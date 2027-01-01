import OMAStatements.S_arxiv_2111_09037_c2

open scoped ENNReal BigOperators Matrix DirectSum
open OMA.S_arxiv_2111_09037_c2

namespace OMA_P_2111_09037_c2

/-! ### Section 0: Walk counts and matrix powers -/

private lemma walks_eq_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (e f : G.Dart), walks G k e f = ((transition G) ^ k) e f
  | 0, e, f => by
      simp [walks, Matrix.one_apply]
  | k + 1, e, f => by
      rw [walks, pow_succ, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [walks_eq_pow G k e g, transition]
      by_cases h : g.snd = f.fst ∧ g.fst ≠ f.snd <;> simp [h]

private lemma walks_cast_eq_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (k : ℕ) (e f : G.Dart), (walks G k e f : ℂ) = ((transitionC G) ^ k) e f
  | 0, e, f => by simp [walks, Matrix.one_apply]
  | k + 1, e, f => by
      rw [walks, pow_succ, Matrix.mul_apply, Nat.cast_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← walks_cast_eq_pow G k e g, transitionC, Matrix.map_apply, transition]
      by_cases h : g.snd = f.fst ∧ g.fst ≠ f.snd <;> simp [h]

private lemma dart_ext {V : Type*} {G : SimpleGraph V} {e f : G.Dart}
    (h1 : e.fst = f.fst) (h2 : e.snd = f.snd) : e = f := by
  cases e; cases f
  simp only [SimpleGraph.Dart.mk.injEq]
  exact Prod.ext h1 h2

private lemma walks_le_lift {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (H : SimpleGraph (Option V))
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hext : ∀ u v, H.Adj (some u) (some v) ↔ G.Adj u v) :
    ∀ (k : ℕ) (e f : G.Dart),
      walks G k e f ≤ walks H k (liftDart hext e) (liftDart hext f)
  | 0, e, f => by
      by_cases h : e = f
      · subst h; simp [walks]
      · have hne : liftDart hext e ≠ liftDart hext f := by
          intro heq
          apply h
          cases e; cases f
          simp only [liftDart, SimpleGraph.Dart.mk.injEq, Prod.mk.injEq, Option.some.injEq] at heq
          exact dart_ext heq.1 heq.2
        simp [walks, h, hne]
  | k + 1, e, f => by
      rw [walks, walks]
      have hinj : Function.Injective (liftDart hext) := by
        intro a b hab
        cases a; cases b
        simp only [liftDart, SimpleGraph.Dart.mk.injEq, Prod.mk.injEq, Option.some.injEq] at hab
        exact dart_ext hab.1 hab.2
      calc ∑ g : G.Dart, (if g.snd = f.fst ∧ g.fst ≠ f.snd then walks G k e g else 0)
          ≤ ∑ g : G.Dart, (if (liftDart hext g).snd = (liftDart hext f).fst ∧
              (liftDart hext g).fst ≠ (liftDart hext f).snd
              then walks H k (liftDart hext e) (liftDart hext g) else 0) := by
            refine Finset.sum_le_sum fun g _ => ?_
            have hcond : (g.snd = f.fst ∧ g.fst ≠ f.snd) ↔
                ((liftDart hext g).snd = (liftDart hext f).fst ∧
                 (liftDart hext g).fst ≠ (liftDart hext f).snd) := by
              simp [liftDart]
            by_cases hc : g.snd = f.fst ∧ g.fst ≠ f.snd
            · simp only [if_pos hc, if_pos (hcond.mp hc)]
              exact walks_le_lift G H hext k e g
            · simp only [if_neg hc, if_neg (mt hcond.mpr hc), le_refl]
        _ = ∑ h ∈ Finset.univ.image (liftDart hext),
              (if h.snd = (liftDart hext f).fst ∧ h.fst ≠ (liftDart hext f).snd
               then walks H k (liftDart hext e) h else 0) := by
            rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
        _ ≤ ∑ h : H.Dart,
              (if h.snd = (liftDart hext f).fst ∧ h.fst ≠ (liftDart hext f).snd
               then walks H k (liftDart hext e) h else 0) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _

/-! ### Section 1a: Parent diagonalizability criterion -/

private lemma trace_pow_eq_sum_mult {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) :
    ∀ r : ℕ, (B ^ r).trace =
      ∑ z ∈ B.charpoly.roots.toFinset, (B.charpoly.roots.count z : ℂ) * z ^ r := by
  classical
  -- Use Schur-free generalized eigenspace decomposition of B.toLin'
  let f : Module.End ℂ (ι → ℂ) := B.toLin'
  have hcp : f.charpoly = B.charpoly := Matrix.charpoly_toLin' B
  have hsplits : f.charpoly.Splits := IsAlgClosed.splits f.charpoly
  have h_eq : ∀ r : ℕ, (B ^ r).trace = LinearMap.trace ℂ (ι → ℂ) (f ^ r) := fun r => by
    have : f ^ r = (B ^ r).toLin' := by
      exact (map_pow (Matrix.toLinAlgEquiv' (n := ι) (R := ℂ)) B r).symm
    rw [this, Matrix.trace_toLin'_eq]
  -- Wait: direct proof via iSup_maxGenEigenspace_eq_top / trace on direct sum
  -- Even simpler: prove via Matrix.charpoly_toLin' and Polynomial.roots.sum:
  -- Using the fact that for any upper-triangularizable / nilpotent + scalar on W_z:
  intro r
  rw [h_eq r]
  have htop : (⨆ z : ℂ, f.maxGenEigenspace z) = ⊤ :=
    Module.End.iSup_maxGenEigenspace_eq_top f
  let S : Finset ℂ := B.charpoly.roots.toFinset
  have hmemS : ∀ z : ℂ, f.maxGenEigenspace z ≠ ⊥ → z ∈ S := by
    intro z hne
    rw [Multiset.mem_toFinset, ← hcp, Polynomial.mem_roots f.charpoly_monic.ne_zero]
    have hev : f.HasEigenvalue z := by
      rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank] at hne
      have hex : ∃ k : ℕ, f.genEigenspace z k ≠ ⊥ := ⟨_, hne⟩
      let k := Nat.find hex
      have hk_ne : f.genEigenspace z k ≠ ⊥ := Nat.find_spec hex
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
        rw [hk0, Nat.cast_zero, Module.End.genEigenspace_zero] at hk_ne
        exact hk_ne rfl
      have hm_eq : f.genEigenspace z (k - 1) = ⊥ :=
        not_not.mp (Nat.find_min hex (Nat.sub_lt hk_pos Nat.one_pos))
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk_ne
      let y : ι → ℂ := ((f - z • LinearMap.id : Module.End ℂ (ι → ℂ)) ^ (k - 1)) x
      have hy0 : y ≠ 0 := by
        intro hy
        have hx_m : x ∈ f.genEigenspace z (k - 1) :=
          Module.End.mem_genEigenspace_nat.mpr hy
        rw [hm_eq] at hx_m
        exact hx0 hx_m
      have hfy : (f - z • LinearMap.id : Module.End ℂ (ι → ℂ)) y = 0 := by
        have hstep : ((f - z • LinearMap.id : Module.End ℂ (ι → ℂ)) ^ k) x = 0 :=
          Module.End.mem_genEigenspace_nat.mp hx
        have hk_succ : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
        rw [hk_succ, pow_succ', Module.End.mul_apply] at hstep
        exact hstep
      exact Module.End.hasEigenvalue_of_hasEigenvector ⟨by
        rw [Module.End.mem_eigenspace_iff]
        exact sub_eq_zero.mp (by simpa [LinearMap.sub_apply] using hfy), hy0⟩
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly f z).mp hev
  have hfin : ∀ z : ℂ, Module.finrank ℂ (f.maxGenEigenspace z) = B.charpoly.roots.count z := by
    intro z
    rw [← hcp, LinearMap.finrank_maxGenEigenspace_eq f z, Polynomial.count_roots]
  have hInd : iSupIndep (fun z : S => f.maxGenEigenspace z.1) :=
    (f.independent_maxGenEigenspace).comp Subtype.val_injective
  have hSup : (⨆ z : S, f.maxGenEigenspace z.1) = ⊤ := by
    rw [eq_top_iff, ← htop]
    refine iSup_le fun z => ?_
    by_cases h : f.maxGenEigenspace z = ⊥
    · simp [h]
    · exact le_iSup_of_le ⟨z, hmemS z h⟩ le_rfl
  have hinv_all : ∀ z : S, ∀ x ∈ f.maxGenEigenspace z.1, f x ∈ f.maxGenEigenspace z.1 :=
    fun z _ hx => Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) z.1 hx
  -- On each invariant subspace W_z, g_z = f^r|_{W_z} satisfies (g_z - z^r)^k = 0!
  have htr_sub : ∀ z : S,
      LinearMap.trace ℂ (f.maxGenEigenspace z.1) ((f.restrict (hinv_all z)) ^ r) =
        (Module.finrank ℂ (f.maxGenEigenspace z.1) : ℂ) * z.1 ^ r := by
    intro z
    let W := f.maxGenEigenspace z.1
    let fW : Module.End ℂ W := f.restrict (hinv_all z)
    have hnil : IsNilpotent (fW - z.1 • LinearMap.id) := by
      have hk := Module.End.maxGenEigenspace_eq_genEigenspace_finrank f z.1
      refine ⟨Module.finrank ℂ (ι → ℂ), ?_⟩
      apply LinearMap.ext
      rintro ⟨x, hx⟩
      apply Subtype.ext
      have hx' : x ∈ f.genEigenspace z.1 (Module.finrank ℂ (ι → ℂ)) := by
        rw [← hk]; exact hx
      change (((fW - z.1 • LinearMap.id : Module.End ℂ W) ^ Module.finrank ℂ (ι → ℂ)) ⟨x, hx⟩).1 = 0
      have hcoe : ∀ m (y : W), (((fW - z.1 • LinearMap.id : Module.End ℂ W) ^ m) y).1 =
          ((f - z.1 • LinearMap.id : Module.End ℂ (ι → ℂ)) ^ m) y.1 := by
        intro m
        induction m with
        | zero => intro y; rfl
        | succ m ih =>
          intro y
          rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
          change f ((((fW - z.1 • LinearMap.id : Module.End ℂ W) ^ m) y).1) -
              z.1 • (((fW - z.1 • LinearMap.id : Module.End ℂ W) ^ m) y).1 = _
          rw [ih]; rfl
      rw [hcoe]
      exact Module.End.mem_genEigenspace_nat.mp hx'
    have hnil_r : IsNilpotent (fW ^ r - z.1 ^ r • LinearMap.id) := by
      let q : Module.End ℂ W := ∑ j ∈ Finset.range r, z.1 ^ (r - 1 - j) • fW ^ j
      have hfac : ∀ m : ℕ, fW ^ m - z.1 ^ m • LinearMap.id =
          (fW - z.1 • LinearMap.id) * ∑ j ∈ Finset.range m, z.1 ^ (m - 1 - j) • fW ^ j := by
        intro m
        induction m with
        | zero => ext x; simp
        | succ m ih =>
          rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul,
            mul_add]
          have hsum_eq : ∑ j ∈ Finset.range m, z.1 ^ (m - j) • fW ^ j =
              z.1 • ∑ j ∈ Finset.range m, z.1 ^ (m - 1 - j) • fW ^ j := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            have hlt : j < m := Finset.mem_range.mp hj
            rw [smul_smul, ← pow_succ', show m - 1 - j + 1 = m - j by omega]
          rw [hsum_eq, mul_smul_comm, ← ih]
          ext x
          simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
            LinearMap.id_apply, Module.End.mul_apply, pow_succ', map_sub, map_smul,
            smul_smul, smul_sub]
          abel
      have hcomm : Commute (fW - z.1 • LinearMap.id) q := by
        refine Commute.sum_right _ _ _ fun j _ => ?_
        have hc : Commute (fW - z.1 • LinearMap.id) fW := by
          ext x; simp [Module.End.mul_apply, map_sub, map_smul]
        exact Commute.smul_right (hc.pow_right j) _
      obtain ⟨n, hn⟩ := hnil
      refine ⟨n, ?_⟩
      rw [hfac r, hcomm.mul_pow, hn, zero_mul]
    have htr0 : LinearMap.trace ℂ W (fW ^ r - z.1 ^ r • LinearMap.id) = 0 :=
      (LinearMap.isNilpotent_trace_of_isNilpotent hnil_r).eq_zero
    have hsub : LinearMap.trace ℂ W (fW ^ r - z.1 ^ r • LinearMap.id) =
        LinearMap.trace ℂ W (fW ^ r) - z.1 ^ r * LinearMap.trace ℂ W LinearMap.id := by
      rw [show (fW ^ r - z.1 ^ r • LinearMap.id) =
        (fW ^ r : W →ₗ[ℂ] W) + (-(z.1 ^ r)) • (LinearMap.id : W →ₗ[ℂ] W) by
          ext x; simp [sub_eq_add_neg],
        map_add, map_smul, smul_eq_mul]; ring
    rw [hsub, LinearMap.trace_id, sub_eq_zero] at htr0
    simpa [mul_comm] using htr0
  -- Trace of f^r equals sum of traces over direct sum summands via Module.Basis.mk
  have hInt : DirectSum.IsInternal (fun z : S => f.maxGenEigenspace z.1) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hInd hSup
  let bW : ∀ z : S, Module.Basis (Fin (Module.finrank ℂ (f.maxGenEigenspace z.1))) ℂ
      (f.maxGenEigenspace z.1) := fun z => Module.finBasis ℂ _
  let I := Sigma (fun z : S => Fin (Module.finrank ℂ (f.maxGenEigenspace z.1)))
  let vB : I → (ι → ℂ) := fun p => (bW p.1 p.2).1
  have hlin : LinearIndependent ℂ vB := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let d : ⨁ z : S, f.maxGenEigenspace z.1 :=
      ∑ z : S, DirectSum.of (fun w : S => f.maxGenEigenspace w.1) z
        (∑ j, c ⟨z, j⟩ • bW z j)
    have hd0 : DirectSum.coeLinearMap (fun w : S => f.maxGenEigenspace w.1) d = 0 := by
      simp only [d, map_sum, DirectSum.coeLinearMap_of, Submodule.coe_sum, Submodule.coe_smul]
      rwa [Fintype.sum_sigma] at hc
    have hd_eq : d = 0 := hInt.1 (by rwa [map_zero])
    intro ⟨z, j⟩
    have hsub0 : ∑ j', c ⟨z, j'⟩ • bW z j' = 0 := by
      have hcoord := congrArg (fun x : ⨁ w : S, f.maxGenEigenspace w.1 => x z) hd_eq
      dsimp only [d] at hcoord
      rw [DFinsupp.finsetSum_apply, DFinsupp.zero_apply] at hcoord
      rw [Finset.sum_eq_single z] at hcoord
      · simpa [DirectSum.of_eq_same] using hcoord
      · intro w _ hne; exact DirectSum.of_eq_of_ne w z _ hne.symm
      · intro h; exact (h (Finset.mem_univ z)).elim
    exact Fintype.linearIndependent_iff.mp (bW z).linearIndependent (fun j' => c ⟨z, j'⟩) hsub0 j
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range vB) := by
    rw [← hSup]
    refine iSup_le fun z x hx => ?_
    have hx_eq : x = ∑ j, ((bW z).repr ⟨x, hx⟩ j) • vB ⟨z, j⟩ := by
      calc x = (⟨x, hx⟩ : f.maxGenEigenspace z.1).1 := rfl
        _ = (∑ j, ((bW z).repr ⟨x, hx⟩ j) • bW z j).1 := by rw [(bW z).sum_repr ⟨x, hx⟩]
        _ = ∑ j, ((bW z).repr ⟨x, hx⟩ j) • vB ⟨z, j⟩ := by
              rw [Submodule.coe_sum]
              exact Finset.sum_congr rfl fun j _ => rfl
    rw [hx_eq]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨z, j⟩, rfl⟩)
  let b : Module.Basis I ℂ (ι → ℂ) := Module.Basis.mk hlin hspan
  have htr_sum : LinearMap.trace ℂ (ι → ℂ) (f ^ r) =
      ∑ z : S, LinearMap.trace ℂ (f.maxGenEigenspace z.1)
        ((f.restrict (hinv_all z)) ^ r) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b (f ^ r), Matrix.trace, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun z _ => ?_
    let fW := f.restrict (hinv_all z)
    rw [LinearMap.trace_eq_matrix_trace ℂ (bW z) (fW ^ r), Matrix.trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    have hpow : ∀ m (x : f.maxGenEigenspace z.1), (f ^ m) x.1 = ((fW ^ m) x).1 := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ih =>
        intro x
        rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
        rfl
    have hbj : b ⟨z, j⟩ = (bW z j).1 := by simp [b, vB]
    have hdecomp : (f ^ r) (b ⟨z, j⟩) =
        ∑ j', ((bW z).repr ((fW ^ r) (bW z j)) j') • b ⟨z, j'⟩ := by
      rw [hbj, hpow r (bW z j)]
      calc ((fW ^ r) (bW z j)).1
          = (∑ j', ((bW z).repr ((fW ^ r) (bW z j)) j') • bW z j').1 := by
              rw [(bW z).sum_repr ((fW ^ r) (bW z j))]
        _ = ∑ j', ((bW z).repr ((fW ^ r) (bW z j)) j') • b ⟨z, j'⟩ := by
              rw [Submodule.coe_sum]
              exact Finset.sum_congr rfl fun j' _ => by simp [b, vB]
    rw [hdecomp, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single j]
    · rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · intro j' _ hne
      have hne' : (⟨z, j'⟩ : I) ≠ ⟨z, j⟩ := fun h => hne (eq_of_heq (Sigma.mk.inj h).2)
      rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne'.symm, smul_zero]
    · intro h; exact (h (Finset.mem_univ j)).elim
  rw [htr_sum, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [htr_sub z, hfin z.1]

private lemma rank_closedCounts_eq_card_roots {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (closedCounts G).rank = (transitionC G).charpoly.roots.toFinset.card := by
  classical
  let B := transitionC G
  let N := Fintype.card G.Dart
  let S : Finset ℂ := B.charpoly.roots.toFinset
  have hS_le : S.card ≤ N := by
    calc S.card = B.charpoly.roots.toFinset.card := rfl
      _ ≤ B.charpoly.roots.card := Multiset.toFinset_card_le _
      _ ≤ B.charpoly.natDegree := Polynomial.card_roots' _
      _ = N := B.charpoly_natDegree_eq_dim
  let Vmat : Matrix S (Fin N) ℂ := fun z k => z.1 ^ k.val
  let Dmat : Matrix S S ℂ := Matrix.diagonal fun z => (B.charpoly.roots.count z.1 : ℂ)
  have hfac : closedCounts G = Vmatᵀ * Dmat * Vmat := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [closedCounts, Matrix.mul_apply, Vmat, Dmat,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    calc ∑ e : G.Dart, (walks G (i.val + j.val) e e : ℂ)
        = (B ^ (i.val + j.val)).trace := by
            simp only [Matrix.trace, Matrix.diag_apply]
            exact Finset.sum_congr rfl fun e _ => walks_cast_eq_pow G (i.val + j.val) e e
      _ = ∑ z ∈ S, (B.charpoly.roots.count z : ℂ) * z ^ (i.val + j.val) :=
            trace_pow_eq_sum_mult B (i.val + j.val)
      _ = ∑ z : S, (fun z k => z.1 ^ k.val)ᵀ i z * (B.charpoly.roots.count z.1 : ℂ) * z.1 ^ j.val := by
            rw [← Finset.sum_coe_sort S]
            exact Finset.sum_congr rfl fun z _ => by
              change (B.charpoly.roots.count z.1 : ℂ) * z.1 ^ (i.val + j.val) =
                z.1 ^ i.val * (B.charpoly.roots.count z.1 : ℂ) * z.1 ^ j.val
              rw [pow_add]; ring
  -- Vmatᵀ has trivial kernel (Lagrange interpolation on S with deg < |S| ≤ N)
  have hVT_inj : ∀ y : S → ℂ, Vmatᵀ.mulVec y = 0 → y = 0 := by
    intro y hy
    funext z0
    let p : Polynomial ℂ := ∏ w ∈ S.erase z0.1, (Polynomial.X - Polynomial.C w)
    have hp_deg : p.natDegree < S.card := by
      calc p.natDegree ≤ ∑ w ∈ S.erase z0.1, (Polynomial.X - Polynomial.C w).natDegree :=
              Polynomial.natDegree_prod_le _ _
        _ = (S.erase z0.1).card := by
              rw [show (S.erase z0.1).card = ∑ _w ∈ S.erase z0.1, 1 by simp]
              exact Finset.sum_congr rfl fun w _ => Polynomial.natDegree_X_sub_C w
        _ = S.card - 1 := Finset.card_erase_of_mem z0.2
        _ < S.card := Nat.sub_lt (Finset.card_pos.mpr ⟨z0.1, z0.2⟩) Nat.one_pos
    have hsum0 : ∑ z : S, p.eval z.1 * y z = 0 := by
      calc ∑ z : S, p.eval z.1 * y z
          = ∑ z : S, (∑ k ∈ Finset.range S.card, p.coeff k * z.1 ^ k) * y z := by
              refine Finset.sum_congr rfl fun z _ => ?_
              congr 1
              exact Polynomial.eval_eq_sum_range' hp_deg z.1
        _ = ∑ k ∈ Finset.range S.card, p.coeff k * ∑ z : S, z.1 ^ k * y z := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => by
                refine Finset.sum_congr rfl fun z _ => by ring
        _ = 0 := by
              refine Finset.sum_eq_zero fun k hk => ?_
              have hkn : k < N := lt_of_lt_of_le (Finset.mem_range.mp hk) hS_le
              have hk0 := congrFun hy ⟨k, hkn⟩
              have hk0' : ∑ z : S, z.1 ^ k * y z = 0 := by
                change ∑ z : S, z.1 ^ k * y z = 0 at hk0
                exact hk0
              rw [hk0', mul_zero]
    have hsingle : ∑ z : S, p.eval z.1 * y z = p.eval z0.1 * y z0 := by
      refine Finset.sum_eq_single z0 ?_ (fun h => (h (Finset.mem_univ z0)).elim)
      intro z _ hne
      have hmem : z.1 ∈ S.erase z0.1 := Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h), z.2⟩
      have hev0 : p.eval z.1 = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hmem (by simp)
      rw [hev0, zero_mul]
    rw [hsingle] at hsum0
    have hpne : p.eval z0.1 ≠ 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun w hw => ?_
      simp [sub_ne_zero, (Finset.mem_erase.mp hw).1.symm]
    exact (mul_eq_zero.mp hsum0).resolve_left hpne
  have hD_inj : ∀ y : S → ℂ, Dmat.mulVec y = 0 → y = 0 := by
    intro y hy
    funext z
    have hz := congrFun hy z
    simp only [Dmat, Matrix.mulVec_diagonal, Pi.zero_apply] at hz
    have hcnt : (B.charpoly.roots.count z.1 : ℂ) ≠ 0 := by
      exact_mod_cast (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp z.2)).ne'
    exact (mul_eq_zero.mp hz).resolve_left hcnt
  have hker : LinearMap.ker (closedCounts G).mulVecLin = LinearMap.ker Vmat.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, hfac, ← Matrix.mulVec_mulVec]
    constructor
    · intro h
      exact hD_inj _ (hVT_inj _ h)
    · intro h
      simp [h]
  have hrank_cc := LinearMap.finrank_range_add_finrank_ker (closedCounts G).mulVecLin
  have hdim_N : Module.finrank ℂ (Fin (Fintype.card G.Dart) → ℂ) = N := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hdim_S : Module.finrank ℂ (S → ℂ) = S.card := by
    rw [Module.finrank_pi, Fintype.card_coe]
  rw [hdim_N] at hrank_cc
  rw [Matrix.rank, Nat.eq_sub_of_add_eq hrank_cc, hker]
  have hV_surj : Function.Surjective Vmat.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    have hinj : Function.Injective Vmatᵀ.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      exact hVT_inj
    have hrk : Vmat.rank = Fintype.card S := by
      rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hinj,
        Module.finrank_pi]
    exact Submodule.eq_top_of_finrank_eq (by rw [← Matrix.rank, hrk, Module.finrank_pi])
  have hrkV : Module.finrank ℂ (LinearMap.range Vmat.mulVecLin) = S.card := by
    rw [LinearMap.range_eq_top.mpr hV_surj, finrank_top, hdim_S]
  have hdim := LinearMap.finrank_range_add_finrank_ker Vmat.mulVecLin
  have hdim_N' : Module.finrank ℂ (Fin N → ℂ) = N := by rw [Module.finrank_pi, Fintype.card_fin]
  rw [hrkV, hdim_N'] at hdim
  change N - Module.finrank ℂ ↥Vmat.mulVecLin.ker = S.card
  omega

private lemma rank_openCounts_eq_natDegree_minpoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (openCounts G).rank = (minpoly ℂ (transitionC G)).natDegree := by
  classical
  let B := transitionC G
  let N := Fintype.card G.Dart
  let φ : Polynomial ℂ →ₗ[ℂ] (G.Dart × G.Dart → ℂ) :=
    { toFun := fun p ef => (Polynomial.aeval B p) ef.1 ef.2
      map_add' := fun p q => by funext ef; simp [map_add]
      map_smul' := fun c p => by funext ef; simp [map_smul] }
  have hrange : LinearMap.range (openCounts G).mulVecLin = LinearMap.range φ := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      refine ⟨∑ k : Fin N, v k • Polynomial.X ^ k.val, ?_⟩
      funext ef
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, map_pow,
        Polynomial.aeval_X, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, openCounts]
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, ← walks_cast_eq_pow G k.val ef.1 ef.2, mul_comm]
    · rintro _ ⟨p, rfl⟩
      have hpow_mem : ∀ k : ℕ, (fun ef : G.Dart × G.Dart => (B ^ k) ef.1 ef.2) ∈
          LinearMap.range (openCounts G).mulVecLin := by
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          by_cases hk : k < N
          · refine ⟨Pi.single ⟨k, hk⟩ 1, ?_⟩
            funext ef
            change ∑ i : Fin N, (walks G i.val ef.1 ef.2 : ℂ) *
              (Pi.single (M := fun _ : Fin N => ℂ) ⟨k, hk⟩ (1 : ℂ)) i = (B ^ k) ef.1 ef.2
            rw [Finset.sum_eq_single ⟨k, hk⟩]
            · rw [Pi.single_eq_same, mul_one]; exact walks_cast_eq_pow G k ef.1 ef.2
            · intro i _ hne; rw [Pi.single_eq_of_ne hne, mul_zero]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · have hch := Matrix.aeval_self_charpoly B
            have hdeg : B.charpoly.natDegree = N := B.charpoly_natDegree_eq_dim
            have hmon : B.charpoly.Monic := B.charpoly_monic
            have hpow_ch : Polynomial.aeval B (Polynomial.X ^ (k - N) * B.charpoly) = 0 := by
              rw [map_mul, hch, mul_zero]
            have hsum_eq : B ^ k =
                - ∑ j ∈ Finset.range N, B.charpoly.coeff j • B ^ (k - N + j) := by
              have hexp : B.charpoly = Polynomial.X ^ N +
                  ∑ j ∈ Finset.range N, Polynomial.C (B.charpoly.coeff j) * Polynomial.X ^ j := by
                have hsum := B.charpoly.as_sum_range_C_mul_X_pow
                rw [hdeg, Finset.sum_range_succ, ← hdeg, hmon.coeff_natDegree, hdeg,
                  map_one, one_mul, add_comm] at hsum
                exact hsum
              rw [hexp, mul_add, Finset.mul_sum] at hpow_ch
              simp only [map_add, map_sum, map_mul, map_pow, Polynomial.aeval_X,
                Polynomial.aeval_C, Algebra.smul_def] at hpow_ch
              have hXN : B ^ (k - N) * B ^ N = B ^ k := by
                rw [← pow_add, show k - N + N = k by omega]
              have hrest : ∀ j ∈ Finset.range N,
                  B ^ (k - N) * (algebraMap ℂ _ (B.charpoly.coeff j) * B ^ j) =
                    B.charpoly.coeff j • B ^ (k - N + j) := fun j _ => by
                rw [← mul_assoc, ← Algebra.commutes, mul_assoc, ← pow_add, ← Algebra.smul_def]
              rw [hXN, Finset.sum_congr rfl hrest] at hpow_ch
              exact eq_neg_of_add_eq_zero_left hpow_ch
            have hmem : (fun ef : G.Dart × G.Dart =>
                (- ∑ j ∈ Finset.range N, B.charpoly.coeff j • B ^ (k - N + j)) ef.1 ef.2) ∈
                LinearMap.range (openCounts G).mulVecLin := by
              have : (fun ef : G.Dart × G.Dart =>
                  (- ∑ j ∈ Finset.range N, B.charpoly.coeff j • B ^ (k - N + j)) ef.1 ef.2) =
                  - ∑ j ∈ Finset.range N, B.charpoly.coeff j •
                    (fun ef : G.Dart × G.Dart => (B ^ (k - N + j)) ef.1 ef.2) := by
                funext ef; simp [Matrix.sum_apply, Finset.sum_apply]
              rw [this]
              refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
              have hjlt : j < N := Finset.mem_range.mp hj
              exact Submodule.smul_mem _ _ (ih (k - N + j) (by omega))
            rwa [← hsum_eq] at hmem
      have hdecomp : p = ∑ k ∈ Finset.range (p.natDegree + 1),
          p.coeff k • Polynomial.X ^ k := by
        simpa [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul] using
          p.as_sum_range_C_mul_X_pow
      have hφeq : φ p = ∑ k ∈ Finset.range (p.natDegree + 1),
          p.coeff k • (fun ef : G.Dart × G.Dart => (B ^ k) ef.1 ef.2) := by
        conv_lhs => rw [hdecomp]
        funext ef
        simp [φ, map_sum, map_smul, map_pow, Matrix.sum_apply, Finset.sum_apply]
      rw [hφeq]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hpow_mem k)
  rw [Matrix.rank, hrange]
  -- finrank (range φ) = natDegree (minpoly ℂ B) via quotient by Ideal.span {minpoly ℂ B}
  let m := minpoly ℂ B
  have hmon : m.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral B)
  have hmem_ker : ∀ p : Polynomial ℂ, p ∈ LinearMap.ker φ ↔ m ∣ p := by
    intro p
    rw [LinearMap.mem_ker]
    constructor
    · intro hp
      have h0 : Polynomial.aeval B p = 0 := by
        ext e f; exact congrFun hp (e, f)
      exact minpoly.dvd ℂ B h0
    · rintro ⟨q, rfl⟩
      funext ef
      change (Polynomial.aeval B (m * q)) ef.1 ef.2 = 0
      rw [map_mul, minpoly.aeval ℂ B, zero_mul]
      rfl
  -- Build isomorphism (Fin m.natDegree → ℂ) ≃ₗ[ℂ] LinearMap.range φ
  let d := m.natDegree
  let ψ : (Fin d → ℂ) →ₗ[ℂ] (G.Dart × G.Dart → ℂ) :=
    φ.comp
      { toFun := fun c => ∑ k : Fin d, c k • Polynomial.X ^ k.val
        map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          rw [RingHom.id_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul] }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    let p : Polynomial ℂ := ∑ k : Fin d, c k • Polynomial.X ^ k.val
    have hdvd : m ∣ p := (hmem_ker p).mp hc
    have hp0 : p = 0 := by
      by_contra hpne
      have hle := Polynomial.natDegree_le_of_dvd hdvd hpne
      have hlt : p.natDegree < d := by
        calc p.natDegree
            ≤ (Finset.univ : Finset (Fin d)).sup (fun k => (c k • Polynomial.X ^ k.val).natDegree) :=
                Polynomial.natDegree_sum_le _ _
          _ < d := by
                have hdpos : 0 < d := by
                  by_contra h0; push Not at h0
                  have hm0 : m = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon (by omega)
                  -- impossible only if N > 0; if N = 0 then d = 0 and Fin 0 → ℂ is empty!
                  have : ∀ k : Fin d, False := fun k => by have := k.isLt; omega
                  exact hpne (by simp [p, Finset.univ_eq_empty_iff.mpr ⟨this⟩])
                rw [Finset.sup_lt_iff hdpos]
                intro k _
                exact lt_of_le_of_lt (Polynomial.natDegree_smul_le _ _)
                  (by rw [Polynomial.natDegree_X_pow]; exact k.isLt)
      omega
    funext k
    have := congrArg (fun q : Polynomial ℂ => q.coeff k.val) hp0
    simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_smul, Polynomial.coeff_X_pow,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single k] at this
    · simpa using this
    · intro j _ hne; simp [Fin.val_ne_of_ne hne.symm]
    · intro h; exact (h (Finset.mem_univ k)).elim
  have hψ_range : LinearMap.range ψ = LinearMap.range φ := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨c, rfl⟩; exact ⟨_, rfl⟩
    · rintro _ ⟨p, rfl⟩
      by_cases hd0 : d = 0
      · have hm1 : m = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon hd0
        have hp0 : φ p = 0 := (hmem_ker p).mpr (hm1 ▸ one_dvd p)
        exact ⟨0, by simp [hp0]⟩
      · let r := p %ₘ m
        have hm_ne1 : m ≠ 1 := fun h => hd0 (by change m.natDegree = 0; rw [h, Polynomial.natDegree_one])
        have hrem_deg : r.natDegree < d := Polynomial.natDegree_modByMonic_lt p hmon hm_ne1
        have heq_φ : φ r = φ p := by
          have : p - r ∈ LinearMap.ker φ := by
            rw [hmem_ker]
            exact ⟨p /ₘ m, by
              have hdiv := Polynomial.modByMonic_add_div p m
              dsimp only [r]
              linear_combination hdiv.symm⟩
          rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
          exact this.symm
        refine ⟨fun k => r.coeff k.val, ?_⟩
        rw [← heq_φ]
        change φ (∑ k : Fin d, r.coeff k.val • Polynomial.X ^ k.val) = φ r
        congr 1
        symm
        have := r.as_sum_range' d hrem_deg
        rw [← Fin.sum_univ_eq_sum_range] at this
        simpa [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul] using this
  rw [← hψ_range, LinearMap.finrank_range_of_inj hψ_inj, Module.finrank_pi, Fintype.card_fin]
  all_goals exact (Algebra.IsIntegral.isIntegral B)

private lemma part1_diag {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((⨆ z : ℂ, Module.End.eigenspace (transitionC G).toLin' z) = ⊤) ↔
      (openCounts G).rank = (closedCounts G).rank := by
  classical
  let B := transitionC G
  let f : Module.End ℂ (G.Dart → ℂ) := B.toLin'
  let m : Polynomial ℂ := minpoly ℂ B
  let S : Finset ℂ := B.charpoly.roots.toFinset
  rw [rank_openCounts_eq_natDegree_minpoly G, rank_closedCounts_eq_card_roots G]
  have hmon : m.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral B)
  have hsplits : m.Splits := IsAlgClosed.splits m
  have hroots_eq : m.roots.toFinset = S := by
    ext z
    simp only [S, Multiset.mem_toFinset, Polynomial.mem_roots hmon.ne_zero,
      Polynomial.mem_roots B.charpoly_monic.ne_zero, Polynomial.IsRoot.def]
    constructor
    · intro hz
      have hdvd : m ∣ B.charpoly := minpoly.dvd ℂ B (Matrix.aeval_self_charpoly B)
      obtain ⟨q, hq⟩ := hdvd
      rw [hq, Polynomial.eval_mul, hz, zero_mul]
    · intro hz
      have hcp : f.charpoly = B.charpoly := Matrix.charpoly_toLin' B
      have hev : f.HasEigenvalue z :=
        (Module.End.hasEigenvalue_iff_isRoot_charpoly f z).mpr (by rwa [hcp])
      obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
      have h0 : (Polynomial.aeval B m).mulVec v = 0 := by rw [minpoly.aeval ℂ B]; simp
      have hact : ∀ p : Polynomial ℂ, (Polynomial.aeval B p).mulVec v = (p.eval z) • v := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p q hp hq => simp [map_add, Matrix.add_mulVec, hp, hq, add_smul]
        | monomial k a =>
          simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.smul_def,
            ← Matrix.mulVec_mulVec]
          have hpow : ∀ r : ℕ, (B ^ r).mulVec v = z ^ r • v := by
            intro r
            induction r with
            | zero => simp
            | succ r ihr =>
              rw [pow_succ', ← Matrix.mulVec_mulVec, ihr, Matrix.mulVec_smul]
              have hBv : B.mulVec v = z • v := by simpa [f] using hv.1
              rw [hBv, smul_smul, mul_comm, pow_succ']
          rw [hpow k]
          ext i
          simp [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal, mul_assoc]
      rw [hact m] at h0
      exact (smul_eq_zero.mp h0).resolve_right hv.2
  have hS_le : S.card ≤ m.natDegree := by
    rw [← hroots_eq]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' m)
  let P : Polynomial ℂ := ∏ z ∈ S, (Polynomial.X - Polynomial.C z)
  have hP_mon : P.Monic := Polynomial.monic_prod_of_monic _ _ fun z _ => Polynomial.monic_X_sub_C z
  have hP_deg : P.natDegree = S.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun z _ => Polynomial.monic_X_sub_C z]
    simp [Polynomial.natDegree_X_sub_C]
  have hP_dvd_m : P ∣ m := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro z1 hz1 z2 hz2 hne
      exact Polynomial.pairwise_coprime_X_sub_C Function.injective_id hne
    · intro z hz
      rw [← hroots_eq, Multiset.mem_toFinset, Polynomial.mem_roots hmon.ne_zero] at hz
      exact Polynomial.dvd_iff_isRoot.mpr hz
  constructor
  · intro htop
    have hP0 : Polynomial.aeval B P = 0 := by
      have hlin0 : (Polynomial.aeval f P) = 0 := by
        have hle : (⨆ z : ℂ, f.eigenspace z) ≤ LinearMap.ker (Polynomial.aeval f P) := by
          refine iSup_le fun z v hv => ?_
          rw [LinearMap.mem_ker]
          by_cases hv0 : v = 0
          · simp [hv0]
          · have hz : z ∈ S := by
              rw [Multiset.mem_toFinset, ← Matrix.charpoly_toLin' B,
                Polynomial.mem_roots f.charpoly_monic.ne_zero]
              exact (Module.End.hasEigenvalue_iff_isRoot_charpoly f z).mp
                (Module.End.hasEigenvalue_iff.mpr (by
                  intro hbot; exact hv0 (by rw [hbot] at hv; exact hv)))
            have hfac : P = (∏ w ∈ S.erase z, (Polynomial.X - Polynomial.C w)) *
                (Polynomial.X - Polynomial.C z) := by
              rw [Finset.prod_erase_mul S _ hz]
            rw [hfac, map_mul, Module.End.mul_apply]
            have hz0 : (Polynomial.aeval f (Polynomial.X - Polynomial.C z)) v = 0 := by
              simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
                Module.algebraMap_end_apply]
              exact sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp hv)
            rw [hz0, map_zero]
        rw [htop, top_le_iff] at hle
        apply LinearMap.ext
        intro v
        have hv : v ∈ LinearMap.ker (Polynomial.aeval f P) := by rw [hle]; trivial
        exact LinearMap.mem_ker.mp hv
      ext e f_
      have h := congrFun (LinearMap.ext_iff.mp hlin0 (Pi.single f_ 1)) e
      have heq : (Polynomial.aeval f P) = (Polynomial.aeval B P).toLin' := by
        exact Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (n := G.Dart) (R := ℂ)).toAlgHom B P
      rw [heq] at h
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq'] using h
    have hm_dvd_P : m ∣ P := minpoly.dvd ℂ B hP0
    have hdeg_le := Polynomial.natDegree_le_of_dvd hm_dvd_P hP_mon.ne_zero
    rw [hP_deg] at hdeg_le
    exact le_antisymm hdeg_le hS_le
  · intro hdeg
    have hm_eq_P : m = P := by
      change m.natDegree = S.card at hdeg
      have hle : m.natDegree ≤ P.natDegree := by omega
      exact (Polynomial.eq_of_monic_of_associated hP_mon hmon
        (Polynomial.associated_of_dvd_of_natDegree_le hP_dvd_m hmon.ne_zero hle)).symm
    rw [eq_top_iff]
    intro v _
    by_cases hS0 : S = ∅
    · have : G.Dart → ℂ := v
      have hdeg0 : B.charpoly.natDegree = 0 := by
        by_contra hne
        have hpos : 0 < B.charpoly.roots.card := by
          rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits B.charpoly)]
          omega
        obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
        exact Finset.notMem_empty z (hS0 ▸ Multiset.mem_toFinset.mpr hz)
      have hcard0 : Fintype.card G.Dart = 0 := by rwa [B.charpoly_natDegree_eq_dim] at hdeg0
      have : IsEmpty G.Dart := Fintype.card_eq_zero_iff.mp hcard0
      have hv0 : v = 0 := Subsingleton.elim v 0
      rw [hv0]; exact zero_mem _
    · -- Lagrange polynomials sum to 1
      let lag (z : ℂ) : Polynomial ℂ :=
        Polynomial.C ((∏ w ∈ S.erase z, (z - w))⁻¹) *
          ∏ w ∈ S.erase z, (Polynomial.X - Polynomial.C w)
      have hsum_lag : ∑ z ∈ S, lag z = 1 := by
        have hdiff_deg : (∑ z ∈ S, lag z - 1).natDegree < S.card := by
          have h1 : (∑ z ∈ S, lag z).natDegree < S.card := by
            have hneS : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
            calc (∑ z ∈ S, lag z).natDegree
                ≤ S.sup (fun z => (lag z).natDegree) := Polynomial.natDegree_sum_le _ _
              _ < S.card := by
                  rw [Finset.sup_lt_iff hneS]
                  intro z hz
                  calc (lag z).natDegree
                      ≤ (∏ w ∈ S.erase z, (Polynomial.X - Polynomial.C w)).natDegree :=
                          Polynomial.natDegree_C_mul_le _ _
                    _ ≤ ∑ w ∈ S.erase z, (Polynomial.X - Polynomial.C w).natDegree :=
                          Polynomial.natDegree_prod_le _ _
                    _ = (S.erase z).card := by
                          rw [show (S.erase z).card = ∑ _w ∈ S.erase z, 1 by simp]
                          exact Finset.sum_congr rfl fun w _ => Polynomial.natDegree_X_sub_C w
                    _ = S.card - 1 := Finset.card_erase_of_mem hz
                    _ < S.card := Nat.sub_lt hneS Nat.one_pos
          exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
            (max_lt h1 (by simp [Finset.nonempty_iff_ne_empty.mpr hS0]))
        by_contra hne
        have hsub_ne : ∑ z ∈ S, lag z - 1 ≠ 0 := sub_ne_zero.mpr hne
        have hroots_sub : S ⊆ (∑ z ∈ S, lag z - 1).roots.toFinset := by
          intro z hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
            Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_finsetSum]
          rw [Finset.sum_eq_single z]
          · have hden : ∏ w ∈ S.erase z, (z - w) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr (Finset.mem_erase.mp hw).1.symm
            simp [lag, Polynomial.eval_prod, inv_mul_cancel₀ hden]
          · intro w hw hne'
            have hmem : z ∈ S.erase w := Finset.mem_erase.mpr ⟨hne'.symm, hz⟩
            rw [show (lag w).eval z = (∏ x ∈ S.erase w, (w - x))⁻¹ * ∏ x ∈ S.erase w, (z - x) by
              simp [lag, Polynomial.eval_prod], Finset.prod_eq_zero hmem (sub_self z), mul_zero]
          · intro h; exact (h hz).elim
        have hcard_le := (Finset.card_le_card hroots_sub).trans
          ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
        omega
      have hv_decomp : v = ∑ z ∈ S, (Polynomial.aeval f (lag z)) v := by
        have := congrArg (fun p => (Polynomial.aeval f p) v) hsum_lag
        simpa [map_sum, LinearMap.sum_apply] using this.symm
      rw [hv_decomp]
      refine Submodule.sum_mem _ fun z hz => ?_
      refine Submodule.mem_iSup_of_mem z ?_
      rw [Module.End.mem_eigenspace_iff]
      have h0 : (Polynomial.aeval f ((Polynomial.X - Polynomial.C z) * lag z)) v = 0 := by
        have hmul : (Polynomial.X - Polynomial.C z) * lag z =
            Polynomial.C ((∏ w ∈ S.erase z, (z - w))⁻¹) * P := by
          simp only [lag, P]
          rw [← mul_assoc, mul_comm (Polynomial.X - Polynomial.C z), mul_assoc,
            Finset.mul_prod_erase S (fun w => Polynomial.X - Polynomial.C w) hz]
        rw [hmul, ← hm_eq_P, map_mul]
        have hm0 : Polynomial.aeval f m = 0 := by
          have heq : Polynomial.aeval f m = (Polynomial.aeval B m).toLin' := by
            exact Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (n := G.Dart) (R := ℂ)).toAlgHom B m
          rw [heq, minpoly.aeval ℂ B, map_zero]
        rw [hm0, mul_zero, LinearMap.zero_apply]
      simp only [map_mul, Module.End.mul_apply, map_sub, Polynomial.aeval_X,
        Polynomial.aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply] at h0
      exact sub_eq_zero.mp h0

/-! ### Section 1b: Perron monotonicity and Gelfand row-sum bound -/

section PerronSection
open scoped Matrix.Norms.Operator

private lemma linfty_norm_pow_transitionC {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ‖(transitionC G) ^ k‖₊ = Finset.univ.sup (fun e : G.Dart => ∑ f : G.Dart, (walks G k e f : NNReal)) := by
  rw [← NNReal.coe_inj, coe_nnnorm, Matrix.linfty_opNorm_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le (f := fun i : G.Dart => ∑ j : G.Dart, ‖((transitionC G) ^ k) i j‖₊)
      fun e _ => ?_
    have hsum : ∑ f : G.Dart, ‖((transitionC G) ^ k) e f‖₊ =
        ∑ f : G.Dart, (walks G k e f : NNReal) :=
      Finset.sum_congr rfl fun f _ => by rw [← walks_cast_eq_pow G k e f, Complex.nnnorm_natCast]
    rw [hsum]
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun e' : G.Dart => ∑ f : G.Dart, (walks G k e' f : NNReal)) (Finset.mem_univ e))
  · by_cases hE : IsEmpty G.Dart
    · have := hE; simp
    · have : Nonempty G.Dart := not_isEmpty_iff.mp hE
      refine NNReal.coe_le_coe.mpr (Finset.sup_le fun e _ => ?_)
      have hsum : ∑ f : G.Dart, (walks G k e f : NNReal) =
          ∑ f : G.Dart, ‖((transitionC G) ^ k) e f‖₊ :=
        Finset.sum_congr rfl fun f _ => by rw [← walks_cast_eq_pow G k e f, Complex.nnnorm_natCast]
      rw [hsum]
      exact Finset.le_sup (f := fun e' : G.Dart => ∑ f : G.Dart, ‖((transitionC G) ^ k) e' f‖₊) (Finset.mem_univ e)

private lemma part1_perron {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (H : SimpleGraph (Option V))
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hext : ∀ u v, H.Adj (some u) (some v) ↔ G.Adj u v) :
    perron G ≤ perron H ∧ ∀ k : ℕ, 0 < k →
      perron H ≤ (↑(Finset.univ.sup (fun e : H.Dart => ∑ f : H.Dart, walks H k e f)) :
        ℝ≥0∞) ^ (1 / (k : ℝ)) := by
  constructor
  · by_cases hE : IsEmpty G.Dart
    · have := hE
      have : perron G = 0 := by
        simp [perron, spectralRadius, spectrum, Subsingleton.elim (transitionC G) 0]
      rw [this]; exact bot_le
    · have : Nonempty G.Dart := not_isEmpty_iff.mp hE
      have : Nonempty H.Dart := ⟨liftDart hext (Classical.arbitrary G.Dart)⟩
      have hle_norm : ∀ k : ℕ, ‖(transitionC G) ^ k‖₊ ≤ ‖(transitionC H) ^ k‖₊ := by
        intro k
        rw [linfty_norm_pow_transitionC G k, linfty_norm_pow_transitionC H k]
        refine Finset.sup_le fun e _ => ?_
        have hsum_le : ∑ f : G.Dart, (walks G k e f : NNReal) ≤
            ∑ g : H.Dart, (walks H k (liftDart hext e) g : NNReal) := by
          have hinj : Function.Injective (liftDart hext) := by
            intro a b hab
            cases a; cases b
            simp only [liftDart, SimpleGraph.Dart.mk.injEq, Prod.mk.injEq, Option.some.injEq] at hab
            exact dart_ext hab.1 hab.2
          calc ∑ f : G.Dart, (walks G k e f : NNReal)
              ≤ ∑ f : G.Dart, (walks H k (liftDart hext e) (liftDart hext f) : NNReal) :=
                  Finset.sum_le_sum fun f _ => by exact_mod_cast walks_le_lift G H hext k e f
            _ = ∑ g ∈ Finset.univ.image (liftDart hext),
                  (walks H k (liftDart hext e) g : NNReal) := by
                  rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
            _ ≤ ∑ g : H.Dart, (walks H k (liftDart hext e) g : NNReal) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => bot_le
        exact hsum_le.trans (Finset.le_sup (f := fun e' : H.Dart => ∑ g : H.Dart, (walks H k e' g : NNReal)) (Finset.mem_univ _))
      have htG := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius (transitionC G)
      have htH := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius (transitionC H)
      exact le_of_tendsto_of_tendsto htG htH (Filter.Eventually.of_forall fun k => by
        have hnn : ((‖(transitionC G) ^ k‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ))) ≤
            ((‖(transitionC H) ^ k‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ))) :=
          ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr (hle_norm k)) (by positivity)
        exact hnn)
  · intro k hk
    by_cases hE : IsEmpty H.Dart
    · have := hE
      have : perron H = 0 := by
        simp [perron, spectralRadius, spectrum, Subsingleton.elim (transitionC H) 0]
      rw [this]; exact bot_le
    · have : Nonempty H.Dart := not_isEmpty_iff.mp hE
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have h1 := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ (transitionC H) m
      have h1norm : ‖(1 : Matrix H.Dart H.Dart ℂ)‖₊ = 1 := by
        apply NNReal.coe_injective
        rw [coe_nnnorm, Matrix.linfty_opNorm_def, NNReal.coe_one]
        have hrow : ∀ e : H.Dart, ∑ f : H.Dart, ‖(1 : Matrix H.Dart H.Dart ℂ) e f‖₊ = 1 := fun e => by
          rw [Finset.sum_eq_single e]
          · simp [Matrix.one_apply]
          · intro f _ hne; simp [Matrix.one_apply, Ne.symm hne]
          · intro h; exact (h (Finset.mem_univ e)).elim
        refine le_antisymm ?_ ?_
        · exact NNReal.coe_le_one.mpr (Finset.sup_le fun e _ => (hrow e).le)
        · let e0 : H.Dart := Classical.arbitrary H.Dart
          have hle := Finset.le_sup (f := fun e : H.Dart => ∑ f : H.Dart, ‖(1 : Matrix H.Dart H.Dart ℂ) e f‖₊)
            (Finset.mem_univ e0)
          rw [hrow e0] at hle
          exact NNReal.coe_le_coe.mpr hle
      rw [h1norm, ENNReal.coe_one, ENNReal.one_rpow, mul_one,
        linfty_norm_pow_transitionC H (m + 1)] at h1
      have hcast : (↑(Finset.univ.sup (fun e : H.Dart => ∑ f : H.Dart, (walks H (m + 1) e f : NNReal))) : ℝ≥0∞) =
          (↑(Finset.univ.sup (fun e : H.Dart => ∑ f : H.Dart, walks H (m + 1) e f)) : ℝ≥0∞) := by
        congr 1
        have : Finset.univ.sup (fun e : H.Dart => ∑ f : H.Dart, (walks H (m + 1) e f : NNReal)) =
            ((Finset.univ.sup (fun e : H.Dart => ∑ f : H.Dart, walks H (m + 1) e f) : ℕ) : NNReal) := by
          refine le_antisymm ?_ ?_
          · refine Finset.sup_le fun e _ => ?_
            rw [← Nat.cast_sum]
            exact Nat.cast_le.mpr (Finset.le_sup (f := fun e' : H.Dart => ∑ f : H.Dart, walks H (m + 1) e' f) (Finset.mem_univ e))
          · obtain ⟨e0, _, he0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
              (fun e' : H.Dart => ∑ f : H.Dart, walks H (m + 1) e' f)
            rw [he0, Nat.cast_sum]
            exact Finset.le_sup (f := fun e' : H.Dart => ∑ f : H.Dart, (walks H (m + 1) e' f : NNReal)) (Finset.mem_univ e0)
        rw [this]
      simpa [perron, hcast, Nat.cast_add, Nat.cast_one] using h1

end PerronSection

/-! ### Section 2: Lemma 1 (lem:left-right) -/

private lemma part2_left_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    let B := transitionC G
    let P := revMat G
    P * P = 1 ∧ Pᵀ = P ∧ P * Pᵀ = 1 ∧ Bᵀ = P * B * P ∧
    (∀ (lam : ℂ) (v : G.Dart → ℂ),
      B.mulVec v = lam • v ↔ (P.mulVec v) ᵥ* B = lam • (P.mulVec v)) ∧
    (∀ (lam mu : ℂ) (v u : G.Dart → ℂ),
      lam ≠ mu → B.mulVec v = lam • v → B.mulVec u = mu • u →
        dotProduct v (P.mulVec u) = 0) := by
  intro B P
  have hPP : P * P = 1 := by
    ext e f
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single e.symm]
    · simp [P, revMat, SimpleGraph.Dart.symm_symm]
    · intro g _ hne
      simp [P, revMat, Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hPT : Pᵀ = P := by
    ext e f
    simp only [P, revMat, Matrix.transpose_apply]
    have hiff : f.symm = e ↔ e.symm = f :=
      ⟨fun h => by rw [← h, SimpleGraph.Dart.symm_symm],
       fun h => by rw [← h, SimpleGraph.Dart.symm_symm]⟩
    simp [hiff]
  have hPPT : P * Pᵀ = 1 := by rw [hPT, hPP]
  have hBT : Bᵀ = P * B * P := by
    ext e f
    have hrhs : (P * B * P) e f = B e.symm f.symm := by
      rw [Matrix.mul_apply]
      have h1 : ∀ g : G.Dart, (P * B) e g = B e.symm g := fun g => by
        simp only [P, revMat, Matrix.mul_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_eq_single f.symm]
      · simp only [h1, P, revMat, SimpleGraph.Dart.symm_symm, ite_true, mul_one]
      · intro g _ hne
        have hgs : g.symm ≠ f := fun h => hne (by rw [← h, SimpleGraph.Dart.symm_symm])
        simp only [P, revMat, if_neg hgs, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hrhs, Matrix.transpose_apply]
    simp only [B, transitionC, transition, Matrix.map_apply, Nat.coe_castRingHom]
    have hiff : (f.snd = e.fst ∧ f.fst ≠ e.snd) ↔
        (e.symm.snd = f.symm.fst ∧ e.symm.fst ≠ f.symm.snd) := by
      change (f.snd = e.fst ∧ f.fst ≠ e.snd) ↔ (e.fst = f.snd ∧ e.snd ≠ f.fst)
      exact ⟨fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩⟩
    rw [if_congr hiff rfl rfl]
  have hlr : ∀ (lam : ℂ) (v : G.Dart → ℂ),
      B.mulVec v = lam • v ↔ (P.mulVec v) ᵥ* B = lam • (P.mulVec v) := by
    intro lam v
    have heq : (P.mulVec v) ᵥ* B = P.mulVec (B.mulVec v) := by
      rw [← Matrix.mulVec_transpose, hBT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc (P * B) P P, hPP, Matrix.mul_one]
    rw [heq]
    constructor
    · intro h; rw [h, Matrix.mulVec_smul]
    · intro h
      have h2 := congrArg P.mulVec h
      rw [Matrix.mulVec_mulVec, hPP, Matrix.one_mulVec, Matrix.mulVec_smul,
        Matrix.mulVec_mulVec, hPP, Matrix.one_mulVec] at h2
      exact h2
  have horth : ∀ (lam mu : ℂ) (v u : G.Dart → ℂ),
      lam ≠ mu → B.mulVec v = lam • v → B.mulVec u = mu • u →
        dotProduct v (P.mulVec u) = 0 := by
    intro lam mu v u hne hv hu
    have h1 : mu * dotProduct v (P.mulVec u) = dotProduct v (P.mulVec (B.mulVec u)) := by
      rw [hu, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have h2 : dotProduct v (P.mulVec (B.mulVec u)) = lam * dotProduct v (P.mulVec u) := by
      have hPBu : P.mulVec (B.mulVec u) = Bᵀ.mulVec (P.mulVec u) := by
        rw [hBT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_assoc (P * B) P P, hPP, Matrix.mul_one]
      calc dotProduct v (P.mulVec (B.mulVec u))
          = dotProduct v (Bᵀ.mulVec (P.mulVec u)) := by rw [hPBu]
        _ = dotProduct (v ᵥ* Bᵀ) (P.mulVec u) := Matrix.dotProduct_mulVec v Bᵀ (P.mulVec u)
        _ = dotProduct (B.mulVec v) (P.mulVec u) := by
              rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        _ = lam * dotProduct v (P.mulVec u) := by rw [hv, smul_dotProduct, smul_eq_mul]
    have hsub : (lam - mu) * dotProduct v (P.mulVec u) = 0 := by linear_combination -h2 - h1
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨hPP, hPT, hPPT, hBT, hlr, horth⟩

/-! ### Section 3: Exact ±1 eigenvector equations -/

private lemma transitionC_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : G.Dart → ℂ) (e : G.Dart) :
    (transitionC G).mulVec v e = outSum G v e.snd - v e.symm := by
  simp only [transitionC, transition, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Nat.coe_castRingHom, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, outSum]
  have hsub : ∑ f : G.Dart, (if e.snd = f.fst ∧ e.fst ≠ f.snd then (1 : ℂ) else 0) * v f =
      ∑ f : G.Dart, ((if f.fst = e.snd then v f else 0) - if f = e.symm then v f else 0) := by
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : f.fst = e.snd
    · by_cases hsym : f = e.symm
      · subst hsym; simp
      · have hne : e.fst ≠ f.snd := by
          intro h
          apply hsym
          exact dart_ext hf h.symm
        simp [hf, hne, hsym]
    · have hne : f ≠ e.symm := by intro h; subst h; exact hf rfl
      simp [hf, Ne.symm hf, hne]
  rw [hsub, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

private lemma part3_pm1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    let B := transitionC G
    (∀ v : G.Dart → ℂ,
      B.mulVec v = v ↔ ∀ e : G.Dart, outSum G v e.snd = v e + v e.symm) ∧
    (∀ v : G.Dart → ℂ,
      B.mulVec v = -v ↔ ∀ e : G.Dart, outSum G v e.snd = v e.symm - v e) ∧
    (G.Connected → Fintype.card G.Dart ≠ 2 * Fintype.card V →
      ∀ v : G.Dart → ℂ,
        B.mulVec v = v ↔ (∀ u : V, outSum G v u = 0) ∧ (∀ e : G.Dart, v e + v e.symm = 0)) ∧
    (G.Connected → HasOddCycle G →
      ∀ v : G.Dart → ℂ,
        B.mulVec v = -v ↔ (∀ u : V, outSum G v u = 0) ∧ (∀ e : G.Dart, v e = v e.symm)) := by
  intro B
  have hpos : ∀ v : G.Dart → ℂ,
      B.mulVec v = v ↔ ∀ e : G.Dart, outSum G v e.snd = v e + v e.symm := by
    intro v
    constructor
    · intro h e
      have he := congrFun h e
      rw [transitionC_mulVec_eq] at he
      linear_combination he
    · intro h
      funext e
      rw [transitionC_mulVec_eq, h e]
      ring
  have hneg : ∀ v : G.Dart → ℂ,
      B.mulVec v = -v ↔ ∀ e : G.Dart, outSum G v e.snd = v e.symm - v e := by
    intro v
    constructor
    · intro h e
      have he := congrFun h e
      simp only [Pi.neg_apply] at he
      rw [transitionC_mulVec_eq] at he
      linear_combination he
    · intro h
      funext e
      simp only [Pi.neg_apply]
      rw [transitionC_mulVec_eq, h e]
      ring
  refine ⟨hpos, hneg, ?_, ?_⟩
  · intro hconn hne v
    rw [hpos v]
    constructor
    · intro h
      have hadj : ∀ u w : V, G.Adj u w → outSum G v u = outSum G v w := by
        intro u w huw
        let e : G.Dart := ⟨(u, w), huw⟩
        have h1 : outSum G v w = v e + v e.symm := h e
        have h2 : outSum G v u = v e.symm + v e := by
          simpa [e, SimpleGraph.Dart.symm_symm] using h e.symm
        linear_combination h2 - h1
      have hconst : ∀ u w : V, outSum G v u = outSum G v w := by
        intro u w
        obtain ⟨p⟩ := hconn u w
        induction p with
        | nil => rfl
        | cons hxy _ ih => exact (hadj _ _ hxy).trans ih
      obtain ⟨v0⟩ := hconn.nonempty
      let c := outSum G v v0
      have hall : ∀ u : V, outSum G v u = c := fun u => hconst u v0
      have hsum1 : ∑ e : G.Dart, v e = (Fintype.card V : ℂ) * c := by
        calc ∑ e : G.Dart, v e
            = ∑ u : V, outSum G v u := by
                simp only [outSum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun e _ => by simp
          _ = ∑ _u : V, c := Finset.sum_congr rfl fun u _ => hall u
          _ = (Fintype.card V : ℂ) * c := by simp
      have hsum2 : 2 * ∑ e : G.Dart, v e = (Fintype.card G.Dart : ℂ) * c := by
        have hsym : ∑ e : G.Dart, v e.symm = ∑ e : G.Dart, v e :=
          Equiv.sum_comp (Function.Involutive.toPerm SimpleGraph.Dart.symm SimpleGraph.Dart.symm_symm) v
        calc 2 * ∑ e : G.Dart, v e
            = ∑ e : G.Dart, (v e + v e.symm) := by
                rw [Finset.sum_add_distrib, hsym, two_mul]
          _ = ∑ e : G.Dart, outSum G v e.snd :=
                Finset.sum_congr rfl fun e _ => (h e).symm
          _ = ∑ _e : G.Dart, c := Finset.sum_congr rfl fun e _ => hall e.snd
          _ = (Fintype.card G.Dart : ℂ) * c := by simp
      have hdiff : ((Fintype.card G.Dart : ℂ) - 2 * (Fintype.card V : ℂ)) * c = 0 := by
        linear_combination 2 * hsum1 - hsum2
      have hcne : (Fintype.card G.Dart : ℂ) - 2 * (Fintype.card V : ℂ) ≠ 0 := by
        intro h0
        have : (Fintype.card G.Dart : ℂ) = ((2 * Fintype.card V : ℕ) : ℂ) := by
          push_cast; linear_combination h0
        exact hne (by exact_mod_cast this)
      have hc0 : c = 0 := (mul_eq_zero.mp hdiff).resolve_left hcne
      refine ⟨fun u => (hall u).trans hc0, fun e => ?_⟩
      rw [← h e, hall e.snd, hc0]
    · rintro ⟨hs, he⟩ e
      rw [hs e.snd, he e]
  · intro hconn ⟨v0, p, hodd⟩ v
    rw [hneg v]
    constructor
    · intro h
      have hadj : ∀ u w : V, G.Adj u w → outSum G v u = -outSum G v w := by
        intro u w huw
        let e : G.Dart := ⟨(u, w), huw⟩
        have h1 : outSum G v w = v e.symm - v e := h e
        have h2 : outSum G v u = v e - v e.symm := by
          simpa [e, SimpleGraph.Dart.symm_symm] using h e.symm
        linear_combination h2 + h1
      have hwalk : ∀ {a b : V} (q : G.Walk a b), outSum G v a = (-1 : ℂ) ^ q.length * outSum G v b := by
        intro a b q
        induction q with
        | nil => simp
        | cons hxy _ ih =>
          rw [SimpleGraph.Walk.length_cons, pow_succ', hadj _ _ hxy, ih]; ring
      have hp0 := hwalk p
      obtain ⟨k, hk⟩ := hodd
      rw [hk, pow_add, pow_mul] at hp0
      norm_num at hp0
      have hv0 : outSum G v v0 = 0 := by linear_combination hp0 / 2
      have hall : ∀ u : V, outSum G v u = 0 := by
        intro u
        obtain ⟨q⟩ := hconn u v0
        rw [hwalk q, hv0, mul_zero]
      refine ⟨hall, fun e => ?_⟩
      have he := h e
      rw [hall e.snd] at he
      linear_combination he
    · rintro ⟨hs, he⟩ e
      rw [hs e.snd, he e, sub_self]

/-! ### Section 4: Block decomposition, X formula, and Schur complement -/

private lemma part4_blocks_schur {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (H : SimpleGraph (Option V))
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hext : ∀ u v, H.Adj (some u) (some v) ↔ G.Adj u v) :
    let D := blockD H hext
    let E := blockE H hext
    let F := blockF H
    let X := blockX H hext
    let d := (Finset.univ.filter fun u : V => H.Adj none (some u)).card
    F * F = 0 ∧ D * E = 0 ∧
    (∀ e f : G.Dart,
      X e f = if H.Adj none (some e.snd) ∧ H.Adj none (some f.fst) ∧ e.snd ≠ f.fst
        then 1 else 0) ∧
    (∑ e : G.Dart, ∑ f : G.Dart, X e f =
      ((∑ u : V, if H.Adj none (some u) then (G.degree u : ℂ) else 0) ^ 2 -
        ∑ u : V, if H.Adj none (some u) then (G.degree u : ℂ) ^ 2 else 0)) ∧
    (∀ t : ℂ, t ≠ 0 →
      (transitionC H - t • (1 : Matrix H.Dart H.Dart ℂ)).det =
        t ^ (2 * d) * (transitionC G - t • 1 + (t ^ 2)⁻¹ • X).det) ∧
    (∀ t : ℂ, t ≠ 0 → (transitionC G - t • (1 : Matrix G.Dart G.Dart ℂ)).det ≠ 0 →
      (transitionC H - t • (1 : Matrix H.Dart H.Dart ℂ)).det =
        t ^ (2 * d) * (transitionC G - t • 1).det *
          (1 + (t ^ 2)⁻¹ • ((transitionC G - t • 1)⁻¹ * X)).det) := by
  classical
  intro D E F X d
  have hFF : F * F = 0 := by
    ext y z
    simp only [F, blockF, transitionC, transition, Matrix.mul_apply, Matrix.map_apply,
      Nat.coe_castRingHom, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases h1 : y.1.snd = q.1.fst ∧ y.1.fst ≠ q.1.snd
    · by_cases h2 : q.1.snd = z.1.fst ∧ q.1.fst ≠ z.1.snd
      · exfalso
        rcases y.2 with hy | hy <;> rcases q.2 with hq | hq
        · exact y.1.adj.ne (hy.trans (h1.1.trans hq).symm)
        · exact h1.2 (hy.trans hq.symm)
        · rcases z.2 with hz | hz
          · exact q.1.adj.ne (hq.trans (h2.1.trans hz).symm)
          · exact h2.2 (hq.trans hz.symm)
        · exact q.1.adj.ne ((h1.1.symm.trans hy).trans hq.symm)
      · simp [h2]
    · simp [h1]
  have hDE : D * E = 0 := by
    ext e f
    simp only [D, E, blockD, blockE, transitionC, transition, Matrix.mul_apply,
      Matrix.map_apply, Nat.coe_castRingHom, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases h1 : (liftDart hext e).snd = y.1.fst ∧ (liftDart hext e).fst ≠ y.1.snd
    · by_cases h2 : y.1.snd = (liftDart hext f).fst ∧ y.1.fst ≠ (liftDart hext f).snd
      · exfalso
        rcases y.2 with hy | hy
        · exact Option.some_ne_none e.snd (h1.1.trans hy)
        · exact Option.some_ne_none f.fst (h2.1.symm.trans hy)
      · simp [h2]
    · simp [h1]
  have hXeq : ∀ e f : G.Dart,
      X e f = if H.Adj none (some e.snd) ∧ H.Adj none (some f.fst) ∧ e.snd ≠ f.fst
        then 1 else 0 := by
    intro e f
    simp only [X, blockX, D, F, E, blockD, blockF, blockE, Matrix.mul_apply,
      transitionC, transition, Matrix.map_apply, Nat.coe_castRingHom]
    by_cases hcond : H.Adj none (some e.snd) ∧ H.Adj none (some f.fst) ∧ e.snd ≠ f.fst
    · rw [if_pos hcond]
      let y0 : NewDart H := ⟨⟨(some e.snd, none), hcond.1.symm⟩, Or.inr rfl⟩
      let z0 : NewDart H := ⟨⟨(none, some f.fst), hcond.2.1⟩, Or.inl rfl⟩
      rw [Finset.sum_eq_single z0]
      · rw [Finset.sum_eq_single y0]
        · simp [y0, z0, liftDart, hcond.2.2]
        · intro y _ hyne
          by_cases h1 : (liftDart hext e).snd = y.1.fst ∧ (liftDart hext e).fst ≠ y.1.snd
          · have h2 : ¬(y.1.snd = z0.1.fst ∧ y.1.fst ≠ z0.1.snd) := by
              rintro ⟨hs, _⟩
              apply hyne
              exact Subtype.ext (dart_ext h1.1.symm hs)
            simp [h2]
          · simp [h1]
        · intro h; exact (h (Finset.mem_univ y0)).elim
      · intro z _ hzne
        by_cases h3 : z.1.snd = (liftDart hext f).fst ∧ z.1.fst ≠ (liftDart hext f).snd
        · refine mul_eq_zero_of_left (Finset.sum_eq_zero fun y _ => ?_) _
          by_cases h1 : (liftDart hext e).snd = y.1.fst ∧ (liftDart hext e).fst ≠ y.1.snd
          · have hy_snd : y.1.snd = none := y.2.resolve_left (by rw [← h1.1]; exact Option.some_ne_none _)
            have h2 : ¬(y.1.snd = z.1.fst ∧ y.1.fst ≠ z.1.snd) := by
              rintro ⟨hs, _⟩
              apply hzne
              exact Subtype.ext (dart_ext (hs.symm.trans hy_snd) h3.1)
            simp [h2]
          · simp [h1]
        · simp [h3]
      · intro h; exact (h (Finset.mem_univ z0)).elim
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases h3 : z.1.snd = (liftDart hext f).fst ∧ z.1.fst ≠ (liftDart hext f).snd
      · refine mul_eq_zero_of_left (Finset.sum_eq_zero fun y _ => ?_) _
        by_cases h1 : (liftDart hext e).snd = y.1.fst ∧ (liftDart hext e).fst ≠ y.1.snd
        · by_cases h2 : y.1.snd = z.1.fst ∧ y.1.fst ≠ z.1.snd
          · exfalso; apply hcond
            have hys : y.1.snd = none := y.2.resolve_left (by rw [← h1.1]; exact Option.some_ne_none _)
            have hzs : z.1.fst = none := h2.1.symm.trans hys
            refine ⟨?_, ?_, ?_⟩
            · have := y.1.adj.symm; rwa [hys, ← h1.1] at this
            · have := z.1.adj; rwa [hzs, h3.1] at this
            · intro heq; apply h2.2
              rw [← h1.1, h3.1]; exact congrArg some heq
          · simp [h2]
        · simp [h1]
      · simp [h3]
  have hXsum : ∑ e : G.Dart, ∑ f : G.Dart, X e f =
      ((∑ u : V, if H.Adj none (some u) then (G.degree u : ℂ) else 0) ^ 2 -
        ∑ u : V, if H.Adj none (some u) then (G.degree u : ℂ) ^ 2 else 0) := by
    have hdeg_snd : ∀ u : V, (Finset.univ.filter fun e : G.Dart => e.snd = u).card = G.degree u := by
      intro u
      rw [← G.card_neighborFinset_eq_degree u]
      refine Finset.card_bij (fun e _ => e.fst) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter] at he
        rw [SimpleGraph.mem_neighborFinset, ← he.2]
        exact e.adj.symm
      · intro e1 he1 e2 he2 h
        rw [Finset.mem_filter] at he1 he2
        exact dart_ext h (he1.2.trans he2.2.symm)
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact ⟨⟨(w, u), hw.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    have hdeg_fst : ∀ u : V, (Finset.univ.filter fun f : G.Dart => f.fst = u).card = G.degree u := by
      intro u
      rw [← hdeg_snd u]
      refine Finset.card_bij (fun f _ => f.symm)
        (fun f hf => by simpa using hf)
        (fun a _ b _ h => by simpa using congrArg SimpleGraph.Dart.symm h)
        (fun e he => ⟨e.symm, by simpa using he, by simp⟩)
    calc ∑ e : G.Dart, ∑ f : G.Dart, X e f
        = ∑ e : G.Dart, ∑ f : G.Dart,
            ((if H.Adj none (some e.snd) then (1 : ℂ) else 0) *
              (if H.Adj none (some f.fst) then (1 : ℂ) else 0) -
             if H.Adj none (some e.snd) ∧ e.snd = f.fst then (1 : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
            rw [hXeq]
            by_cases h1 : H.Adj none (some e.snd) <;>
              by_cases h2 : H.Adj none (some f.fst) <;>
              by_cases h3 : e.snd = f.fst <;> simp [h1, h2, h3]
            all_goals (subst h3; exact absurd h2 h1 <|> exact absurd h1 h2)
      _ = (∑ e : G.Dart, if H.Adj none (some e.snd) then (1 : ℂ) else 0) *
          (∑ f : G.Dart, if H.Adj none (some f.fst) then (1 : ℂ) else 0) -
          ∑ e : G.Dart, ∑ f : G.Dart,
            if H.Adj none (some e.snd) ∧ e.snd = f.fst then (1 : ℂ) else 0 := by
            simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ u : V, if H.Adj none (some u) then (G.degree u : ℂ) else 0) ^ 2 -
          ∑ u : V, if H.Adj none (some u) then (G.degree u : ℂ) ^ 2 else 0 := by
            have hs1 : ∑ e : G.Dart, (if H.Adj none (some e.snd) then (1 : ℂ) else 0) =
                ∑ u : V, if H.Adj none (some u) then (G.degree u : ℂ) else 0 := by
              rw [show (∑ e : G.Dart, if H.Adj none (some e.snd) then (1 : ℂ) else 0) =
                  ∑ u : V, ∑ e ∈ Finset.univ.filter (fun e : G.Dart => e.snd = u),
                    if H.Adj none (some u) then (1 : ℂ) else 0 from by
                rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : G.Dart => e.toProd.2) (fun _ _ => Finset.mem_univ _)]
                refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e he => by
                  rw [(Finset.mem_filter.mp he).2]]
              refine Finset.sum_congr rfl fun u _ => by
                rw [Finset.sum_const, nsmul_eq_mul, hdeg_snd u]; split_ifs <;> simp
            have hs2 : ∑ f : G.Dart, (if H.Adj none (some f.fst) then (1 : ℂ) else 0) =
                ∑ u : V, if H.Adj none (some u) then (G.degree u : ℂ) else 0 := by
              rw [show (∑ f : G.Dart, if H.Adj none (some f.fst) then (1 : ℂ) else 0) =
                  ∑ u : V, ∑ f ∈ Finset.univ.filter (fun f : G.Dart => f.fst = u),
                    if H.Adj none (some u) then (1 : ℂ) else 0 from by
                rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : G.Dart => f.toProd.1) (fun _ _ => Finset.mem_univ _)]
                refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun f hf => by
                  rw [(Finset.mem_filter.mp hf).2]]
              refine Finset.sum_congr rfl fun u _ => by
                rw [Finset.sum_const, nsmul_eq_mul, hdeg_fst u]; split_ifs <;> simp
            have hs3 : ∑ e : G.Dart, ∑ f : G.Dart,
                  (if H.Adj none (some e.snd) ∧ e.snd = f.fst then (1 : ℂ) else 0) =
                ∑ u : V, if H.Adj none (some u) then (G.degree u : ℂ) ^ 2 else 0 := by
              rw [show (∑ e : G.Dart, ∑ f : G.Dart,
                    if H.Adj none (some e.snd) ∧ e.snd = f.fst then (1 : ℂ) else 0) =
                  ∑ u : V, ∑ e ∈ Finset.univ.filter (fun e : G.Dart => e.snd = u),
                    if H.Adj none (some u) then (G.degree u : ℂ) else 0 from by
                rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : G.Dart => e.toProd.2) (fun _ _ => Finset.mem_univ _)]
                refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun e he => ?_
                have hu := (Finset.mem_filter.mp he).2
                rw [hu]
                by_cases ha : H.Adj none (some u)
                · simp only [ha, true_and, if_true, Finset.sum_boole]
                  have heq : (Finset.univ.filter fun f : G.Dart => u = f.fst) =
                      (Finset.univ.filter fun f : G.Dart => f.fst = u) := by
                    ext f; simp [eq_comm]
                  rw [heq, hdeg_fst u]
                · simp [ha]]
              refine Finset.sum_congr rfl fun u _ => by
                rw [Finset.sum_const, nsmul_eq_mul, hdeg_snd u]; split_ifs <;> simp [pow_two]
            rw [hs1, hs2, hs3, pow_two]
  -- Card of NewDart H = 2 * d
  have hcard_new : Fintype.card (NewDart H) = 2 * d := by
    let eNew : NewDart H ≃ ({u : V // H.Adj none (some u)} ⊕ {u : V // H.Adj none (some u)}) :=
      { toFun := fun y =>
          match h1 : y.1.fst, h2 : y.1.snd with
          | none, some u => Sum.inl ⟨u, by have := y.1.adj; rwa [h1, h2] at this⟩
          | some u, none => Sum.inr ⟨u, by have := y.1.adj.symm; rwa [h1, h2] at this⟩
          | none, none => False.elim (y.1.adj.ne (h1.trans h2.symm))
          | some _, some _ => False.elim (by rcases y.2 with h | h <;> simp_all)
        invFun := fun s => match s with
          | Sum.inl ⟨u, hu⟩ => ⟨⟨(none, some u), hu⟩, Or.inl rfl⟩
          | Sum.inr ⟨u, hu⟩ => ⟨⟨(some u, none), hu.symm⟩, Or.inr rfl⟩
        left_inv := fun ⟨⟨⟨a, b⟩, hab⟩, hor⟩ => by
          cases a <;> cases b
          · exact (hab.ne rfl).elim
          · rfl
          · rfl
          · rcases hor with h | h <;> simp at h
        right_inv := fun s => by cases s <;> rfl }
    rw [Fintype.card_congr eNew, Fintype.card_sum, Fintype.card_subtype]
    simp [d, two_mul]
  -- Equivalence H.Dart ≃ G.Dart ⊕ NewDart H
  let eDart : G.Dart ⊕ NewDart H ≃ H.Dart :=
    { toFun := fun s => match s with
        | Sum.inl e => liftDart hext e
        | Sum.inr y => y.1
      invFun := fun z =>
        match h1 : z.fst, h2 : z.snd with
        | some u, some v => Sum.inl ⟨(u, v), (hext u v).mp (by have := z.adj; rwa [h1, h2] at this)⟩
        | none, _ => Sum.inr ⟨z, Or.inl h1⟩
        | _, none => Sum.inr ⟨z, Or.inr h2⟩
      left_inv := fun s => by
        cases s with
        | inl e => cases e; rfl
        | inr y =>
          rcases y with ⟨⟨⟨a, b⟩, hab⟩, hor⟩
          cases a <;> cases b <;> try rfl
          rcases hor with h | h <;> simp at h
      right_inv := fun ⟨⟨a, b⟩, hab⟩ => by
        cases a <;> cases b <;> rfl }
  have hschur : ∀ t : ℂ, t ≠ 0 →
      (transitionC H - t • (1 : Matrix H.Dart H.Dart ℂ)).det =
        t ^ (2 * d) * (transitionC G - t • 1 + (t ^ 2)⁻¹ • X).det := by
    intro t ht
    have hblk : (transitionC H - t • (1 : Matrix H.Dart H.Dart ℂ)).submatrix eDart eDart =
        Matrix.fromBlocks (transitionC G - t • 1) D E (F - t • 1) := by
      ext i j
      cases i with
      | inl e =>
        cases j with
        | inl f =>
          simp [eDart, liftDart, transitionC, transition, Matrix.one_apply, Matrix.sub_apply]
          split_ifs with h1 h2 h3 <;> try rfl
          all_goals
            simp_all [SimpleGraph.Dart.ext_iff, Prod.ext_iff]
        | inr y =>
          simp only [Matrix.submatrix_apply, eDart, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₂,
            D, blockD, Matrix.sub_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
          have hne : liftDart hext e ≠ y.1 := by
            intro h
            have hfst := congrArg (fun d : H.Dart => d.toProd.1) h
            have hsnd := congrArg (fun d : H.Dart => d.toProd.2) h
            rcases y.2 with hy | hy
            · exact Option.some_ne_none _ (hfst.trans hy)
            · exact Option.some_ne_none _ (hsnd.trans hy)
          rw [Matrix.smul_apply, Matrix.one_apply, if_neg hne, smul_zero, sub_zero]
      | inr y =>
        cases j with
        | inl e =>
          simp only [Matrix.submatrix_apply, eDart, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁,
            E, blockE, Matrix.sub_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
          have hne : y.1 ≠ liftDart hext e := by
            intro h
            have hfst := congrArg (fun d : H.Dart => d.toProd.1) h
            have hsnd := congrArg (fun d : H.Dart => d.toProd.2) h
            rcases y.2 with hy | hy
            · exact Option.some_ne_none _ (hfst.symm.trans hy)
            · exact Option.some_ne_none _ (hsnd.symm.trans hy)
          rw [Matrix.smul_apply, Matrix.one_apply, if_neg hne, smul_zero, sub_zero]
        | inr z =>
          simp [eDart, F, blockF, Matrix.one_apply, Matrix.sub_apply, Subtype.ext_iff]
    let invFt : Matrix (NewDart H) (NewDart H) ℂ := -(t⁻¹ • (1 : Matrix (NewDart H) (NewDart H) ℂ)) - (t ^ 2)⁻¹ • F
    have hmul_inv : (F - t • 1) * invFt = 1 := by
      simp only [invFt, mul_sub, sub_mul, mul_neg, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, hFF, smul_zero, sub_zero, smul_smul]
      have h1 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht
      have h2 : (t ^ 2)⁻¹ * t = t⁻¹ := by field_simp
      rw [h1, h2, one_smul]; abel
    have hinv_mul : invFt * (F - t • 1) = 1 := by
      simp only [invFt, mul_sub, sub_mul, neg_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, Matrix.one_mul, hFF, smul_zero, sub_zero, smul_smul]
      have h1 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
      have h2 : t * (t ^ 2)⁻¹ = t⁻¹ := by field_simp
      rw [h1, h2, one_smul]; abel
    letI : Invertible (F - t • 1) := ⟨invFt, hinv_mul, hmul_inv⟩
    have hdetFt : (F - t • 1).det = t ^ (2 * d) := by
      -- Since F^2 = 0, (1 - t⁻¹ F) is unipotent so det(1 - t⁻¹ F) = 1!
      have hunip : (1 - t⁻¹ • F).det = 1 := by
        have hF_nil : (-(t⁻¹ • F)) ^ 2 = 0 := by
          simp [pow_two, Matrix.mul_smul, Matrix.smul_mul, hFF]
        have h1 : (1 - t⁻¹ • F) = 1 + (-(t⁻¹ • F)) := by abel
        -- Eigenvalues of -(t⁻¹ F) are all 0 since square is 0
        have hroots : ∀ z ∈ (1 - t⁻¹ • F).charpoly.roots, z = 1 := by
          intro z hz
          have hev : Module.End.HasEigenvalue (1 - t⁻¹ • F).toLin' z :=
            (Module.End.hasEigenvalue_iff_isRoot_charpoly _ z).mpr
              (by rw [Matrix.charpoly_toLin']; exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hz)
          obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
          have hmv : (1 - t⁻¹ • F).mulVec v = z • v := Module.End.mem_eigenspace_iff.mp hv.1
          have hFv : (t⁻¹ • F).mulVec v = (1 - z) • v := by
            simp only [Matrix.sub_mulVec, Matrix.one_mulVec] at hmv
            ext i; have := congrFun hmv i; simp at this ⊢; linear_combination -this
          have h0 : ((1 - z) ^ 2) • v = 0 := by
            have hstep := congrArg (t⁻¹ • F).mulVec hFv
            rw [Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.mul_smul, hFF,
              smul_zero, smul_zero, Matrix.zero_mulVec, Matrix.mulVec_smul, hFv, smul_smul] at hstep
            simpa [pow_two] using hstep.symm
          have hsq : (1 - z) ^ 2 = 0 := (smul_eq_zero.mp h0).resolve_right hv.2
          exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)).symm
        rw [Matrix.det_eq_prod_roots_charpoly]
        have hprod1 : (1 - t⁻¹ • F).charpoly.roots.prod = 1 :=
          Multiset.prod_eq_one hroots
        exact hprod1
      have hfac : F - t • (1 : Matrix (NewDart H) (NewDart H) ℂ) = (-t) • (1 - t⁻¹ • F) := by
        rw [smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ ht, neg_one_smul, sub_neg_eq_add,
          neg_smul]; abel
      rw [hfac, Matrix.det_smul, hunip, mul_one, hcard_new, pow_mul, pow_mul]
      simp [neg_sq]
    rw [← Matrix.det_submatrix_equiv_self eDart, hblk, Matrix.det_fromBlocks₂₂, hdetFt]
    congr 1
    have hcomp : D * ⅟(F - t • 1) * E = -((t ^ 2)⁻¹ • X) := by
      let I1 : Matrix (NewDart H) (NewDart H) ℂ := 1
      calc D * ⅟(F - t • 1) * E
          = D * (-(t⁻¹ • I1) - (t ^ 2)⁻¹ • F) * E := rfl
        _ = (D * -(t⁻¹ • I1) - D * ((t ^ 2)⁻¹ • F)) * E := by rw [Matrix.mul_sub]
        _ = D * -(t⁻¹ • I1) * E - D * ((t ^ 2)⁻¹ • F) * E := by rw [Matrix.sub_mul]
        _ = -(t⁻¹ • (D * E)) - (t ^ 2)⁻¹ • (D * F * E) := by
              rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
                Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
        _ = -((t ^ 2)⁻¹ • X) := by rw [hDE, smul_zero, neg_zero, zero_sub]; rfl
    rw [hcomp, sub_neg_eq_add]
  have hyx : ∀ t : ℂ, t ≠ 0 → (transitionC G - t • (1 : Matrix G.Dart G.Dart ℂ)).det ≠ 0 →
      (transitionC H - t • (1 : Matrix H.Dart H.Dart ℂ)).det =
        t ^ (2 * d) * (transitionC G - t • 1).det *
          (1 + (t ^ 2)⁻¹ • ((transitionC G - t • 1)⁻¹ * X)).det := by
    intro t ht hdet
    rw [hschur t ht, mul_assoc, ← Matrix.det_mul]
    congr 2
    have hunit : IsUnit (transitionC G - t • (1 : Matrix G.Dart G.Dart ℂ)).det :=
      isUnit_iff_ne_zero.mpr hdet
    rw [mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul]
  exact ⟨hFF, hDE, hXeq, hXsum, hschur, hyx⟩

/-! ### Section 5: Corrected Theorem 3 (thm:bound) in Euclidean operator norm -/

private lemma opNorm_diag_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (M : ℝ) (hM : 0 ≤ M) (hd : ∀ j : ι, ‖d j‖ ≤ M) :
    matOpNorm2 (Matrix.diagonal d) ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  have hsq : ‖((Matrix.toEuclideanLin (Matrix.diagonal d)).toContinuousLinearMap x)‖ ^ 2 ≤
      (M * ‖x‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin_apply,
      Matrix.mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hd j) 2) (sq_nonneg _)
  nlinarith [norm_nonneg ((Matrix.toEuclideanLin (Matrix.diagonal d)).toContinuousLinearMap x),
    mul_nonneg hM (norm_nonneg x)]

private lemma part5_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R L X : Matrix ι ι ℂ) (lam : ι → ℂ) (j1 : ι) (lam1 eps gam : ℝ)
    (hRL : R * L = 1) (hlam1 : 0 < lam1) (heps : 0 < eps) (hgam : 0 < gam)
    (hj1 : lam j1 = (lam1 : ℂ))
    (hgap : ∀ j : ι, j ≠ j1 → (lam j).re ≤ lam1 ∧ gam ≤ ‖(lam1 : ℂ) - lam j‖)
    (heig : ∃ v : ι → ℂ, v ≠ 0 ∧
      (R * Matrix.diagonal (fun j => (lam j - ((lam1 + eps : ℝ) : ℂ))⁻¹) * L * X).mulVec v =
        (-(((lam1 + eps : ℝ) : ℂ) ^ 2)) • v) :
    eps ≤ max (matOpNorm2 (L * X * R) / lam1 ^ 2)
      (Real.sqrt (matOpNorm2 (L * X * R) / gam) - lam1) := by
  set t : ℝ := lam1 + eps
  have htpos : 0 < t := by linarith
  let d : ι → ℂ := fun j => (lam j - (t : ℂ))⁻¹
  let T : Matrix ι ι ℂ := Matrix.diagonal d
  let H : Matrix ι ι ℂ := T * (L * X * R)
  obtain ⟨v, hvne, hv⟩ := heig
  let w : ι → ℂ := L.mulVec v
  have hwne : w ≠ 0 := by
    intro h0
    apply hvne
    have := congrArg R.mulVec h0
    rw [Matrix.mulVec_mulVec, hRL, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  have hHw : H.mulVec w = (-(t : ℂ) ^ 2) • w := by
    have h1 := congrArg L.mulVec hv
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec] at h1
    have hmat : L * (R * Matrix.diagonal d * L * X) = Matrix.diagonal d * (L * X * R) * L := by
      -- WAIT: L * R = 1 (not given directly, derive from R * L = 1 via mul_eq_one_comm!)
      have hLR : L * R = 1 := mul_eq_one_comm.mp hRL
      calc L * (R * Matrix.diagonal d * L * X)
          = (L * R) * Matrix.diagonal d * L * X := by simp [Matrix.mul_assoc]
        _ = Matrix.diagonal d * L * X * (R * L) := by rw [hLR, hRL, Matrix.one_mul, Matrix.mul_one]
        _ = Matrix.diagonal d * (L * X * R) * L := by simp [Matrix.mul_assoc]
    rw [hmat, ← Matrix.mulVec_mulVec] at h1
    simpa [H, T, w, Matrix.mul_assoc] using h1
  let wE : EuclideanSpace ℂ ι := WithLp.toLp 2 w
  have hwEpos : 0 < ‖wE‖ := by
    rw [norm_pos_iff]
    intro h0; apply hwne; funext i; exact congrArg (fun x => x.ofLp i) h0
  have hnorm_eig : t ^ 2 ≤ matOpNorm2 H := by
    have h1 := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin H).toContinuousLinearMap wE
    have h2 : (Matrix.toEuclideanLin H).toContinuousLinearMap wE = (-(t : ℂ) ^ 2) • wE := by
      ext i
      have := congrFun hHw i
      simpa [wE, Matrix.toEuclideanLin_apply] using this
    rw [h2, norm_smul, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg htpos.le] at h1
    exact le_of_mul_le_mul_right h1 hwEpos
  have hsubmul : matOpNorm2 H ≤ matOpNorm2 T * matOpNorm2 (L * X * R) := by
    have hcomp : (Matrix.toEuclideanLin H).toContinuousLinearMap =
        (Matrix.toEuclideanLin T).toContinuousLinearMap.comp
          (Matrix.toEuclideanLin (L * X * R)).toContinuousLinearMap := by
      ext x i
      simp [H, Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]
    rw [matOpNorm2, hcomp]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  have hT_bound : matOpNorm2 T ≤ max eps⁻¹ gam⁻¹ := by
    refine opNorm_diag_le d (max eps⁻¹ gam⁻¹) (by positivity) fun j => ?_
    simp only [d, norm_inv]
    by_cases h : j = j1
    · subst h
      rw [hj1]
      have hsub : (lam1 : ℂ) - (t : ℂ) = (-eps : ℝ) := by push_cast [t]; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos heps]
      exact le_max_left _ _
    · obtain ⟨hre, hgj⟩ := hgap j h
      have hge : ‖(lam1 : ℂ) - lam j‖ ≤ ‖lam j - (t : ℂ)‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
        -- Compare squared norms directly
        have hsq1 : ‖(lam1 : ℂ) - lam j‖ ^ 2 = (lam1 - (lam j).re) ^ 2 + (lam j).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [pow_two]
        have hsq2 : ‖lam j - (t : ℂ)‖ ^ 2 = (t - (lam j).re) ^ 2 + (lam j).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; simp [pow_two]; ring
        rw [hsq1, hsq2]
        nlinarith [hre, heps]
      have hgam_le : gam ≤ ‖lam j - (t : ℂ)‖ := hgj.trans hge
      exact (inv_anti₀ hgam hgam_le).trans (le_max_right _ _)
  have hLXR_nn : 0 ≤ matOpNorm2 (L * X * R) := norm_nonneg _
  have ht2_le : t ^ 2 ≤ max eps⁻¹ gam⁻¹ * matOpNorm2 (L * X * R) :=
    hnorm_eig.trans (hsubmul.trans (mul_le_mul_of_nonneg_right hT_bound hLXR_nn))
  by_cases hcase : eps⁻¹ ≥ gam⁻¹
  · rw [max_eq_left hcase] at ht2_le
    refine le_max_of_le_left ?_
    have hlam_lt : lam1 ^ 2 < t ^ 2 := by nlinarith
    have h1 : lam1 ^ 2 * eps ≤ matOpNorm2 (L * X * R) := by
      have := mul_le_mul_of_nonneg_left ht2_le heps.le
      rw [← mul_assoc, mul_inv_cancel₀ heps.ne', one_mul] at this
      nlinarith
    exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  · push Not at hcase
    rw [max_eq_right hcase.le] at ht2_le
    refine le_max_of_le_right ?_
    have hsq : t ^ 2 ≤ matOpNorm2 (L * X * R) / gam := by
      rwa [div_eq_inv_mul]
    have hrt : t ≤ Real.sqrt (matOpNorm2 (L * X * R) / gam) :=
      Real.le_sqrt_of_sq_le hsq
    linarith

/-! ### Section 6: Exact K_4 refutation of Proposition pro:bound-x -/

private lemma k4_mat_diag_le (M : Matrix graphK4.Dart graphK4.Dart ℂ) (i : graphK4.Dart) :
    ‖M i i‖ ≤ matOpNorm2 M := by
  let ei : EuclideanSpace ℂ graphK4.Dart := EuclideanSpace.single i 1
  have hei : ‖ei‖ = 1 := by simp [ei]
  have h1 := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin M).toContinuousLinearMap ei
  rw [hei, mul_one] at h1
  have hcoord := PiLp.norm_apply_le ((Matrix.toEuclideanLin M).toContinuousLinearMap ei) i
  have hval : ((Matrix.toEuclideanLin M).toContinuousLinearMap ei) i = M i i := by
    simp [ei, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]
  rw [hval] at hcoord
  exact hcoord.trans h1

private lemma k4_PX_factor (u v : graphK4.Dart → ℂ) :
    let hext : ∀ a b : Fin 4, graphK4Plus.Adj (some a) (some b) ↔ graphK4.Adj a b :=
      fun _ _ => Iff.rfl
    dotProduct u ((revMat graphK4).mulVec ((blockX graphK4Plus hext).mulVec v)) =
      outSum graphK4 u 0 * outSum graphK4 v 1 + outSum graphK4 u 1 * outSum graphK4 v 0 := by
  intro hext
  let P := revMat graphK4
  let X := blockX graphK4Plus hext
  have ⟨_, _, hXeq, _, _, _⟩ := part4_blocks_schur graphK4 graphK4Plus hext
  have hP_app : ∀ (w : graphK4.Dart → ℂ) (e : graphK4.Dart), (P.mulVec w) e = w e.symm := fun w e => by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single e.symm]
    · simp [P, revMat]
    · intro f _ hf; simp [P, revMat, hf.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hstep1 : dotProduct u (P.mulVec (X.mulVec v)) =
      ∑ e : graphK4.Dart, ∑ f : graphK4.Dart, u e * X e.symm f * v f := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hP_app (X.mulVec v) e, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [hstep1]
  have hrewrite : ∀ e f : graphK4.Dart,
      u e * X e.symm f * v f =
        (if e.fst = 0 then u e else 0) * (if f.fst = 1 then v f else 0) +
        (if e.fst = 1 then u e else 0) * (if f.fst = 0 then v f else 0) := by
    intro e f
    dsimp only [X]
    rw [hXeq]
    change u e * (if graphK4Plus.Adj none (some e.fst) ∧ graphK4Plus.Adj none (some f.fst) ∧
        e.fst ≠ f.fst then (1 : ℂ) else 0) * v f = _
    have ha : ∀ w : Fin 4, graphK4Plus.Adj none (some w) ↔ w = 0 ∨ w = 1 := fun _ => Iff.rfl
    have hite : (if graphK4Plus.Adj none (some e.fst) ∧ graphK4Plus.Adj none (some f.fst) ∧
          e.fst ≠ f.fst then (1 : ℂ) else 0) =
        (if e.fst = 0 then (1 : ℂ) else 0) * (if f.fst = 1 then 1 else 0) +
        (if e.fst = 1 then (1 : ℂ) else 0) * (if f.fst = 0 then 1 else 0) := by
      simp only [ha]
      generalize e.fst = a; generalize f.fst = b
      fin_cases a <;> fin_cases b <;> norm_num
    rw [hite]
    by_cases he0 : e.fst = 0 <;> by_cases he1 : e.fst = 1 <;>
      by_cases hf0 : f.fst = 0 <;> by_cases hf1 : f.fst = 1 <;>
      simp [he0, he1, hf0, hf1]
  simp_rw [hrewrite, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rfl

private lemma k4_norm_ub_arith (C : ℝ) (val : ℂ) :
    let n : ℕ := 3 * (Nat.ceil (max 0 C) + 1)
    let cQ : ℂ := ((n : ℂ) ^ 2 + 1) / (2 * (n : ℂ))
    let sQ : ℂ := ((n : ℂ) ^ 2 - 1) / (2 * (n : ℂ))
    let G0 : ℂ := 7 - 5 * Complex.I * Real.sqrt 7
    val = (cQ ^ 2 + sQ ^ 2 / 2) * ((-9 - 5 * Complex.I * Real.sqrt 7) / G0) →
    C < ‖val‖ := by
  intro n cQ sQ G0 hval
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnorm_fac : ‖(-9 - 5 * Complex.I * Real.sqrt 7) / G0‖ ^ 2 = 8 / 7 := by
    rw [norm_div, div_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have h7 : Real.sqrt 7 * Real.sqrt 7 = 7 := Real.mul_self_sqrt (by norm_num)
    have hre1 : (-9 - 5 * Complex.I * (Real.sqrt 7 : ℂ)).re = -9 := by simp
    have him1 : (-9 - 5 * Complex.I * (Real.sqrt 7 : ℂ)).im = -5 * Real.sqrt 7 := by simp
    have hre2 : G0.re = 7 := by simp [G0]
    have him2 : G0.im = -5 * Real.sqrt 7 := by simp [G0]
    rw [hre1, him1, hre2, him2, div_eq_div_iff (by nlinarith [h7]) (by norm_num)]
    nlinarith [h7]
  have hcoeff_eq : cQ ^ 2 + sQ ^ 2 / 2 =
      (((3 * (n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 2 + 3) / (8 * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    simp only [cQ, sQ]; push_cast; field_simp; ring
  have hcoeff_nn : 0 ≤ (3 * (n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 2 + 3) / (8 * (n : ℝ) ^ 2) :=
    div_nonneg (by nlinarith [sq_nonneg ((n : ℝ) ^ 2), sq_nonneg (n : ℝ)])
      (by nlinarith [sq_nonneg (n : ℝ)])
  rw [hval, hcoeff_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoeff_nn]
  have hsq_rhs : 0 ≤ (3 * (n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 2 + 3) / (8 * (n : ℝ) ^ 2) *
      ‖(-9 - 5 * Complex.I * Real.sqrt 7) / G0‖ :=
    mul_nonneg hcoeff_nn (norm_nonneg _)
  by_cases hC : C < 0
  · linarith
  · push Not at hC
    have hsq_lt : C ^ 2 <
        ((3 * (n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 2 + 3) / (8 * (n : ℝ) ^ 2) *
          ‖(-9 - 5 * Complex.I * Real.sqrt 7) / G0‖) ^ 2 := by
      rw [mul_pow, hnorm_fac]
      have hn_def : (n : ℝ) = 3 * ((Nat.ceil (max 0 C) : ℝ) + 1) := by
        dsimp only [n]; push_cast; ring
      have h1 : C ≤ (Nat.ceil (max 0 C) : ℝ) :=
        (le_max_right 0 C).trans (Nat.le_ceil (max 0 C))
      have hn_lb : 3 * (C + 1) ≤ (n : ℝ) := by linarith [hn_def, h1]
      have hn_rpos : 0 < (n : ℝ) := by linarith
      have hfrac : (n : ℝ) ^ 2 / 3 ≤
          (3 * (n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 2 + 3) / (8 * (n : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by nlinarith [hn_rpos])]
        nlinarith [sq_nonneg ((n : ℝ) ^ 2)]
      have hstep1 : ((n : ℝ) ^ 2 / 3) ^ 2 * (8 / 7) ≤
          ((3 * (n : ℝ) ^ 4 + 2 * (n : ℝ) ^ 2 + 3) / (8 * (n : ℝ) ^ 2)) ^ 2 * (8 / 7) := by
        nlinarith [sq_nonneg ((n : ℝ) ^ 2 / 3), hfrac]
      have hn2 : 9 * (C + 1) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith [hn_lb, hC]
      have hn4 : 81 * ((C + 1) ^ 2) ^ 2 ≤ ((n : ℝ) ^ 2) ^ 2 := by nlinarith [hn2, sq_nonneg (C + 1)]
      have hC2 : C ^ 2 < (C + 1) ^ 2 := by nlinarith [hC]
      have hC4 : (C + 1) ^ 2 ≤ ((C + 1) ^ 2) ^ 2 := by nlinarith [sq_nonneg (C + 1), hC]
      have hmid : C ^ 2 < ((n : ℝ) ^ 2 / 3) ^ 2 * (8 / 7) := by
        have : ((n : ℝ) ^ 2 / 3) ^ 2 * (8 / 7) = (8 / 63) * ((n : ℝ) ^ 2) ^ 2 := by ring
        rw [this]; nlinarith [hn4, hC2, hC4]
      exact hmid.trans_le hstep1
    nlinarith [hsq_rhs, hC]

private lemma part6_k4_refute :
    let hext : ∀ u v : Fin 4, graphK4Plus.Adj (some u) (some v) ↔ graphK4.Adj u v :=
      fun _ _ => Iff.rfl
    let B := transitionC graphK4
    let P := revMat graphK4
    let X := blockX graphK4Plus hext
    graphK4.Connected ∧ (∀ u : Fin 4, 3 ≤ graphK4.degree u) ∧
    (∑ e : graphK4.Dart, ∑ f : graphK4.Dart, X e f = (18 : ℂ)) ∧
    (∀ C : ℝ, ∃ (R L : Matrix graphK4.Dart graphK4.Dart ℂ) (lam : graphK4.Dart → ℂ),
      R * L = 1 ∧ L = Rᵀ * P ∧ Rᵀ * P * R = 1 ∧ B = R * Matrix.diagonal lam * L ∧
      C < matOpNorm2 (L * X * R)) := by
  classical
  intro hext B P X
  have hconn : graphK4.Connected := by
    refine ⟨fun u v => ?_⟩
    by_cases h : u = v
    · subst h; exact ⟨SimpleGraph.Walk.nil⟩
    · exact ⟨SimpleGraph.Walk.cons h SimpleGraph.Walk.nil⟩
  have hdeg : ∀ u : Fin 4, graphK4.degree u = 3 := by
    intro u; fin_cases u <;> decide
  have ⟨_, _, hXeq, hXsum, _, _⟩ := part4_blocks_schur graphK4 graphK4Plus hext
  have hX18 : ∑ e : graphK4.Dart, ∑ f : graphK4.Dart, X e f = (18 : ℂ) := by
    rw [hXsum]
    have h1 : (∑ u : Fin 4, if graphK4Plus.Adj none (some u) then (graphK4.degree u : ℂ) else 0) = 6 := by
      simp [Fin.sum_univ_four, graphK4Plus, hdeg]; norm_num
    have h2 : (∑ u : Fin 4, if graphK4Plus.Adj none (some u) then (graphK4.degree u : ℂ) ^ 2 else 0) = 18 := by
      simp [Fin.sum_univ_four, graphK4Plus, hdeg]; norm_num
    rw [h1, h2]; norm_num
  refine ⟨hconn, fun u => by rw [hdeg u], hX18, ?_⟩
  -- Enumerate the 12 darts of K_4 explicitly
  let mkD (a b : Fin 4) (h : a ≠ b) : graphK4.Dart := ⟨(a, b), h⟩
  let dList : Fin 12 → graphK4.Dart
    | 0 => mkD 0 1 (by decide) | 1 => mkD 1 0 (by decide)
    | 2 => mkD 0 2 (by decide) | 3 => mkD 2 0 (by decide)
    | 4 => mkD 0 3 (by decide) | 5 => mkD 3 0 (by decide)
    | 6 => mkD 1 2 (by decide) | 7 => mkD 2 1 (by decide)
    | 8 => mkD 1 3 (by decide) | 9 => mkD 3 1 (by decide)
    | 10 => mkD 2 3 (by decide) | 11 => mkD 3 2 (by decide)
  have hd_bij : Function.Bijective dList := by
    let dIdx : Fin 4 → Fin 4 → Fin 12
      | 0, 1 => 0 | 1, 0 => 1 | 0, 2 => 2 | 2, 0 => 3
      | 0, 3 => 4 | 3, 0 => 5 | 1, 2 => 6 | 2, 1 => 7
      | 1, 3 => 8 | 3, 1 => 9 | 2, 3 => 10 | 3, 2 => 11
      | _, _ => 0
    have hd_left : ∀ i : Fin 12, dIdx (dList i).fst (dList i).snd = i := by
      intro i; fin_cases i <;> rfl
    have hd_right : ∀ e : graphK4.Dart, dList (dIdx e.fst e.snd) = e := by
      rintro ⟨⟨a, b⟩, hab⟩
      fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | rfl
    exact ⟨fun a b h => by rw [← hd_left a, ← hd_left b, h],
      fun e => ⟨dIdx e.fst e.snd, hd_right e⟩⟩
  let eD : Fin 12 ≃ graphK4.Dart := Equiv.ofBijective dList hd_bij
  -- Explicit vectors in the 5 eigenspaces
  let alpha : ℂ := ((1 : ℂ) - Complex.I * Real.sqrt 7) / 2
  let alphac : ℂ := ((1 : ℂ) + Complex.I * Real.sqrt 7) / 2
  have halpha_sq : alpha ^ 2 - alpha + 2 = 0 := by
    have h7 : (Real.sqrt 7 : ℂ) ^ 2 = 7 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
    simp only [alpha]; ring_nf; rw [Complex.I_sq, h7]; ring
  have halphac_sq : alphac ^ 2 - alphac + 2 = 0 := by
    have h7 : (Real.sqrt 7 : ℂ) ^ 2 = 7 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
    simp only [alphac]; ring_nf; rw [Complex.I_sq, h7]; ring
  let c1Z : Fin 4 → Fin 4 → ℤ
    | 0, 2 => -2 | 2, 0 => 2
    | 0, 3 => 2 | 3, 0 => -2
    | 1, 2 => 2 | 2, 1 => -2
    | 1, 3 => -2 | 3, 1 => 2
    | _, _ => 0
  let c2Z : Fin 4 → Fin 4 → ℤ
    | 0, 1 => 2 | 1, 0 => -2
    | 0, 3 => -2 | 3, 0 => 2
    | 1, 2 => 2 | 2, 1 => -2
    | 2, 3 => 2 | 3, 2 => -2
    | _, _ => 0
  let c3Z : Fin 4 → Fin 4 → ℤ
    | 0, 1 => -2 | 1, 0 => 2
    | 0, 2 => 2 | 2, 0 => -2
    | 1, 3 => -2 | 3, 1 => 2
    | 2, 3 => 2 | 3, 2 => -2
    | _, _ => 0
  let h1Z : Fin 4 → Fin 4 → ℤ
    | 0, 1 => 2 | 1, 0 => 2 | 2, 3 => 2 | 3, 2 => 2
    | 0, 2 => -1 | 2, 0 => -1 | 1, 3 => -1 | 3, 1 => -1
    | 0, 3 => -1 | 3, 0 => -1 | 1, 2 => -1 | 2, 1 => -1
    | _, _ => 0
  let h2Z : Fin 4 → Fin 4 → ℤ
    | 0, 3 => 1 | 3, 0 => 1 | 1, 2 => 1 | 2, 1 => 1
    | 0, 2 => -1 | 2, 0 => -1 | 1, 3 => -1 | 3, 1 => -1
    | _, _ => 0
  let v_e0 : graphK4.Dart → ℂ := fun _ => 1
  let v_c1 : graphK4.Dart → ℂ := fun e => (c1Z e.fst e.snd : ℂ)
  let v_c2 : graphK4.Dart → ℂ := fun e => (c2Z e.fst e.snd : ℂ)
  let v_c3 : graphK4.Dart → ℂ := fun e => (c3Z e.fst e.snd : ℂ)
  let v_h1 : graphK4.Dart → ℂ := fun e => (h1Z e.fst e.snd : ℂ)
  let v_h2 : graphK4.Dart → ℂ := fun e => (h2Z e.fst e.snd : ℂ)
  let mkA (al : ℂ) (h : Fin 4 → ℂ) (e : graphK4.Dart) : ℂ := h e.fst + al * h e.snd
  let hA : Fin 4 → ℂ := ![1, -1, 0, 0]
  let hB : Fin 4 → ℂ := ![1, 1, -1, -1]
  let hC : Fin 4 → ℂ := ![0, 0, 1, -1]
  let va := mkA alpha hA; let vb := mkA alpha hB; let vc := mkA alpha hC
  let vma := mkA alphac hA; let vmb := mkA alphac hB; let vmc := mkA alphac hC
  -- Eigenvector checks
  have hsum_d : ∀ g : graphK4.Dart → ℂ, ∑ e : graphK4.Dart, g e = ∑ i : Fin 12, g (eD i) :=
    fun g => (Equiv.sum_comp eD g).symm
  have hdeg3 : ∀ u : Fin 4, (Finset.univ.filter fun f : graphK4.Dart => f.fst = u).card = 3 :=
    fun u => by fin_cases u <;> decide
  have hB_e0 : B.mulVec v_e0 = (2 : ℂ) • v_e0 := by
    funext e; rw [transitionC_mulVec_eq]
    have hout : outSum graphK4 v_e0 e.snd = 3 := by
      simp only [outSum, v_e0, Finset.sum_boole]
      exact_mod_cast hdeg3 e.snd
    simp [hout, v_e0]; norm_num
  -- Fast vertex-pair summation lemma (avoids unfolding eD/dList/mkD inside simp)
  have hsum_pair : ∀ g : Fin 4 → Fin 4 → ℂ,
      ∑ e : graphK4.Dart, g e.fst e.snd =
        ∑ u : Fin 4, ∑ v : Fin 4, if u ≠ v then g u v else 0 := by
    intro g
    rw [← Fintype.sum_prod_type', show (∑ p : Fin 4 × Fin 4, if p.1 ≠ p.2 then g p.1 p.2 else 0) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2), g p.1 p.2 by
      rw [Finset.sum_filter]]
    exact Finset.sum_bij (fun e _ => e.toProd)
      (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.adj⟩)
      (fun e1 _ e2 _ h => dart_ext (congrArg Prod.fst h) (congrArg Prod.snd h))
      (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  have hsum_pair_z : ∀ g : Fin 4 → Fin 4 → ℤ,
      ∑ e : graphK4.Dart, (g e.fst e.snd : ℂ) =
        ((∑ u : Fin 4, ∑ v : Fin 4, if u ≠ v then g u v else 0 : ℤ) : ℂ) := by
    intro g
    rw [hsum_pair (fun u v => (g u v : ℂ))]
    push_cast
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  have hrow_4 : ∀ (fz : Fin 4 → Fin 4 → ℤ) (u : Fin 4),
      (∑ b : Fin 4, if u ≠ b then fz u b else 0) =
        (if u ≠ 0 then fz u 0 else 0) + (if u ≠ 1 then fz u 1 else 0) +
        (if u ≠ 2 then fz u 2 else 0) + (if u ≠ 3 then fz u 3 else 0) := by
    intro fz u; rw [Fin.sum_univ_four]
  have hsum_12 : ∀ (fz : Fin 4 → Fin 4 → ℤ),
      (∑ u : Fin 4, ∑ v : Fin 4, if u ≠ v then fz u v else 0) =
        fz 0 1 + fz 1 0 + fz 0 2 + fz 2 0 + fz 0 3 + fz 3 0 +
        fz 1 2 + fz 2 1 + fz 1 3 + fz 3 1 + fz 2 3 + fz 3 2 := by
    intro fz; simp [Fin.sum_univ_four]; ring
  have hout_z : ∀ (fz : Fin 4 → Fin 4 → ℤ) (u : Fin 4),
      (if u ≠ 0 then fz u 0 else 0) + (if u ≠ 1 then fz u 1 else 0) +
      (if u ≠ 2 then fz u 2 else 0) + (if u ≠ 3 then fz u 3 else 0) = 0 →
      outSum graphK4 (fun e => (fz e.fst e.snd : ℂ)) u = 0 := by
    intro fz u hrow
    rw [outSum]
    have heq : ∑ x : graphK4.Dart, (if x.fst = u then (fz x.fst x.snd : ℂ) else 0) =
        ∑ x : graphK4.Dart, ((if x.fst = u then fz x.fst x.snd else 0 : ℤ) : ℂ) :=
      Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [heq, hsum_pair_z (fun a b => if a = u then fz a b else 0)]
    have hz : (∑ a : Fin 4, ∑ b : Fin 4, if a ≠ b then (if a = u then fz a b else 0) else 0) = 0 := by
      rw [Finset.sum_eq_single u]
      · simp_rw [ite_true]; rw [hrow_4]; exact hrow
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
      · intro hu; exact (hu (Finset.mem_univ u)).elim
    exact_mod_cast hz
  have hB_zz_pos : ∀ (fz : Fin 4 → Fin 4 → ℤ),
      (∀ a b : Fin 4, fz a b + fz b a = 0) →
      (∀ u : Fin 4, (if u ≠ 0 then fz u 0 else 0) + (if u ≠ 1 then fz u 1 else 0) +
        (if u ≠ 2 then fz u 2 else 0) + (if u ≠ 3 then fz u 3 else 0) = 0) →
      B.mulVec (fun e => (fz e.fst e.snd : ℂ)) = (1 : ℂ) • (fun e => (fz e.fst e.snd : ℂ)) := by
    intro fz hanti hrow
    rw [one_smul]
    refine ((part3_pm1 graphK4).1 _).mpr fun e => ?_
    have h1 : (fz e.fst e.snd : ℂ) + (fz e.snd e.fst : ℂ) = 0 := by
      exact_mod_cast hanti e.fst e.snd
    rw [show e.symm.toProd = (e.toProd.2, e.toProd.1) from rfl]
    change outSum graphK4 _ e.snd = (fz e.fst e.snd : ℂ) + (fz e.snd e.fst : ℂ)
    rw [h1, hout_z fz e.snd (hrow e.snd)]
  have hB_zz_neg : ∀ (fz : Fin 4 → Fin 4 → ℤ),
      (∀ a b : Fin 4, fz b a = fz a b) →
      (∀ u : Fin 4, (if u ≠ 0 then fz u 0 else 0) + (if u ≠ 1 then fz u 1 else 0) +
        (if u ≠ 2 then fz u 2 else 0) + (if u ≠ 3 then fz u 3 else 0) = 0) →
      B.mulVec (fun e => (fz e.fst e.snd : ℂ)) = (-1 : ℂ) • (fun e => (fz e.fst e.snd : ℂ)) := by
    intro fz hsym hrow
    rw [neg_one_smul]
    refine ((part3_pm1 graphK4).2.1 _).mpr fun e => ?_
    have h1 : (fz e.snd e.fst : ℂ) = (fz e.fst e.snd : ℂ) := by
      exact_mod_cast hsym e.fst e.snd
    rw [show e.symm.toProd = (e.toProd.2, e.toProd.1) from rfl]
    change outSum graphK4 _ e.snd = (fz e.snd e.fst : ℂ) - (fz e.fst e.snd : ℂ)
    rw [h1, sub_self, hout_z fz e.snd (hrow e.snd)]
  have hB_c1 : B.mulVec v_c1 = (1 : ℂ) • v_c1 :=
    hB_zz_pos c1Z
      (fun a b => by fin_cases a <;> fin_cases b <;> rfl)
      (fun u => by fin_cases u <;> rfl)
  have hB_c2 : B.mulVec v_c2 = (1 : ℂ) • v_c2 :=
    hB_zz_pos c2Z
      (fun a b => by fin_cases a <;> fin_cases b <;> rfl)
      (fun u => by fin_cases u <;> rfl)
  have hB_c3 : B.mulVec v_c3 = (1 : ℂ) • v_c3 :=
    hB_zz_pos c3Z
      (fun a b => by fin_cases a <;> fin_cases b <;> rfl)
      (fun u => by fin_cases u <;> rfl)
  have hB_h1 : B.mulVec v_h1 = (-1 : ℂ) • v_h1 :=
    hB_zz_neg h1Z
      (fun a b => by fin_cases a <;> fin_cases b <;> rfl)
      (fun u => by fin_cases u <;> rfl)
  have hB_h2 : B.mulVec v_h2 = (-1 : ℂ) • v_h2 :=
    hB_zz_neg h2Z
      (fun a b => by fin_cases a <;> fin_cases b <;> rfl)
      (fun u => by fin_cases u <;> rfl)
  have hout_mkA : ∀ (al : ℂ) (h : Fin 4 → ℂ) (u : Fin 4),
      h 0 + h 1 + h 2 + h 3 = 0 → outSum graphK4 (mkA al h) u = (3 - al) * h u := by
    intro al h u hsum0
    rw [outSum]
    have hbij : ∑ f : graphK4.Dart, (if f.fst = u then mkA al h f else 0) =
        ∑ w ∈ Finset.univ.erase u, (h u + al * h w) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun f _ => f.snd)
        (fun f hf => Finset.mem_erase.mpr ⟨by have := f.adj; rw [(Finset.mem_filter.mp hf).2] at this; exact this.symm, Finset.mem_univ _⟩)
        (fun f1 hf1 f2 hf2 heq => dart_ext ((Finset.mem_filter.mp hf1).2.trans (Finset.mem_filter.mp hf2).2.symm) heq)
        (fun w hw => ⟨⟨(u, w), (Finset.mem_erase.mp hw).1.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun f hf => by simp [mkA, (Finset.mem_filter.mp hf).2])
    rw [hbij, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin, nsmul_eq_mul]
    have hrest : ∑ w ∈ Finset.univ.erase u, h w = -h u := by
      have ht : ∑ w : Fin 4, h w = 0 := by simpa [Fin.sum_univ_four] using hsum0
      rw [← Finset.add_sum_erase Finset.univ h (Finset.mem_univ u)] at ht
      linear_combination ht
    rw [hrest]; norm_num; ring
  have hB_alpha : ∀ (al : ℂ) (h : Fin 4 → ℂ),
      al ^ 2 - al + 2 = 0 → h 0 + h 1 + h 2 + h 3 = 0 →
      B.mulVec (mkA al h) = (-al) • mkA al h := by
    intro al h hsq hsum0
    funext e; rw [transitionC_mulVec_eq, hout_mkA al h e.snd hsum0]
    change (3 - al) * h e.snd - (h e.snd + al * h e.fst) = (-al) * (h e.fst + al * h e.snd)
    linear_combination h e.snd * hsq
  have hB_va : B.mulVec va = (-alpha) • va := hB_alpha alpha hA halpha_sq (by simp [hA])
  have hB_vb : B.mulVec vb = (-alpha) • vb := hB_alpha alpha hB halpha_sq (by simp [hB])
  have hB_vc : B.mulVec vc = (-alpha) • vc := hB_alpha alpha hC halpha_sq (by simp [hC])
  have hB_vma : B.mulVec vma = (-alphac) • vma := hB_alpha alphac hA halphac_sq (by simp [hA])
  have hB_vmb : B.mulVec vmb = (-alphac) • vmb := hB_alpha alphac hB halphac_sq (by simp [hB])
  have hB_vmc : B.mulVec vmc = (-alphac) • vmc := hB_alpha alphac hC halphac_sq (by simp [hC])
  -- P-pairing helper
  have hPdot_dart : ∀ u v : graphK4.Dart → ℂ,
      dotProduct u (P.mulVec v) = ∑ e : graphK4.Dart, u e * v e.symm := by
    intro u v
    rw [dotProduct]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    simp only [P, revMat, Matrix.mulVec, dotProduct, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  -- Closed-form P-Gram entry for mkA al h and mkA al k
  have hP_mkA : ∀ (al : ℂ) (h k : Fin 4 → ℂ),
      al ^ 2 - al + 2 = 0 → h 0 + h 1 + h 2 + h 3 = 0 → k 0 + k 1 + k 2 + k 3 = 0 →
      dotProduct (mkA al h) (P.mulVec (mkA al k)) =
        (5 * al + 1) * (h 0 * k 0 + h 1 * k 1 + h 2 * k 2 + h 3 * k 3) := by
    intro al h k hsq hh hk
    rw [hPdot_dart]
    have hstep : ∑ e : graphK4.Dart, mkA al h e * mkA al k e.symm =
        ∑ u : Fin 4, ∑ v : Fin 4,
          ((h u + al * h v) * (k v + al * k u) - if u = v then (1 + al) ^ 2 * (h u * k u) else 0) := by
      rw [show (∑ e : graphK4.Dart, mkA al h e * mkA al k e.symm) =
          ∑ e : graphK4.Dart, (h e.fst + al * h e.snd) * (k e.snd + al * k e.fst) from rfl,
        hsum_pair (fun u v => (h u + al * h v) * (k v + al * k u))]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases hne : u = v
      · subst hne; simp; ring
      · simp [hne]
    rw [hstep]
    have hsum_h : ∑ u : Fin 4, h u = 0 := by simpa [Fin.sum_univ_four] using hh
    have hsum_k : ∑ u : Fin 4, k u = 0 := by simpa [Fin.sum_univ_four] using hk
    simp_rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hexp : ∑ u : Fin 4, ∑ v : Fin 4, (h u + al * h v) * (k v + al * k u) =
        8 * al * (∑ u : Fin 4, h u * k u) + (1 + al ^ 2) * ((∑ u : Fin 4, h u) * (∑ v : Fin 4, k v)) := by
      have hrw : ∀ u v : Fin 4, (h u + al * h v) * (k v + al * k u) =
          al * (h u * k u) + al * (h v * k v) + h u * k v + al ^ 2 * (h v * k u) := fun _ _ => by ring
      simp_rw [hrw, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have h1 : ∑ x : Fin 4, h x * (((4 : ℕ) : ℂ) * k x) = 4 * ∑ x : Fin 4, h x * k x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by push_cast; ring
      have h2 : ∑ i : Fin 4, ∑ i_1 : Fin 4, h i_1 * k i = (∑ u : Fin 4, h u) * ∑ i : Fin 4, k i := by
        simp_rw [← Finset.sum_mul]
        rw [← Finset.mul_sum]
      rw [h1, h2]; simp_rw [← Finset.sum_mul]; push_cast; ring
    have htot : ∑ u : Fin 4, (h u * k u) = h 0 * k 0 + h 1 * k 1 + h 2 * k 2 + h 3 * k 3 := by
      simp [Fin.sum_univ_four]
    rw [show (∑ u : Fin 4, (1 + al) ^ 2 * (h u * k u)) =
        (1 + al) ^ 2 * (∑ u : Fin 4, h u * k u) from (Finset.mul_sum _ _ _).symm]
    rw [hexp, hsum_h, hsum_k, htot]
    linear_combination -hsq * (h 0 * k 0 + h 1 * k 1 + h 2 * k 2 + h 3 * k 3)
  -- Wait: check sign of (2*al - (1 + al)^2) vs 5*al + 1!
  -- Wait! 4*al - (1 + al)^2 = 4*al - 1 - 2*al - al^2 = 2*al - 1 - (al-2) = al + 1!
  -- Wait: (∑_u al*(h u*k u)) summed over v gives 4*al! (Finset.card_fin = 4!)
  -- So 8*al - (1 + al)^2 = 8*al - 1 - 2*al - al^2 = 6*al - 1 - (al-2) = 5*al + 1!
  -- Exact! (4*al + 4*al = 8*al!)
  -- Compute exact diagonal P-Gram entries
  let G0 : ℂ := 7 - 5 * Complex.I * Real.sqrt 7
  let G0c : ℂ := 7 + 5 * Complex.I * Real.sqrt 7
  have hG0_val : dotProduct va (P.mulVec va) = G0 := by
    rw [hP_mkA alpha hA hA halpha_sq (by simp [hA]) (by simp [hA])]
    simp [hA, alpha, G0]; ring
  have hG0_vb : dotProduct vb (P.mulVec vb) = 2 * G0 := by
    rw [hP_mkA alpha hB hB halpha_sq (by simp [hB]) (by simp [hB])]
    simp [hB, alpha, G0]; ring
  have hG0_vc : dotProduct vc (P.mulVec vc) = G0 := by
    rw [hP_mkA alpha hC hC halpha_sq (by simp [hC]) (by simp [hC])]
    simp [hC, alpha, G0]; ring
  have hG0c_va : dotProduct vma (P.mulVec vma) = G0c := by
    rw [hP_mkA alphac hA hA halphac_sq (by simp [hA]) (by simp [hA])]
    simp [hA, alphac, G0c]; ring
  have hG0c_vb : dotProduct vmb (P.mulVec vmb) = 2 * G0c := by
    rw [hP_mkA alphac hB hB halphac_sq (by simp [hB]) (by simp [hB])]
    simp [hB, alphac, G0c]; ring
  have hG0c_vc : dotProduct vmc (P.mulVec vmc) = G0c := by
    rw [hP_mkA alphac hC hC halphac_sq (by simp [hC]) (by simp [hC])]
    simp [hC, alphac, G0c]; ring
  have hP_e0 : dotProduct v_e0 (P.mulVec v_e0) = 12 := by
    rw [hPdot_dart]
    simp only [v_e0, mul_one]
    rw [hsum_pair (fun _ _ => (1 : ℂ))]; simp [Fin.sum_univ_four]; norm_num
  have hP_zz : ∀ (f g : graphK4.Dart → ℂ) (fz gz : Fin 4 → Fin 4 → ℤ) (val : ℤ),
      (∀ e : graphK4.Dart, f e = (fz e.fst e.snd : ℂ)) →
      (∀ e : graphK4.Dart, g e = (gz e.fst e.snd : ℂ)) →
      fz 0 1 * gz 1 0 + fz 1 0 * gz 0 1 + fz 0 2 * gz 2 0 + fz 2 0 * gz 0 2 +
        fz 0 3 * gz 3 0 + fz 3 0 * gz 0 3 + fz 1 2 * gz 2 1 + fz 2 1 * gz 1 2 +
        fz 1 3 * gz 3 1 + fz 3 1 * gz 1 3 + fz 2 3 * gz 3 2 + fz 3 2 * gz 2 3 = val →
      dotProduct f (P.mulVec g) = (val : ℂ) := by
    intro f g fz gz val hf hg hv
    rw [hPdot_dart]
    have heq : ∑ e : graphK4.Dart, f e * g e.symm =
        ∑ e : graphK4.Dart, ((fz e.fst e.snd * gz e.snd e.fst : ℤ) : ℂ) :=
      Finset.sum_congr rfl fun e _ => by rw [hf e, hg e.symm]; push_cast; rfl
    rw [heq, hsum_pair_z (fun u v => fz u v * gz v u), hsum_12, hv]
  have hP_c11 : dotProduct v_c1 (P.mulVec v_c1) = -32 := by
    exact_mod_cast hP_zz v_c1 v_c1 c1Z c1Z (-32) (fun _ => rfl) (fun _ => rfl) rfl
  have hP_c22 : dotProduct v_c2 (P.mulVec v_c2) = -32 := by
    exact_mod_cast hP_zz v_c2 v_c2 c2Z c2Z (-32) (fun _ => rfl) (fun _ => rfl) rfl
  have hP_c33 : dotProduct v_c3 (P.mulVec v_c3) = -32 := by
    exact_mod_cast hP_zz v_c3 v_c3 c3Z c3Z (-32) (fun _ => rfl) (fun _ => rfl) rfl
  have hP_c12 : dotProduct v_c1 (P.mulVec v_c2) = 0 := by
    exact_mod_cast hP_zz v_c1 v_c2 c1Z c2Z 0 (fun _ => rfl) (fun _ => rfl) rfl
  have hP_c13 : dotProduct v_c1 (P.mulVec v_c3) = 0 := by
    exact_mod_cast hP_zz v_c1 v_c3 c1Z c3Z 0 (fun _ => rfl) (fun _ => rfl) rfl
  have hP_c23 : dotProduct v_c2 (P.mulVec v_c3) = 0 := by
    exact_mod_cast hP_zz v_c2 v_c3 c2Z c3Z 0 (fun _ => rfl) (fun _ => rfl) rfl
  have hP_h11 : dotProduct v_h1 (P.mulVec v_h1) = 24 := by
    exact_mod_cast hP_zz v_h1 v_h1 h1Z h1Z 24 (fun _ => rfl) (fun _ => rfl) rfl
  have hP_h22 : dotProduct v_h2 (P.mulVec v_h2) = 8 := by
    exact_mod_cast hP_zz v_h2 v_h2 h2Z h2Z 8 (fun _ => rfl) (fun _ => rfl) rfl
  have hP_h12 : dotProduct v_h1 (P.mulVec v_h2) = 0 := by
    exact_mod_cast hP_zz v_h1 v_h2 h1Z h2Z 0 (fun _ => rfl) (fun _ => rfl) rfl
  have hP_vab : dotProduct va (P.mulVec vb) = 0 := by
    rw [hP_mkA alpha hA hB halpha_sq (by simp [hA]) (by simp [hB])]; simp [hA, hB]
  have hP_vac : dotProduct va (P.mulVec vc) = 0 := by
    rw [hP_mkA alpha hA hC halpha_sq (by simp [hA]) (by simp [hC])]; simp [hA, hC]
  have hP_vbc : dotProduct vb (P.mulVec vc) = 0 := by
    rw [hP_mkA alpha hB hC halpha_sq (by simp [hB]) (by simp [hC])]; simp [hB, hC]
  have hP_vmab : dotProduct vma (P.mulVec vmb) = 0 := by
    rw [hP_mkA alphac hA hB halphac_sq (by simp [hA]) (by simp [hB])]; simp [hA, hB]
  have hP_vmac : dotProduct vma (P.mulVec vmc) = 0 := by
    rw [hP_mkA alphac hA hC halphac_sq (by simp [hA]) (by simp [hC])]; simp [hA, hC]
  have hP_vmbc : dotProduct vmb (P.mulVec vmc) = 0 := by
    rw [hP_mkA alphac hB hC halphac_sq (by simp [hB]) (by simp [hC])]; simp [hB, hC]
  -- Square roots in ℂ
  have ex_sqrt : ∀ z : ℂ, z ≠ 0 → ∃ s : ℂ, s ≠ 0 ∧ s ^ 2 = z := by
    intro z hz
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq z (by norm_num : 0 < 2)
    exact ⟨s, fun h => hz (by rw [← hs, h, zero_pow (by norm_num)]), hs⟩
  have hG0_ne : G0 ≠ 0 := by
    intro h
    have := congrArg Complex.re h; simp [G0] at this
  have hG0c_ne : G0c ≠ 0 := by
    intro h
    have := congrArg Complex.re h; simp [G0c] at this
  obtain ⟨s12, hs12_ne, hs12⟩ := ex_sqrt 12 (by norm_num)
  obtain ⟨sm32, hsm32_ne, hsm32⟩ := ex_sqrt (-32) (by norm_num)
  obtain ⟨s24, hs24_ne, hs24⟩ := ex_sqrt 24 (by norm_num)
  obtain ⟨s8, hs8_ne, hs8⟩ := ex_sqrt 8 (by norm_num)
  obtain ⟨sG0, hsG0_ne, hsG0⟩ := ex_sqrt G0 hG0_ne
  obtain ⟨s2G0, hs2G0_ne, hs2G0⟩ := ex_sqrt (2 * G0) (mul_ne_zero (by norm_num) hG0_ne)
  obtain ⟨sG0c, hsG0c_ne, hsG0c⟩ := ex_sqrt G0c hG0c_ne
  obtain ⟨s2G0c, hs2G0c_ne, hs2G0c⟩ := ex_sqrt (2 * G0c) (mul_ne_zero (by norm_num) hG0c_ne)
  -- Normalized u1, u2
  let u1 : graphK4.Dart → ℂ := fun e => sG0⁻¹ * va e
  let u2 : graphK4.Dart → ℂ := fun e => s2G0⁻¹ * vb e
  -- Pick rational Pythagorean pair (c, s) with c^2 - s^2 = 1 and large enough for C
  intro C
  let n : ℕ := 3 * (Nat.ceil (max 0 C) + 1)
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let cQ : ℂ := ((n : ℂ) ^ 2 + 1) / (2 * (n : ℂ))
  let sQ : ℂ := ((n : ℂ) ^ 2 - 1) / (2 * (n : ℂ))
  have hcs : cQ ^ 2 - sQ ^ 2 = 1 := by
    simp only [cQ, sQ]; field_simp; ring
  let ub : graphK4.Dart → ℂ := fun e => cQ * u1 e + Complex.I * sQ * u2 e
  let ub2 : graphK4.Dart → ℂ := fun e => -Complex.I * sQ * u1 e + cQ * u2 e
  let colVec : Fin 12 → (graphK4.Dart → ℂ)
    | 0 => fun e => s12⁻¹ * v_e0 e
    | 1 => fun e => sm32⁻¹ * v_c1 e
    | 2 => fun e => sm32⁻¹ * v_c2 e
    | 3 => fun e => sm32⁻¹ * v_c3 e
    | 4 => fun e => s24⁻¹ * v_h1 e
    | 5 => fun e => s8⁻¹ * v_h2 e
    | 6 => ub
    | 7 => ub2
    | 8 => fun e => sG0⁻¹ * vc e
    | 9 => fun e => sG0c⁻¹ * vma e
    | 10 => fun e => s2G0c⁻¹ * vmb e
    | 11 => fun e => sG0c⁻¹ * vmc e
  let eigVal : Fin 12 → ℂ
    | 0 => 2 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => -1 | 5 => -1
    | 6 => -alpha | 7 => -alpha | 8 => -alpha
    | 9 => -alphac | 10 => -alphac | 11 => -alphac
  let R : Matrix graphK4.Dart graphK4.Dart ℂ := fun e f => colVec (eD.symm f) e
  let lam : graphK4.Dart → ℂ := fun f => eigVal (eD.symm f)
  let L : Matrix graphK4.Dart graphK4.Dart ℂ := Rᵀ * P
  have ⟨_, _, _, _, _, horth⟩ := part2_left_right graphK4
  have hBeig : ∀ j : Fin 12, B.mulVec (colVec j) = eigVal j • colVec j := by
    have hsc : ∀ (c lam0 : ℂ) (v : graphK4.Dart → ℂ), B.mulVec v = lam0 • v →
        B.mulVec (fun e => c * v e) = lam0 • (fun e => c * v e) := fun c lam0 v hv => by
      change B.mulVec (c • v) = lam0 • (c • v)
      rw [Matrix.mulVec_smul, hv, smul_comm]
    have hub_eq : ub = (cQ * sG0⁻¹) • va + (Complex.I * sQ * s2G0⁻¹) • vb := by
      funext e; simp [ub, u1, u2]; ring
    have hub2_eq : ub2 = (-Complex.I * sQ * sG0⁻¹) • va + (cQ * s2G0⁻¹) • vb := by
      funext e; simp [ub2, u1, u2]; ring
    intro j
    fin_cases j
    · exact hsc s12⁻¹ 2 v_e0 hB_e0
    · exact hsc sm32⁻¹ 1 v_c1 hB_c1
    · exact hsc sm32⁻¹ 1 v_c2 hB_c2
    · exact hsc sm32⁻¹ 1 v_c3 hB_c3
    · exact hsc s24⁻¹ (-1) v_h1 hB_h1
    · exact hsc s8⁻¹ (-1) v_h2 hB_h2
    · change B.mulVec ub = (-alpha) • ub
      rw [hub_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hB_va, hB_vb]
      funext e; simp; ring
    · change B.mulVec ub2 = (-alpha) • ub2
      rw [hub2_eq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hB_va, hB_vb]
      funext e; simp; ring
    · exact hsc sG0⁻¹ (-alpha) vc hB_vc
    · exact hsc sG0c⁻¹ (-alphac) vma hB_vma
    · exact hsc s2G0c⁻¹ (-alphac) vmb hB_vmb
    · exact hsc sG0c⁻¹ (-alphac) vmc hB_vmc
  have hP_sym : ∀ u v : graphK4.Dart → ℂ, dotProduct u (P.mulVec v) = dotProduct v (P.mulVec u) := by
    intro u v
    rw [Matrix.dotProduct_mulVec, dotProduct_comm,
      show Matrix.vecMul u P = Pᵀ.mulVec u from (Matrix.mulVec_transpose P u).symm,
      (part2_left_right graphK4).2.1]
  have hLMR : ∀ (M : Matrix graphK4.Dart graphK4.Dart ℂ) (f1 f2 : graphK4.Dart),
      (L * M * R) f1 f2 = dotProduct (colVec (eD.symm f1)) (P.mulVec (M.mulVec (colVec (eD.symm f2)))) := by
    intro M f1 f2
    have hassoc : L * M * R = Rᵀ * (P * (M * R)) := by simp only [L, Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun e _ => ?_
    change R e f1 * ∑ j, P e j * (M * R) j f2 =
      colVec (eD.symm f1) e * ∑ j, P e j * ∑ k, M j k * colVec (eD.symm f2) k
    congr 1
  have hRTPR : Rᵀ * P * R = 1 := by
    ext f1 f2
    have hval : (Rᵀ * P * R) f1 f2 = dotProduct (colVec (eD.symm f1)) (P.mulVec (colVec (eD.symm f2))) := by
      have := hLMR 1 f1 f2
      simpa only [L, Matrix.mul_one, Matrix.one_mulVec] using this
    rw [hval, Matrix.one_apply]
    set j1 := eD.symm f1; set j2 := eD.symm f2
    have hfeq : f1 = f2 ↔ j1 = j2 := (eD.symm.injective.eq_iff).symm
    have hite : (if f1 = f2 then (1 : ℂ) else 0) = (if j1 = j2 then 1 else 0) := by
      by_cases h : f1 = f2
      · rw [if_pos h, if_pos (hfeq.mp h)]
      · rw [if_neg h, if_neg (mt hfeq.mpr h)]
    rw [hite]
    by_cases he : eigVal j1 = eigVal j2
    · -- Same eigenspace: 1+9+4+9+9 tiny checks
      have hsm : ∀ (a b : ℂ) (x y : graphK4.Dart → ℂ),
          dotProduct (a • x) (P.mulVec (b • y)) = a * b * dotProduct x (P.mulVec y) := by
        intro a b x y; rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]; simp [mul_assoc, mul_left_comm]
      have hu11 : dotProduct u1 (P.mulVec u1) = 1 := by
        change dotProduct (sG0⁻¹ • va) (P.mulVec (sG0⁻¹ • va)) = 1
        rw [hsm, hG0_val, ← hsG0]; field_simp
      have hu22 : dotProduct u2 (P.mulVec u2) = 1 := by
        change dotProduct (s2G0⁻¹ • vb) (P.mulVec (s2G0⁻¹ • vb)) = 1
        rw [hsm, hG0_vb, ← hs2G0]; field_simp
      have hu12 : dotProduct u1 (P.mulVec u2) = 0 := by
        change dotProduct (sG0⁻¹ • va) (P.mulVec (s2G0⁻¹ • vb)) = 0
        rw [hsm, hP_vab, mul_zero]
      have hu21 : dotProduct u2 (P.mulVec u1) = 0 := by rw [hP_sym, hu12]
      have hpair_same : ∀ (j1 j2 : Fin 12), eigVal j1 = eigVal j2 →
          dotProduct (colVec j1) (P.mulVec (colVec j2)) = if j1 = j2 then 1 else 0 := by
        have hdiag0 : dotProduct (colVec 0) (P.mulVec (colVec 0)) = 1 := by
          change dotProduct (s12⁻¹ • v_e0) (P.mulVec (s12⁻¹ • v_e0)) = 1
          rw [hsm, hP_e0, ← hs12]; field_simp
        have hnorm_c : ∀ x : graphK4.Dart → ℂ, dotProduct x (P.mulVec x) = -32 →
            dotProduct (sm32⁻¹ • x) (P.mulVec (sm32⁻¹ • x)) = 1 := fun x hx => by
          rw [hsm, hx, ← hsm32]; field_simp
        have hnorm_24 : dotProduct (s24⁻¹ • v_h1) (P.mulVec (s24⁻¹ • v_h1)) = 1 := by
          rw [hsm, hP_h11, ← hs24]; field_simp
        have hnorm_8 : dotProduct (s8⁻¹ • v_h2) (P.mulVec (s8⁻¹ • v_h2)) = 1 := by
          rw [hsm, hP_h22, ← hs8]; field_simp
        have hnorm_vc : dotProduct (sG0⁻¹ • vc) (P.mulVec (sG0⁻¹ • vc)) = 1 := by
          rw [hsm, hG0_vc, ← hsG0]; field_simp
        have hnorm_vma : dotProduct (sG0c⁻¹ • vma) (P.mulVec (sG0c⁻¹ • vma)) = 1 := by
          rw [hsm, hG0c_va, ← hsG0c]; field_simp
        have hnorm_vmb : dotProduct (s2G0c⁻¹ • vmb) (P.mulVec (s2G0c⁻¹ • vmb)) = 1 := by
          rw [hsm, hG0c_vb, ← hs2G0c]; field_simp
        have hnorm_vmc : dotProduct (sG0c⁻¹ • vmc) (P.mulVec (sG0c⁻¹ • vmc)) = 1 := by
          rw [hsm, hG0c_vc, ← hsG0c]; field_simp
        have hub11 : dotProduct ub (P.mulVec ub) = 1 := by
          change dotProduct (cQ • u1 + (Complex.I * sQ) • u2) (P.mulVec (cQ • u1 + (Complex.I * sQ) • u2)) = 1
          simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hsm,
            hu11, hu22, hu12, hu21, mul_one, mul_zero, add_zero, zero_add]
          linear_combination hcs + sQ ^ 2 * Complex.I_sq
        have hub22 : dotProduct ub2 (P.mulVec ub2) = 1 := by
          change dotProduct ((-Complex.I * sQ) • u1 + cQ • u2) (P.mulVec ((-Complex.I * sQ) • u1 + cQ • u2)) = 1
          simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hsm,
            hu11, hu22, hu12, hu21, mul_one, mul_zero, add_zero, zero_add]
          linear_combination hcs + sQ ^ 2 * Complex.I_sq
        have hub12 : dotProduct ub (P.mulVec ub2) = 0 := by
          change dotProduct (cQ • u1 + (Complex.I * sQ) • u2) (P.mulVec ((-Complex.I * sQ) • u1 + cQ • u2)) = 0
          simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hsm,
            hu11, hu22, hu12, hu21, mul_one, mul_zero, add_zero, zero_add]
          ring
        have hub_vc : dotProduct ub (P.mulVec (sG0⁻¹ • vc)) = 0 := by
          change dotProduct (cQ • u1 + (Complex.I * sQ) • u2) (P.mulVec (sG0⁻¹ • vc)) = 0
          rw [add_dotProduct, hsm, hsm]
          have h1 : dotProduct u1 (P.mulVec vc) = 0 := by
            change dotProduct (sG0⁻¹ • va) (P.mulVec vc) = 0
            rw [show vc = (1 : ℂ) • vc by simp, hsm, hP_vac, mul_zero]
          have h2 : dotProduct u2 (P.mulVec vc) = 0 := by
            change dotProduct (s2G0⁻¹ • vb) (P.mulVec vc) = 0
            rw [show vc = (1 : ℂ) • vc by simp, hsm, hP_vbc, mul_zero]
          rw [h1, h2]; ring
        have hub2_vc : dotProduct ub2 (P.mulVec (sG0⁻¹ • vc)) = 0 := by
          change dotProduct ((-Complex.I * sQ) • u1 + cQ • u2) (P.mulVec (sG0⁻¹ • vc)) = 0
          rw [add_dotProduct, hsm, hsm]
          have h1 : dotProduct u1 (P.mulVec vc) = 0 := by
            change dotProduct (sG0⁻¹ • va) (P.mulVec vc) = 0
            rw [show vc = (1 : ℂ) • vc by simp, hsm, hP_vac, mul_zero]
          have h2 : dotProduct u2 (P.mulVec vc) = 0 := by
            change dotProduct (s2G0⁻¹ • vb) (P.mulVec vc) = 0
            rw [show vc = (1 : ℂ) • vc by simp, hsm, hP_vbc, mul_zero]
          rw [h1, h2]; ring
        have hbad_im : (alpha : ℂ) ≠ alphac := by
          intro h
          have hi := congrArg Complex.im h
          simp [alpha, alphac] at hi
          linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7)]
        have hbad_1 : (2 : ℂ) ≠ -alpha := fun h => by
          have := congrArg Complex.re h; simp [alpha] at this; norm_num at this
        have hbad_2 : (2 : ℂ) ≠ -alphac := fun h => by
          have := congrArg Complex.re h; simp [alphac] at this; norm_num at this
        have hbad_3 : (1 : ℂ) ≠ -alpha := fun h => by
          have := congrArg Complex.re h; simp [alpha] at this; norm_num at this
        have hbad_4 : (1 : ℂ) ≠ -alphac := fun h => by
          have := congrArg Complex.re h; simp [alphac] at this; norm_num at this
        have hbad_5 : (-1 : ℂ) ≠ -alpha := fun h => by
          have := congrArg Complex.re h; simp [alpha] at this
        have hbad_6 : (-1 : ℂ) ≠ -alphac := fun h => by
          have := congrArg Complex.re h; simp [alphac] at this
        let blkVal : Fin 5 → ℂ
          | 0 => 2 | 1 => 1 | 2 => -1 | 3 => -alpha | 4 => -alphac
        have hblk_eq : ∀ j : Fin 12,
            let b : Fin 5 :=
              if j.val = 0 then 0
              else if j.val ≤ 3 then 1
              else if j.val ≤ 5 then 2
              else if j.val ≤ 8 then 3
              else 4
            eigVal j = blkVal b := by
          intro j; fin_cases j <;> rfl
        have hblk_inj : Function.Injective blkVal := by
          intro a b hab
          have hab' : (if a = 0 then (2 : ℂ) else if a = 1 then 1 else if a = 2 then -1 else if a = 3 then -alpha else -alphac) =
              (if b = 0 then (2 : ℂ) else if b = 1 then 1 else if b = 2 then -1 else if b = 3 then -alpha else -alphac) := by
            have ha : blkVal a = if a = 0 then 2 else if a = 1 then 1 else if a = 2 then -1 else if a = 3 then -alpha else -alphac := by
              fin_cases a <;> rfl
            have hb : blkVal b = if b = 0 then 2 else if b = 1 then 1 else if b = 2 then -1 else if b = 3 then -alpha else -alphac := by
              fin_cases b <;> rfl
            rwa [← ha, ← hb]
          fin_cases a <;> fin_cases b <;> simp only [Fin.reduceEq, ite_true, ite_false] at hab'
          · rfl
          · exact absurd (congrArg Complex.re hab') (by simp)
          · exact absurd (congrArg Complex.re hab') (by simp; norm_num)
          · exact absurd hab' hbad_1
          · exact absurd hab' hbad_2
          · exact absurd (congrArg Complex.re hab') (by simp)
          · rfl
          · exact absurd (congrArg Complex.re hab') (by simp; norm_num)
          · exact absurd hab' hbad_3
          · exact absurd hab' hbad_4
          · exact absurd (congrArg Complex.re hab') (by simp; norm_num)
          · exact absurd (congrArg Complex.re hab') (by simp; norm_num)
          · rfl
          · exact absurd hab' hbad_5
          · exact absurd hab' hbad_6
          · exact absurd hab'.symm hbad_1
          · exact absurd hab'.symm hbad_3
          · exact absurd hab'.symm hbad_5
          · rfl
          · exact absurd (neg_injective hab') hbad_im
          · exact absurd hab'.symm hbad_2
          · exact absurd hab'.symm hbad_4
          · exact absurd hab'.symm hbad_6
          · exact absurd (neg_injective hab'.symm) hbad_im
          · rfl
        have hlt_zero : ∀ j1 j2 : Fin 12, eigVal j1 = eigVal j2 → j1.val < j2.val →
            dotProduct (colVec j1) (P.mulVec (colVec j2)) = 0 := by
          intro j1 j2 he hlt
          have hb : (if j1.val = 0 then (0 : Fin 5) else if j1.val ≤ 3 then 1 else if j1.val ≤ 5 then 2 else if j1.val ≤ 8 then 3 else 4) =
              (if j2.val = 0 then (0 : Fin 5) else if j2.val ≤ 3 then 1 else if j2.val ≤ 5 then 2 else if j2.val ≤ 8 then 3 else 4) :=
            hblk_inj (by rw [← hblk_eq j1, ← hblk_eq j2, he])
          have hcases := (by decide : ∀ a b : Fin 12,
              (if a.val = 0 then (0 : Fin 5) else if a.val ≤ 3 then 1 else if a.val ≤ 5 then 2 else if a.val ≤ 8 then 3 else 4) =
              (if b.val = 0 then (0 : Fin 5) else if b.val ≤ 3 then 1 else if b.val ≤ 5 then 2 else if b.val ≤ 8 then 3 else 4) →
              a.val < b.val →
              (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) ∨
              (a = 4 ∧ b = 5) ∨ (a = 6 ∧ b = 7) ∨ (a = 6 ∧ b = 8) ∨ (a = 7 ∧ b = 8) ∨
              (a = 9 ∧ b = 10) ∨ (a = 9 ∧ b = 11) ∨ (a = 10 ∧ b = 11)) j1 j2 hb hlt
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · change dotProduct (sm32⁻¹ • v_c1) (P.mulVec (sm32⁻¹ • v_c2)) = 0; rw [hsm, hP_c12, mul_zero]
          · change dotProduct (sm32⁻¹ • v_c1) (P.mulVec (sm32⁻¹ • v_c3)) = 0; rw [hsm, hP_c13, mul_zero]
          · change dotProduct (sm32⁻¹ • v_c2) (P.mulVec (sm32⁻¹ • v_c3)) = 0; rw [hsm, hP_c23, mul_zero]
          · change dotProduct (s24⁻¹ • v_h1) (P.mulVec (s8⁻¹ • v_h2)) = 0; rw [hsm, hP_h12, mul_zero]
          · exact hub12
          · exact hub_vc
          · exact hub2_vc
          · change dotProduct (sG0c⁻¹ • vma) (P.mulVec (s2G0c⁻¹ • vmb)) = 0; rw [hsm, hP_vmab, mul_zero]
          · change dotProduct (sG0c⁻¹ • vma) (P.mulVec (sG0c⁻¹ • vmc)) = 0; rw [hsm, hP_vmac, mul_zero]
          · change dotProduct (s2G0c⁻¹ • vmb) (P.mulVec (sG0c⁻¹ • vmc)) = 0; rw [hsm, hP_vmbc, mul_zero]
        intro j1 j2 he
        by_cases h12 : j1 = j2
        · subst h12; simp only [ite_true]
          fin_cases j1
          · exact hdiag0
          · exact hnorm_c v_c1 hP_c11
          · exact hnorm_c v_c2 hP_c22
          · exact hnorm_c v_c3 hP_c33
          · exact hnorm_24
          · exact hnorm_8
          · exact hub11
          · exact hub22
          · exact hnorm_vc
          · exact hnorm_vma
          · exact hnorm_vmb
          · exact hnorm_vmc
        · rw [if_neg h12]
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h12) with hlt | hgt
          · exact hlt_zero j1 j2 he hlt
          · rw [hP_sym]; exact hlt_zero j2 j1 he.symm hgt
      exact hpair_same j1 j2 he
    · rw [if_neg (fun h => he (congrArg eigVal h))]
      exact horth (eigVal j1) (eigVal j2) _ _ he (hBeig j1) (hBeig j2)
  have hRL : R * L = 1 := mul_eq_one_comm.mp (by simpa [L, Matrix.mul_assoc] using hRTPR)
  have hBR : B * R = R * Matrix.diagonal lam := by
    ext e f
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have h := congrFun (hBeig (eD.symm f)) e
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    change (∑ x, B e x * colVec (eD.symm f) x) = colVec (eD.symm f) e * eigVal (eD.symm f)
    rw [h, mul_comm]
  have hBfact : B = R * Matrix.diagonal lam * L := by
    calc B = B * (R * L) := by rw [hRL, Matrix.mul_one]
      _ = (B * R) * L := (Matrix.mul_assoc _ _ _).symm
      _ = R * Matrix.diagonal lam * L := by rw [hBR]
  -- Lower bound matOpNorm2 (L * X * R) using entry (eD 6, eD 6)
  refine ⟨R, L, lam, hRL, rfl, hRTPR, hBfact, ?_⟩
  have hentry_eq : (L * X * R) (eD 6) (eD 6) = dotProduct ub (P.mulVec (X.mulVec ub)) := by
    rw [hLMR X (eD 6) (eD 6), eD.symm_apply_apply]
  have hop_lb : ‖(L * X * R) (eD 6) (eD 6)‖ ≤ matOpNorm2 (L * X * R) :=
    k4_mat_diag_le (L * X * R) (eD 6)
  have hPX_k4 : ∀ u v : graphK4.Dart → ℂ,
      dotProduct u (P.mulVec (X.mulVec v)) =
        outSum graphK4 u 0 * outSum graphK4 v 1 + outSum graphK4 u 1 * outSum graphK4 v 0 :=
    k4_PX_factor
  have hsumA0 : hA 0 + hA 1 + hA 2 + hA 3 = 0 := by simp [hA]
  have hsumB0 : hB 0 + hB 1 + hB 2 + hB 3 = 0 := by simp [hB]
  have hout_va0 : outSum graphK4 va 0 = 3 - alpha := by
    rw [hout_mkA alpha hA 0 hsumA0]; simp [hA]
  have hout_va1 : outSum graphK4 va 1 = alpha - 3 := by
    rw [hout_mkA alpha hA 1 hsumA0]; simp [hA]
  have hout_vb0 : outSum graphK4 vb 0 = 3 - alpha := by
    rw [hout_mkA alpha hB 0 hsumB0]; simp [hB]
  have hout_vb1 : outSum graphK4 vb 1 = 3 - alpha := by
    rw [hout_mkA alpha hB 1 hsumB0]; simp [hB]
  have hvaX : dotProduct va (P.mulVec (X.mulVec va)) = -9 - 5 * Complex.I * Real.sqrt 7 := by
    rw [hPX_k4, hout_va0, hout_va1]
    have hsq : (3 - alpha) * (alpha - 3) + (alpha - 3) * (3 - alpha) = -14 + 10 * alpha := by
      linear_combination -2 * halpha_sq
    rw [hsq]; simp only [alpha]; ring
  have hvbX : dotProduct vb (P.mulVec (X.mulVec vb)) = -(-9 - 5 * Complex.I * Real.sqrt 7) := by
    rw [hPX_k4, hout_vb0, hout_vb1]
    have hsq : (3 - alpha) * (3 - alpha) + (3 - alpha) * (3 - alpha) = 14 - 10 * alpha := by
      linear_combination 2 * halpha_sq
    rw [hsq]; simp only [alpha]; ring
  have hvabX : dotProduct va (P.mulVec (X.mulVec vb)) = 0 := by
    rw [hPX_k4, hout_va0, hout_va1, hout_vb0, hout_vb1]; ring
  have hPX_sym : ∀ u v : graphK4.Dart → ℂ,
      dotProduct u (P.mulVec (X.mulVec v)) = dotProduct v (P.mulVec (X.mulVec u)) := fun u v => by
    rw [hPX_k4 u v, hPX_k4 v u]; ring
  have hubX : dotProduct ub (P.mulVec (X.mulVec ub)) =
      (cQ ^ 2 + sQ ^ 2 / 2) * ((-9 - 5 * Complex.I * Real.sqrt 7) / G0) := by
    have hbil : ∀ (a b : ℂ) (x y : graphK4.Dart → ℂ),
        dotProduct (a • x) (P.mulVec (X.mulVec (b • y))) = a * b * dotProduct x (P.mulVec (X.mulVec y)) := by
      intro a b x y
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]; simp [mul_assoc, mul_left_comm]
    have hub_eq : ub = (cQ * sG0⁻¹) • va + (Complex.I * sQ * s2G0⁻¹) • vb := by
      funext e; simp [ub, u1, u2]; ring
    rw [hub_eq]
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hbil,
      hvaX, hvbX, hvabX, hPX_sym vb va, mul_zero, add_zero, zero_add]
    have hs1 : sG0⁻¹ * sG0⁻¹ = G0⁻¹ := by rw [← mul_inv, ← pow_two, hsG0]
    have hs2 : s2G0⁻¹ * s2G0⁻¹ = (2 * G0)⁻¹ := by rw [← mul_inv, ← pow_two, hs2G0]
    calc (cQ * sG0⁻¹) * (cQ * sG0⁻¹) * (-9 - 5 * Complex.I * Real.sqrt 7) +
          (Complex.I * sQ * s2G0⁻¹) * (Complex.I * sQ * s2G0⁻¹) * -(-9 - 5 * Complex.I * Real.sqrt 7)
        = cQ ^ 2 * (sG0⁻¹ * sG0⁻¹) * (-9 - 5 * Complex.I * Real.sqrt 7) -
          (Complex.I ^ 2 * sQ ^ 2) * (s2G0⁻¹ * s2G0⁻¹) * (-9 - 5 * Complex.I * Real.sqrt 7) := by ring
      _ = (cQ ^ 2 + sQ ^ 2 / 2) * ((-9 - 5 * Complex.I * Real.sqrt 7) / G0) := by
            rw [Complex.I_sq, hs1, hs2]; field_simp; ring
  have hnorm_ub : C < ‖dotProduct ub (P.mulVec (X.mulVec ub))‖ :=
    k4_norm_ub_arith C _ hubX
  exact hnorm_ub.trans_le (by rw [← hentry_eq]; exact hop_lb)

/-! ### Section 7: Exact C_4 counterexamples -/

private lemma part7_c4 :
    graphC4.Connected ∧ (∀ u : Fin 4, graphC4.degree u = 2) ∧
    (∃ e1 e2 : graphC4.Dart, ∀ k : ℕ, walks graphC4 k e1 e2 = 0) ∧
    (∃ v : graphC4.Dart → ℂ, v ≠ 0 ∧ (transitionC graphC4).mulVec v = v ∧
      ∃ e : graphC4.Dart, v e + v e.symm ≠ 0) ∧
    (∃ v : graphC4.Dart → ℂ, v ≠ 0 ∧ (transitionC graphC4).mulVec v = -v ∧
      ∃ e : graphC4.Dart, v e ≠ v e.symm) := by
  have hconn : graphC4.Connected := by
    refine ⟨fun u v => ?_⟩
    have step : ∀ a : Fin 4, graphC4.Reachable 0 a := by
      intro a
      fin_cases a
      · exact ⟨SimpleGraph.Walk.nil⟩
      · exact ⟨SimpleGraph.Walk.cons (by decide : graphC4.Adj 0 1) SimpleGraph.Walk.nil⟩
      · exact ⟨SimpleGraph.Walk.cons (by decide : graphC4.Adj 0 1)
          (SimpleGraph.Walk.cons (by decide : graphC4.Adj 1 2) SimpleGraph.Walk.nil)⟩
      · exact ⟨SimpleGraph.Walk.cons (by decide : graphC4.Adj 0 3) SimpleGraph.Walk.nil⟩
    exact (step u).symm.trans (step v)
  have hdeg : ∀ u : Fin 4, graphC4.degree u = 2 := by
    intro u; fin_cases u <;> decide
  let mkC (a b : Fin 4) (h : graphC4.Adj a b) : graphC4.Dart := ⟨(a, b), h⟩
  let cList : Fin 8 → graphC4.Dart
    | 0 => mkC 0 1 (by decide) | 1 => mkC 1 2 (by decide)
    | 2 => mkC 2 3 (by decide) | 3 => mkC 3 0 (by decide)
    | 4 => mkC 1 0 (by decide) | 5 => mkC 0 3 (by decide)
    | 6 => mkC 3 2 (by decide) | 7 => mkC 2 1 (by decide)
  have hc_bij : Function.Bijective cList := by
    let cIdx : Fin 4 → Fin 4 → Fin 8
      | 0, 1 => 0 | 1, 2 => 1 | 2, 3 => 2 | 3, 0 => 3
      | 1, 0 => 4 | 0, 3 => 5 | 3, 2 => 6 | 2, 1 => 7
      | _, _ => 0
    have hc_left : ∀ i : Fin 8, cIdx (cList i).fst (cList i).snd = i := by
      intro i; fin_cases i <;> rfl
    have hc_right : ∀ e : graphC4.Dart, cList (cIdx e.fst e.snd) = e := by
      rintro ⟨⟨a, b⟩, hab⟩
      fin_cases a <;> fin_cases b <;> first | exact (absurd hab (by decide)) | rfl
    exact ⟨fun a b h => by rw [← hc_left a, ← hc_left b, h],
      fun e => ⟨cIdx e.fst e.snd, hc_right e⟩⟩
  let eC : Fin 8 ≃ graphC4.Dart := Equiv.ofBijective cList hc_bij
  have hsumC : ∀ g : graphC4.Dart → ℂ, ∑ e : graphC4.Dart, g e = ∑ i : Fin 8, g (eC i) :=
    fun g => (Equiv.sum_comp eC g).symm
  have hwalks0 : ∀ (k : ℕ) (e f : graphC4.Dart),
      (e.fst.val + 1) % 4 = e.snd.val → (f.snd.val + 1) % 4 = f.fst.val →
      walks graphC4 k e f = 0 := by
    intro k
    induction k with
    | zero =>
      intro e f he hf
      simp only [walks]
      split_ifs with h
      · subst h; exfalso; omega
      · rfl
    | succ k ih =>
      intro e f he hf
      rw [walks]
      refine Finset.sum_eq_zero fun g _ => ?_
      split_ifs with hc
      · by_cases hg : (g.fst.val + 1) % 4 = g.snd.val
        · exfalso
          have h1 : g.snd.val = f.fst.val := congrArg Fin.val hc.1
          have hne : g.fst.val ≠ f.snd.val := fun h => hc.2 (Fin.ext h)
          omega
        · exact ih e g he (by have := g.adj; rcases this with h | h; exact absurd h hg; exact h)
      · rfl
  let fwd : graphC4.Dart → ℂ := fun e => if (e.fst.val + 1) % 4 = e.snd.val then 1 else 0
  let alt : graphC4.Dart → ℂ := fun e =>
    if (e.fst.val + 1) % 4 = e.snd.val then (if e.fst.val % 2 = 0 then 1 else -1) else 0
  refine ⟨hconn, hdeg,
    ⟨mkC 0 1 (by decide), mkC 1 0 (by decide), fun k => hwalks0 k _ _ (by decide) (by decide)⟩,
    ⟨fwd, ?_, ?_, ⟨mkC 0 1 (by decide), by simp [fwd, mkC]⟩⟩,
    ⟨alt, ?_, ?_, ⟨mkC 0 1 (by decide), by simp [alt, mkC]⟩⟩⟩
  · intro h
    have := congrFun h (mkC 0 1 (by decide))
    simp [fwd, mkC] at this
  · funext e; rw [transitionC_mulVec_eq]
    rcases e with ⟨⟨a, b⟩, hab⟩
    simp only [outSum, hsumC]
    fin_cases a <;> fin_cases b <;>
      first | (exfalso; exact absurd hab (by decide))
            | simp [eC, cList, mkC, fwd, Fin.sum_univ_succ]
  · intro h
    have := congrFun h (mkC 0 1 (by decide))
    simp [alt, mkC] at this
  · funext e; rw [transitionC_mulVec_eq]
    rcases e with ⟨⟨a, b⟩, hab⟩
    simp only [outSum, hsumC, Pi.neg_apply]
    fin_cases a <;> fin_cases b <;>
      first | (exfalso; exact absurd hab (by decide))
            | simp [eC, cList, mkC, alt, Fin.sum_univ_succ]

end OMA_P_2111_09037_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_09037_c2.main := by
  exact ⟨⟨OMA_P_2111_09037_c2.part1_diag, OMA_P_2111_09037_c2.part1_perron⟩,
    OMA_P_2111_09037_c2.part2_left_right,
    OMA_P_2111_09037_c2.part3_pm1,
    OMA_P_2111_09037_c2.part4_blocks_schur,
    OMA_P_2111_09037_c2.part5_bound,
    OMA_P_2111_09037_c2.part6_k4_refute,
    OMA_P_2111_09037_c2.part7_c4⟩
