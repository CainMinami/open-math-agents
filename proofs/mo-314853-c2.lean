import OMAStatements.S_mo_314853_c2

open OMA.S_mo_314853_c2

namespace MultiplicationDegree

variable {n : ℕ} {K : Type} [Field K]

open MvPolynomial in
private theorem closedFinite (G : Subgroup (Mat n K)ˣ) [Finite G] : Algebraic G := by
  classical
  let := Fintype.ofFinite G
  intro a ha
  have sep (g : G) : ∃ i : Fin n × Fin n,
      Function.uncurry a.val i ≠ Function.uncurry g.val.val i := by
    by_contra! h
    have e : a = g.val := Units.ext (Matrix.ext fun i j => h (i, j))
    exact ha (e.symm ▸ g.property)
  choose i hi using sep
  let p (g : G) : MvPolynomial (Fin n × Fin n) K :=
    X (i g) - C (Function.uncurry g.val.val (i g))
  refine ⟨∏ g, p g, ?_, ?_⟩
  · intro g
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ g) (by simp [p])
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun g _ => by simp [p, sub_ne_zero.mpr (hi g)]

private theorem finiteDegree (K : Type) [Field K] {E : Type} [AddCommGroup E]
    [Module K E] {V : Set E} (h : V.Finite) : degree K V = V.ncard := by
  unfold degree
  apply le_antisymm
  · refine iSup_le fun L => iSup_le fun _ => ?_
    exact_mod_cast Set.ncard_le_ncard Set.inter_subset_left h
  · refine le_iSup_of_le (⊤ : AffineSubspace K E) ?_
    refine le_iSup_of_le (h.inter_of_left _) ?_
    simp

private theorem graphDegree (G : Subgroup (Mat n K)ˣ) [Finite G] :
    degree K (graph G) = (Nat.card G : ℕ∞) ^ 2 := by
  let f := fun x : G × G =>
    (x.1.val.val, x.2.val.val, x.1.val.val * x.2.val.val)
  have hf : Function.Injective f := by
    intro x y h
    exact Prod.ext (Subtype.ext (Units.ext (congrArg Prod.fst h)))
      (Subtype.ext (Units.ext (congrArg (fun z => z.2.1) h)))
  change degree K (Set.range f) = _
  rw [finiteDegree K (Set.finite_range f), ← Nat.card_coe_set_eq,
    Nat.card_range_of_injective hf, Nat.card_prod, pow_two, Nat.cast_mul]

private theorem scalarOrder [IsAlgClosed K] (hn : 0 < n) (k : ℕ)
    (hk : 0 < k) (hc : (k : K) ≠ 0) :
    ∃ G : Subgroup (Mat n K)ˣ, Nat.card G = k := by
  let : NeZero k := ⟨hk.ne'⟩
  let : NeZero (k : K) := ⟨hc⟩
  have hd : (Polynomial.cyclotomic k K).degree ≠ 0 := by
    rw [Polynomial.degree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.mpr hk).ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root _ hd
  have hp : IsPrimitiveRoot ζ k := Polynomial.isRoot_cyclotomic_iff.mp hζ
  let f : Kˣ →* (Mat n K)ˣ := Matrix.GeneralLinearGroup.scalar (Fin n)
  have hf : Function.Injective f := by
    intro u v e
    apply Units.ext
    let i : Fin n := ⟨0, hn⟩
    have h := congrArg (fun a : (Mat n K)ˣ => a.val i i) e
    change Matrix.scalar (Fin n) u.val i i = Matrix.scalar (Fin n) v.val i i at h
    simpa [Matrix.scalar_apply] using h
  exact ⟨(rootsOfUnity k K).map f, (Subgroup.card_map_of_injective hf).trans hp.card_rootsOfUnity⟩

end MultiplicationDegree

open MultiplicationDegree

theorem OMA.solution : type_of% @OMA.S_mo_314853_c2.main := by
  intro K _ _ n hn
  refine ⟨?_, ?_, fun G _ => ⟨closedFinite G, graphDegree G⟩, ?_⟩
  · intro G _
    obtain ⟨x, hx⟩ : (graph G).Nonempty := ⟨_, (1, 1), rfl⟩
    unfold degree
    refine le_iSup_of_le (affineSpan K {x}) ?_
    rw [AffineSubspace.coe_affineSpan_singleton, Set.inter_singleton_of_mem hx]
    exact le_iSup_of_le (Set.finite_singleton x) (by simp)
  · obtain ⟨G, hG⟩ := scalarOrder (K := K) hn 1 (by decide) (by simp)
    have : Finite G := (Nat.card_pos_iff.mp (by rw [hG]; decide)).2
    exact ⟨G, closedFinite G, by rw [graphDegree, hG]; simp⟩
  · intro B
    have ex : ∃ k : ℕ, B < k ∧ (k : K) ≠ 0 := by
      by_cases h : ((B + 1 : ℕ) : K) = 0
      · exact ⟨B + 1 + 1, by omega, by rw [Nat.cast_add, h]; simp⟩
      · exact ⟨B + 1, by omega, h⟩
    obtain ⟨k, hk, hc⟩ := ex
    obtain ⟨G, hG⟩ := scalarOrder hn k (K := K) (by omega) hc
    have hfin : Finite G := (Nat.card_pos_iff.mp (by rw [hG]; omega)).2
    refine ⟨G, closedFinite G, hfin, ?_⟩
    rw [graphDegree, hG]
    exact_mod_cast (show B < k ^ 2 by nlinarith)

