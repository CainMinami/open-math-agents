import OMAStatements.S_mo_408653_c2

open OMA.S_mo_408653_c2
namespace HallProof
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (IsLocalRing.ResidueField R)] {n : ℕ}

lemma large : 1 < q R := by
  let := Fintype.ofFinite (IsLocalRing.ResidueField R)
  rw [q, Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

omit [Finite (IsLocalRing.ResidueField R)] in
lemma contains {p : HallPartition n} {s : Shape} {T : Model R s} (F : Flags R p T)
    (i : Fin (n+1)) : rad R T.M i.val ≤ F.val i := by
  induction i using Fin.induction with
  | zero => rw [F.property.1]; exact le_top
  | succ i ih =>
    rw [Fin.val_succ, rad]
    exact (Submodule.smul_mono le_rfl ih).trans (F.property.2.2.2.1 i)

lemma degree {p : HallPartition n} {s : Shape} {T : Model R s} (F : Flags R p T) : s.1 = n := by
  have a := T.sizes 0
  have b := F.property.2.2.2.2 0
  rw [F.property.1] at b
  simp only [Fin.val_zero, rad, s.2.property.1, p.property.1, Nat.sub_zero] at a b
  exact (pow_right_strictMono₀ (large (R := R))).injective (a.symm.trans b)

lemma support {p t : HallPartition n} {T : Model R ⟨n,t⟩} (F : Flags R p T) :
    dominates p t := by
  intro i
  have h := Nat.card_mono (Set.toFinite _) (contains F i)
  change Nat.card (rad R T.M i.val) ≤ Nat.card (F.val i) at h
  rw [T.sizes i, F.property.2.2.2.2] at h
  have he : n - (t.val i).val ≤ n - (p.val i).val :=
    (pow_right_strictMono₀ (large (R := R))).le_iff_le.mp h
  change (p.val i).val ≤ (t.val i).val
  omega

omit [Finite (IsLocalRing.ResidueField R)] in
lemma diagonal (p : HallPartition n) (T : Model R ⟨n,p⟩) : Nat.card (Flags R p T) = 1 := by
  have anti : Antitone (rad R T.M) := by
    apply antitone_nat_of_succ_le
    intro k
    rw [rad]
    exact Submodule.smul_le_right
  let D : Flags R p T := ⟨fun i => rad R T.M i.val, rfl, T.last,
    fun _ _ h => anti h, fun i => le_rfl, T.sizes⟩
  have uniq (F : Flags R p T) : D = F := by
    apply Subtype.ext
    funext i
    apply SetLike.coe_injective
    apply Set.eq_of_subset_of_ncard_le (contains F i)
    rw [Set.ncard_def, Set.ncard_def]
    change Nat.card (F.val i) ≤ Nat.card (rad R T.M i.val)
    rw [F.property.2.2.2.2, T.sizes]
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun F G => (uniq F).symm.trans (uniq G)⟩, ⟨D⟩⟩

variable {A : Type} [CommRing A] (b : Module.Basis Shape ℤ A)

lemma expansion (p : HallPartition n) (h : ∀ s, b.repr (word b p) s ≠ 0 → s.1 = n) :
    word b p = ∑ t : HallPartition n, block b n p t • b ⟨n,t⟩ := by
  classical
  apply b.repr.injective
  ext ⟨m,u⟩
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  by_cases e : m = n
  · subst m
    simp [Finsupp.single_apply, block]
  · have z := not_imp_comm.mp (h ⟨m,u⟩) e
    simp [
      z, Ne.symm e, Sigma.mk.injEq]

lemma generated (rows : ∀ p : HallPartition n,
    word b p = ∑ t : HallPartition n, block b n p t • b ⟨n,t⟩)
    (diag : ∀ p, block b n p p = 1)
    (tri : ∀ p t, block b n p t ≠ 0 → dominates p t)
    (p : HallPartition n) : b ⟨n,p⟩ ∈ Algebra.adjoin ℤ (Set.range (gen b)) := by
  classical
  let S := Algebra.adjoin ℤ (Set.range (gen b))
  induction p using (InvImage.wf (fun t : HallPartition n => t.val) wellFounded_gt).induction with
  | h p ih =>
    have w : word b p ∈ S := by
      unfold word
      apply S.prod_mem
      intro i _
      dsimp only
      split
      · exact Algebra.subset_adjoin ⟨_, rfl⟩
      · exact S.one_mem
    rw [rows, ← Finset.add_sum_erase _ _ (Finset.mem_univ p), diag, one_smul] at w
    have rest : (∑ t ∈ Finset.univ.erase p, block b n p t • b ⟨n,t⟩) ∈ S := by
      apply S.sum_mem
      intro t ht
      by_cases z : block b n p t = 0
      · rw [z, zero_smul]; exact S.zero_mem
      apply S.smul_mem
      exact ih t (lt_of_le_of_ne (tri p t z) (fun e =>
        (Finset.mem_erase.mp ht).1 (Subtype.ext e.symm)))
    simpa using S.sub_mem w rest
end HallProof

open HallProof

theorem OMA.solution : type_of% @OMA.S_mo_408653_c2.main := by
  classical
  intro R _ _ _ _ A _ T b hall
  have flag (n) (p : HallPartition n) (s : Shape) (h : b.repr (word b p) s ≠ 0) :
      Nonempty (Flags R p (T s)) := by
    rw [hall] at h
    exact (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero (fun e => h (by rw [e]; simp)))).1
  have deg (n) (p : HallPartition n) (s : Shape) (h : b.repr (word b p) s ≠ 0) : s.1 = n :=
    degree (flag n p s h).some
  have diag (n) (p : HallPartition n) : block b n p p = 1 := by
    change b.repr (word b p) ⟨n,p⟩ = 1
    rw [hall, diagonal, Nat.cast_one]
  have tri (n) (p t : HallPartition n) (h : block b n p t ≠ 0) : dominates p t :=
    support (flag n p ⟨n,t⟩ h).some
  have rows (n) (p : HallPartition n) := expansion b p (deg n p)
  have mem (s : Shape) : b s ∈ Algebra.adjoin ℤ (Set.range (gen b)) :=
    generated b (rows s.1) (diag s.1) (tri s.1) s.2
  refine ⟨fun n p => ⟨deg n p, rows n p, diag n p, tri n p⟩, ?_, ?_⟩
  · intro s
    have h := mem s
    rw [← MvPolynomial.aeval_range] at h
    exact h
  · apply top_unique
    intro x _
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (mem i) _
