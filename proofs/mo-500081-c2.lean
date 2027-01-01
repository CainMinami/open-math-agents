import OMAStatements.S_mo_500081_c2

open OMA.S_mo_500081_c2 RingTheory.Sequence MvPolynomial

namespace MixedProof
variable {S : Type} [CommRing S] {m : ℕ}

private lemma top_mul (I : Ideal S) : (I • ⊤ : Submodule S S) = I :=
  (Ideal.smul_eq_mul I ⊤).trans (Ideal.mul_top I)

private lemma step (f : Fin (m+1) → S) :
    IsWeaklyRegular S (List.ofFn f) ↔
    IsWeaklyRegular S (List.ofFn fun i : Fin m => f i.castSucc) ∧
    ∀ x : S, (∃ c : Fin m → S, ∑ i, c i * f i.castSucc = x * f (Fin.last m)) →
      ∃ c : Fin m → S, ∑ i, c i * f i.castSucc = x := by
  rw [List.ofFn_succ', List.concat_eq_append, isWeaklyRegular_append_iff,
    isWeaklyRegular_singleton_iff, top_mul, isSMulRegular_iff_right_eq_zero_of_smul]
  refine and_congr Iff.rfl ?_
  let I := Ideal.ofList (List.ofFn fun i : Fin m => f i.castSucc)
  have mem (y : S) : y ∈ I ↔ ∃ c : Fin m → S, ∑ i, c i * f i.castSucc = y := by
    have he : I = Ideal.span (Set.range fun i : Fin m => f i.castSucc) := by
      unfold I Ideal.ofList
      congr 1
      ext
      exact List.mem_ofFn
    rw [he, Ideal.mem_span_range_iff_exists_fun]
  simp_rw [← mem]
  constructor
  · intro h x hx
    apply (Submodule.Quotient.mk_eq_zero I).mp
    apply h
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_comm]
    exact hx
  · intro h y
    obtain ⟨x, rfl⟩ := I.mkQ_surjective y
    change f (Fin.last m) • Submodule.Quotient.mk (p := I) x = 0 →
      Submodule.Quotient.mk (p := I) x = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_comm]
    exact h x

private lemma forward (f : Fin m → S) (h : IsWeaklyRegular S (List.ofFn f)) :
    KoszulTest f := by
  induction m with
  | zero => exact fun _ _ => ⟨0, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨hp, hx⟩ := (step f).mp h
    intro a ha
    rw [Fin.sum_univ_castSucc] at ha
    obtain ⟨c, hc⟩ := hx (a (Fin.last m)) ⟨fun i => -a i.castSucc, by
      simp only [neg_mul, Finset.sum_neg_distrib]
      exact (neg_eq_of_add_eq_zero_right ha)⟩
    let b (i : Fin m) := a i.castSucc + c i * f (Fin.last m)
    have hb : ∑ i, b i * f i.castSucc = 0 := by
      simp only [b, add_mul, Finset.sum_add_distrib]
      simp_rw [mul_right_comm (c _) (f (Fin.last m)), ← Finset.sum_mul, hc]
      exact ha
    obtain ⟨B, hB⟩ := ih _ hp b hb
    let D : Fin (m+1) → Fin (m+1) → S :=
      Fin.snoc (fun i => Fin.snoc (B i) (0 : S)) (Fin.snoc c (0 : S))
    refine ⟨D, fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
    · rw [Fin.sum_univ_castSucc]
      simpa [D] using hc.symm
    · rw [Fin.sum_univ_castSucc]
      simp only [D, Fin.snoc_castSucc, Fin.snoc_last, zero_sub, neg_mul, ← hB, b]
      ring

private lemma peel (f : Fin (m+1) → S) (h : KoszulTest f)
    (a : Fin m → S) (ha : ∑ i, a i * f i.castSucc = 0) :
    ∃ (B : Fin m → Fin m → S) (b : Fin m → S),
      (∑ i, b i * f i.castSucc = 0) ∧
      ∀ i, a i = (∑ j, (B i j - B j i) * f j.castSucc) + b i * f (Fin.last m) := by
  let u : Fin (m+1) → S := Fin.snoc a 0
  obtain ⟨B, hB⟩ := h u (by rw [Fin.sum_univ_castSucc]; simp [u, ha])
  refine ⟨fun i j => B i.castSucc j.castSucc,
    fun i => B i.castSucc (Fin.last m) - B (Fin.last m) i.castSucc, ?_, ?_⟩
  · have e := hB (Fin.last m)
    rw [Fin.sum_univ_castSucc] at e
    simpa [u, neg_sub, ← Finset.sum_neg_distrib, ← neg_mul] using
      congrArg Neg.neg e.symm
  · intro i
    have e := hB i.castSucc
    rw [Fin.sum_univ_castSucc] at e
    simpa [u] using e

variable {R : Type} [CommRing R] {n : ℕ}

noncomputable def cut (d : ℕ) : Poly R n →ₗ[R] Poly R n :=
  ∑ i ∈ Finset.range d, homogeneousComponent i

private lemma cut_hom {p : Poly R n} {k : ℕ} (h : p.IsHomogeneous k) (d : ℕ) :
    cut d p = if k < d then p else 0 := by
  simp [cut, LinearMap.sum_apply, homogeneousComponent_of_mem h]

private lemma cut_full (p : Poly R n) {d : ℕ} (h : p.totalDegree < d) :
    cut d p = p := by
  simp only [cut, LinearMap.sum_apply]
  refine Eq.trans ?_ (sum_homogeneousComponent p)
  symm
  apply Finset.sum_subset (Finset.range_mono h)
  intro i _ hi
  simp only [Finset.mem_range] at hi
  exact homogeneousComponent_eq_zero _ _ (by omega)

private lemma cut_mul (p q : Poly R n) {k : ℕ} (hq : q.IsHomogeneous k) (d : ℕ) :
    cut d (p * q) = cut (d-k) p * q := by
  have aux (s : Finset ℕ) :
      cut d ((∑ i ∈ s, homogeneousComponent i p) * q) =
        cut (d-k) (∑ i ∈ s, homogeneousComponent i p) * q := by
    rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hi := homogeneousComponent_isHomogeneous i p
    rw [cut_hom (hi.mul hq), cut_hom hi]
    split_ifs <;> first | rfl | exact (zero_mul _).symm | omega
  simpa only [sum_homogeneousComponent] using aux (Finset.range (p.totalDegree+1))


-- Truncate each coordinate according to its shift in the graded free module.
-- The last form has positive degree, so its residual relation needs a smaller bound.
private lemma prefix_test (f : Fin (m+1) → Poly R n)
    (hf : ∀ i, (f i).IsHomogeneous (i.val+1)) (h : KoszulTest f) :
    KoszulTest (fun i : Fin m => f i.castSucc) := by
  have trunc (d : ℕ) (a : Fin m → Poly R n) (ha : ∑ i, a i * f i.castSucc = 0) :
      ∃ B : Fin m → Fin m → Poly R n, ∀ i,
        cut (d - (i.val+1)) (a i) = ∑ j, (B i j - B j i) * f j.castSucc := by
    induction d using Nat.strong_induction_on generalizing a with
    | h d ih =>
      by_cases hd : d = 0
      · exact ⟨0, by simp [hd, cut]⟩
      obtain ⟨B, b, hb, e⟩ := peel f h a ha
      obtain ⟨C, hc⟩ := ih (d - (m+1)) (by omega) b hb
      let D (i j : Fin m) := cut (d - (i.val+1) - (j.val+1)) (B i j)
      refine ⟨fun i j => D i j + C i j * f (Fin.last m), ?_⟩
      intro i
      rw [e i, map_add, map_sum, cut_mul _ _ (hf (Fin.last m))]
      simp only [Fin.val_last]
      rw [show d - (i.val+1) - (m+1) = d - (m+1) - (i.val+1) by omega,
        hc i, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [cut_mul _ _ (hf j.castSucc), map_sub]
      simp only [D, Fin.val_castSucc]
      rw [show d - (j.val+1) - (i.val+1) = d - (i.val+1) - (j.val+1) by omega]
      ring
  intro a ha
  let w (i : Fin m) := (a i).totalDegree + (i.val+1)
  obtain ⟨B, e⟩ := trunc (Finset.univ.sup w + 1) a ha
  refine ⟨B, fun i => ?_⟩
  have hi : (a i).totalDegree + (i.val+1) ≤ Finset.univ.sup w :=
    Finset.le_sup (f := w) (Finset.mem_univ i)
  exact (cut_full (a i) (d := Finset.univ.sup w + 1 - (i.val+1)) (by omega)).symm.trans (e i)


private lemma backward (f : Fin m → Poly R n)
    (hf : ∀ i, (f i).IsHomogeneous (i.val+1)) (h : KoszulTest f) :
    IsWeaklyRegular (Poly R n) (List.ofFn f) := by
  induction m with
  | zero =>
    rw [List.ofFn_zero]
    exact .nil _ _
  | succ m ih =>
    refine (step f).mpr ⟨ih _ (fun i => hf i.castSucc) (prefix_test f hf h), ?_⟩
    rintro x ⟨c, hc⟩
    let a : Fin (m+1) → Poly R n := Fin.snoc (fun i => -c i) x
    obtain ⟨B, e⟩ := h a (by
      rw [Fin.sum_univ_castSucc]
      simp [a, neg_mul, Finset.sum_neg_distrib, hc])
    have he := e (Fin.last m)
    rw [Fin.sum_univ_castSucc] at he
    refine ⟨fun i => B (Fin.last m) i.castSucc - B i.castSucc (Fin.last m), ?_⟩
    simpa [a] using he.symm

private lemma mixed_hom (A : Fin n → Matrix.GeneralLinearGroup (Fin n) R) (i : Fin n) :
    (mixed A i).IsHomogeneous (i.val+1) := by
  unfold mixed
  apply IsHomogeneous.sum
  intro t ht
  have ht' := (Finset.mem_powersetCard.mp ht).2
  have he : (∑ _j ∈ t, (1 : ℕ)) = i.val+1 := by simp [ht']
  rw [← he]
  apply IsHomogeneous.prod
  intro j _
  apply IsHomogeneous.sum
  intro k _
  exact isHomogeneous_C_mul_X _ _

end MixedProof

open MixedProof

theorem OMA.solution : type_of% @OMA.S_mo_500081_c2.main := by
  intro R _ _ n A
  constructor
  · exact fun h => forward _ h.toIsWeaklyRegular
  · intro h
    refine ⟨backward _ (mixed_hom A) h, ?_⟩
    rw [top_mul]
    have le : Ideal.ofList (List.ofFn (mixed A)) ≤ RingHom.ker constantCoeff := by
      apply Ideal.span_le.mpr
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      change MvPolynomial.coeff 0 (mixed A i) = 0
      exact (mixed_hom A i).coeff_eq_zero (by simp)
    intro eq
    have ho : (1 : Poly R n) ∈ Ideal.ofList (List.ofFn (mixed A)) := by
      rw [← eq]
      exact Submodule.mem_top
    simpa [RingHom.mem_ker] using le ho
