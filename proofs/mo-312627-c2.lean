import OMAStatements.S_mo_312627_c2
import Mathlib

open OMA.S_mo_312627_c2 MonoidAlgebra

namespace DiagonalPotential

variable {k : Type} [Field k] {n : ℕ}

/-- The relators of the diagonal potential. -/
noncomputable abbrev rel (c : Fin n → k) (s : ℕ) : Fin n → FreeAlgebra k (Fin n) :=
  fun i => c i • FreeAlgebra.ι k i ^ s

/-- Words with a block `xᵢ^s`, `cᵢ ≠ 0`. -/
def Bad (c : Fin n → k) (s : ℕ) (u : FreeMonoid (Fin n)) : Prop :=
  ∃ i, c i ≠ 0 ∧ ∃ p q : FreeMonoid (Fin n), u = p * FreeMonoid.of i ^ s * q

noncomputable abbrev θ : FreeAlgebra k (Fin n) ≃ₐ[k] MonoidAlgebra k (FreeMonoid (Fin n)) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid

lemma θ_ι (i : Fin n) : θ (FreeAlgebra.ι k i) = single (FreeMonoid.of i) 1 := by
  simp [θ, FreeAlgebra.equivMonoidAlgebraFreeMonoid]

lemma θ_rel (c : Fin n → k) (s : ℕ) (i : Fin n) :
    θ (rel c s i) = single (FreeMonoid.of i ^ s) (c i) := by
  simp [rel, θ_ι, single_pow]

/-- Combinations of bad words form a two-sided ideal. -/
noncomputable def J (c : Fin n → k) (s : ℕ) : TwoSidedIdeal (MonoidAlgebra k (FreeMonoid (Fin n))) :=
  TwoSidedIdeal.mk' {x | ∀ u ∈ x.coeff.support, Bad c s u}
    (by simp)
    (by
      classical
      intro x y hx hy u hu
      rcases Finset.mem_union.1 (Finsupp.support_add hu) with h | h
      exacts [hx u h, hy u h])
    (by intro x hx u hu; exact hx u (by simpa using hu))
    (by
      classical
      intro x y hy u hu
      obtain ⟨v, -, w, hw, rfl⟩ := Finset.mem_mul.1 (support_coeff_mul_subset x y hu)
      obtain ⟨i, hi, p, q, rfl⟩ := hy w hw
      exact ⟨i, hi, v * p, q, by simp only [mul_assoc]⟩)
    (by
      classical
      intro x y hx u hu
      obtain ⟨v, hv, w, -, rfl⟩ := Finset.mem_mul.1 (support_coeff_mul_subset x y hu)
      obtain ⟨i, hi, p, q, rfl⟩ := hx v hv
      exact ⟨i, hi, p, q * w, by simp only [mul_assoc]⟩)

lemma mem_J (c : Fin n → k) (s : ℕ) (x : MonoidAlgebra k (FreeMonoid (Fin n))) :
    x ∈ J c s ↔ ∀ u ∈ x.coeff.support, Bad c s u := TwoSidedIdeal.mem_mk' ..

lemma mem_of_mk_eq_zero (c : Fin n → k) (s : ℕ) (g : FreeAlgebra k (Fin n))
    (h : RingQuot.mkRingHom (relations (rel c s)) g = 0) : θ g ∈ J c s := by
  let ψ : FreeAlgebra k (Fin n) →+* (J c s).ringCon.Quotient :=
    (J c s).ringCon.mk'.comp (θ : FreeAlgebra k (Fin n) ≃ₐ[k] _).toRingEquiv.toRingHom
  have hψ : ∀ x, ψ x = 0 ↔ θ x ∈ J c s := fun x => by
    conv_rhs => rw [← TwoSidedIdeal.ker_ringCon_mk' (J c s), TwoSidedIdeal.mem_ker]
    rfl
  have hr : ∀ ⦃x y⦄, relations (rel c s) x y → ψ x = ψ y := by
    rintro x y ⟨i, rfl, rfl⟩
    rw [map_zero, hψ, mem_J, θ_rel]
    intro u hu
    rw [coeff_single] at hu
    have h1 := Finsupp.support_single_subset hu
    rw [Finset.mem_singleton] at h1
    refine ⟨i, fun h0 => ?_, 1, 1, by rw [h1]; simp⟩
    rw [h0] at hu
    simp at hu
  rw [← hψ, ← RingQuot.lift_mkRingHom_apply ψ hr, h, map_zero]

lemma mk_eq_zero_of_mem (c : Fin n → k) (s : ℕ) (g : FreeAlgebra k (Fin n)) (h : θ g ∈ J c s) :
    RingQuot.mkRingHom (relations (rel c s)) g = 0 := by
  rw [mem_J] at h
  have hg : g = ∑ u ∈ (θ g).coeff.support, θ.symm (single u ((θ g).coeff u)) := by
    rw [← map_sum]
    apply θ.injective
    rw [AlgEquiv.apply_symm_apply]
    exact (sum_coeff_single (θ g)).symm
  rw [hg, map_sum]
  refine Finset.sum_eq_zero fun u hu => ?_
  obtain ⟨i, hi, p, q, rfl⟩ := h u hu
  set r := (θ g).coeff (p * FreeMonoid.of i ^ s * q)
  have : (θ (k := k) (n := n)).symm (single (p * FreeMonoid.of i ^ s * q) r) =
      θ.symm (single p (r / c i)) * rel c s i * θ.symm (single q 1) := by
    apply (θ (k := k) (n := n)).injective
    rw [map_mul, map_mul, θ_rel]
    simp only [AlgEquiv.apply_symm_apply, single_mul_single, mul_one]
    rw [div_mul_cancel₀ _ hi]
  have hz : RingQuot.mkRingHom (relations (rel c s)) (rel c s i) = 0 := by
    rw [RingQuot.mkRingHom_rel (⟨i, rfl, rfl⟩ : relations (rel c s) (rel c s i) 0), map_zero]
  rw [this, map_mul, map_mul, hz, mul_zero, zero_mul]

lemma coeff_ι_mul (i : Fin n) (g : FreeAlgebra k (Fin n)) (u : FreeMonoid (Fin n)) :
    (θ (FreeAlgebra.ι k i * g)).coeff (FreeMonoid.of i * u) = (θ g).coeff u := by
  rw [map_mul θ (FreeAlgebra.ι k i) g, θ_ι, coeff_single_mul_mul, one_mul]

/-- If every good word stays good after a suitable left multiplication by a letter, nothing is annihilated. -/
lemma no_annihilator (c : Fin n → k) (s : ℕ) (hgood : ∀ u, ¬ Bad c s u → ∃ i, ¬ Bad c s (FreeMonoid.of i * u))
    (g : Jacobian (rel c s)) (h : ∀ i, gen (rel c s) i * g = 0) : g = 0 := by
  obtain ⟨g, rfl⟩ := RingQuot.mkRingHom_surjective _ g
  refine mk_eq_zero_of_mem c s g ((mem_J _ _ _).2 fun u hu => ?_)
  by_contra hb
  obtain ⟨i, hi⟩ := hgood u hb
  have h1 := mem_of_mk_eq_zero c s (FreeAlgebra.ι k i * g) (by rw [map_mul]; exact h i)
  refine hi ((mem_J _ _ _).1 h1 _ ?_)
  rw [Finsupp.mem_support_iff, coeff_ι_mul]
  exact Finsupp.mem_support_iff.1 hu

lemma toList_pow (i : Fin n) (s : ℕ) : (FreeMonoid.of i ^ s).toList = List.replicate s i := by
  induction s with
  | zero => rfl
  | succ s ih => rw [pow_succ', FreeMonoid.toList_mul, ih]; rfl

/-- Multiplying a good word by a letter different from its first letter keeps it good. -/
lemma good_step (c : Fin n → k) (s : ℕ) (hs : 2 ≤ s) (u : FreeMonoid (Fin n)) (i : Fin n)
    (hi : u.toList.head? ≠ some i) (hu : ¬ Bad c s u) : ¬ Bad c s (FreeMonoid.of i * u) := by
  rintro ⟨j, hj, p, q, h⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  have h' : i :: u.toList = p.toList ++ List.replicate (2 + t) j ++ q.toList := by
    have := congrArg FreeMonoid.toList h
    simpa [FreeMonoid.toList_mul, toList_pow] using this
  rcases hp : p.toList with _ | ⟨x, p'⟩
  · rw [hp, show 2 + t = (t + 1) + 1 by omega, List.replicate_succ, List.replicate_succ] at h'
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h'
    exact hi (by rw [h'.2, h'.1]; rfl)
  · rw [hp] at h'
    simp only [List.cons_append, List.cons.injEq] at h'
    refine hu ⟨j, hj, FreeMonoid.ofList p', q, ?_⟩
    apply FreeMonoid.toList.injective
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, toList_pow, h'.2]
    rfl

end DiagonalPotential

open DiagonalPotential in
theorem OMA.solution : type_of% @OMA.S_mo_312627_c2.main := by
  intro k _ n s hn hs c
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, pow_succ']
  · exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, pow_succ]
  · rintro ⟨g, hg, h⟩
    by_contra hcon
    refine hg (no_annihilator c s (fun u hu => ?_) g h)
    by_cases h1 : n = 1
    · subst h1
      have h0 : ∀ i, c i = 0 := by
        have : ¬ ∀ i, c i ≠ 0 := fun h => hcon ⟨rfl, h⟩
        push Not at this
        obtain ⟨j, hj⟩ := this
        intro i
        rwa [Subsingleton.elim i j]
      exact ⟨0, fun ⟨i, hi, _⟩ => hi (h0 i)⟩
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, u.toList.head? ≠ some i := by
        by_contra hall
        push Not at hall
        have := (hall ⟨0, by omega⟩).symm.trans (hall ⟨1, by omega⟩)
        simp at this
      exact ⟨i, good_step c s hs u i hi hu⟩
  · rintro ⟨rfl, hc⟩
    refine ⟨gen (rel c s) 0 ^ (s - 1), fun h0 => ?_, fun i => ?_⟩
    · have h1 : θ (FreeAlgebra.ι k (0 : Fin 1) ^ (s - 1)) ∈ J c s :=
        mem_of_mk_eq_zero c s _ (by rw [map_pow]; exact h0)
      rw [map_pow, θ_ι, single_pow, one_pow, mem_J] at h1
      obtain ⟨i, -, p, q, h⟩ := h1 (FreeMonoid.of 0 ^ (s - 1)) (by rw [coeff_single]; simp)
      have h2 := congrArg (fun w => w.toList.length) h
      simp only [FreeMonoid.toList_mul, toList_pow, List.length_append, List.length_replicate] at h2
      omega
    · rw [Subsingleton.elim i 0, ← pow_succ', Nat.sub_add_cancel (by omega), gen, ← map_pow]
      have h1 : RingQuot.mkRingHom (relations (rel c s)) (rel c s 0) = 0 := by
        rw [RingQuot.mkRingHom_rel ⟨0, rfl, rfl⟩, map_zero]
      have h2 : FreeAlgebra.ι k (0 : Fin 1) ^ s = (algebraMap k _ (c 0)⁻¹) * rel c s 0 := by
        rw [← Algebra.smul_def, smul_smul, inv_mul_cancel₀ (hc 0), one_smul]
      rw [h2, map_mul, h1, mul_zero]
