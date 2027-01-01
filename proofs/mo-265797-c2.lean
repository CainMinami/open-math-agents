import OMAStatements.S_mo_265797_c2

open OMA.S_mo_265797_c2 Multiplicative
open scoped TensorProduct

namespace MuExamples

variable (k : Type) [Field k] {n : ℕ} [NeZero n]

omit [NeZero n] in
private lemma gen_pow (m : ℕ) :
    t k n ^ m = MonoidAlgebra.of k (Multiplicative (ZMod n)) (ofAdd (m : ZMod n)) := by
  rw [t, ← map_pow, ← ofAdd_nsmul, nsmul_one]

private lemma relation (n : ℕ) [NeZero n] : t k n ^ n = 1 := by
  rw [gen_pow, (ZMod.natCast_eq_zero_iff n n).mpr dvd_rfl, ofAdd_zero, map_one]

omit [NeZero n] in
private lemma distinct {m : ℕ} (hm : 0 < m) (hlt : m < n) : t k n ^ m ≠ 1 := by
  rw [gen_pow]
  intro h
  have e := MonoidAlgebra.of_injective (h.trans
    (map_one (MonoidAlgebra.of k (Multiplicative (ZMod n)))).symm)
  exact (Nat.not_dvd_of_pos_of_lt hm hlt)
    ((ZMod.natCast_eq_zero_iff m n).mp (congrArg toAdd e))

omit [NeZero n] in
private lemma reducePow {R : Type} [CommRing R] {x : R} (hx : x ^ n = 1) (m : ℕ) :
    x ^ (m % n) = x ^ m := by
  calc
    _ = x ^ (m % n + n * (m / n)) := by rw [pow_add, pow_mul, hx, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

private lemma points (hn : 1 < n) {R : Type} [CommRing R] [Algebra k R] (x : R) :
    x ^ n = 1 ↔ ∃! f : Mu k n →ₐ[k] R, f (t k n) = x := by
  constructor
  · intro hx
    let χ : Multiplicative (ZMod n) →* R :=
      { toFun := fun a => x ^ a.toAdd.val
        map_one' := by simp
        map_mul' := by
          intro a b
          rw [toAdd_mul, ZMod.val_add, reducePow hx, pow_add] }
    let E := MonoidAlgebra.lift k R (Multiplicative (ZMod n))
    have : Fact (1 < n) := ⟨hn⟩
    refine ⟨E χ, ?_, ?_⟩
    · change E χ (t k n) = x
      unfold E t
      rw [MonoidAlgebra.lift_of]
      change x ^ (1 : ZMod n).val = x
      rw [ZMod.val_one, pow_one]
    · intro f hf
      apply E.symm.injective
      rw [E.symm_apply_apply]
      apply MonoidHom.ext
      intro a
      change f (MonoidAlgebra.of k _ a) = x ^ a.toAdd.val
      change f (t k n) = x at hf
      rw [← hf, ← map_pow, gen_pow, ZMod.natCast_zmod_val, ofAdd_toAdd]
  · rintro ⟨f, rfl, _⟩
    rw [← map_pow, relation, map_one]

variable (p : ℕ) [hp : Fact p.Prime] [CharP k p]

-- A nilpotent thickening in μ_(np) obstructs lifting the universal root.
private lemma obstruction (hn : 1 < n) (hd : p ∣ n)
    (hs : Algebra.Smooth k (Mu k n)) : False := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let B := Mu k (n * p)
  have : CharP B p := (Algebra.charP_iff k B p).mp inferInstance
  let y : B := t k (n * p)
  let I : Ideal B := Ideal.span {y ^ n - 1}
  have hI : I ^ p = ⊥ := by
    unfold I
    rw [Ideal.span_singleton_pow, sub_pow_char, one_pow, ← pow_mul, relation, sub_self,
      Ideal.span_singleton_eq_bot.mpr rfl]
  let q := Ideal.Quotient.mkₐ k I
  have hq : q y ^ n = 1 := by
    rw [← map_pow, ← map_one q]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨f, hf, _⟩ := (points k hn _).mp hq
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_lift I ⟨p, hI⟩ f
  have he : q (g (t k n)) = q y := (DFunLike.congr_fun hg (t k n)).trans hf
  have hz := Ideal.pow_mem_pow (Ideal.Quotient.eq.mp he) p
  rw [hI, Ideal.mem_bot, sub_pow_char, sub_eq_zero] at hz
  have heq : g (t k n) ^ n = y ^ n := by
    obtain ⟨d, hd'⟩ := hd
    exact (congrArg (fun m : ℕ => g (t k n) ^ m) hd').trans
      (by rw [pow_mul, hz, ← pow_mul, ← hd'])
  apply distinct k (NeZero.pos n) (show n < n * p from
    lt_mul_of_one_lt_right (NeZero.pos n) hp.out.one_lt)
  change y ^ n = 1
  rw [← heq, ← map_pow, relation, map_one]

-- When p is invertible modulo n, raising a lift to a multiple of p
-- kills the square-zero error while preserving its residue.
private lemma smooth (hn : 1 < n) (hd : ¬ p ∣ n) [Module.Finite k (Mu k n)] :
    Algebra.Smooth k (Mu k n) := by
  refine ⟨Algebra.FormallySmooth.iff_comp_surjective.mpr ?_,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  intro B _ _ I hI f
  let q := Ideal.Quotient.mkₐ k I
  obtain ⟨y, hy⟩ := Ideal.Quotient.mkₐ_surjective k I (f (t k n))
  change q y = f (t k n) at hy
  have hr : q y ^ n = 1 := by rw [hy, ← map_pow, relation, map_one]
  have hz : (y ^ n - 1) ^ p = 0 := by
    have hm : y ^ n - 1 ∈ I := Ideal.Quotient.eq.mp
      (show q (y ^ n) = q 1 by rw [map_pow, hr, map_one])
    have h2 := Ideal.pow_mem_pow hm 2
    rw [hI, Ideal.mem_bot] at h2
    exact pow_eq_zero_of_le hp.out.two_le h2
  have hy' : (y ^ n) ^ p = 1 := by
    rcases subsingleton_or_nontrivial B with h | h
    · exact Subsingleton.elim _ _
    have : CharP B p := (Algebra.charP_iff k B p).mp inferInstance
    rwa [sub_pow_char, one_pow, sub_eq_zero] at hz
  obtain ⟨m, _, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (hp.out.coprime_iff_not_dvd.mpr hd) hn
  have hroot : (y ^ (p * m)) ^ n = 1 := by
    rw [← pow_mul, Nat.mul_comm _ n, pow_mul, pow_mul, hy', one_pow]
  obtain ⟨g, hg, _⟩ := (points k hn _).mp hroot
  refine ⟨g, ?_⟩
  have hu := (points k hn _).mp hr
  apply hu.unique
  · change q (g (t k n)) = q y
    rw [hg, map_pow, ← reducePow hr, hm, pow_one]
  · exact hy.symm

end MuExamples

open MuExamples

theorem OMA.solution :
    type_of% @OMA.S_mo_265797_c2.main := by
  intro K _ l hl _ m _ hm
  let b := MonoidAlgebra.basis (Multiplicative (ZMod m)) K
  have : Module.Finite K (Mu K m) := Module.Finite.of_basis b
  refine ⟨⟨inferInstance⟩, inferInstance, ?_, ?_, fun R _ _ => points K hm,
    ⟨fun hs hd => obstruction K l hm hd hs, fun hd => smooth K l hm hd⟩, ?_⟩
  · rw [Module.finrank_eq_card_basis b]
    simp [ZMod.card]
  · simp [t, MonoidAlgebra.of_apply]
  · rintro rfl
    have : CharP (Mu K m) m := (Algebra.charP_iff K (Mu K m) m).mp inferInstance
    have hz : (t K m - 1) ^ m = 0 := by
      rw [sub_pow_char, relation, one_pow, sub_self]
    refine ⟨sub_ne_zero.mpr (by simpa using distinct K Nat.one_pos hm), hz, ?_⟩
    intro R _ _ _
    have he (f : Mu K m →ₐ[K] R) : f (t K m) = 1 := by
      apply sub_eq_zero.mp
      apply IsNilpotent.eq_zero
      exact ⟨m, by rw [← map_one f, ← map_sub, ← map_pow, hz, map_zero]⟩
    exact ⟨fun f g => ((points K hm (1 : R)).mp (one_pow m)).unique (he f) (he g)⟩
