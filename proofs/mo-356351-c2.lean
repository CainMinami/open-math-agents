import OMAStatements.S_mo_356351_c2

namespace OMA.S_mo_356351_c2

open Submodule.IsPrincipal

variable {p : ℕ} [Fact p.Prime]

private lemma sameNorm {x y : GaussianInt} (h : Ideal.span {x} = Ideal.span {y}) :
    x.norm = y.norm :=
  Zsqrtd.norm_eq_of_associated (by decide) (Ideal.span_singleton_eq_span_singleton.mp h)

private lemma genNorm (I : ideals p) {x : GaussianInt} (h : I.val = Ideal.span {x}) :
    (generator I.val).norm = x.norm :=
  sameNorm ((Ideal.span_singleton_generator I.val).trans h)

private lemma normNe (I : ideals p) {x : GaussianInt} (h : I.val = Ideal.span {x}) :
    (x.norm : ZMod p) ≠ 0 := by
  obtain ⟨y, hy, hny⟩ := I.property
  rwa [sameNorm (hy.symm.trans h)] at hny

private lemma realWeight (z : GaussianInt) (hz : (z.norm : ZMod p) ≠ 0)
    (ho : inOrder p z) : legendreSym p z.norm = 1 := by
  apply (legendreSym.eq_one_iff p hz).mpr
  refine ⟨z.re, ?_⟩
  unfold inOrder at ho
  simp [Zsqrtd.norm_def, ho]

/- 高斯整数范数在模 4 下只可能为 0、1、2。因此两个符号都非零时相等。 -/
private lemma siegelNorm (z : GaussianInt) (hz : (z.norm : ZMod p) ≠ 0) :
    siegel p z.norm = legendreSym p z.norm := by
  have hn : legendreSym p z.norm ≠ 0 := mt (legendreSym.eq_zero_iff p z.norm).mp hz
  have h4 : ∀ a b : ZMod 4, ZMod.χ₄ (a*a + b*b) = 0 ∨ ZMod.χ₄ (a*a + b*b) = 1 := by
    decide
  have he : (z.norm : ZMod 4) = z.re * (z.re : ZMod 4) + z.im * (z.im : ZMod 4) := by
    simp [Zsqrtd.norm_def]
  unfold siegel
  rw [he]
  rcases h4 z.re z.im with h | h <;> by_cases hmod : p % 4 = 1 <;> simp [h, hn, hmod]

private noncomputable def raw (p : ℕ) [Fact p.Prime] : ideals p →* ℤ where
  toFun I := legendreSym p (generator I.val).norm
  map_one' := by
    have h : (1 : ideals p).val = Ideal.span {(1 : GaussianInt)} := by
      change (1 : Ideal GaussianInt) = _
      simp [Ideal.one_eq_top]
    rw [genNorm 1 h, Zsqrtd.norm_one, legendreSym.at_one]
  map_mul' I J := by
    have h : (I * J).val = Ideal.span {generator I.val * generator J.val} := by
      rw [← Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_generator,
        Ideal.span_singleton_generator]
      rfl
    rw [genNorm (I * J) h, Zsqrtd.norm_mul, legendreSym.mul]

private lemma raw_span (I : ideals p) {z : GaussianInt} (h : I.val = Ideal.span {z}) :
    raw p I = legendreSym p z.norm := by
  change legendreSym p (generator I.val).norm = _
  rw [genNorm I h]

private lemma descends (p : ℕ) [Fact p.Prime] : ringRel p ≤ Con.ker (raw p) := by
  apply Con.conGen_le.mpr
  rintro I J ⟨rfl, z, hz, ho⟩
  change raw p I = raw p 1
  rw [map_one, raw_span I hz]
  exact realWeight z (normNe I hz) ho

private noncomputable def weight (p : ℕ) [Fact p.Prime] :
    (ringRel p).Quotient →* ℤ :=
  (ringRel p).lift (raw p) (descends p)

private lemma weight_span (I : ideals p) {z : GaussianInt} (h : I.val = Ideal.span {z}) :
    weight p ((ringRel p).mk' I) = legendreSym p z.norm :=
  raw_span I h

private lemma classUnit (I : ideals p) : IsUnit ((ringRel p).mk' I) := by
  obtain ⟨z, hI, hz⟩ := I.property
  let J : ideals p := ⟨Ideal.span {star z}, star z, rfl, by rwa [Zsqrtd.norm_conj]⟩
  apply IsUnit.of_mul_eq_one ((ringRel p).mk' J)
  rw [← map_mul, ← map_one (ringRel p).mk']
  apply (ringRel p).eq.mpr
  apply Con.le_conGen
  refine ⟨rfl, (z.norm : GaussianInt), ?_, by simp [inOrder]⟩
  change I.val * Ideal.span {star z} = _
  rw [hI, Ideal.span_singleton_mul_span_singleton, Zsqrtd.norm_eq_mul_conj]

private lemma negativeClass (hp : p ≠ 2) : ∃ C, weight p C = -1 := by
  obtain ⟨t, ht⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p t
  obtain ⟨r, hr⟩ := ZMod.intCast_surjective a
  obtain ⟨s, hs⟩ := ZMod.intCast_surjective b
  let z : GaussianInt := ⟨r, s⟩
  have he : (z.norm : ZMod p) = t := by
    rw [← hab, Zsqrtd.norm_def]
    change ((r * r - -1 * s * s : ℤ) : ZMod p) = _
    simp [hr, hs, pow_two]
  have hn : (z.norm : ZMod p) ≠ 0 := by
    rw [he]
    exact fun h => ht ⟨0, by simp [h]⟩
  let I : ideals p := ⟨Ideal.span {z}, z, rfl, hn⟩
  refine ⟨(ringRel p).mk' I, ?_⟩
  rw [weight_span I (z := z) rfl, legendreSym.eq_neg_one_iff, he]
  exact ht

/- 将 (z) 收缩至导子整环再除以 z，得到如下核格。 -/
private def residue (p : ℕ) (z : GaussianInt) : GaussianInt →+ ZMod p where
  toFun x := (z * x).im
  map_zero' := by simp
  map_add' x y := by simp [mul_add]

private lemma memKer (z x : GaussianInt) : x ∈ (residue p z).ker ↔ inOrder p (z * x) :=
  Iff.rfl

private lemma indexKer (z : GaussianInt) (hz : (z.norm : ZMod p) ≠ 0) :
    (residue p z).ker.index = p := by
  have hs : Function.Surjective (residue p z) := by
    intro t
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (t / (z.norm : ZMod p))
    refine ⟨star z * (⟨0, n⟩ : GaussianInt), ?_⟩
    change ((z * (star z * (⟨0, n⟩ : GaussianInt))).im : ZMod p) = t
    rw [← mul_assoc, ← Zsqrtd.norm_eq_mul_conj]
    simp [hn, mul_div_cancel₀ _ hz]
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hs, AddSubgroup.card_top,
    Nat.card_eq_fintype_card, ZMod.card]

private lemma orderMul {x y : GaussianInt} (hx : inOrder p x) (hy : inOrder p y) :
    inOrder p (x * y) := by
  unfold inOrder at *
  simp [hx, hy]

private lemma orderPMul (x : GaussianInt) : inOrder p (p * x) := by
  simp [inOrder]

private lemma kerLattice (p : ℕ) [Fact p.Prime] (z : GaussianInt) : lattice p (residue p z).ker := by
  refine ⟨?_, fun x _ => orderPMul x⟩
  intro a x ha hx
  rw [memKer, mul_left_comm]
  exact orderMul ha ((memKer z x).mp hx)

private lemma kerProduct (z : GaussianInt) (hz : (z.norm : ZMod p) ≠ 0)
    (x : GaussianInt) (hx : x ∈ (residue p z).ker)
    (y : GaussianInt) (hy : y ∈ (residue p (star z)).ker) : inOrder p (x * y) := by
  have h := orderMul ((memKer z x).mp hx) ((memKer (star z) y).mp hy)
  rw [mul_mul_mul_comm, ← Zsqrtd.norm_eq_mul_conj] at h
  unfold inOrder at *
  simpa [hz] using h

private lemma kerInv (z : GaussianInt) (hz : (z.norm : ZMod p) ≠ 0) :
    invertibleLattice p (residue p z).ker := by
  have hp : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using Fact.out (p := p.Prime))
  have hc : IsCoprime z.norm (p : ℤ) :=
    (hp.coprime_iff_not_dvd.mpr (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hz)).symm
  obtain ⟨a, b, h⟩ := (show IsCoprime z.norm ((p : ℤ) ^ 2) from hc.pow_right)
  refine ⟨kerLattice p z, (residue p (star z)).ker, kerLattice p (star z),
    kerProduct z hz, (a : GaussianInt) * star z, ?_, z, ?_,
    (p : GaussianInt) * b, ?_, p, ?_, ?_⟩
  · rw [memKer, mul_left_comm, ← Zsqrtd.norm_eq_mul_conj]
    simp [inOrder]
  · rw [memKer, mul_comm, ← Zsqrtd.norm_eq_mul_conj]
    simp [inOrder]
  · rw [memKer, mul_left_comm]
    exact orderPMul _
  · rw [memKer, mul_comm]
    exact orderPMul _
  · calc
      _ = (a : GaussianInt) * (z.norm : GaussianInt) + (b : GaussianInt) * p ^ 2 := by
        rw [Zsqrtd.norm_eq_mul_conj]
        ring
      _ = 1 := by exact_mod_cast h

private lemma represents (I : ideals p) (z : GaussianInt) (hI : I.val = Ideal.span {z})
    (hz : (z.norm : ZMod p) ≠ 0) : normOneRep p I.val (residue p z).ker := by
  refine ⟨kerInv z hz, indexKer z hz, z, ?_, ?_⟩
  · intro h
    simp [h] at hz
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by rw [hI, Ideal.mem_span_singleton]; exact dvd_mul_right _ _, hx⟩
    · rintro ⟨hy, ho⟩
      rw [hI, Ideal.mem_span_singleton] at hy
      obtain ⟨x, rfl⟩ := hy
      exact ⟨x, ho, rfl⟩

private lemma denominator (I : ideals p) (z : GaussianInt) (hI : I.val = Ideal.span {z})
    (hC : (ringRel p).mk' I ≠ 1) (d : ℤ)
    (hd : ∀ x ∈ (residue p z).ker, inOrder p (d * x)) : (p : ℤ) ∣ d := by
  by_contra h
  have hn := mt (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h
  have hx := hd (star z) (by
    rw [memKer, ← Zsqrtd.norm_eq_mul_conj]
    simp [inOrder])
  apply hC
  rw [← map_one (ringRel p).mk']
  apply (ringRel p).eq.mpr
  apply Con.le_conGen
  refine ⟨rfl, z, hI, ?_⟩
  simpa [inOrder, hn] using hx

private lemma latticeValue (z : GaussianInt) (hz : (z.norm : ZMod p) ≠ 0)
    (x : GaussianInt) (hx : x ∈ (residue p z).ker) (hn : (x.norm : ZMod p) ≠ 0) :
    legendreSym p z.norm = legendreSym p x.norm := by
  have he := realWeight (p := p) (z * x)
    (by rw [Zsqrtd.norm_mul, Int.cast_mul]; exact mul_ne_zero hz hn) hx
  rw [Zsqrtd.norm_mul, legendreSym.mul] at he
  calc
    _ = legendreSym p z.norm * (legendreSym p x.norm ^ 2) := by
      rw [legendreSym.sq_one p hn, mul_one]
    _ = legendreSym p x.norm := by rw [sq, ← mul_assoc, he, one_mul]

end OMA.S_mo_356351_c2

open OMA.S_mo_356351_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_356351_c2.main := by
  intro p hp hodd
  refine ⟨⟨(residue p 1).ker, ?_, indexKer 1 (by simp)⟩,
    weight p, ?_, ?_, negativeClass hodd⟩
  · intro z
    rw [memKer, one_mul]
  · intro I z hz
    rw [weight_span I hz, siegelNorm z (normNe I hz)]
  · intro C
    obtain ⟨I, rfl⟩ := (Con.mk'_surjective (c := ringRel p)) C
    obtain ⟨z, hI, hz⟩ := I.property
    refine ⟨classUnit I, ?_, I, rfl, (residue p z).ker, represents I z hI hz, ?_, ?_,
      denominator I z hI⟩
    · rw [weight_span I hI]
      exact legendreSym.eq_one_or_neg_one p hz
    · refine ⟨star z, ?_, by rwa [Zsqrtd.norm_conj]⟩
      rw [memKer, ← Zsqrtd.norm_eq_mul_conj]
      simp [inOrder]
    · intro x hx hn
      rw [weight_span I hI]
      exact latticeValue z hz x hx hn
