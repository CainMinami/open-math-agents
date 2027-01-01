import OMAStatements.S_mo_235491_c2

open NumberField IntermediateField Polynomial
open OMA.S_mo_235491_c2

namespace NormRay

lemma frob_root {L : IntermediateField ℚ ℂ} [NumberField L]
    {p : ℕ} (hp : p.Prime) (ho : p % 2 = 1)
    {P : Ideal (𝓞 L)} (hq : P.under ℤ = Ideal.span {(p : ℤ)})
    {σ : Gal(L/ℚ)} (hσ : IsArithFrobAt ℤ σ P)
    {x : L} (hx : x ^ 8 = 1) : σ x = x ^ (p % 8) := by
  let u : 𝓞 L := ⟨x, IsIntegral.of_pow (n := 8) (by decide) (by rw [hx]; exact isIntegral_one)⟩
  have hu : u ^ 8 = 1 := by
    apply Subtype.ext
    change (algebraMap (𝓞 L) L) (u ^ 8) = (algebraMap (𝓞 L) L) 1
    rw [map_pow, map_one]
    exact hx
  have h8 : (↑(8 : ℕ) : 𝓞 L) ∉ P := by
    intro h
    have h' : (8 : ℤ) ∈ P.under ℤ := (Ideal.mem_under ℤ P).mpr (by simpa using h)
    rw [hq, Ideal.mem_span_singleton] at h'
    have hd : p ∣ 8 := by exact_mod_cast h'
    have := Nat.le_of_dvd (by decide : 0 < 8) hd
    interval_cases p <;> contradiction
  have hc : Nat.card (ℤ ⧸ P.under ℤ) = p := by
    rw [hq, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  have hh := AlgHom.IsArithFrobAt.apply_of_pow_eq_one hσ hu h8
  rw [hc] at hh
  have hh' := congrArg (fun v : 𝓞 L => (v : L)) hh
  change σ x = ((u ^ p : 𝓞 L) : L) at hh'
  have hpow : σ x = x ^ p := by
    change σ x = (algebraMap (𝓞 L) L) (u ^ p) at hh'
    rw [map_pow] at hh'
    exact hh'
  rw [hpow]
  conv => lhs; rw [← Nat.mod_add_div p 8, pow_add, pow_mul, hx, one_pow, mul_one]

lemma getFrob (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L]
    (p : ℕ) (hp : p.Prime) :
    ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P.under ℤ = Ideal.span {(p : ℤ)} ∧
      ∃ σ : Gal(L/ℚ), IsArithFrobAt ℤ σ P := by
  let J : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : J.IsPrime := Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero) |>.mpr
    (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨P, _, hP, h⟩ := Ideal.exists_ideal_over_prime_of_isIntegral J (⊥ : Ideal (𝓞 L))
    (by rw [Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective ℤ (𝓞 L))]; exact bot_le)
  have hne : P ≠ ⊥ := by
    have hm : (p : ℤ) ∈ P.under ℤ := by rw [show P.under ℤ = J from h]; exact Ideal.subset_span (by simp)
    rw [Ideal.mem_under] at hm
    intro he
    rw [he, Ideal.mem_bot] at hm
    exact hp.ne_zero (by simpa using hm)
  have := P.finiteQuotientOfFreeOfNeBot hne
  exact ⟨P, hP, h, IsArithFrobAt.exists_of_isInvariant ℤ Gal(L/ℚ) P⟩

/-- 在八次单位根生成的域内，把固定域成员条件化为对素数剩余类的判定。
必要性方向取公共正规闭包，并实际构造每个所需的 Frobenius。 -/
lemma cyclotomic_mem_iff {S : ℕ → Prop} (odd : ∀ p, p.Prime → S p → p % 2 = 1)
    {z : ℂ} (hz : z ^ 8 = 1) (f : ℚ[X]) :
    aeval z f ∈ rayField S ↔
      ∀ p : ℕ, p.Prime → S p → aeval (z ^ (p % 8)) f = aeval z f := by
  have hi : IsIntegral ℚ z := IsIntegral.of_pow (n := 8) (by decide)
    (by rw [hz]; exact isIntegral_one)
  let D := ℚ⟮z⟯
  have hD : FiniteDimensional ℚ D := IntermediateField.adjoin.finiteDimensional hi
  have hzD : z ∈ D := mem_adjoin_simple_self ℚ z
  have key (L : IntermediateField ℚ ℂ) (hL : D ≤ L) [NumberField L]
      (p : ℕ) (hp : p.Prime) (hs : S p)
      (P : Ideal (𝓞 L)) (hq : P.under ℤ = Ideal.span {(p : ℤ)})
      (σ : Gal(L/ℚ)) (hσ : IsArithFrobAt ℤ σ P) :
      ∃ y : L, L.val y = aeval z f ∧ L.val (σ y) = aeval (z ^ (p % 8)) f := by
    let u : L := ⟨z, hL hzD⟩
    have hu : u ^ 8 = 1 := by
      apply L.val.injective
      rw [map_pow, map_one]
      exact hz
    refine ⟨aeval u f, (aeval_algHom_apply L.val u f).symm, ?_⟩
    rw [← aeval_algHom_apply σ, frob_root hp (odd p hp hs) hq hσ hu]
    refine (aeval_algHom_apply L.val (u ^ (p % 8)) f).symm.trans ?_
    rw [map_pow]
    rfl
  constructor
  · rintro ⟨E, hE, _, fix⟩ p hp hs
    let B := E ⊔ D
    have hB : FiniteDimensional ℚ B := IntermediateField.finiteDimensional_sup E D
    let L := normalClosure ℚ B ℂ
    have hn : Normal ℚ L := (Algebra.IsAlgebraic.isNormalClosure_normalClosure
      (F := ℚ) (K := B) (L := ℂ) (fun _ => IsAlgClosed.splits _)).normal
    have hg : IsGalois ℚ L := IsGalois.mk
    have hnf : NumberField L := NumberField.of_module_finite ℚ L
    have hBL : B ≤ L := le_normalClosure B
    obtain ⟨P, hP, hq, σ, hσ⟩ := getFrob L p hp
    obtain ⟨y, hy, hy'⟩ := key L (le_sup_right.trans hBL) p hp hs P hq σ hσ
    obtain ⟨v, hv, hv'⟩ := fix L (le_sup_left.trans hBL) p hp hs P hP hq σ hσ
    have e : y = v := L.val.injective (hy.trans hv.symm)
    rw [← hy', e, hv']
    exact hv
  · intro h
    have hm : aeval z f ∈ D := by
      let u : D := ⟨z, hzD⟩
      rw [show z = D.val u from rfl, aeval_algHom_apply]
      exact (aeval u f).property
    refine ⟨D, hD, hm, ?_⟩
    intro L hL _ _ p hp hs P _ hq σ hσ
    obtain ⟨y, hy, hy'⟩ := key L hL p hp hs P hq σ hσ
    exact ⟨y, hy, L.val.injective (hy'.trans ((h p hp hs).trans hy.symm))⟩

/-- 平方为有理整数的元素在任意 ℚ-嵌入下至多改变符号。 -/
lemma noMap {A B : Subfield ℂ} {x : ℂ} (ha : x ∈ A) (hb : x ∉ B)
    (a : ℤ) (hs : x ^ 2 = (a : ℂ)) : IsEmpty (A →ₐ[ℚ] B) := by
  constructor
  intro φ
  let u : A := ⟨x, ha⟩
  have hu : u ^ 2 = (a : A) := by
    apply A.subtype.injective
    rw [map_pow, map_intCast]
    exact hs
  have hv : ((φ u : B) : ℂ) ^ 2 = x ^ 2 := by
    change B.subtype (φ u) ^ 2 = _
    rw [← map_pow, ← map_pow, hu, map_intCast, map_intCast, hs]
  apply hb
  have hmem := (φ u).property
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with h | h
  · exact h ▸ hmem
  · rw [h] at hmem
    simpa using B.neg_mem hmem

end NormRay

open NormRay

theorem OMA.solution : type_of% @OMA.S_mo_235491_c2.main := by
  constructor
  · have h : IsCyclotomicExtension {4} ℚ ℚ⟮Complex.I⟯ := by
      change IsCyclotomicExtension {4} ℚ ℚ⟮Complex.I⟯.toSubalgebra
      have hi : IsIntegral ℚ Complex.I :=
        (Complex.isPrimitiveRoot_I.isIntegral (by decide)).tower_top
      rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic]
      exact Complex.isPrimitiveRoot_I.adjoin_isCyclotomicExtension ℚ
    exact IsCyclotomicExtension.isAbelianGalois {4} ℚ ℚ⟮Complex.I⟯
  let d : GaussianInt := ⟨2, 2⟩
  refine ⟨d, by decide, ?_, ?_⟩
  · apply le_antisymm
    · exact Ideal.span_singleton_le_span_singleton.mpr ⟨⟨0, -1⟩, by decide⟩
    · exact Ideal.span_singleton_le_span_singleton.mpr ⟨⟨0, 1⟩, by decide⟩
  have hn : normModulus d = 8 := by decide
  rw [hn]
  let G : ℕ → Prop := fun p => p % 4 = 1 ∧
    ∃ a : GaussianInt, a.norm.natAbs = p ∧ a - 1 ∈ Ideal.span {d}
  let R : ℕ → Prop := fun p => p % 8 = 1 ∨ p % 8 = 7
  change ℚ⟮Complex.I⟯.toSubfield ≤ rayField G ∧
    IsEmpty (rayField G →ₐ[ℚ] rayField R) ∧ IsEmpty (rayField R →ₐ[ℚ] rayField G)
  have oddG : ∀ p, p.Prime → G p → p % 2 = 1 := by
    intro p _ hp
    have := hp.1
    omega
  have oddR : ∀ p, p.Prime → R p → p % 2 = 1 := by
    intro p _ hp
    unfold R at hp
    omega
  -- -1 + 2i = 1 + i(2 + 2i) 的范数为 5，另有 7 ≡ -1 mod 8。
  have g5 : G 5 :=
    ⟨rfl, ⟨-1, 2⟩, by decide, Ideal.mem_span_singleton.mpr ⟨⟨0, 1⟩, by decide⟩⟩
  have r7 : R 7 := Or.inr rfl
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (n := 4) (by decide)
  have h8 : z ^ 8 = 1 := by rw [show 8 = 4 * 2 by rfl, pow_mul, hz]; norm_num
  have h5 : z ^ 5 = -z := by rw [pow_succ, hz, neg_one_mul]
  have h7 : z ^ 7 = -z ^ 3 := by rw [show 7 = 4 + 3 by rfl, pow_add, hz, neg_one_mul]
  -- 两个域分别包含 z² 和 z - z³，另一侧的 Frobenius 将对应元素变号。
  have hi : (z ^ 2) ^ 2 = (-1 : ℂ) := by rw [← pow_mul]; exact hz
  have ht : (z - z ^ 3) ^ 2 = (2 : ℂ) := by linear_combination (z ^ 2 - 2) * hz
  have hiG : z ^ 2 ∈ rayField G := by
    have h := (cyclotomic_mem_iff oddG h8 (X ^ 2)).mpr
    simp only [map_pow, aeval_X] at h
    apply h
    intro p _ hp
    have hmod : p % 8 = 1 ∨ p % 8 = 5 := by have := hp.1; omega
    rcases hmod with h | h <;> rw [h] <;> simp [h5]
  constructor
  · let F : IntermediateField ℚ ℂ := (rayField G).toIntermediateField
      (fun q => by simp)
    change ℚ⟮Complex.I⟯ ≤ F
    apply adjoin_simple_le_iff.mpr
    change Complex.I ∈ rayField G
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hi.trans Complex.I_sq.symm) with h | h
    · rwa [h] at hiG
    · rw [h] at hiG
      simpa using (rayField G).neg_mem hiG
  have hiR : z ^ 2 ∉ rayField R := by
    intro hiR
    have h := (cyclotomic_mem_iff oddR h8 (X ^ 2)).mp (by simpa using hiR) 7 (by decide) r7
    norm_num [h7] at h
    have hz2 : z ^ 2 = 0 := by linear_combination (z ^ 2 * hz - h) / 2
    rw [hz2] at hi
    norm_num at hi
  have htR : z - z ^ 3 ∈ rayField R := by
    have h := (cyclotomic_mem_iff oddR h8 (X - X ^ 3)).mpr
    simp only [map_sub, map_pow, aeval_X] at h
    apply h
    intro p _ hp
    rcases hp with h | h
    · rw [h, pow_one]
    · rw [h, h7]
      have h9 : z ^ 9 = z := by rw [pow_succ, h8, one_mul]
      linear_combination h9
  have htG : z - z ^ 3 ∉ rayField G := by
    intro htG
    have h := (cyclotomic_mem_iff oddG h8 (X - X ^ 3)).mp (by simpa using htG) 5 (by decide) g5
    norm_num [h5] at h
    have he : z - z ^ 3 = 0 := by linear_combination -h / 2
    rw [he] at ht
    norm_num at ht
  exact ⟨noMap hiG hiR (-1) (by simpa using hi), noMap htR htG 2 (by simpa using ht)⟩
