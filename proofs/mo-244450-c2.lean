import OMAStatements.S_mo_244450_c2

open Module
open scoped InnerProductSpace

namespace MonsterDegree

section Frobenius

variable {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [Nontrivial V] (ρ : Representation ℂ G V)

/- 有限阶矩阵的每个特征值都是单位根，故特征标值是代数整数。 -/
private theorem integralChar (g : G) : IsIntegral ℤ (ρ.character g) := by
  unfold Representation.character
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  apply (integralClosure ℤ ℂ).multiset_sum_mem
  intro x hx
  have h := (Module.End.hasEigenvalue_iff_isRoot_charpoly (ρ g) x).mpr
    (Polynomial.isRoot_of_mem_roots hx)
  have hp := h.pow (orderOf g)
  rw [← map_pow, pow_orderOf_eq_one, map_one,
    Module.End.hasEigenvalue_iff_mem_spectrum, spectrum.one_eq, Set.mem_singleton_iff] at hp
  change IsIntegral ℤ x
  apply IsIntegral.of_pow (orderOf_pos g)
  rw [hp]
  exact isIntegral_one

/- 若这个特征标加权的群代数元作用为标量，则该标量保持由群像张成的
代数整数模。行列式技巧给出它的整性，无需预设整矩阵模型。 -/
private theorem integralScalar [Fintype G] (c : ℂ)
    (hc : c • (1 : End ℂ V) = ∑ g : G, ρ.character g • ρ g⁻¹) :
    IsIntegral ℤ c := by
  let R := integralClosure ℤ ℂ
  let N := Submodule.span R (Set.range ρ)
  have mem (g : G) : ρ g ∈ N := Submodule.subset_span ⟨g, rfl⟩
  have hn : N ≠ ⊥ := by
    intro he
    have h := mem 1
    rw [he, Submodule.mem_bot, map_one] at h
    exact one_ne_zero h
  apply isIntegral_trans (A := R) c
  apply isIntegral_of_smul_mem_submodule N hn (Submodule.fg_span (Set.finite_range ρ))
  intro x hx
  change x ∈ Submodule.span R (Set.range ρ) at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, rfl⟩ := hy
    rw [← one_mul (ρ g), ← smul_mul_assoc, hc, Finset.sum_mul]
    apply N.sum_mem
    intro h _
    rw [smul_mul_assoc, ← map_mul]
    exact N.smul_mem (⟨ρ.character h, integralChar ρ h⟩ : R) (mem _)
  | zero => rw [smul_zero]; exact N.zero_mem
  | add _ _ _ _ h k => rw [smul_add]; exact N.add_mem h k
  | smul a _ _ h => rw [smul_comm]; exact N.smul_mem a h

private theorem dvd_of_integral_ratio {d n : ℕ} (hd : 0 < d) (c : ℂ)
    (hi : IsIntegral ℤ c) (hc : c * (d : ℂ) = (n : ℂ)) : d ∣ n := by
  have he : algebraMap ℚ ℂ ((n : ℚ) / d) = c := by
    rw [map_div₀, map_natCast, map_natCast, div_eq_iff (Nat.cast_ne_zero.mpr hd.ne'), hc]
  have hq : IsIntegral ℤ ((n : ℚ) / d) := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp
    rwa [he]
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  change (a : ℚ) = (n : ℚ) / d at ha
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hd.ne'), mul_comm] at ha
  apply Int.natCast_dvd_natCast.mp
  refine ⟨a, ?_⟩
  exact_mod_cast ha.symm

/- Schur 引理给出标量，正交性算出迹为群阶。 -/
private theorem degree_dvd [ρ.IsIrreducible] : finrank ℂ V ∣ Nat.card G := by
  classical
  let _ := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let T : End ℂ V := ∑ g : G, ρ.character g • ρ g⁻¹
  have comm (h : G) : T * ρ h = ρ h * T := by
    unfold T
    rw [Finset.sum_mul, Finset.mul_sum]
    symm
    apply Fintype.sum_equiv (MulAut.conj h).toEquiv
    intro g
    change ρ h * (ρ.character g • ρ g⁻¹) =
      (ρ.character (h * g * h⁻¹) • ρ (h * g * h⁻¹)⁻¹) * ρ h
    rw [ρ.char_conj, mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul]
    congr 2
    group
  let f : ρ.IntertwiningMap ρ := ⟨T, comm⟩
  obtain ⟨c, hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)).2 f
  have he : c • (1 : End ℂ V) = T :=
    congrArg (fun u : ρ.IntertwiningMap ρ => u.toLinearMap) hc
  apply dvd_of_integral_ratio finrank_pos c (integralScalar ρ c he)
  have ht := congrArg (LinearMap.trace ℂ V) he
  rw [map_smul, LinearMap.trace_one, smul_eq_mul] at ht
  rw [ht]
  unfold T
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  have ho := ρ.char_orthonormal ρ
  rw [if_pos ⟨Representation.Equiv.refl ρ⟩, mul_comm, ← div_eq_mul_inv,
    div_eq_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul] at ho
  exact ho

end Frobenius

section Local

variable {G B : Type} [Group G] [AddCommGroup B] [Module ℂ B]
  [FiniteDimensional ℂ B] (ρ : Representation ℂ G B)

/- 对合的正投影。 -/
private theorem fixed_trace (z : G) (hz : z * z = 1) :
    (finrank ℂ B : ℂ) + ρ.character z =
      2 * (finrank ℂ (LinearMap.ker (ρ z - 1)) : ℂ) := by
  have hz' (v : B) : ρ z (ρ z v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, hz, map_one, Module.End.one_apply]
  have hp : LinearMap.IsProj (LinearMap.ker (ρ z - 1))
      ((2 : ℂ)⁻¹ • (1 + ρ z) : End ℂ B) := by
    constructor
    · intro v
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.add_apply, Module.End.one_apply, map_smul, map_add, hz']
      rw [sub_add_sub_cancel, sub_self, smul_zero]
    · intro v hv
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hv
      simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply, hv,
        ← two_smul ℂ v, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  have ht := hp.trace
  rw [map_smul, map_add, LinearMap.trace_one, smul_eq_mul,
    mul_comm, ← div_eq_mul_inv, div_eq_iff (by norm_num : (2 : ℂ) ≠ 0), mul_comm _ (2 : ℂ)] at ht
  exact ht

/- S 是 H 上的未归一化平均。T 除以 2|H| 后投影到 z 的负特征空间内
的 H-不变向量。取迹时，除单位元外的各项都因共轭而抵消。 -/
private theorem local_rank [Finite G] (z : G) (H : Subgroup G) (hz : z * z = 1)
    (hH : Nat.card H = 2 ^ 12)
    (hc : ∀ h : H, z * (h : G) = (h : G) * z)
    (hf : ∀ h : H, h ≠ 1 → ∃ u : G, u * (h : G) * u⁻¹ = z * (h : G)) :
    ∃ m : ℕ, finrank ℂ B = finrank ℂ (LinearMap.ker (ρ z - 1)) + 4096 * m := by
  classical
  let _ := Fintype.ofFinite H
  let S : End ℂ B := ∑ h : H, ρ (h : G)
  let T : End ℂ B := (1 - ρ z) * S
  have hs (h : H) : ρ (h : G) * S = S := by
    unfold S
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (Equiv.mulLeft h)
    intro k
    exact (map_mul ρ _ _).symm
  have ht (h : H) : ρ (h : G) * T = T := by
    have hc' : ρ (h : G) * ρ z = ρ z * ρ (h : G) := by
      rw [← map_mul, ← map_mul, hc]
    unfold T
    rw [← mul_assoc, mul_sub, mul_one, hc', sub_mul, mul_assoc, hs, sub_mul, one_mul]
  have hst : S * T = (4096 : ℂ) • T := by
    unfold S
    rw [Finset.sum_mul]
    simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, hH,
      ← Nat.cast_smul_eq_nsmul ℂ]
    norm_num
  have hzt : ρ z * T = -T := by
    unfold T
    rw [← mul_assoc, mul_sub, mul_one, ← map_mul, hz, map_one, ← neg_sub, neg_mul]
  have htt : T * T = (8192 : ℂ) • T := by
    change (1 - ρ z) * S * T = _
    rw [mul_assoc, hst, mul_smul_comm, sub_mul, one_mul, hzt, sub_neg_eq_add,
      ← two_smul ℂ T, smul_smul]
    norm_num
  let P : End ℂ B := (8192 : ℂ)⁻¹ • T
  have hp : IsIdempotentElem P := by
    change P * P = P
    unfold P
    rw [smul_mul_assoc, mul_smul_comm, htt, smul_smul (8192 : ℂ)⁻¹ (8192 : ℂ),
      inv_mul_cancel₀ (by norm_num),
      one_smul]
  have htr : LinearMap.trace ℂ B T = (finrank ℂ B : ℂ) - ρ.character z := by
    unfold T S
    rw [Finset.mul_sum, map_sum, Finset.sum_eq_single (1 : H)]
    · simp [LinearMap.trace_one, Representation.character]
    · intro h _ hne
      obtain ⟨u, hu⟩ := hf h hne
      rw [sub_mul, one_mul, ← map_mul, map_sub, ← hu]
      exact sub_eq_zero.mpr (ρ.char_conj _ _).symm
    · simp
  refine ⟨finrank ℂ (LinearMap.range P), ?_⟩
  have hpt := ((LinearMap.isProj_range_iff_isIdempotentElem P).mpr hp).trace
  change LinearMap.trace ℂ B ((8192 : ℂ)⁻¹ • T) = _ at hpt
  rw [map_smul, smul_eq_mul, htr] at hpt
  apply Nat.cast_injective (R := ℂ)
  push_cast
  linear_combination (fixed_trace ρ z hz) / 2 + 4096 * hpt

end Local

/- 群阶的素因子与候选维数分开计算。 -/
private theorem top_primes :
    ((808017424794512875886459904961710757005754368000000000 : ℕ).primeFactors.filter
      (41 < ·)) = {47, 59, 71} := by
  have h : (808017424794512875886459904961710757005754368000000000 : ℕ) =
      2^46 * 3^20 * 5^9 * 7^6 * 11^2 * 13^3 * 17 * 19 * 23 * 29 * 31 * 41 * 47 * 59 * 71 := by
    norm_num
  rw [h]
  simp (disch := positivity) only [Nat.primeFactors_mul, Nat.primeFactors_pow]
  decide +kernel

/- 在上界内检验所有可能的 H-不变负向量空间的维数。 -/
private theorem unique_degree (m : ℕ) (hm : m < 104)
    (h : 98579 + 4096 * m ∣ 808017424794512875886459904961710757005754368000000000) :
    m = 24 := by
  have hcheck : ∀ i : Fin 104,
      98579 + 4096 * i.val ∣ 808017424794512875886459904961710757005754368000000000 →
        i.val = 24 := by decide +kernel
  exact hcheck ⟨m, hm⟩ h

end MonsterDegree

open MonsterDegree

theorem OMA.solution : type_of% @OMA.S_mo_244450_c2.main := by
  intro G _ _ B _ _ _ ρ e z H hord he _ W hW hirr hbound hz _ hplus hH hc hf large
  obtain ⟨m, hm⟩ := local_rank ρ z H hz hH hc hf
  rw [hplus] at hm
  have hdim : 1 + finrank ℂ W = finrank ℂ B := by
    rw [← finrank_span_singleton (K := ℂ) he]
    exact (ℂ ∙ e).finrank_add_finrank_orthogonal
  have hw : finrank ℂ W = 98579 + 4096 * m := by omega
  have : Nontrivial W := finrank_pos_iff.mp (show 0 < finrank ℂ W by omega)
  have hd := degree_dvd (ρ.subrepresentation W hW)
  rw [hord, hw] at hd
  have hm' := unique_degree m (by omega) hd
  have hl : large = {47, 59, 71} := by
    unfold large
    rw [hord]
    exact top_primes
  refine ⟨hl, ?_, by omega, by omega⟩
  rw [hl, hw, hm']
  decide +kernel
