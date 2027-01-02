import OMAStatements.S_oeis_a098530_c2

open Finset ArithmeticFunction

namespace OMA.S_oeis_a098530_c2

variable {r n : ℕ} {S : Finset (Fin r → ℕ)}

/- 删去任一极大元都保留下闭性。 -/
private lemma erase_max (h : IsPartition (n + 1) S) {x : Fin r → ℕ}
    (hx : Maximal (· ∈ S) x) : IsPartition n (S.erase x) := by
  refine ⟨by rw [card_erase_of_mem hx.1, h.1, Nat.add_sub_cancel], ?_⟩
  intro a b ha hba
  obtain ⟨hne, has⟩ := mem_erase.mp ha
  refine mem_erase.mpr ⟨?_, h.2 has hba⟩
  rintro rfl
  exact hne (le_antisymm (hx.2 has hba) hba)

private lemma unique_iff_box (h : IsPartition (n + 1) S) :
    shrinkings n S = 1 ↔ ∃ x, S = Iic x := by
  rw [shrinkings, Set.ncard_eq_one]
  constructor
  · rintro ⟨U, hU⟩
    have he : ∀ x, Maximal (· ∈ S) x → S.erase x = U := by
      intro x hx
      apply Set.mem_singleton_iff.mp
      rw [← hU]
      exact ⟨erase_max h hx, erase_subset _ _⟩
    obtain ⟨x, hx⟩ := S.exists_maximal (card_pos.mp (by rw [h.1]; omega))
    refine ⟨x, Subset.antisymm ?_ ?_⟩
    · intro a ha
      obtain ⟨y, hay, hy⟩ := S.exists_le_maximal ha
      have hyx : y = x := by
        by_contra hne
        have hy' := mem_erase.mpr ⟨hne, hy.1⟩
        rw [he x hx, ← he y hy] at hy'
        exact notMem_erase _ _ hy'
      exact mem_Iic.mpr (hyx ▸ hay)
    · exact fun _ ha => h.2 hx.1 (mem_Iic.mp ha)
  · rintro ⟨x, rfl⟩
    have hx : Maximal (· ∈ Iic x) x :=
      ⟨mem_Iic.mpr le_rfl, fun _ ha _ => mem_Iic.mp ha⟩
    have he := erase_max h hx
    refine ⟨(Iic x).erase x, Set.ext fun U => ?_⟩
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hu, hsub⟩
      have hmiss : x ∉ U := by
        intro hxu
        have hle := card_le_card (show Iic x ⊆ U from
          fun _ ha => hu.2 hxu (mem_Iic.mp ha))
        rw [h.1, hu.1] at hle
        omega
      exact eq_of_subset_of_card_le
        (fun a ha => mem_erase.mpr ⟨fun e => hmiss (e ▸ ha), hsub ha⟩)
        (by rw [he.1, hu.1])
    · rintro rfl
      exact ⟨he, erase_subset _ _⟩

private lemma first_column (r n : ℕ) :
    column r n 1 = orderedFactors r (n + 1) := by
  symm
  unfold orderedFactors column
  refine Set.ncard_congr (fun a _ => Iic (fun i => a i - 1)) ?_ ?_ ?_
  · rintro a ⟨hpos, hprod⟩
    have h : IsPartition (n + 1) (Iic (fun i => a i - 1)) := by
      constructor
      · rw [Pi.card_Iic, ← hprod]
        exact prod_congr rfl fun i _ => by rw [Nat.card_Iic, Nat.sub_add_cancel (hpos i)]
      · exact fun _ _ ha hba => mem_Iic.mpr (hba.trans (mem_Iic.mp ha))
    exact ⟨h, (unique_iff_box h).mpr ⟨_, rfl⟩⟩
  · rintro a b ⟨ha, _⟩ ⟨hb, _⟩ he
    have hinj : Function.Injective (Iic : (Fin r → ℕ) → Finset (Fin r → ℕ)) := by
      intro x y hxy
      apply le_antisymm
      · exact mem_Iic.mp (hxy ▸ (show x ∈ Iic x from mem_Iic.mpr le_rfl) : x ∈ Iic y)
      · exact mem_Iic.mp (hxy.symm ▸ (show y ∈ Iic y from mem_Iic.mpr le_rfl) : y ∈ Iic x)
    funext i
    have hi : a i - 1 = b i - 1 := congrFun (hinj he) i
    specialize ha i
    specialize hb i
    omega
  · rintro S ⟨h, hs⟩
    obtain ⟨x, rfl⟩ := (unique_iff_box h).mp hs
    refine ⟨fun i => x i + 1, ⟨fun _ => Nat.succ_pos _, ?_⟩, ?_⟩
    · simpa only [Pi.card_Iic, Nat.card_Iic] using h.1
    · simp

/- 首因子取遍 m 的正因子，剩余因子的乘积必须等于商。 -/
private def tuples : (d : ℕ) → ℕ → Finset (Fin (d + 1) → ℕ)
  | 0, m => {fun _ => m}
  | d + 1, m => m.divisors.biUnion fun k =>
      (tuples d (m / k)).image (Fin.cons (α := fun _ => ℕ) k)

private lemma mem_tuples (d m : ℕ) (hm : m ≠ 0) (a : Fin (d + 1) → ℕ) :
    a ∈ tuples d m ↔ (∏ i, a i) = m := by
  induction d generalizing m with
  | zero =>
    rw [tuples, mem_singleton, Fin.prod_univ_one]
    exact ⟨fun h => congrFun h 0, fun h => funext fun i => by
      rw [show i = 0 by omega]; exact h⟩
  | succ d ih =>
    rw [tuples, mem_biUnion, Fin.prod_univ_succ]
    constructor
    · rintro ⟨k, hk, ha⟩
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      have hq := Nat.div_pos (Nat.divisor_le hk) (Nat.pos_of_mem_divisors hk)
      simp only [Fin.cons_zero, Fin.cons_succ, (ih _ hq.ne' b).mp hb]
      exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
    · intro h
      have hk : a 0 ∈ m.divisors := Nat.mem_divisors.mpr ⟨⟨_, h.symm⟩, hm⟩
      have hp := Nat.pos_of_mem_divisors hk
      have hq := Nat.div_pos (Nat.divisor_le hk) hp
      refine ⟨a 0, hk, mem_image.mpr ⟨Fin.tail a, (ih _ hq.ne' _).mpr ?_,
        Fin.cons_self_tail a⟩⟩
      rw [← h, Nat.mul_div_cancel_left _ hp]
      rfl

private lemma card_tuples (d m : ℕ) (hm : m ≠ 0) :
    (tuples d m).card = (zeta ^ (d + 1)) m := by
  induction d generalizing m with
  | zero => simp [tuples, zeta_apply_ne hm]
  | succ d ih =>
    rw [tuples, pow_succ, mul_zeta_apply, ← Nat.sum_div_divisors]
    rw [card_biUnion]
    · refine sum_congr rfl fun k hk => ?_
      rw [card_image_of_injective _ (Fin.cons_right_injective _)]
      exact ih _ (Nat.div_pos (Nat.divisor_le hk) (Nat.pos_of_mem_divisors hk)).ne'
    · intro k _ l _ hne
      apply disjoint_left.mpr
      intro a ha hb
      obtain ⟨b, _, rfl⟩ := mem_image.mp ha
      obtain ⟨c, _, hc⟩ := mem_image.mp hb
      exact hne (Fin.cons_inj.mp hc).1.symm

private lemma count_factors (d m : ℕ) (hm : m ≠ 0) :
    orderedFactors (d + 1) m = (zeta ^ (d + 1)) m := by
  have hset : {a : Fin (d + 1) → ℕ | (∀ i, 0 < a i) ∧ (∏ i, a i) = m} =
      (tuples d m : Set (Fin (d + 1) → ℕ)) := by
    ext a
    rw [Set.mem_ofPred_eq, mem_coe, mem_tuples d m hm]
    refine ⟨And.right, fun h => ⟨fun i => ?_, h⟩⟩
    have hne : (∏ j, a j) ≠ 0 := h ▸ hm
    exact Nat.pos_of_ne_zero (prod_ne_zero_iff.mp hne i (mem_univ _))
  rw [orderedFactors, hset, Set.ncard_coe_finset, card_tuples _ _ hm]

/- 在素数幂上，卷积递推化为二项式系数的求和恒等式。 -/
private lemma prime_count (d p e : ℕ) (hp : p.Prime) :
    (zeta ^ (d + 1)) (p ^ e) = (e + d).choose d := by
  induction d generalizing e with
  | zero => simp [zeta_apply_ne (pow_ne_zero e hp.ne_zero)]
  | succ d ih =>
    rw [pow_succ, mul_zeta_apply, Nat.divisors_prime_pow hp, sum_map]
    simp only [Function.Embedding.coeFn_mk, ih]
    exact Nat.sum_range_add_choose e d

private lemma factor_formula (d m : ℕ) (hm : m ≠ 0) :
    orderedFactors (d + 1) m =
      ∏ p ∈ m.primeFactors, (m.factorization p + d).choose d := by
  rw [count_factors d m hm, isMultiplicative_zeta.pow.multiplicative_factorization _ hm]
  exact prod_congr m.support_factorization fun p hp =>
    prime_count d p _ (Nat.prime_of_mem_primeFactors (m.support_factorization ▸ hp))

end OMA.S_oeis_a098530_c2

open OMA.S_oeis_a098530_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a098530_c2.main := by
  constructor
  · exact fun n _ => first_column 4 n
  · intro d n
    exact (first_column (d + 1) n).trans (factor_formula d _ (Nat.succ_ne_zero n))
