import OMAStatements.S_mo_130316_c2

open Nat Finset Filter Topology OMA.S_mo_130316_c2

namespace SparseDifferences

private lemma represented {n : ℕ} (h : f n ≠ 0) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 3 ^ a = 2 ^ b + n := by
  obtain ⟨⟨a, b⟩, hp⟩ := Set.encard_ne_zero.mp h
  exact ⟨a, b, hp⟩

private lemma multiplePeriod {x t m u : ℕ}
    (h : x ^ t ≡ 1 [MOD m]) (d : t ∣ u) : x ^ u ≡ 1 [MOD m] := by
  obtain ⟨v, rfl⟩ := d
  rw [pow_mul]
  simpa only [one_pow] using h.pow v

/- 在 Fᵢ 上 2 的阶为 2^(i+1)。因此三个相邻模数的 Euler 函数值
   都含有公因子 2^k，构造 3 的公共周期时只需保留一次这个因子。 -/
private lemma localPeriods (k i : ℕ) (hi : 0 < i) (lo : k ≤ i) (up : i ≤ k + 2) :
    ∃ u : ℕ, 0 < u ∧ 2 ^ k * u ≤ fermatNumber i ∧
      3 ^ (2 ^ k * u) ≡ 1 [MOD fermatNumber i] ∧
      2 ^ (2 ^ (k + 3)) ≡ 1 [MOD fermatNumber i] := by
  let _ : Fact (2 < fermatNumber i) := ⟨two_lt_fermatNumber i⟩
  have neg : (2 : ZMod (fermatNumber i)) ^ (2 ^ i) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2 ^ (2 ^ i) + 1) (fermatNumber i)).mpr
      (dvd_refl _)
  have per : (2 : ZMod (fermatNumber i)) ^ (2 ^ (i+1)) = 1 := by
    rw [pow_succ, pow_mul, neg, neg_one_sq]
  have ord : orderOf (2 : ZMod (fermatNumber i)) = 2 ^ (i+1) := by
    apply orderOf_eq_prime_pow _ per
    rw [neg]
    exact ZMod.neg_one_ne_one
  have c2 : Coprime 2 (fermatNumber i) := coprime_two_left.mpr (odd_fermatNumber i)
  have c3 : Coprime 3 (fermatNumber i) :=
    coprime_fermatNumber_fermatNumber (show 0 ≠ i by omega)
  have d : 2 ^ k ∣ totient (fermatNumber i) := by
    refine (pow_dvd_pow 2 (show k ≤ i+1 by omega)).trans ?_
    rw [← ord, orderOf_dvd_iff_pow_eq_one]
    have h := Nat.ModEq.pow_totient c2
    rw [← ZMod.natCast_eq_natCast_iff] at h
    push_cast at h
    exact h
  obtain ⟨u, hu⟩ := d
  have pos := Nat.totient_pos.mpr (show 0 < fermatNumber i from
    lt_trans (by decide : 0 < 2) (two_lt_fermatNumber i))
  rw [hu] at pos
  refine ⟨u, pos_of_mul_pos_right pos (Nat.zero_le _), ?_, ?_, ?_⟩
  · rw [← hu]
    exact totient_le _
  · rw [← hu]
    exact Nat.ModEq.pow_totient c3
  · refine multiplePeriod (t := 2 ^ (i+1)) ?_ (pow_dvd_pow 2 (by omega))
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact per

private lemma combine {p q r x : ℕ} (a : Coprime p q) (b : Coprime p r)
    (c : Coprime q r) (hp : x ≡ 1 [MOD p]) (hq : x ≡ 1 [MOD q])
    (hr : x ≡ 1 [MOD r]) : x ≡ 1 [MOD p * q * r] :=
  (Nat.modEq_and_modEq_iff_modEq_mul (b.mul_left c)).mp
    ⟨(Nat.modEq_and_modEq_iff_modEq_mul a).mp ⟨hp, hq⟩, hr⟩

private lemma sparsePeriods (L : ℕ) :
    ∃ M A B : ℕ, 0 < M ∧ 0 < A ∧ 0 < B ∧
      2 * L * (A * B) ≤ M ∧ 3 ^ A ≡ 1 [MOD M] ∧ 2 ^ B ≡ 1 [MOD M] := by
  let k := 16 * L + 1
  have hk : 0 < k := Nat.succ_pos _
  have large : 16 * L ≤ 2 ^ k := le_trans (Nat.le_succ _) (k.lt_two_pow_self.le)
  obtain ⟨u, hu, lu, au, bu⟩ := localPeriods k k hk le_rfl (by omega)
  obtain ⟨v, hv, lv, av, bv⟩ := localPeriods k (k+1) (by omega) (by omega) (by omega)
  obtain ⟨w, hw, lw, aw, bw⟩ := localPeriods k (k+2) (by omega) (by omega) le_rfl
  have c₁ := coprime_fermatNumber_fermatNumber (show k ≠ k+1 by omega)
  have c₂ := coprime_fermatNumber_fermatNumber (show k ≠ k+2 by omega)
  have c₃ := coprime_fermatNumber_fermatNumber (show k+1 ≠ k+2 by omega)
  refine ⟨fermatNumber k * fermatNumber (k+1) * fermatNumber (k+2),
    2 ^ k * u * v * w, 2 ^ (k+3), ?_, by positivity, by positivity, ?_, ?_,
    combine c₁ c₂ c₃ bu bv bw⟩
  · exact Nat.mul_pos (Nat.mul_pos (lt_of_lt_of_le (by positivity) lu)
      (lt_of_lt_of_le (by positivity) lv)) (lt_of_lt_of_le (by positivity) lw)
  · calc
      _ = (16 * L) * ((2 ^ k)^2 * u * v * w) := by rw [pow_add]; ring
      _ ≤ 2 ^ k * ((2 ^ k)^2 * u * v * w) := Nat.mul_le_mul_right _ large
      _ = (2 ^ k * u) * (2 ^ k * v) * (2 ^ k * w) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul lu lv) lw
  · apply combine c₁ c₂ c₃
    · exact multiplePeriod au ⟨v * w, by ring⟩
    · exact multiplePeriod av ⟨u * w, by ring⟩
    · exact multiplePeriod aw ⟨u * v, by ring⟩

private lemma reducePower {x t m : ℕ} (h : x ^ t ≡ 1 [MOD m]) (a : ℕ) :
    (x : ZMod m) ^ (a % t) = (x : ZMod m) ^ a := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one] at h
  calc
    _ = (x : ZMod m) ^ (a % t + t * (a / t)) := by
      rw [pow_add, pow_mul, h, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

private noncomputable def hits (N : ℕ) :=
  (Finset.Icc 1 N).filter fun n => f n ≠ 0

/- 每个正差都由商和两个化简后的指数确定。只对可表示的数计数，
   因而不需要先假设每个数的表示次数有限。 -/
private lemma countHits {M A B : ℕ} (ha : 0 < A) (hb : 0 < B)
    (pa : 3 ^ A ≡ 1 [MOD M]) (pb : 2 ^ B ≡ 1 [MOD M]) (N : ℕ) :
    (hits N).card ≤ (N / M + 1) * (A * B) := by
  let box := range (N / M + 1) ×ˢ (range A ×ˢ range B)
  let g : ℕ × ℕ × ℕ → ℕ := fun t =>
    M * t.1 + ((3 : ZMod M) ^ t.2.1 - 2 ^ t.2.2).val
  suffices h : (hits N).card ≤ box.card by simpa [box] using h
  apply Finset.card_le_card_of_surjOn g
  intro n hn
  obtain ⟨hn', hnz⟩ := Finset.mem_filter.mp hn
  obtain ⟨a, b, _, _, eq⟩ := represented hnz
  refine ⟨(n / M, a % A, b % B), ?_, ?_⟩
  · exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Finset.mem_Icc.mp hn').2)),
      mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ ha), mem_range.mpr (Nat.mod_lt _ hb)⟩⟩
  · have ea := reducePower pa a
    have eb := reducePower pb b
    have ec := congrArg (fun t : ℕ => (t : ZMod M)) eq
    push_cast at ea eb ec
    change M * (n / M) + ((3 : ZMod M) ^ (a % A) - 2 ^ (b % B)).val = n
    rw [ea, eb, ec, add_sub_cancel_left, ZMod.val_natCast, Nat.div_add_mod]

private lemma sparse (L : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ N ≥ M, L * (hits N).card ≤ N := by
  obtain ⟨M, A, B, hm, ha, hb, bound, pa, pb⟩ := sparsePeriods L
  refine ⟨M, hm, fun N hN => ?_⟩
  have hd : 1 ≤ N / M := (Nat.le_div_iff_mul_le hm).mpr (by simpa using hN)
  calc
    _ ≤ L * ((N / M + 1) * (A * B)) := Nat.mul_le_mul_left _ (countHits ha hb pa pb N)
    _ ≤ L * ((2 * (N / M)) * (A * B)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = N / M * (2 * L * (A * B)) := by ring
    _ ≤ N / M * M := Nat.mul_le_mul_left _ bound
    _ ≤ N := Nat.div_mul_le_self _ _

private lemma density :
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter fun n => f n = 0).card : ℝ) / (N : ℝ))
      atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨L, hl⟩ := exists_nat_gt (1 / ε)
  obtain ⟨M, hm, bound⟩ := sparse L
  refine ⟨M, fun N hn => ?_⟩
  have np : (0 : ℝ) < N := by exact_mod_cast hm.trans_le hn
  have lp : (0 : ℝ) < L := lt_trans (by positivity) hl
  have small : ((hits N).card : ℝ) / N < ε := by
    calc
      _ ≤ 1 / (L : ℝ) := by
        rw [div_le_div_iff₀ np lp, one_mul, mul_comm]
        exact_mod_cast bound N hn
      _ < ε := (div_lt_iff₀ lp).mpr (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hl)
  let Z := ((Finset.Icc 1 N).filter fun n => f n = 0).card
  have parts : Z + (hits N).card = N := by
    simpa [Z, hits, Nat.card_Icc] using
      (Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N) (fun n => f n = 0))
  have split : (Z : ℝ) + (hits N).card = N := by exact_mod_cast parts
  change dist ((Z : ℝ) / N) 1 < ε
  rw [Real.dist_eq, abs_sub_comm, show 1 - (Z : ℝ) / N = ((hits N).card : ℝ) / N by
    field_simp
    linarith, abs_of_nonneg (by positivity)]
  exact small

private lemma zeroRuns (L R : ℕ) :
    ∃ s : ℕ, R < s ∧ ∀ i : ℕ, i < L → f (s + i) = 0 := by
  by_contra! bad
  obtain ⟨M, hm, bound⟩ := sparse (L + 2)
  let T := M + R
  have ht : 0 < T := by unfold T; omega
  have hT : M ≤ T := Nat.le_add_right _ _
  have hr : R ≤ T := Nat.le_add_left _ _
  have h : ∀ j : ℕ, ∃ i : ℕ, i < L ∧ f (R + 1 + j * L + i) ≠ 0 :=
    fun j => bad (R + 1 + j * L) (by omega)
  choose i hi hn using h
  let g (j : ℕ) := R + 1 + j * L + i j
  have inc : StrictMono g := by
    intro a b hab
    have hab' := Nat.mul_le_mul_right L (show a + 1 ≤ b from hab)
    rw [Nat.add_mul, one_mul] at hab'
    unfold g
    have := hi a
    omega
  have lower : T ≤ (hits ((L + 1) * T)).card := by
    apply le_trans (Finset.card_range T).symm.le
    apply Finset.card_le_card_of_injOn g _ inc.injective.injOn
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hn j⟩
    · unfold g; omega
    · have hj' := Nat.mul_le_mul_right L (show j + 1 ≤ T from Finset.mem_range.mp hj)
      rw [Nat.add_mul, one_mul, mul_comm T] at hj'
      rw [Nat.add_mul, one_mul]
      unfold g
      have := hi j
      omega
  have upper := bound ((L + 1) * T) (hT.trans (Nat.le_mul_of_pos_left _ (by omega)))
  have contra := (Nat.mul_le_mul_left (L + 2) lower).trans upper
  exact (show L + 1 < L + 2 by omega).not_ge (Nat.le_of_mul_le_mul_right contra ht)

private lemma oddHit {n : ℕ} (h : f n ≠ 0) : n % 2 = 1 := by
  obtain ⟨a, b, _, hb, e⟩ := represented h
  have h₃ := Nat.odd_iff.mp (Odd.pow (n := a) (show Odd (3 : ℕ) from ⟨1, rfl⟩))
  have h₂ : 2 ^ b % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ hb.ne')
  rw [e, Nat.add_mod, h₂, zero_add, Nat.mod_mod] at h₃
  exact h₃

end SparseDifferences

open SparseDifferences

theorem OMA.solution : type_of% @OMA.S_mo_130316_c2.main := by
  refine ⟨density, zeroRuns, ?_⟩
  rintro n _ ⟨h, h'⟩
  have a := oddHit (n := n) (by rw [h]; exact one_ne_zero)
  have b := oddHit (n := n+1) (by rw [h']; exact one_ne_zero)
  omega

