import OMAStatements.S_oeis_a366362_c2

namespace OMA.S_oeis_a366362_c2

open Finset

private def reps (n : ℕ) [NeZero n] : (Icc 1 n) ≃ ZMod n where
  toFun x := x.val
  invFun a := ⟨(a - 1).val + 1, mem_Icc.mpr ⟨by omega, (a - 1).val_lt⟩⟩
  left_inv x := by
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp x.property
    apply Subtype.ext
    change ((x.val : ZMod n) - 1).val + 1 = x.val
    rw [← Nat.cast_one (R := ZMod n), ← Nat.cast_sub h₁,
      ZMod.val_natCast_of_lt (by omega)]
    omega
  right_inv a := by
    change (((a - 1).val + 1 : ℕ) : ZMod n) = a
    simp

private theorem gcd_nat (a : ℤ) (n : ℕ) :
    Int.gcd a n = Nat.gcd a.natAbs n := by
  change Nat.gcd a.natAbs (n : ℤ).natAbs = _
  rw [Int.natAbs_natCast]

private theorem diagonal (n : ℕ) [NeZero n] : T n n = a060457 n := by
  unfold T a060457
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (Equiv.prodCongr (reps n) (reps n)) ?_
  rintro ⟨x, y⟩
  change Int.gcd (f (x.val : ℤ) (y.val : ℤ)) n = n ↔
    (y.val : ZMod n) ^ 2 + y.val = (x.val : ZMod n) ^ 3 - (x.val : ZMod n) ^ 2
  rw [gcd_nat, Nat.gcd_eq_right_iff_dvd, ← Int.natCast_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold f
  push_cast
  rw [sub_sub, sub_eq_zero, eq_comm]

private abbrev points (n : ℕ) :=
  {z : ZMod n × ZMod n // z.2 ^ 2 + z.2 = z.1 ^ 3 - z.1 ^ 2}

/- 中国剩余定理在两个坐标上作用，曲线方程恰好逐分量成立。 -/
private noncomputable def localPoints (n : ℕ) (hn : n ≠ 0) :
    points n ≃ ∀ p : n.primeFactors, points (p.val ^ n.factorization p.val) := by
  let e := ZMod.equivPi n hn
  let R := fun p : n.primeFactors => ZMod (p.val ^ n.factorization p.val)
  let split : (ZMod n × ZMod n) ≃ (∀ p, R p × R p) :=
    { toFun := fun z p => (e z.1 p, e z.2 p)
      invFun := fun w => (e.symm (fun p => (w p).1), e.symm (fun p => (w p).2))
      left_inv := by intro z; simp
      right_inv := by intro w; funext p; simp }
  let cond := fun (p : n.primeFactors) (z : R p × R p) =>
    z.2 ^ 2 + z.2 = z.1 ^ 3 - z.1 ^ 2
  refine Equiv.trans ?_ (Equiv.subtypePiEquivPi (p := cond))
  refine Equiv.subtypeEquiv split ?_
  intro z
  rw [← e.injective.eq_iff, map_add, map_sub, map_pow, map_pow, map_pow, funext_iff]
  rfl

private theorem factorization (n : ℕ) (hn : n ≠ 0) :
    a060457 n = ∏ p ∈ n.primeFactors, a060457 (p ^ n.factorization p) := by
  change Nat.card (points n) = _
  rw [Nat.card_congr (localPoints n hn), Nat.card_pi]
  exact prod_attach n.primeFactors (fun p => a060457 (p ^ n.factorization p))

private theorem even_f (x y : ℤ) : 2 ∣ (f x y).natAbs := by
  rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold f
  push_cast
  exact (show ∀ a b : ZMod 2, a ^ 3 - a ^ 2 - b ^ 2 - b = 0 by decide) _ _

/- 令 n = k*m。对每个 p ∣ m 选 u 使 p 不整除 u*(k*u+1)。
通常取 1 即可；若 k ≡ -1，则 p 必为奇素数，可以改取 2。 -/
private theorem choose_unit (k m : ℕ) (hm : m ≠ 0) (h₂ : 2 ∣ m → 2 ∣ k) :
    ∃ u : ℕ, Nat.Coprime (u * (k * u + 1)) m := by
  let a := fun p : ℕ => if p ∣ k + 1 then 2 else 1
  obtain ⟨u, hu⟩ := Nat.chineseRemainderOfFinset a id m.primeFactors
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun _ hp _ hq hne => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne)
  refine ⟨u, ?_⟩
  by_contra h
  obtain ⟨p, hp, hd, hm'⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have he : u ≡ a p [MOD p] := hu p (hp.mem_primeFactors hm' hm)
  have ha := ((he.mul ((he.mul_left k).add_right 1)).dvd_iff (dvd_refl p)).mp hd
  by_cases hk : p ∣ k + 1
  · have hne : p ≠ 2 := by
      rintro rfl
      have := h₂ hm'
      omega
    simp only [a, if_pos hk] at ha
    rcases hp.dvd_mul.mp ha with htwo | hlin
    · exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp htwo)
    · have hsum : p ∣ (k * 2 + 1) + 1 := by
        rw [show k * 2 + 1 + 1 = (k + 1) * 2 by omega]
        exact dvd_mul_of_dvd_left hk _
      apply hp.not_dvd_one
      simpa using Nat.dvd_sub hsum hlin
  · simp [a, hk] at ha

private theorem support (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    T n k ≠ 0 ↔ k ∣ n ∧ (2 ∣ n → 2 ∣ k) := by
  unfold T
  rw [Nat.card_ne_zero]
  constructor
  · rintro ⟨⟨⟨⟨x, y⟩, hxy⟩⟩, _⟩
    rw [gcd_nat] at hxy
    rw [← hxy]
    exact ⟨Nat.gcd_dvd_right _ _, fun h => Nat.dvd_gcd (even_f _ _) h⟩
  · rintro ⟨⟨m, rfl⟩, h₂⟩
    have hm : m ≠ 0 := by rintro rfl; simp at hn
    obtain ⟨u, hu⟩ := choose_unit k m hm (fun h => h₂ (dvd_mul_of_dvd_right h k))
    let : NeZero (k * m) := ⟨by omega⟩
    let y := (reps (k * m)).symm (↑(k * u : ℕ))
    have hy : y.val ≡ k * u [MOD k * m] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp ((reps (k * m)).apply_symm_apply _)
    refine ⟨⟨⟨(⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩⟩, y), ?_⟩⟩, inferInstance⟩
    change Int.gcd (f (↑(1 : ℕ)) (y.val : ℤ)) (↑(k * m : ℕ)) = k
    have hf : f (↑(1 : ℕ)) (y.val : ℤ) = -((↑(y.val * (y.val + 1) : ℕ)) : ℤ) := by
      unfold f
      push_cast
      ring
    rw [hf, gcd_nat, Int.natAbs_neg, Int.natAbs_natCast, (hy.mul (hy.add_right 1)).gcd_eq,
      mul_assoc, Nat.gcd_mul_left, hu.gcd_eq_one, mul_one]

/- 若 n 为偶数，把非零位置中恰含一个因子 2 的 k 送到 k/2，
其余位置保持不动。这正好把这些位置换成 A320111 所计的约数。 -/
private theorem count_row (n : ℕ) (hn : 1 ≤ n) :
    ((Icc 1 n).filter fun k => T n k ≠ 0).card = a320111 n := by
  have hs : (Icc 1 n).filter (fun k => T n k ≠ 0) =
      n.divisors.filter (fun k => 2 ∣ n → 2 ∣ k) := by
    ext k
    simp only [mem_filter, mem_Icc, support n hn, Nat.mem_divisors]
    constructor
    · exact fun h => ⟨⟨h.2.1, by omega⟩, h.2.2⟩
    · rintro ⟨⟨hd, _⟩, he⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, Nat.le_of_dvd hn hd⟩, hd, he⟩
  rw [hs, a320111]
  refine card_bij (fun k _ => if k % 4 = 2 then k / 2 else k) ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk, _⟩ := mem_filter.mp hk
    obtain ⟨hd, hn'⟩ := Nat.mem_divisors.mp hk
    rw [mem_filter, Nat.mem_divisors]
    split
    · exact ⟨⟨dvd_trans (show k / 2 ∣ k from ⟨2, by omega⟩) hd, hn'⟩, by omega⟩
    · exact ⟨⟨hd, hn'⟩, by omega⟩
  · intro k hk l hl h
    have h₁ := (mem_filter.mp hk).2
    have h₂ := (mem_filter.mp hl).2
    have h₃ := (Nat.mem_divisors.mp (mem_filter.mp hk).1).1
    have h₄ := (Nat.mem_divisors.mp (mem_filter.mp hl).1).1
    have hk' : 2 ∣ k → 2 ∣ n := fun h => dvd_trans h h₃
    have hl' : 2 ∣ l → 2 ∣ n := fun h => dvd_trans h h₄
    split_ifs at h <;> omega
  · intro d hd
    obtain ⟨hd, hr⟩ := mem_filter.mp hd
    by_cases h : 2 ∣ n → 2 ∣ d
    · exact ⟨d, mem_filter.mpr ⟨hd, h⟩, if_neg hr⟩
    · push Not at h
      have hcop := Nat.prime_two.coprime_iff_not_dvd.mpr h.2
      obtain ⟨hd, hn'⟩ := Nat.mem_divisors.mp hd
      refine ⟨2 * d, mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨hcop.mul_dvd_of_dvd_of_dvd h.1 hd, hn'⟩, fun _ => by omega⟩, ?_⟩
      split <;> omega

end OMA.S_oeis_a366362_c2

open OMA.S_oeis_a366362_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a366362_c2.main := by
  intro n hn
  have hn' : n ≠ 0 := by omega
  let : NeZero n := ⟨hn'⟩
  exact ⟨diagonal n, (diagonal n).trans (factorization n hn'), support n hn, count_row n hn⟩

