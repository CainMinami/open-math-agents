import OMAStatements.S_oeis_a143700_c2

namespace OMA.S_oeis_a143700_c2

private lemma scan_spec (f : ℕ → ℕ) (j : ℕ) :
    FirstMin (fun m => Odd m ∧ m ≤ 2 * j + 1) f (scan f j) := by
  induction j with
  | zero =>
    rw [scan]
    refine ⟨⟨⟨0, rfl⟩, le_rfl⟩, ?_⟩
    rintro m ⟨⟨i, rfl⟩, hi⟩
    have : i = 0 := by omega
    subst i
    exact ⟨le_rfl, fun _ => le_rfl⟩
  | succ j ih =>
    obtain ⟨⟨hodd, hbound⟩, hbest⟩ := ih
    rw [scan]
    split
    · rename_i h
      refine ⟨⟨⟨j + 1, rfl⟩, le_rfl⟩, ?_⟩
      rintro m ⟨hm, hle⟩
      by_cases he : m = 2 * (j + 1) + 1
      · subst m
        exact ⟨le_rfl, fun _ => le_rfl⟩
      have hprev := hbest m ⟨hm, by rw [Nat.odd_iff] at hm; omega⟩
      have hlt := lt_of_lt_of_le h hprev.1
      exact ⟨hlt.le, fun e => (hlt.ne e).elim⟩
    · rename_i h
      refine ⟨⟨hodd, by omega⟩, ?_⟩
      rintro m ⟨hm, hle⟩
      by_cases he : m = 2 * (j + 1) + 1
      · subst m
        exact ⟨le_of_not_gt h, fun _ => by omega⟩
      exact hbest m ⟨hm, by rw [Nat.odd_iff] at hm; omega⟩

private lemma rad_mul {x y : ℕ} (h : Nat.Coprime x y) :
    rad (x * y) = rad x * rad y := by
  unfold rad
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

private lemma split_coprime {n m : ℕ} (hm : Odd m) (hlt : m < 2 ^ n) :
    Nat.Coprime m (2 ^ n - m) :=
  (Nat.coprime_sub_self_right hlt.le).mpr ((Nat.coprime_two_right.mpr hm).pow_right n)

private lemma odd_complement {n m : ℕ} (hn : 0 < n) (hm : Odd m) (hlt : m < 2 ^ n) :
    Odd (2 ^ n - m) := by
  rw [← Nat.coprime_two_left, ← Nat.coprime_pow_left_iff hn,
    Nat.coprime_self_sub_right hlt.le]
  exact (Nat.coprime_two_left.mpr hm).pow_left n

private lemma rad_triple {n m : ℕ} (hn : 0 < n) (hm : Odd m) (hlt : m < 2 ^ n) :
    rad (2 ^ n * (m * (2 ^ n - m))) = 2 * rad (m * (2 ^ n - m)) := by
  have h : Nat.Coprime (2 ^ n) m := (Nat.coprime_two_left.mpr hm).pow_left n
  have hc := (Nat.coprime_self_sub_right hlt.le).mpr h
  have htwo : rad (2 ^ n) = 2 := by
    rw [rad, Nat.primeFactors_prime_pow hn.ne' Nat.prime_two, Finset.prod_singleton]
    rfl
  rw [rad_mul (Nat.coprime_mul_iff_right.mpr ⟨h, hc⟩), htwo]

end OMA.S_oeis_a143700_c2

open OMA.S_oeis_a143700_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a143700_c2.main := by
  intro n hn
  have htwo : 2 ≤ 2 ^ n := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hs : FirstMin (fun m => Odd m ∧ m ≤ 2 * ((2 ^ n - 2) / 4) + 1)
      (fun m => rad m * rad (2 ^ n - m)) (a n) := scan_spec _ _
  obtain ⟨⟨hao, hab⟩, hmin⟩ := hs
  have hap : 0 < a n := by have := Nat.odd_iff.mp hao; omega
  have hal : a n < 2 ^ n := by omega
  have hah : a n ≤ 2 ^ n - a n := by omega
  have hac := split_coprime hao hal
  -- 在较小的一半中，两个因子的素因子集合不相交。
  have half : ∀ m : ℕ, Odd m → m ≤ 2 ^ n - m →
      rad (a n * (2 ^ n - a n)) ≤ rad (m * (2 ^ n - m)) ∧
      (rad (a n * (2 ^ n - a n)) = rad (m * (2 ^ n - m)) → a n ≤ m) := by
    intro m hm hle
    have hpos : 0 < m := by have := Nat.odd_iff.mp hm; omega
    have hlt : m < 2 ^ n := by omega
    rw [rad_mul hac, rad_mul (split_coprime hm hlt)]
    exact hmin m ⟨hm, by rw [Nat.odd_iff] at hm; omega⟩
  -- 较大一半的每个候选数都有分数相同且更小的镜像。
  have full : FirstMin (fun m => 0 < m ∧ m < 2 ^ n ∧ Odd m)
      (fun m => rad (m * (2 ^ n - m))) (a n) := by
    refine ⟨⟨hap, hal, hao⟩, ?_⟩
    rintro m ⟨_, hlt, hm⟩
    by_cases hle : m ≤ 2 ^ n - m
    · exact half m hm hle
    have hr := half (2 ^ n - m) (odd_complement hn hm hlt) (by omega)
    rw [Nat.sub_sub_self hlt.le, mul_comm (2 ^ n - m) m] at hr
    exact ⟨hr.1, fun e => (hr.2 e).trans (by omega)⟩
  refine ⟨full, ⟨⟨hao, hah, by omega⟩, ?_⟩, ?_⟩
  · rintro m ⟨hm, hle, hlt⟩
    have hm' : m < 2 ^ n := by omega
    dsimp only
    rw [rad_triple hn hao hal, rad_triple hn hm hm']
    obtain ⟨h, htie⟩ := half m hm hle
    exact ⟨Nat.mul_le_mul_left 2 h, fun e => htie (by omega)⟩
  · intro ε K hε hK
    constructor
    · intro h
      have hbest := h (a n) (2 ^ n - a n) hap (by omega) hac (by omega)
      rw [rad_triple hn hao hal, Nat.cast_mul, Nat.cast_ofNat] at hbest
      exact hbest
    · intro h x y hx hy hxy hsum
      have hxo : Odd x := by
        rw [← Nat.coprime_two_right, ← Nat.coprime_pow_right_iff hn,
          ← hsum, Nat.coprime_self_add_right]
        exact hxy
      have hxl : x < 2 ^ n := by omega
      have hrad := (full.2 x ⟨hx, hxl, hxo⟩).1
      rw [show y = 2 ^ n - x by omega, rad_triple hn hxo hxl, Nat.cast_mul, Nat.cast_ofNat]
      apply h.trans
      apply mul_le_mul_of_nonneg_left _ hK.le
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrad) (by norm_num)
