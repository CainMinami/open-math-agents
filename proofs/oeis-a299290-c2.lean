import OMAStatements.S_oeis_a299290_c2

namespace OMA.P_oeis_a299290_c2

open OMA.S_oeis_a299290_c2

/-! ### Part 1: Closed forms, recurrences, and generating functions for `shell` and `a` -/

private lemma interiorLayers_eq (r m : ℕ) :
    interiorLayers r m = (4 * (r : ℚ) - (m : ℚ) - 1) * (m : ℚ) := by
  induction m with
  | zero => simp [interiorLayers]
  | succ m ih =>
    unfold interiorLayers at ih ⊢
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

private lemma shell_closed (r : ℕ) (hr : 1 ≤ r) :
    shell r = if Even r then (13 * (r : ℚ) ^ 2 + 4) / 2 else (13 * (r : ℚ) ^ 2 + 3) / 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  rw [shell, interiorLayers_eq]
  rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hEv : Even (n + 1) := ⟨m, hm⟩
    have h1 : (n + 1) / 2 = m := by omega
    have h2 : (n + 2) / 2 = m := by omega
    have hnr : (n : ℚ) + 1 = 2 * (m : ℚ) := by exact_mod_cast (by omega : n + 1 = 2 * m)
    · have hnr' : (n : ℚ) = 2 * (m : ℚ) - 1 := by linarith
      rw [if_pos hEv, h1, h2]
      push_cast
      rw [hnr']; ring
  · have hOd : ¬ Even (n + 1) := by rintro ⟨t, ht⟩; omega
    have h1 : (n + 1) / 2 = m := by omega
    have h2 : (n + 2) / 2 = m + 1 := by omega
    have hnr : (n : ℚ) + 1 = 2 * (m : ℚ) + 1 := by exact_mod_cast hm
    have hnr' : (n : ℚ) = 2 * (m : ℚ) := by linarith
    rw [if_neg hOd, h1, h2]
    push_cast
    rw [hnr']; ring

private lemma a_even_odd (n : ℕ) :
    (Even n → a n = (12 + 34 * (n : ℚ) + 39 * (n : ℚ) ^ 2 + 26 * (n : ℚ) ^ 3) / 12) ∧
    (Odd n → a n = (9 + 34 * (n : ℚ) + 39 * (n : ℚ) ^ 2 + 26 * (n : ℚ) ^ 3) / 12) := by
  induction n with
  | zero =>
    constructor
    · intro _; norm_num [a, shell]
    · intro h; rcases h with ⟨k, hk⟩; omega
  | succ k ih =>
    have hstep : a (k + 1) = a k + shell (k + 1) := by
      unfold a; rw [Finset.sum_range_succ]
    rw [hstep, shell_closed (k + 1) (by omega)]
    constructor
    · intro hEv
      have hOd : Odd k := by rcases hEv with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
      rw [ih.2 hOd, if_pos hEv]; push_cast; ring
    · intro hOd
      have hEv : Even k := by rcases hOd with ⟨m, hm⟩; exact ⟨m, by omega⟩
      have hNEv : ¬ Even (k + 1) := by rcases hOd with ⟨m, hm⟩; rintro ⟨t, ht⟩; omega
      rw [ih.1 hEv, if_neg hNEv]; push_cast; ring

private lemma a_even (n : ℕ) (h : Even n) :
    a n = (12 + 34 * (n : ℚ) + 39 * (n : ℚ) ^ 2 + 26 * (n : ℚ) ^ 3) / 12 :=
  (a_even_odd n).1 h

private lemma a_odd (n : ℕ) (h : Odd n) :
    a n = (9 + 34 * (n : ℚ) + 39 * (n : ℚ) ^ 2 + 26 * (n : ℚ) ^ 3) / 12 :=
  (a_even_odd n).2 h

private lemma a_rec (n : ℕ) (hn : 4 < n) :
    a n = 3 * a (n - 1) - 2 * a (n - 2) - 2 * a (n - 3) + 3 * a (n - 4) - a (n - 5) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  simp only [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega,
    show k + 5 - 3 = k + 2 by omega, show k + 5 - 4 = k + 1 by omega,
    show k + 5 - 5 = k by omega]
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [a_odd (k + 5) ⟨m + 2, by omega⟩, a_even (k + 4) ⟨m + 2, by omega⟩,
      a_odd (k + 3) ⟨m + 1, by omega⟩, a_even (k + 2) ⟨m + 1, by omega⟩,
      a_odd (k + 1) ⟨m, by omega⟩, a_even k ⟨m, hm⟩]
    push_cast; ring
  · rw [a_even (k + 5) ⟨m + 3, by omega⟩, a_odd (k + 4) ⟨m + 2, by omega⟩,
      a_even (k + 3) ⟨m + 2, by omega⟩, a_odd (k + 2) ⟨m + 1, by omega⟩,
      a_even (k + 1) ⟨m + 1, by omega⟩, a_odd k ⟨m, hm⟩]
    push_cast; ring

private lemma coeff_ofNat_Xpow (c : ℕ) [c.AtLeastTwo] (k n : ℕ) :
    PowerSeries.coeff n ((OfNat.ofNat c : PowerSeries ℚ) * PowerSeries.X ^ k) =
      if n = k then (OfNat.ofNat c : ℚ) else 0 := by
  rw [show (OfNat.ofNat c : PowerSeries ℚ) = PowerSeries.C (OfNat.ofNat c : ℚ) from
    (map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) c).symm,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> ring

private lemma coeff_ofNat_mul (c : ℕ) [c.AtLeastTwo] (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n ((OfNat.ofNat c : PowerSeries ℚ) * f) =
      (OfNat.ofNat c : ℚ) * PowerSeries.coeff n f := by
  rw [show (OfNat.ofNat c : PowerSeries ℚ) = PowerSeries.C (OfNat.ofNat c : ℚ) from
    (map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) c).symm, PowerSeries.coeff_C_mul]

private lemma a_gf :
    let X : PowerSeries ℚ := PowerSeries.X
    PowerSeries.mk a * ((1 - X) ^ 4 * (1 + X)) = 1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4 := by
  intro X
  have hl : PowerSeries.mk a * ((1 - X) ^ 4 * (1 + X)) =
      PowerSeries.mk a - 3 * (X ^ 1 * PowerSeries.mk a) + 2 * (X ^ 2 * PowerSeries.mk a) +
        2 * (X ^ 3 * PowerSeries.mk a) - 3 * (X ^ 4 * PowerSeries.mk a) +
        X ^ 5 * PowerSeries.mk a := by ring
  rw [hl]
  ext n
  have hX : ∀ k, PowerSeries.coeff n (X ^ k * PowerSeries.mk a) =
      if k ≤ n then a (n - k) else 0 := fun k => by
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp [PowerSeries.coeff_mk]
  have hR : PowerSeries.coeff n (1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4) =
      (if n = 0 then 1 else 0) + (if n = 1 then 6 else 0) +
        (if n = 2 then 12 else 0) + (if n = 3 then 6 else 0) + (if n = 4 then 1 else 0) := by
    simp only [map_add, PowerSeries.coeff_one,
      show (6 : PowerSeries ℚ) * X = 6 * X ^ 1 by ring]
    rw [coeff_ofNat_Xpow, coeff_ofNat_Xpow, coeff_ofNat_Xpow, PowerSeries.coeff_X_pow]
  rw [hR]
  simp only [map_add, map_sub]
  rw [coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul, coeff_ofNat_mul]
  simp only [hX, PowerSeries.coeff_mk]
  match n with
  | 0 => norm_num [a, shell, interiorLayers]
  | 1 => norm_num [a, shell, interiorLayers, Finset.sum_range_succ]
  | 2 => norm_num [a, shell, interiorLayers, Finset.sum_range_succ]
  | 3 => norm_num [a, shell, interiorLayers, Finset.sum_range_succ]
  | 4 => norm_num [a, shell, interiorLayers, Finset.sum_range_succ]
  | k + 5 =>
    have h := a_rec (k + 5) (by omega)
    simp only [if_pos (by omega : 1 ≤ k + 5), if_pos (by omega : 2 ≤ k + 5),
      if_pos (by omega : 3 ≤ k + 5), if_pos (by omega : 4 ≤ k + 5),
      if_pos (by omega : 5 ≤ k + 5),
      show ¬(k + 5 = 0) by omega, show ¬(k + 5 = 1) by omega,
      show ¬(k + 5 = 2) by omega, show ¬(k + 5 = 3) by omega, show ¬(k + 5 = 4) by omega,
      ↓reduceIte]
    linarith

private lemma shell_gf :
    let X : PowerSeries ℚ := PowerSeries.X
    PowerSeries.mk shell * ((1 - X) ^ 3 * (1 + X)) = 1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4 := by
  intro X
  have hlink : PowerSeries.mk a * (1 - X) = PowerSeries.mk shell := by
    ext n
    rw [mul_sub, mul_one, map_sub, mul_comm (PowerSeries.mk a) X,
      show X = X ^ 1 by rw [pow_one], PowerSeries.coeff_X_pow_mul']
    cases n with
    | zero => simp [a, PowerSeries.coeff_mk]
    | succ k => simp [a, Finset.sum_range_succ, PowerSeries.coeff_mk]
  calc PowerSeries.mk shell * ((1 - X) ^ 3 * (1 + X))
      = PowerSeries.mk a * ((1 - X) ^ 4 * (1 + X)) := by rw [← hlink]; ring
    _ = 1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4 := a_gf

/-! ### Part 2: Isomorphism of `tsiGraph` with alternating prism slabs -/

private abbrev SlabV : Type := ℤ × ℤ × ℤ

private def slabAdj (p q : SlabV) : Prop :=
  (p.2.2 = q.2.2 ∧
    ((q.1 = p.1 + 1 ∧ q.2.1 = p.2.1) ∨
     (q.1 = p.1 - 1 ∧ q.2.1 = p.2.1) ∨
     (q.1 = p.1 ∧ q.2.1 = p.2.1 + 1) ∨
     (q.1 = p.1 ∧ q.2.1 = p.2.1 - 1))) ∨
  (p.2.2 % 2 = 0 ∧
    ((q.2.2 = p.2.2 + 1 ∧ ((q.1 = p.1 ∧ q.2.1 = p.2.1) ∨ (q.1 = p.1 + 1 ∧ q.2.1 = p.2.1))) ∨
     (q.2.2 = p.2.2 - 1 ∧ ((q.1 = p.1 ∧ q.2.1 = p.2.1) ∨ (q.1 = p.1 ∧ q.2.1 = p.2.1 - 1))))) ∨
  (p.2.2 % 2 = 1 ∧
    ((q.2.2 = p.2.2 + 1 ∧ ((q.1 = p.1 ∧ q.2.1 = p.2.1) ∨ (q.1 = p.1 ∧ q.2.1 = p.2.1 + 1))) ∨
     (q.2.2 = p.2.2 - 1 ∧ ((q.1 = p.1 ∧ q.2.1 = p.2.1) ∨ (q.1 = p.1 - 1 ∧ q.2.1 = p.2.1)))))

private def slabGraph : SimpleGraph SlabV where
  Adj := slabAdj
  symm := ⟨by
    rintro ⟨u1, v1, w1⟩ ⟨u2, v2, w2⟩ h
    unfold slabAdj at h ⊢
    dsimp only at h ⊢
    rcases h with ⟨hw, hxy⟩ | ⟨hp, h⟩ | ⟨hp, h⟩
    · left; refine ⟨hw.symm, ?_⟩; omega
    · right; right; omega
    · right; left; omega⟩
  loopless := ⟨by
    rintro ⟨u, v, w⟩ h
    unfold slabAdj at h
    dsimp only at h
    omega⟩

private def toSlab : TsiV → SlabV
  | (t, x, y, z) => (-x, y, -2 * z + (t.val : ℤ))

private def fromSlab : SlabV → TsiV
  | (u, v, w) => (⟨(w % 2).toNat, by omega⟩, -u, v, -(w / 2))

private def slabIso : tsiGraph ≃g slabGraph where
  toFun := toSlab
  invFun := fromSlab
  left_inv := by
    rintro ⟨⟨t, ht⟩, x, y, z⟩
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    · simp only [toSlab, fromSlab, Prod.mk.injEq, Fin.ext_iff]
      exact ⟨by change ((-2 * z + (0 : ℤ)) % 2).toNat = 0; omega,
             by omega, trivial, by change -((-2 * z + (0 : ℤ)) / 2) = z; omega⟩
    · simp only [toSlab, fromSlab, Prod.mk.injEq, Fin.ext_iff]
      exact ⟨by change ((-2 * z + (1 : ℤ)) % 2).toNat = 1; omega,
             by omega, trivial, by change -((-2 * z + (1 : ℤ)) / 2) = z; omega⟩
  right_inv := by
    rintro ⟨u, v, w⟩
    simp only [toSlab, fromSlab, Prod.mk.injEq]
    exact ⟨by omega, trivial, by omega⟩
  map_rel_iff' := by
    rintro ⟨⟨t1, ht1⟩, x1, y1, z1⟩ ⟨⟨t2, ht2⟩, x2, y2, z2⟩
    have h1 : t1 = 0 ∨ t1 = 1 := by omega
    have h2 : t2 = 0 ∨ t2 = 1 := by omega
    change slabAdj (toSlab (⟨t1, ht1⟩, x1, y1, z1)) (toSlab (⟨t2, ht2⟩, x2, y2, z2)) ↔
      tsiAdj (⟨t1, ht1⟩, x1, y1, z1) (⟨t2, ht2⟩, x2, y2, z2)
    unfold slabAdj tsiAdj toSlab
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Nat.cast_zero, add_zero,
        show ¬((0 : ℤ) = 1) by omega, show ¬((0 : ℕ) = 1) by omega,
        show (-2 * z1) % 2 = 0 by omega,
        show ¬(-2 * z2 = -2 * z1 + 1) by omega, show ¬(-2 * z2 = -2 * z1 - 1) by omega,
        true_and, false_and, or_false]
      constructor
      · rintro ⟨hz, h⟩
        refine ⟨by omega, ?_⟩
        rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> omega
      · rintro ⟨hz, h⟩
        refine ⟨by omega, ?_⟩
        rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> omega
    · simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero,
        show ¬((0 : ℤ) = 1) by omega,
        show ¬((0 : ℕ) = 1) by omega, show ¬((1 : ℕ) = 0) by omega,
        show (-2 * z1) % 2 = 0 by omega, show ¬(-2 * z1 = -2 * z2 + 1) by omega,
        true_and, false_and, or_false, false_or]
      constructor
      · rintro (⟨hz, (⟨a, b⟩ | ⟨a, b⟩)⟩ | ⟨hz, (⟨a, b⟩ | ⟨a, b⟩)⟩)
        · right; right; left; exact ⟨by omega, by omega, by omega⟩
        · left; exact ⟨by omega, by omega, by omega⟩
        · right; right; right; exact ⟨by omega, by omega, by omega⟩
        · right; left; exact ⟨by omega, by omega, by omega⟩
      · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩)
        · left; exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
        · right; exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
        · left; exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
        · right; exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
    · simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero,
        show ¬((1 : ℤ) = 0) by omega,
        show ¬((0 : ℕ) = 1) by omega, show ¬((1 : ℕ) = 0) by omega,
        show (-2 * z1 + 1) % 2 = 1 by omega, show ¬(-2 * z1 + 1 = -2 * z2) by omega,
        true_and, false_and, false_or]
      constructor
      · rintro (⟨hz, (⟨a, b⟩ | ⟨a, b⟩)⟩ | ⟨hz, (⟨a, b⟩ | ⟨a, b⟩)⟩)
        · right; right; right; exact ⟨by omega, by omega, by omega⟩
        · right; left; exact ⟨by omega, by omega, by omega⟩
        · right; right; left; exact ⟨by omega, by omega, by omega⟩
        · left; exact ⟨by omega, by omega, by omega⟩
      · rintro (⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩)
        · right; exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
        · left; exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
        · right; exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
        · left; exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
    · simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Nat.cast_one,
        show ¬((1 : ℤ) = 0) by omega, show ¬((1 : ℕ) = 0) by omega,
        show (-2 * z1 + 1) % 2 = 1 by omega,
        show ¬(-2 * z2 + 1 = -2 * z1 + 1 + 1) by omega,
        show ¬(-2 * z2 + 1 = -2 * z1 + 1 - 1) by omega,
        true_and, false_and, or_false]
      constructor
      · rintro ⟨hz, h⟩
        refine ⟨by omega, ?_⟩
        rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> omega
      · rintro ⟨hz, h⟩
        refine ⟨by omega, ?_⟩
        rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> omega

/-! ### Part 3: Vertex-transitivity and 8-regularity -/

private def transAut (x0 y0 z0 : ℤ) : tsiGraph ≃g tsiGraph where
  toFun v := (v.1, v.2.1 + x0, v.2.2.1 + y0, v.2.2.2 + z0)
  invFun v := (v.1, v.2.1 - x0, v.2.2.1 - y0, v.2.2.2 - z0)
  left_inv := by rintro ⟨t, x, y, z⟩; simp
  right_inv := by rintro ⟨t, x, y, z⟩; simp
  map_rel_iff' := by
    rintro ⟨t1, x1, y1, z1⟩ ⟨t2, x2, y2, z2⟩
    change tsiAdj (t1, x1 + x0, y1 + y0, z1 + z0) (t2, x2 + x0, y2 + y0, z2 + z0) ↔
      tsiAdj (t1, x1, y1, z1) (t2, x2, y2, z2)
    unfold tsiAdj; dsimp only
    constructor
    · rintro (⟨ht, hz, h⟩ | ⟨h0, h1, h⟩ | ⟨h1, h0, h⟩)
      · left; exact ⟨ht, by omega, by omega⟩
      · right; left; exact ⟨h0, h1, by omega⟩
      · right; right; exact ⟨h1, h0, by omega⟩
    · rintro (⟨ht, hz, h⟩ | ⟨h0, h1, h⟩ | ⟨h1, h0, h⟩)
      · left; exact ⟨ht, by omega, by omega⟩
      · right; left; exact ⟨h0, h1, by omega⟩
      · right; right; exact ⟨h1, h0, by omega⟩

private def flipAut : tsiGraph ≃g tsiGraph where
  toFun v := (⟨1 - v.1.val, by omega⟩, -v.2.1, -v.2.2.1, -v.2.2.2)
  invFun v := (⟨1 - v.1.val, by omega⟩, -v.2.1, -v.2.2.1, -v.2.2.2)
  left_inv := by rintro ⟨⟨t, ht⟩, x, y, z⟩; simp [Fin.ext_iff]; omega
  right_inv := by rintro ⟨⟨t, ht⟩, x, y, z⟩; simp [Fin.ext_iff]; omega
  map_rel_iff' := by
    rintro ⟨⟨t1, ht1⟩, x1, y1, z1⟩ ⟨⟨t2, ht2⟩, x2, y2, z2⟩
    have h1 : t1 = 0 ∨ t1 = 1 := by omega
    have h2 : t2 = 0 ∨ t2 = 1 := by omega
    change tsiAdj (⟨1 - t1, by omega⟩, -x1, -y1, -z1) (⟨1 - t2, by omega⟩, -x2, -y2, -z2) ↔
      tsiAdj (⟨t1, ht1⟩, x1, y1, z1) (⟨t2, ht2⟩, x2, y2, z2)
    unfold tsiAdj
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, show ¬((0 : ℕ) = 1) by omega,
        show ¬((1 : ℕ) = 0) by omega, Nat.sub_zero, true_and, false_and, or_false]
      constructor <;> rintro ⟨hz, h⟩ <;> exact ⟨by omega, by omega⟩
    · simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, show ¬((0 : ℕ) = 1) by omega,
        show ¬((1 : ℕ) = 0) by omega, Nat.sub_zero, Nat.sub_self, true_and, false_and, or_false, false_or]
      constructor <;> intro h <;> omega
    · simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, show ¬((0 : ℕ) = 1) by omega,
        show ¬((1 : ℕ) = 0) by omega, Nat.sub_zero, Nat.sub_self, true_and, false_and, or_false, false_or]
      constructor <;> intro h <;> omega
    · simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, show ¬((0 : ℕ) = 1) by omega,
        show ¬((1 : ℕ) = 0) by omega, Nat.sub_self, true_and, false_and, or_false]
      constructor <;> rintro ⟨hz, h⟩ <;> exact ⟨by omega, by omega⟩

private lemma exists_aut_to_origin (v0 : TsiV) :
    ∃ φ : tsiGraph ≃g tsiGraph, φ v0 = tsiOrigin := by
  rcases v0 with ⟨⟨t, ht⟩, x, y, z⟩
  have htv : t = 0 ∨ t = 1 := by omega
  rcases htv with rfl | rfl
  · refine ⟨transAut (-x) (-y) (-z), ?_⟩
    simp [transAut, tsiOrigin]
  · refine ⟨(transAut (-x) (-y) (-z)).trans flipAut, ?_⟩
    simp [transAut, flipAut, tsiOrigin]

private lemma tsiGraph_deg (v0 : TsiV) : Nat.card {v : TsiV | tsiGraph.Adj v0 v} = 8 := by
  rcases exists_aut_to_origin v0 with ⟨φ, hφ⟩
  have heq : {v : TsiV | tsiGraph.Adj v0 v} ≃ {v : TsiV | tsiGraph.Adj tsiOrigin v} :=
    { toFun := fun v => ⟨φ v.1, by rw [← hφ]; exact φ.map_rel_iff.mpr v.2⟩
      invFun := fun v => ⟨φ.symm v.1, by
        have h : tsiGraph.Adj (φ v0) v.1 := hφ.symm ▸ v.2
        exact φ.map_rel_iff.mp (by simpa using h)⟩
      left_inv := fun v => Subtype.ext (φ.symm_apply_apply v.1)
      right_inv := fun v => Subtype.ext (φ.apply_symm_apply v.1) }
  rw [Nat.card_congr heq]
  let nbrs : Finset TsiV :=
    {(0, 1, 0, 0), (0, -1, 0, 0), (0, 0, 1, 0), (0, 0, -1, 0),
     (1, -1, 0, 0), (1, 0, -1, 1), (1, 0, 0, 0), (1, 0, 0, 1)}
  have hmem : ∀ v : TsiV, tsiGraph.Adj tsiOrigin v ↔ v ∈ nbrs := by
    rintro ⟨⟨t, ht⟩, x, y, z⟩
    have htv : t = 0 ∨ t = 1 := by omega
    change tsiAdj (0, 0, 0, 0) (⟨t, ht⟩, x, y, z) ↔ _
    unfold tsiAdj
    rcases htv with rfl | rfl <;> (simp [nbrs]; try omega)
  have hset : ({v : TsiV | tsiGraph.Adj tsiOrigin v} : Set TsiV) = (nbrs : Set TsiV) := by
    ext v; exact hmem v
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

/-! ### Part 4: Exact closed-form graph distance in `slabGraph` -/

private def gap (x lo hi : ℤ) : ℕ :=
  (lo - x).toNat + (x - hi).toNat

private def uLo (w : ℤ) : ℤ := if 0 ≤ w then 0 else -((-w) / 2)
private def uHi (w : ℤ) : ℤ := if 0 ≤ w then (w + 1) / 2 else 0
private def vLo (w : ℤ) : ℤ := if 0 ≤ w then 0 else -((-w + 1) / 2)
private def vHi (w : ℤ) : ℤ := if 0 ≤ w then w / 2 else 0

private def closedDist (p : SlabV) : ℕ :=
  p.2.2.natAbs + gap p.1 (uLo p.2.2) (uHi p.2.2) + gap p.2.1 (vLo p.2.2) (vHi p.2.2)

private lemma closedDist_zero : closedDist (0, 0, 0) = 0 := by
  simp [closedDist, gap, uLo, uHi, vLo, vHi]

private lemma closedDist_eq_zero_iff (p : SlabV) : closedDist p = 0 ↔ p = (0, 0, 0) := by
  rcases p with ⟨u, v, w⟩
  unfold closedDist gap uLo uHi vLo vHi
  dsimp only
  split_ifs <;> simp [Prod.mk.injEq] <;> omega

private lemma slabAdj_lipschitz {p q : SlabV} (h : slabAdj p q) :
    closedDist q ≤ closedDist p + 1 := by
  rcases p with ⟨u1, v1, w1⟩
  rcases q with ⟨u2, v2, w2⟩
  unfold slabAdj at h
  unfold closedDist
  dsimp only at h ⊢
  have hu1 : uLo w1 ≤ uHi w1 := by unfold uLo uHi; split_ifs <;> omega
  have hv1 : vLo w1 ≤ vHi w1 := by unfold vLo vHi; split_ifs <;> omega
  have h1 : ∀ x1 x2 lo hi, lo ≤ hi → x2 = x1 + 1 ∨ x2 = x1 - 1 → gap x2 lo hi ≤ gap x1 lo hi + 1 :=
    fun _ _ _ _ hl hd => by unfold gap; omega
  rcases h with ⟨hw, hxy⟩ | ⟨hp, h⟩ | ⟨hp, h⟩
  · subst hw
    rcases hxy with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hv]; have := h1 u1 u2 _ _ hu1 (Or.inl hu); omega
    · rw [hv]; have := h1 u1 u2 _ _ hu1 (Or.inr hu); omega
    · rw [hu]; have := h1 v1 v2 _ _ hv1 (Or.inl hv); omega
    · rw [hu]; have := h1 v1 v2 _ _ hv1 (Or.inr hv); omega
  · rcases h with ⟨hw, hxy⟩ | ⟨hw, hxy⟩
    · subst hw
      have hgu : gap u2 (uLo (w1 + 1)) (uHi (w1 + 1)) ≤ gap u1 (uLo w1) (uHi w1) + (if w1 < 0 then 1 else 0) := by
        unfold gap uLo uHi; rcases hxy with ⟨hu, _⟩ | ⟨hu, _⟩ <;> (subst hu; split_ifs <;> omega)
      have hgv : gap v2 (vLo (w1 + 1)) (vHi (w1 + 1)) ≤ gap v1 (vLo w1) (vHi w1) := by
        unfold gap vLo vHi; rcases hxy with ⟨_, hv⟩ | ⟨_, hv⟩ <;> (subst hv; split_ifs <;> omega)
      split_ifs at hgu <;> omega
    · subst hw
      have hgu : gap u2 (uLo (w1 - 1)) (uHi (w1 - 1)) ≤ gap u1 (uLo w1) (uHi w1) := by
        unfold gap uLo uHi; rcases hxy with ⟨hu, _⟩ | ⟨hu, _⟩ <;> (subst hu; split_ifs <;> omega)
      have hgv : gap v2 (vLo (w1 - 1)) (vHi (w1 - 1)) ≤ gap v1 (vLo w1) (vHi w1) + (if 0 < w1 then 1 else 0) := by
        unfold gap vLo vHi; rcases hxy with ⟨_, hv⟩ | ⟨_, hv⟩ <;> (subst hv; split_ifs <;> omega)
      split_ifs at hgv <;> omega
  · rcases h with ⟨hw, hxy⟩ | ⟨hw, hxy⟩
    · subst hw
      have hgu : gap u2 (uLo (w1 + 1)) (uHi (w1 + 1)) ≤ gap u1 (uLo w1) (uHi w1) := by
        unfold gap uLo uHi; rcases hxy with ⟨hu, _⟩ | ⟨hu, _⟩ <;> (subst hu; split_ifs <;> omega)
      have hgv : gap v2 (vLo (w1 + 1)) (vHi (w1 + 1)) ≤ gap v1 (vLo w1) (vHi w1) + (if w1 < 0 then 1 else 0) := by
        unfold gap vLo vHi; rcases hxy with ⟨_, hv⟩ | ⟨_, hv⟩ <;> (subst hv; split_ifs <;> omega)
      split_ifs at hgv <;> omega
    · subst hw
      have hgu : gap u2 (uLo (w1 - 1)) (uHi (w1 - 1)) ≤ gap u1 (uLo w1) (uHi w1) + (if 0 < w1 then 1 else 0) := by
        unfold gap uLo uHi; rcases hxy with ⟨hu, _⟩ | ⟨hu, _⟩ <;> (subst hu; split_ifs <;> omega)
      have hgv : gap v2 (vLo (w1 - 1)) (vHi (w1 - 1)) ≤ gap v1 (vLo w1) (vHi w1) := by
        unfold gap vLo vHi; rcases hxy with ⟨_, hv⟩ | ⟨_, hv⟩ <;> (subst hv; split_ifs <;> omega)
      split_ifs at hgu <;> omega

private lemma exists_descent {p : SlabV} (hp : p ≠ (0, 0, 0)) :
    ∃ q : SlabV, slabAdj p q ∧ closedDist q < closedDist p := by
  rcases p with ⟨u, v, w⟩
  by_cases hw0 : w = 0
  · subst hw0
    have hne : u ≠ 0 ∨ v ≠ 0 := by
      by_contra h; push Not at h; exact hp (by simp [h.1, h.2])
    rcases lt_trichotomy u 0 with hu | hu | hu
    · refine ⟨(u + 1, v, 0), Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      unfold closedDist gap uLo uHi vLo vHi; dsimp only; omega
    · subst hu
      rcases lt_trichotomy v 0 with hv | hv | hv
      · refine ⟨(0, v + 1, 0), Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, ?_⟩
        unfold closedDist gap uLo uHi vLo vHi; dsimp only; omega
      · subst hv; exact absurd rfl hp
      · refine ⟨(0, v - 1, 0), Or.inl ⟨rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩, ?_⟩
        unfold closedDist gap uLo uHi vLo vHi; dsimp only; omega
    · refine ⟨(u - 1, v, 0), Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, ?_⟩
      unfold closedDist gap uLo uHi vLo vHi; dsimp only; omega
  · rcases lt_or_gt_of_ne hw0 with hwneg | hwpos
    · have hpar : w % 2 = 0 ∨ w % 2 = 1 := by omega
      rcases hpar with hev | hod
      · have hgu_le : ∀ u' : ℤ, (u' = if u < uLo (w + 1) then u + 1 else u) →
            gap u' (uLo (w + 1)) (uHi (w + 1)) ≤ gap u (uLo w) (uHi w) := by
          intro u' hu'; unfold uLo at hu' ⊢; unfold gap uHi; split_ifs at hu' ⊢ <;> omega
        have hgv_le : gap v (vLo (w + 1)) (vHi (w + 1)) ≤ gap v (vLo w) (vHi w) := by
          unfold gap vLo vHi; split_ifs <;> omega
        by_cases hu : u < uLo (w + 1)
        · refine ⟨(u + 1, v, w + 1), Or.inr (Or.inl ⟨hev, Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩), ?_⟩
          have h1 := hgu_le (u + 1) (by rw [if_pos hu])
          unfold closedDist; dsimp only; omega
        · refine ⟨(u, v, w + 1), Or.inr (Or.inl ⟨hev, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩), ?_⟩
          have h1 := hgu_le u (by rw [if_neg hu])
          unfold closedDist; dsimp only; omega
      · have hgv_le : ∀ v' : ℤ, (v' = if v < vLo (w + 1) then v + 1 else v) →
            gap v' (vLo (w + 1)) (vHi (w + 1)) ≤ gap v (vLo w) (vHi w) := by
          intro v' hv'; unfold vLo at hv' ⊢; unfold gap vHi; split_ifs at hv' ⊢ <;> omega
        have hgu_le : gap u (uLo (w + 1)) (uHi (w + 1)) ≤ gap u (uLo w) (uHi w) := by
          unfold gap uLo uHi; split_ifs <;> omega
        by_cases hv : v < vLo (w + 1)
        · refine ⟨(u, v + 1, w + 1), Or.inr (Or.inr ⟨hod, Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩), ?_⟩
          have h1 := hgv_le (v + 1) (by rw [if_pos hv])
          unfold closedDist; dsimp only; omega
        · refine ⟨(u, v, w + 1), Or.inr (Or.inr ⟨hod, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩), ?_⟩
          have h1 := hgv_le v (by rw [if_neg hv])
          unfold closedDist; dsimp only; omega
    · have hpar : w % 2 = 0 ∨ w % 2 = 1 := by omega
      rcases hpar with hev | hod
      · have hgv_le : ∀ v' : ℤ, (v' = if vHi (w - 1) < v then v - 1 else v) →
            gap v' (vLo (w - 1)) (vHi (w - 1)) ≤ gap v (vLo w) (vHi w) := by
          intro v' hv'; unfold vHi at hv' ⊢; unfold gap vLo; split_ifs at hv' ⊢ <;> omega
        have hgu_le : gap u (uLo (w - 1)) (uHi (w - 1)) ≤ gap u (uLo w) (uHi w) := by
          unfold gap uLo uHi; split_ifs <;> omega
        by_cases hv : vHi (w - 1) < v
        · refine ⟨(u, v - 1, w - 1), Or.inr (Or.inl ⟨hev, Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩), ?_⟩
          have h1 := hgv_le (v - 1) (by rw [if_pos hv])
          unfold closedDist; dsimp only; omega
        · refine ⟨(u, v, w - 1), Or.inr (Or.inl ⟨hev, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩), ?_⟩
          have h1 := hgv_le v (by rw [if_neg hv])
          unfold closedDist; dsimp only; omega
      · have hgu_le : ∀ u' : ℤ, (u' = if uHi (w - 1) < u then u - 1 else u) →
            gap u' (uLo (w - 1)) (uHi (w - 1)) ≤ gap u (uLo w) (uHi w) := by
          intro u' hu'; unfold uHi at hu' ⊢; unfold gap uLo; split_ifs at hu' ⊢ <;> omega
        have hgv_le : gap v (vLo (w - 1)) (vHi (w - 1)) ≤ gap v (vLo w) (vHi w) := by
          unfold gap vLo vHi; split_ifs <;> omega
        by_cases hu : uHi (w - 1) < u
        · refine ⟨(u - 1, v, w - 1), Or.inr (Or.inr ⟨hod, Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩), ?_⟩
          have h1 := hgu_le (u - 1) (by rw [if_pos hu])
          unfold closedDist; dsimp only; omega
        · refine ⟨(u, v, w - 1), Or.inr (Or.inr ⟨hod, Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩), ?_⟩
          have h1 := hgu_le u (by rw [if_neg hu])
          unfold closedDist; dsimp only; omega

private lemma walk_lipschitz {a b : SlabV} (w : slabGraph.Walk a b) :
    closedDist b ≤ closedDist a + w.length := by
  induction w with
  | nil => simp
  | cons h rest ih =>
    have h1 : closedDist _ ≤ closedDist _ + 1 := slabAdj_lipschitz h
    simp only [SimpleGraph.Walk.length_cons]; omega

private lemma iso_reachable {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (φ : G ≃g H) {u v : α} (h : G.Reachable u v) : H.Reachable (φ u) (φ v) := by
  rcases h with ⟨w⟩
  exact ⟨w.map ⟨φ, fun hab => φ.map_rel_iff.mpr hab⟩⟩

private lemma iso_dist_eq {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (φ : G ≃g H) (u v : α) : G.dist u v = H.dist (φ u) (φ v) := by
  apply le_antisymm
  · by_cases h : H.Reachable (φ u) (φ v)
    · rcases h.exists_walk_length_eq_dist with ⟨w, hw⟩
      let w' : G.Walk u v := (w.map ⟨φ.symm, fun hab => φ.symm.map_rel_iff.mpr hab⟩).copy
        (φ.symm_apply_apply u) (φ.symm_apply_apply v)
      have hlen : w'.length = w.length := by
        dsimp only [w']
        rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
      rw [← hw, ← hlen]; exact SimpleGraph.dist_le w'
    · have hnot : ¬ G.Reachable u v := fun hr => h (iso_reachable φ hr)
      rw [SimpleGraph.dist_eq_zero_of_not_reachable hnot]; exact Nat.zero_le _
  · by_cases h : G.Reachable u v
    · rcases h.exists_walk_length_eq_dist with ⟨w, hw⟩
      let w' : H.Walk (φ u) (φ v) := w.map ⟨φ, fun hab => φ.map_rel_iff.mpr hab⟩
      have hlen : w'.length = w.length := SimpleGraph.Walk.length_map _ _
      rw [← hw, ← hlen]; exact SimpleGraph.dist_le w'
    · have hnot : ¬ H.Reachable (φ u) (φ v) := fun hr =>
        h (by simpa using iso_reachable φ.symm hr)
      rw [SimpleGraph.dist_eq_zero_of_not_reachable hnot]; exact Nat.zero_le _

private lemma reachable_from_zero (p : SlabV) : slabGraph.Reachable (0, 0, 0) p := by
  suffices ∀ d : ℕ, ∀ p : SlabV, closedDist p = d → slabGraph.Reachable (0, 0, 0) p from
    this (closedDist p) p rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p hd
    by_cases hp : p = (0, 0, 0)
    · subst hp; exact SimpleGraph.Reachable.refl _
    · rcases exists_descent hp with ⟨q, hq, hlt⟩
      have hr : slabGraph.Reachable (0, 0, 0) q := ih (closedDist q) (by omega) q rfl
      exact hr.trans (SimpleGraph.Adj.reachable (slabGraph.symm.symm _ _ hq))

private lemma exists_walk_len (p : SlabV) :
    ∃ w : slabGraph.Walk (0, 0, 0) p, w.length = closedDist p := by
  suffices ∀ d : ℕ, ∀ p : SlabV, closedDist p = d →
      ∃ w : slabGraph.Walk (0, 0, 0) p, w.length = d from
    this (closedDist p) p rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p hd
    by_cases hp : p = (0, 0, 0)
    · subst hp; exact ⟨SimpleGraph.Walk.nil, by simp [← hd, closedDist_zero]⟩
    · rcases exists_descent hp with ⟨q, hq, hlt⟩
      have hle : closedDist p ≤ closedDist q + 1 := slabAdj_lipschitz (slabGraph.symm.symm _ _ hq)
      have heq : closedDist q = d - 1 := by omega
      rcases ih (closedDist q) (by omega) q rfl with ⟨w, hw⟩
      refine ⟨w.concat (slabGraph.symm.symm _ _ hq), ?_⟩
      simp only [SimpleGraph.Walk.length_concat]; omega

private lemma slabGraph_dist_eq (p : SlabV) : slabGraph.dist (0, 0, 0) p = closedDist p := by
  apply le_antisymm
  · rcases exists_walk_len p with ⟨w, hw⟩
    rw [← hw]; exact SimpleGraph.dist_le w
  · rcases (reachable_from_zero p).exists_walk_length_eq_dist with ⟨w, hw⟩
    have h := walk_lipschitz w
    rw [closedDist_zero, zero_add, hw] at h
    exact h

private lemma tsiGraph_connected : tsiGraph.Connected := by
  have hs : slabGraph.Connected :=
    ⟨fun p q => (reachable_from_zero p).symm.trans (reachable_from_zero q)⟩
  exact ⟨fun u v => by simpa using iso_reachable slabIso.symm (hs.preconnected (slabIso u) (slabIso v))⟩

private lemma tsiGraph_dist_origin (v : TsiV) :
    tsiGraph.dist tsiOrigin v = closedDist (toSlab v) := by
  have h0 : toSlab tsiOrigin = (0, 0, 0) := by simp [toSlab, tsiOrigin]
  calc tsiGraph.dist tsiOrigin v
      = slabGraph.dist (slabIso tsiOrigin) (slabIso v) := iso_dist_eq slabIso tsiOrigin v
    _ = slabGraph.dist (0, 0, 0) (toSlab v) := by rw [show slabIso tsiOrigin = (0, 0, 0) from h0]; rfl
    _ = closedDist (toSlab v) := slabGraph_dist_eq (toSlab v)

/-! ### Part 5: Counting spheres and balls = `shell` and `a` -/

private noncomputable def rectShell (u0 u1 v0 v1 : ℤ) (d : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (u0 - d) (u1 + d) ×ˢ Finset.Icc (v0 - d) (v1 + d)).filter fun q =>
    gap q.1 u0 u1 + gap q.2 v0 v1 = d

private lemma mem_rectShell {u0 u1 v0 v1 : ℤ} (h1 : u0 ≤ u1) (h2 : v0 ≤ v1) (d : ℕ) (q : ℤ × ℤ) :
    q ∈ rectShell u0 u1 v0 v1 d ↔ gap q.1 u0 u1 + gap q.2 v0 v1 = d := by
  simp only [rectShell, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h; refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h⟩ <;> (unfold gap at h; omega)

private lemma rectShell_card_zero {u0 u1 v0 v1 : ℤ} (h1 : u0 ≤ u1) (h2 : v0 ≤ v1) :
    ((rectShell u0 u1 v0 v1 0).card : ℚ) = ((u1 - u0 : ℚ) + 1) * ((v1 - v0 : ℚ) + 1) := by
  have heq : rectShell u0 u1 v0 v1 0 = Finset.Icc u0 u1 ×ˢ Finset.Icc v0 v1 := by
    ext ⟨u, v⟩; rw [mem_rectShell h1 h2, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    unfold gap; omega
  rw [heq, Finset.card_product, Int.card_Icc, Int.card_Icc]
  have ha : ((u1 + 1 - u0).toNat : ℚ) = (u1 - u0 : ℚ) + 1 := by
    exact_mod_cast (by omega : ((u1 + 1 - u0).toNat : ℤ) = u1 - u0 + 1)
  have hb : ((v1 + 1 - v0).toNat : ℚ) = (v1 - v0 : ℚ) + 1 := by
    exact_mod_cast (by omega : ((v1 + 1 - v0).toNat : ℤ) = v1 - v0 + 1)
  push_cast; rw [ha, hb]

private lemma rectShell_card_pos {u0 u1 v0 v1 : ℤ} (h1 : u0 ≤ u1) (h2 : v0 ≤ v1) {d : ℕ} (hd : 1 ≤ d) :
    ((rectShell u0 u1 v0 v1 d).card : ℚ) = 2 * ((u1 - u0 : ℚ) + (v1 - v0 : ℚ)) + 4 * (d : ℚ) := by
  have hfiber : ∀ u : ℤ,
      (((Finset.Icc (v0 - d) (v1 + d)).filter fun v => gap u u0 u1 + gap v v0 v1 = d).card : ℚ) =
        if u = u0 - d ∨ u = u1 + d then (v1 - v0 : ℚ) + 1
        else if u0 - d < u ∧ u < u1 + d then 2
        else 0 := by
    intro u
    by_cases he : u = u0 - d ∨ u = u1 + d
    · rw [if_pos he]
      have hgu : gap u u0 u1 = d := by unfold gap; rcases he with rfl | rfl <;> omega
      have hset : ((Finset.Icc (v0 - d) (v1 + d)).filter fun v => gap u u0 u1 + gap v v0 v1 = d) =
          Finset.Icc v0 v1 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_Icc, hgu]
        unfold gap; omega
      rw [hset, Int.card_Icc]
      exact_mod_cast (by omega : ((v1 + 1 - v0).toNat : ℤ) = v1 - v0 + 1)
    · rw [if_neg he]
      by_cases hi : u0 - d < u ∧ u < u1 + d
      · rw [if_pos hi]
        have hlt : gap u u0 u1 < d := by unfold gap; omega
        set k : ℤ := (d : ℤ) - (gap u u0 u1 : ℤ) with hkdef
        have hkpos : 1 ≤ k := by omega
        have hset : ((Finset.Icc (v0 - d) (v1 + d)).filter fun v => gap u u0 u1 + gap v v0 v1 = d) =
            {v0 - k, v1 + k} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
          unfold gap at hkdef ⊢; omega
        have hne : v0 - k ≠ v1 + k := by omega
        rw [hset, Finset.card_pair hne]; norm_num
      · rw [if_neg hi]
        have hset : ((Finset.Icc (v0 - d) (v1 + d)).filter fun v => gap u u0 u1 + gap v v0 v1 = d) = ∅ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
          unfold gap; omega
        rw [hset]; simp
  have hsum : (rectShell u0 u1 v0 v1 d).card =
      ∑ u ∈ Finset.Icc (u0 - d) (u1 + d),
        ((Finset.Icc (v0 - d) (v1 + d)).filter fun v => gap u u0 u1 + gap v v0 v1 = d).card := by
    unfold rectShell
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  rw [hsum]; push_cast
  rw [Finset.sum_congr rfl fun u _ => hfiber u]
  have hsplit1 : Finset.Icc (u0 - d) (u1 + d) =
      insert (u0 - d) (insert (u1 + d) (Finset.Icc (u0 - d + 1) (u1 + d - 1))) := by
    ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit1]
  have hnot1 : u0 - d ∉ insert (u1 + d) (Finset.Icc (u0 - d + 1) (u1 + d - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hnot2 : u1 + d ∉ Finset.Icc (u0 - d + 1) (u1 + d - 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2]
  have hmid : ∑ u ∈ Finset.Icc (u0 - d + 1) (u1 + d - 1),
      (if u = u0 - d ∨ u = u1 + d then (v1 - v0 : ℚ) + 1
       else if u0 - d < u ∧ u < u1 + d then (2 : ℚ) else 0) =
      ((Finset.Icc (u0 - d + 1) (u1 + d - 1)).card : ℚ) * 2 := by
    rw [Finset.sum_congr rfl fun u hu => ?_]
    · rw [Finset.sum_const, nsmul_eq_mul]
    · simp only [Finset.mem_Icc] at hu
      rw [if_neg (by omega), if_pos (by omega)]
  rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl), hmid, Int.card_Icc]
  have hcm : (((u1 + d - 1) + 1 - (u0 - d + 1)).toNat : ℚ) = (u1 - u0 : ℚ) + 2 * (d : ℚ) - 1 := by
    exact_mod_cast (by omega : (((u1 + d - 1) + 1 - (u0 - d + 1)).toNat : ℤ) = u1 - u0 + 2 * d - 1)
  rw [hcm]; ring

private noncomputable def slabSphere (r : ℕ) : Finset SlabV :=
  (Finset.Icc (-(r : ℤ)) (r : ℤ)).biUnion fun w =>
    (rectShell (uLo w) (uHi w) (vLo w) (vHi w) (r - w.natAbs)).map
      ⟨fun q => (q.1, q.2, w), by
        intro a b h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1⟩

private lemma mem_slabSphere (r : ℕ) (p : SlabV) : p ∈ slabSphere r ↔ closedDist p = r := by
  rcases p with ⟨u, v, w⟩
  simp only [slabSphere, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_map]
  constructor
  · rintro ⟨w', ⟨hl, hr⟩, ⟨u', v'⟩, hq, heq⟩
    change (u', v', w') = (u, v, w) at heq
    rw [Prod.mk.injEq, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    have h1 : uLo w' ≤ uHi w' := by unfold uLo uHi; split_ifs <;> omega
    have h2 : vLo w' ≤ vHi w' := by unfold vLo vHi; split_ifs <;> omega
    have hd := (mem_rectShell h1 h2 _ (u', v')).mp hq
    dsimp only at hd
    unfold closedDist; dsimp only; omega
  · intro hd
    unfold closedDist at hd; dsimp only at hd
    have h1 : uLo w ≤ uHi w := by unfold uLo uHi; split_ifs <;> omega
    have h2 : vLo w ≤ vHi w := by unfold vLo vHi; split_ifs <;> omega
    refine ⟨w, ⟨by omega, by omega⟩, (u, v), (mem_rectShell h1 h2 _ (u, v)).mpr (by dsimp only; omega), rfl⟩

private lemma slabSphere_card (r : ℕ) : ((slabSphere r).card : ℚ) = shell r := by
  have hcard : (slabSphere r).card =
      ∑ w ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
        (rectShell (uLo w) (uHi w) (vLo w) (vHi w) (r - w.natAbs)).card := by
    unfold slabSphere
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun w _ => Finset.card_map _
    · intro w1 _ w2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩
      exact hne (congrArg (fun x => x.2.2) heq).symm
  rw [hcard]; push_cast
  cases r with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, Int.natAbs_zero,
      Nat.sub_zero, uLo, uHi, vLo, vHi, le_refl, ↓reduceIte, Int.zero_ediv, zero_add]
    rw [rectShell_card_zero (by omega) (by omega)]
    norm_num [shell]
  | succ n =>
    set r : ℕ := n + 1 with hrdef
    have hterm : ∀ w : ℤ, w ∈ Finset.Icc (-(r : ℤ)) (r : ℤ) →
        ((rectShell (uLo w) (uHi w) (vLo w) (vHi w) (r - w.natAbs)).card : ℚ) =
          if w.natAbs = r then (((r / 2 : ℕ) : ℚ) + 1) * ((((r + 1) / 2 : ℕ) : ℚ) + 1)
          else 4 * (r : ℚ) - 2 * (w.natAbs : ℚ) := by
      intro w hw
      have h1 : uLo w ≤ uHi w := by unfold uLo uHi; split_ifs <;> omega
      have h2 : vLo w ≤ vHi w := by unfold vLo vHi; split_ifs <;> omega
      by_cases he : w.natAbs = r
      · rw [if_pos he, he, Nat.sub_self, rectShell_card_zero h1 h2]
        unfold uLo uHi vLo vHi
        by_cases hwn : 0 ≤ w
        · have hwval : w = (r : ℤ) := by omega
          rw [if_pos hwn, if_pos hwn, if_pos hwn, if_pos hwn, hwval]
          have h1 : (((r : ℤ) + 1) / 2 : ℤ) = (((r + 1) / 2 : ℕ) : ℤ) := by omega
          have h2 : ((r : ℤ) / 2 : ℤ) = ((r / 2 : ℕ) : ℤ) := by omega
          simp only [Int.cast_zero, sub_zero, h1, h2, Int.cast_natCast]; ring
        · have hwval : -w = (r : ℤ) := by omega
          rw [if_neg hwn, if_neg hwn, if_neg hwn, if_neg hwn, hwval]
          have h1 : (((r : ℤ) + 1) / 2 : ℤ) = (((r + 1) / 2 : ℕ) : ℤ) := by omega
          have h2 : ((r : ℤ) / 2 : ℤ) = ((r / 2 : ℕ) : ℤ) := by omega
          simp only [Int.cast_zero, zero_sub, Int.cast_neg, neg_neg, h1, h2, Int.cast_natCast]
      · simp only [Finset.mem_Icc] at hw
        have hpos : 1 ≤ r - w.natAbs := by omega
        rw [if_neg he, rectShell_card_pos h1 h2 hpos]
        have hwidth : (uHi w - uLo w : ℚ) + (vHi w - vLo w : ℚ) = (w.natAbs : ℚ) := by
          have hz : (uHi w - uLo w) + (vHi w - vLo w) = (w.natAbs : ℤ) := by
            unfold uLo uHi vLo vHi; split_ifs <;> omega
          have hq := congrArg (fun z : ℤ => (z : ℚ)) hz
          simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast] at hq; exact hq
        have hsub : ((r - w.natAbs : ℕ) : ℚ) = (r : ℚ) - (w.natAbs : ℚ) := by
          exact_mod_cast (by omega : ((r - w.natAbs : ℕ) : ℤ) = (r : ℤ) - (w.natAbs : ℤ))
        rw [hwidth, hsub]; ring
    rw [Finset.sum_congr rfl hterm]
    have hsum_split : ∑ w ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
        (if w.natAbs = r then (((r / 2 : ℕ) : ℚ) + 1) * ((((r + 1) / 2 : ℕ) : ℚ) + 1)
         else 4 * (r : ℚ) - 2 * (w.natAbs : ℚ)) =
        2 * ((((r / 2 : ℕ) : ℚ) + 1) * ((((r + 1) / 2 : ℕ) : ℚ) + 1)) +
        4 * (r : ℚ) +
        2 * ∑ j ∈ Finset.range n, (4 * (r : ℚ) - 2 * ((j : ℚ) + 1)) := by
      have hset : Finset.Icc (-(r : ℤ)) (r : ℤ) =
          {-(r : ℤ), (r : ℤ), 0} ∪
          ((Finset.range n).image fun j : ℕ => ((j : ℤ) + 1)) ∪
          ((Finset.range n).image fun j : ℕ => -((j : ℤ) + 1)) := by
        ext w; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨hl, hr⟩
          by_cases h1 : w = -(r : ℤ); · left; left; exact Or.inl h1
          by_cases h2 : w = (r : ℤ); · left; left; exact Or.inr (Or.inl h2)
          by_cases h3 : w = 0; · left; left; exact Or.inr (Or.inr h3)
          rcases lt_or_gt_of_ne h3 with hlt | hgt
          · right; exact ⟨(-w - 1).toNat, by omega, by omega⟩
          · left; right; exact ⟨(w - 1).toNat, by omega, by omega⟩
        · rintro (((rfl | rfl | rfl) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) <;> omega
      rw [hset, Finset.sum_union, Finset.sum_union]
      · have h012 : ∑ w ∈ ({-(r : ℤ), (r : ℤ), 0} : Finset ℤ),
            (if w.natAbs = r then (((r / 2 : ℕ) : ℚ) + 1) * ((((r + 1) / 2 : ℕ) : ℚ) + 1)
             else 4 * (r : ℚ) - 2 * (w.natAbs : ℚ)) =
            2 * ((((r / 2 : ℕ) : ℚ) + 1) * ((((r + 1) / 2 : ℕ) : ℚ) + 1)) + 4 * (r : ℚ) := by
          rw [Finset.sum_insert (by simp [show r ≠ 0 by omega]),
            Finset.sum_insert (by simp [show r ≠ 0 by omega]), Finset.sum_singleton]
          simp; ring
        have hpos : ∑ w ∈ (Finset.range n).image (fun j : ℕ => ((j : ℤ) + 1)),
            (if w.natAbs = r then (((r / 2 : ℕ) : ℚ) + 1) * ((((r + 1) / 2 : ℕ) : ℚ) + 1)
             else 4 * (r : ℚ) - 2 * (w.natAbs : ℚ)) =
            ∑ j ∈ Finset.range n, (4 * (r : ℚ) - 2 * ((j : ℚ) + 1)) := by
          rw [Finset.sum_image (fun i _ j _ h => by omega)]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [if_neg (by omega)]
          have : (((j : ℤ) + 1).natAbs : ℚ) = (j : ℚ) + 1 := by
            exact_mod_cast (by omega : (((j : ℤ) + 1).natAbs : ℤ) = (j : ℤ) + 1)
          rw [this]
        have hneg : ∑ w ∈ (Finset.range n).image (fun j : ℕ => -((j : ℤ) + 1)),
            (if w.natAbs = r then (((r / 2 : ℕ) : ℚ) + 1) * ((((r + 1) / 2 : ℕ) : ℚ) + 1)
             else 4 * (r : ℚ) - 2 * (w.natAbs : ℚ)) =
            ∑ j ∈ Finset.range n, (4 * (r : ℚ) - 2 * ((j : ℚ) + 1)) := by
          rw [Finset.sum_image (fun i _ j _ h => by omega)]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [if_neg (by omega)]
          have : ((-((j : ℤ) + 1)).natAbs : ℚ) = (j : ℚ) + 1 := by
            exact_mod_cast (by omega : ((-((j : ℤ) + 1)).natAbs : ℤ) = (j : ℤ) + 1)
          rw [this]
        rw [h012, hpos, hneg]; ring
      · rw [Finset.disjoint_left]; intro w h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range] at h1 h2
        rcases h2 with ⟨j, hj, rfl⟩; rcases h1 with h | h | h <;> omega
      · rw [Finset.disjoint_left]; intro w h1 h2
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_range] at h1 h2
        rcases h2 with ⟨j, hj, rfl⟩; rcases h1 with (h | h | h) | ⟨k, hk, h⟩ <;> omega
    rw [hsum_split]
    unfold shell interiorLayers
    rw [hrdef, show (n + 1) + 1 = n + 2 by omega]
    push_cast; ring

private lemma tsi_sphere_card (v0 : TsiV) (r : ℕ) :
    (Nat.card {v : TsiV | tsiGraph.dist v0 v = r} : ℚ) = shell r := by
  rcases exists_aut_to_origin v0 with ⟨φ, hφ⟩
  have heq : {v : TsiV | tsiGraph.dist v0 v = r} ≃ {p : SlabV | closedDist p = r} :=
    { toFun := fun v => ⟨toSlab (φ v.1), by
        dsimp only [Set.mem_ofPred_eq]
        rw [← tsiGraph_dist_origin, ← hφ, ← iso_dist_eq φ, v.2]⟩
      invFun := fun p => ⟨φ.symm (fromSlab p.1), by
        dsimp only [Set.mem_ofPred_eq]
        have h1 : tsiGraph.dist tsiOrigin (fromSlab p.1) = r := by
          rw [tsiGraph_dist_origin, show toSlab (fromSlab p.1) = p.1 from slabIso.right_inv p.1, p.2]
        rw [← hφ] at h1
        rw [iso_dist_eq φ, φ.apply_symm_apply, h1]⟩
      left_inv := fun v => Subtype.ext (by
        change φ.symm (fromSlab (toSlab (φ v.1))) = v.1
        rw [show fromSlab (toSlab (φ v.1)) = φ v.1 from slabIso.left_inv _, φ.symm_apply_apply])
      right_inv := fun p => Subtype.ext (by
        change toSlab (φ (φ.symm (fromSlab p.1))) = p.1
        rw [φ.apply_symm_apply, show toSlab (fromSlab p.1) = p.1 from slabIso.right_inv _]) }
  rw [Nat.card_congr heq]
  have hset : ({p : SlabV | closedDist p = r} : Set SlabV) = (slabSphere r : Set SlabV) := by
    ext p; exact (mem_slabSphere r p).symm
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, slabSphere_card]

private lemma tsi_ball_card (v0 : TsiV) (n : ℕ) :
    (Nat.card {v : TsiV | tsiGraph.dist v0 v ≤ n} : ℚ) = a n := by
  rcases exists_aut_to_origin v0 with ⟨φ, hφ⟩
  have heq : {v : TsiV | tsiGraph.dist v0 v ≤ n} ≃ {p : SlabV | closedDist p ≤ n} :=
    { toFun := fun v => ⟨toSlab (φ v.1), by
        dsimp only [Set.mem_ofPred_eq]
        rw [← tsiGraph_dist_origin, ← hφ, ← iso_dist_eq φ]; exact v.2⟩
      invFun := fun p => ⟨φ.symm (fromSlab p.1), by
        dsimp only [Set.mem_ofPred_eq]
        have h1 : tsiGraph.dist tsiOrigin (fromSlab p.1) ≤ n := by
          rw [tsiGraph_dist_origin, show toSlab (fromSlab p.1) = p.1 from slabIso.right_inv p.1]
          exact p.2
        rw [← hφ] at h1
        rw [iso_dist_eq φ, φ.apply_symm_apply]; exact h1⟩
      left_inv := fun v => Subtype.ext (by
        change φ.symm (fromSlab (toSlab (φ v.1))) = v.1
        rw [show fromSlab (toSlab (φ v.1)) = φ v.1 from slabIso.left_inv _, φ.symm_apply_apply])
      right_inv := fun p => Subtype.ext (by
        change toSlab (φ (φ.symm (fromSlab p.1))) = p.1
        rw [φ.apply_symm_apply, show toSlab (fromSlab p.1) = p.1 from slabIso.right_inv _]) }
  rw [Nat.card_congr heq]
  let ball : Finset SlabV := (Finset.range (n + 1)).biUnion slabSphere
  have hset : ({p : SlabV | closedDist p ≤ n} : Set SlabV) = (ball : Set SlabV) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, ball, Finset.mem_biUnion, Finset.mem_range,
      mem_slabSphere]
    constructor
    · intro h; exact ⟨closedDist p, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩; omega
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_biUnion]
  · push_cast; unfold a
    exact Finset.sum_congr rfl fun k _ => slabSphere_card k
  · intro k1 _ k2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro p h1 h2
    rw [mem_slabSphere] at h1 h2
    exact hne (h1.symm.trans h2)

end OMA.P_oeis_a299290_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a299290_c2.main := by
  have heq : OMA.S_oeis_a299290_c2.tsiBallCard = OMA.S_oeis_a299290_c2.a := by
    ext n
    exact OMA.P_oeis_a299290_c2.tsi_ball_card OMA.S_oeis_a299290_c2.tsiOrigin n
  refine ⟨OMA.P_oeis_a299290_c2.a_gf, OMA.P_oeis_a299290_c2.a_even,
    OMA.P_oeis_a299290_c2.a_odd, OMA.P_oeis_a299290_c2.a_rec,
    OMA.P_oeis_a299290_c2.tsiGraph_connected, OMA.P_oeis_a299290_c2.tsiGraph_deg,
    OMA.P_oeis_a299290_c2.tsi_sphere_card, OMA.P_oeis_a299290_c2.tsi_ball_card,
    OMA.P_oeis_a299290_c2.shell_gf, ?_⟩
  rw [heq]
  exact ⟨OMA.P_oeis_a299290_c2.a_gf, OMA.P_oeis_a299290_c2.a_even,
    OMA.P_oeis_a299290_c2.a_odd, OMA.P_oeis_a299290_c2.a_rec⟩
