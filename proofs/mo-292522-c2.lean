import OMAStatements.S_mo_292522_c2

open CategoryTheory Polynomial DualNumber
open OMA.S_mo_292522_c2

namespace ChowObstruction

/-- 比较分母 b 的首项所在次数。两项含 X^n 的乘积在此次数的系数均为零。 -/
lemma denominator {R : Type} [CommRing R] {a b : Polynomial R}
    (hb : b.Monic) (z : R) {n : ℕ} (hn : b.natDegree < n)
    (h : a * X ^ n = b * (X ^ n + C z)) : z = 0 := by
  have hc := congrArg (fun p : Polynomial R => p.coeff b.natDegree) h
  have hlead : b.coeff b.natDegree = 1 := hb
  simpa only [mul_add, coeff_add, coeff_mul_X_pow', if_neg (not_le.mpr hn),
    coeff_mul_C, hlead, one_mul, zero_add] using hc.symm

variable {k : Type} [Field k] {F : CommAlgCat.{0} k ⥤ Type 1}

/-- 一个仿射图上的单个截面在有限覆盖上给出统一的分母次数界。
任意拉回后，若其差分为 (X^n + z, X^n) 且 n 超过此界，则 z 消失。 -/
lemma bounded (Q : ChowQuotient F) {A : CommAlgCat.{0} k} (x : F.obj A) :
    ∃ m : ℕ, ∀ (n : ℕ) (h : m < n), ∀ {D : CommAlgCat.{0} k} (t : A ⟶ D) (z : D),
      F.map t x = Q.diff (X ^ n + C z) (X ^ n)
        (monic_X_pow_add_C z (Nat.ne_of_gt (Nat.zero_lt_of_lt h))) (monic_X_pow n) → z = 0 := by
  obtain ⟨U, a, b, ha, hb, hx⟩ := Q.locally x
  let m := Finset.univ.sup (fun i => (b i).natDegree)
  refine ⟨m, ?_⟩
  intro n hn D t z ht
  by_contra hz
  obtain ⟨i, E, u, v, huv, hv⟩ := U.jointly t z hz
  have h := calc
    F.map u (Q.diff (a i) (b i) (ha i) (hb i)) = F.map (U.f i ≫ u) x := by
      rw [← hx, F.map_comp_apply]
    _ = F.map v (Q.diff (X ^ n + C z) (X ^ n)
        (monic_X_pow_add_C z (Nat.ne_of_gt (Nat.zero_lt_of_lt hn))) (monic_X_pow _)) := by
      rw [huv, F.map_comp_apply, ht]
  rw [Q.natural, Q.natural, Q.relation] at h
  have hi : (b i).natDegree ≤ m :=
    Finset.le_sup (f := fun j => (b j).natDegree) (Finset.mem_univ i)
  apply hv
  apply denominator ((hb i).map u.hom.toRingHom) (v.hom.toRingHom z)
    (n := n) (lt_of_le_of_lt (natDegree_map_le.trans hi) hn)
    (a := (a i).map u.hom.toRingHom)
  simpa only [Polynomial.map_add, Polynomial.map_pow, map_X, map_C] using h

end ChowObstruction

theorem OMA.solution : type_of% @OMA.S_mo_292522_c2.main := by
  intro k _ _ F Q
  rintro ⟨A, x, s, hs, lift⟩
  obtain ⟨m, bound⟩ := ChowObstruction.bounded Q x
  let n := m + 1
  have hn : n ≠ 0 := Nat.succ_ne_zero m
  let D := CommAlgCat.of k (DualNumber k)
  let p : D ⟶ CommAlgCat.of k k := CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k)
  have surj : Function.Surjective p.hom :=
    fun r => ⟨TrivSqZeroExt.inl r, rfl⟩
  have sq : ∀ a b : D, p.hom a = 0 → p.hom b = 0 → a * b = 0 := by
    intro a b ha hb
    change TrivSqZeroExt.fst (a : DualNumber k) = 0 at ha
    change TrivSqZeroExt.fst (b : DualNumber k) = 0 at hb
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_mul, ha, zero_mul, TrivSqZeroExt.fst_zero]
    · rw [DualNumber.snd_mul, ha, hb, zero_mul, mul_zero, add_zero, TrivSqZeroExt.snd_zero]
  let z : D := (ε : DualNumber k)
  let y : F.obj D := Q.diff (X ^ n + C z) (X ^ n) (monic_X_pow_add_C z hn) (monic_X_pow n)
  have hy : F.map s x = F.map p y := by
    unfold y
    rw [hs, Q.natural, Q.relation]
    have hz : p.hom.toRingHom z = 0 := rfl
    rw [Polynomial.map_add, map_C, hz, map_zero, add_zero]
  obtain ⟨t, ⟨_, ht⟩, _⟩ := lift p surj sq s y hy
  have he : (ε : DualNumber k) = 0 := bound n (Nat.lt_succ_self m) t z ht
  exact one_ne_zero (congrArg TrivSqZeroExt.snd he : (1 : k) = 0)
