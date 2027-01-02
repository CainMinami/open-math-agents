import OMAStatements.S_mo_414360_c2

namespace Duo414360

variable {R : Type} [Ring R]

private def LeftDuo (R : Type) [Ring R] : Prop :=
  ∀ a b : R, ∃ c : R, a * b = c * a

private theorem twoSided (h : LeftDuo R) (I : Ideal R) : I.IsTwoSided where
  mul_mem_of_left {a} b ha := by
    obtain ⟨c, hc⟩ := h a b
    rw [hc]
    exact I.mul_mem_left c ha

/- 若一个元素在每个除环像下非零，它生成的左理想就是全环。
   左 duo 条件还保证其左逆也是右逆。 -/
private theorem force_one (h : LeftDuo R) (hu : ∀ u : Rˣ, u = 1) (z : R)
    (hn : ∀ (D : Type) [DivisionRing D] (f : R →+* D), Function.Surjective f → f z ≠ 0) : z = 1 := by
  have ht : Ideal.span ({z} : Set R) = ⊤ := by
    by_contra hn'
    obtain ⟨I, hI, hle⟩ := Ideal.exists_le_maximal _ hn'
    let : I.IsTwoSided := twoSided h I
    let : DivisionRing (R ⧸ I) := Ideal.Quotient.divisionRing I
    exact hn _ (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      (Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.mem_span_singleton_self z)))
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp ((Ideal.eq_top_iff_one _).mp ht)
  obtain ⟨v, hv⟩ := h w z
  have hvw : v * w = 1 := hv.symm.trans hw
  have hvz : v = z := by
    calc
      v = v * (w * z) := by rw [hw, mul_one]
      _ = z := by rw [← mul_assoc, hvw, one_mul]
  rw [hvz] at hvw
  exact congrArg Units.val (hu ⟨z, w, hvw, hw⟩)

/- 1 - pq 与 1 - qp 生成相同的左理想。 -/
private theorem swap_factor (h : LeftDuo R) (p q : R) :
    ∃ c : R, c * (1 - p * q) = 1 - q * p := by
  obtain ⟨u, hu⟩ := h p q
  obtain ⟨v, hv⟩ := h (1 - p * q) p
  obtain ⟨w, hw⟩ := h (1 - p * q) (1 - q * p)
  refine ⟨w + u * v, ?_⟩
  calc
    _ = (1 - p * q) * (1 - q * p) + u * ((1 - p * q) * p) := by
      rw [add_mul, hw, hv, mul_assoc]
    _ = (1 - p * q) * (1 - q * p) + u * (p * (1 - q * p)) := by noncomm_ring
    _ = 1 - q * p := by rw [← mul_assoc u, ← hu]; noncomm_ring

/- 取 t = xy, s = yx。因 s² = ytx 属于 Rt，可以把系数 c 写成 1 + rt。 -/
private theorem factors (h : LeftDuo R) (x y : R) :
    ∃ r d : R,
      (1 + r * (x * y)) * (1 - (x * y) ^ 2) = 1 - (y * x) ^ 2 ∧
      d * (1 - (y * x) ^ 2) = 1 - (x * y) ^ 2 := by
  obtain ⟨c, hc⟩ := swap_factor h x (y * x * y)
  obtain ⟨d, hd⟩ := swap_factor h y (x * y * x)
  simp only [mul_assoc] at hc hd
  obtain ⟨k, hk⟩ := h (x * y) x
  have he : c = 1 + (c * (x * y) - y * k) * (x * y) := by
    calc
      c = c * (1 - x * (y * (x * y))) + c * (x * y) * (x * y) := by noncomm_ring
      _ = 1 - y * (x * (y * x)) + c * (x * y) * (x * y) := by rw [hc]
      _ = _ := by rw [sub_mul, mul_assoc y k, ← hk]; noncomm_ring
  refine ⟨c * (x * y) - y * k, d, ?_, ?_⟩
  · rw [← he]
    simpa only [pow_two, mul_assoc] using hc
  · simpa only [pow_two, mul_assoc] using hd

section Division

variable {D : Type} [DivisionRing D]

private theorem commute_of_sq_one (t r : D) (ha : 1 - t ^ 2 = 0) :
    t * r = r * t := by
  have hp : (1 - t) * (1 + t) = 0 := by
    calc
      _ = 1 - t ^ 2 := by noncomm_ring
      _ = 0 := ha
  rcases mul_eq_zero.mp hp with h | h
  · rw [← sub_eq_zero.mp h, one_mul, mul_one]
  · have ht : t = -1 := eq_neg_of_add_eq_zero_left ((add_comm t 1).trans h)
    rw [ht, neg_one_mul, mul_neg_one]

/- 在 1 - t² 非零的分支，d 是 1 + rt 的逆。
   在另一分支，t 为 ±1，故 tr - rt 为零。 -/
private theorem test_ne_zero (t s r d : D)
    (hc : (1 + r * t) * (1 - t ^ 2) = 1 - s ^ 2)
    (hd : d * (1 - s ^ 2) = 1 - t ^ 2) :
    1 + (t * r - r * t) * d ≠ 0 := by
  by_cases ha : 1 - t ^ 2 = 0
  · simp [commute_of_sq_one t r ha]
  have hi : d * (1 + r * t) = 1 := by
    apply mul_right_cancel₀ ha
    rw [mul_assoc, hc, hd, one_mul]
  have hd0 : d ≠ 0 := by
    intro he
    rw [he, zero_mul] at hi
    exact zero_ne_one hi
  have hj : (1 + r * t) * d = 1 := by
    apply mul_left_cancel₀ hd0
    rw [← mul_assoc, hi, one_mul, mul_one]
  have hi' : 1 + t * r ≠ 0 := by
    intro hz
    have ht : t * (1 + r * t) = 0 := by
      rw [show t * (1 + r * t) = (1 + t * r) * t by noncomm_ring, hz, zero_mul]
    have ht0 : t = 0 := by
      calc
        t = t * ((1 + r * t) * d) := by rw [hj, mul_one]
        _ = 0 := by rw [← mul_assoc, ht, zero_mul]
    simp [ht0] at hz
  have he : 1 + (t * r - r * t) * d = (1 + t * r) * d := by
    calc
      _ = (1 + r * t) * d + (t * r - r * t) * d := by rw [hj]
      _ = _ := by noncomm_ring
  rw [he]
  exact mul_ne_zero hi' hd0

private theorem test_eq_one (t s r d : D)
    (hc : (1 + r * t) * (1 - t ^ 2) = 1 - s ^ 2)
    (hd : d * (1 - s ^ 2) = 1 - t ^ 2)
    (he : 1 + (t * r - r * t) * d = 1) :
    t * s ^ 2 = s ^ 2 * t := by
  have htr : t * r = r * t := by
    have hz : (t * r - r * t) * d = 0 := add_left_cancel (he.trans (add_zero _).symm)
    rcases mul_eq_zero.mp hz with hh | hh
    · exact sub_eq_zero.mp hh
    · rw [hh, zero_mul] at hd
      exact commute_of_sq_one t r hd.symm
  have hs : s ^ 2 = 1 - (1 + r * t) * (1 - t ^ 2) := by rw [hc, sub_sub_cancel]
  rw [hs]
  have hh : Commute t r := htr
  exact (Commute.one_right t).sub_right
    (((Commute.one_right t).add_right (hh.mul_right (Commute.refl t))).mul_right
      ((Commute.one_right t).sub_right ((Commute.refl t).pow_right 2)))

end Division

private theorem image_identity (h : LeftDuo R) (hu : ∀ u : Rˣ, u = 1)
    {D : Type} [DivisionRing D] (f : R →+* D) (x y : R) :
    (f x * f y) * (f y * f x) ^ 2 = (f y * f x) ^ 2 * (f x * f y) := by
  obtain ⟨r, d, hc, hd⟩ := factors h x y
  have he : 1 + (x * y * r - r * (x * y)) * d = 1 := by
    apply force_one h hu
    intro K _ g _
    have hc' := congrArg g hc
    have hd' := congrArg g hd
    simp only [map_one, map_sub, map_add, map_mul, map_pow] at hc' hd' ⊢
    exact test_ne_zero _ _ _ _ hc' hd'
  have hc' := congrArg f hc
  have hd' := congrArg f hd
  have he' := congrArg f he
  simp only [map_one, map_sub, map_add, map_mul, map_pow] at hc' hd' he'
  exact test_eq_one _ _ _ _ hc' hd' he'

section Division

variable {D : Type} [DivisionRing D]

/- 取 y = z x⁻¹，可知 z 与 z² 的任意共轭元交换。 -/
private theorem conjugate (H : ∀ x y : D, (x * y) * (y * x) ^ 2 = (y * x) ^ 2 * (x * y))
    (z x : D) (hx : x ≠ 0) :
    ∃ c : D, c * x = x * z ^ 2 ∧ Commute z c := by
  let y := z * x⁻¹
  have hy : y * x = z := by simp [y, hx]
  have hh := H y x
  rw [hy] at hh
  refine ⟨(x * y) ^ 2, ?_, hh⟩
  calc
    _ = x * (y * x) ^ 2 := by noncomm_ring
    _ = x * z ^ 2 := by rw [hy]

/- 比较 x 和 x + 1 给出的共轭元 c 和 d。
   (c - d)x = d - z² 的两侧都与 z 交换。 -/
private theorem central_sq (H : ∀ x y : D, (x * y) * (y * x) ^ 2 = (y * x) ^ 2 * (x * y))
    (x z : D) : Commute x (z ^ 2) := by
  by_cases h : Commute x z
  · exact h.pow_right 2
  have hx : x ≠ 0 := by
    intro he
    exact h (he.symm ▸ (Commute.zero_left z))
  have hx' : x + 1 ≠ 0 := by
    intro he
    apply h
    rw [eq_neg_of_add_eq_zero_left he]
    exact (Commute.one_left z).neg_left
  obtain ⟨c, hc, hzc⟩ := conjugate H z x hx
  obtain ⟨d, hd, hzd⟩ := conjugate H z (x + 1) hx'
  have he : (c - d) * x = d - z ^ 2 := by
    calc
      _ = x * z ^ 2 - d * x := by rw [sub_mul, hc]
      _ = d - z ^ 2 + ((x + 1) * z ^ 2 - d * (x + 1)) := by noncomm_ring
      _ = d - z ^ 2 := by rw [hd, sub_self, add_zero]
  have hcomm : z * ((c - d) * x) = (c - d) * x * z := by
    rw [he]
    exact hzd.sub_right ((Commute.refl z).pow_right 2)
  have hzero : (c - d) * (z * x - x * z) = 0 := by
    rw [mul_sub, ← mul_assoc, ← (hzc.sub_right hzd).eq, mul_assoc z, hcomm,
      mul_assoc, sub_self]
  have hcd := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right
    (fun hz => h (sub_eq_zero.mp hz).symm))
  rw [hcd, sub_self, zero_mul] at he
  have hds := sub_eq_zero.mp he.symm
  rw [hcd, hds] at hc
  exact hc.symm

/- 用平方的线性组合表示交换子。若所有交换子都在中心，
   则由 [x,xy] = x[x,y] 得到 [x,y]² = 0。 -/
private theorem division_comm (H : ∀ x y : D, (x * y) * (y * x) ^ 2 = (y * x) ^ 2 * (x * y))
    (x y : D) : x * y = y * x := by
  have hcentral (a b : D) : Commute y (a * b - b * a) := by
    have he : a * b - b * a =
        (a + b) ^ 2 - a ^ 2 - b ^ 2 - ((b * a + 1) ^ 2 - (b * a) ^ 2 - 1) := by
      noncomm_ring
    rw [he]
    have hs := central_sq H y
    exact (((hs _).sub_right (hs _)).sub_right (hs _)).sub_right
      (((hs _).sub_right (hs _)).sub_right (Commute.one_right _))
  let k := x * y - y * x
  have hk : y * k = k * y := hcentral x y
  have hxk : y * (x * k) = x * k * y := by
    rw [show x * k = x * (x * y) - (x * y) * x by dsimp [k]; noncomm_ring]
    exact hcentral x (x * y)
  have hz : k * k = 0 := by
    calc
      _ = (x * y - y * x) * k := rfl
      _ = x * (y * k) - y * (x * k) := by rw [sub_mul, mul_assoc, mul_assoc]
      _ = 0 := by rw [hk, hxk, ← mul_assoc, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).elim id id)

end Division

theorem commutative (h : LeftDuo R) (hu : ∀ u : Rˣ, u = 1) (x y : R) :
    x * y = y * x := by
  have he : 1 + (x * y - y * x) = 1 := by
    apply force_one h hu
    intro D _ f hf
    have H (a b : D) : (a * b) * (b * a) ^ 2 = (b * a) ^ 2 * (a * b) := by
      obtain ⟨a', rfl⟩ := hf a
      obtain ⟨b', rfl⟩ := hf b
      exact image_identity h hu f a' b'
    rw [map_add, map_one, map_sub, map_mul, map_mul, division_comm H (f x) (f y),
      sub_self, add_zero]
    exact one_ne_zero
  exact sub_eq_zero.mp (add_left_cancel (he.trans (add_zero _).symm))

end Duo414360

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414360_c2.main) := by
  rintro ⟨R, inst, _, ⟨x, y, hxy⟩, h, hu⟩
  exact hxy (Duo414360.commutative h hu x y)
