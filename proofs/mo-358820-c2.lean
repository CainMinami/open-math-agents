import OMAStatements.S_mo_358820_c2

/-!
取 R = 𝔽₂[[x²,x³]] ⊂ S = 𝔽₂[[x]]，在 S((h)) 中令 z = x/h，a = 1+z，b = -z²。
由 a²+b = 1，矩阵 M 的行列式为 1，逆矩阵为 N。虽然 a 不在 R((h)) 中，
但 a²、ab、b 都在，因此 M 和 N 的任意一对条目的乘积都给出 R((h)) 中的坐标。
若这些坐标来自 R((h)) 上的矩阵，其左上角必须是 a 的可逆标量倍，
这与该条目每个 Laurent 系数的 x 一次项均为零矛盾。
-/

open OMA.S_mo_358820_c2

namespace CuspExample

noncomputable section

abbrev S := PowerSeries (ZMod 2)
abbrev B := LaurentSeries S

open PowerSeries

/-- 尖点环 𝔽₂[[x²,x³]]。 -/
def cusp : Subring S where
  carrier := {x | coeff 1 x = 0}
  zero_mem' := map_zero _
  one_mem' := by simp [coeff_one]
  add_mem' := by
    intro x y hx hy
    exact (map_add (coeff 1) x y).trans (by rw [show coeff 1 x = 0 from hx,
      show coeff 1 y = 0 from hy, add_zero])
  neg_mem' := by
    intro x hx
    exact (map_neg (coeff 1) x).trans (by rw [show coeff 1 x = 0 from hx, neg_zero])
  mul_mem' := by
    intro x y hx hy
    change coeff 1 (x * y) = 0
    rw [coeff_one_mul, show coeff 1 x = 0 from hx, show coeff 1 y = 0 from hy]
    simp

abbrev R := ↥cusp
abbrev A := LaurentSeries R
def inc : A →+* B := laurentSeriesMap cusp.subtype

lemma inc_inj : Function.Injective inc := by
  intro x y h
  apply HahnSeries.ext
  funext i
  exact Subtype.ext (congrArg (fun t : B => t.coeff i) h)

lemma cover_unit {m : ℕ} (fs : Fin m → R) (hc : Ideal.span (Set.range fs) = ⊤) :
    ∃ i, IsUnit (fs i) := by
  let e : R →+* ZMod 2 := constantCoeff.comp cusp.subtype
  have he : ∃ i, e (fs i) ≠ 0 := by
    by_contra! h
    have hle : Ideal.span (Set.range fs) ≤ RingHom.ker e := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact h i
    have h1 : e 1 = 0 := hle ((Ideal.eq_top_iff_one _).mp hc)
    exact one_ne_zero ((map_one e).symm.trans h1)
  obtain ⟨i, hi⟩ := he
  have hn : constantCoeff (fs i).val ≠ 0 := hi
  obtain ⟨v, hv⟩ := (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)).exists_right_inv
  have hv' : v ∈ cusp := by
    have h := congrArg (coeff (R := ZMod 2) 1) hv
    rw [coeff_one_mul, show coeff 1 (fs i).val = 0 from (fs i).property,
      zero_mul, zero_add, coeff_one, if_neg one_ne_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hn
  exact ⟨i, IsUnit.of_mul_eq_one (⟨v, hv'⟩ : R) (Subtype.ext hv)⟩

def z : B := HahnSeries.single (-1 : ℤ) (X : S)
def a : B := 1 + z
def b : B := -(z * z)

lemma aa : a * a = 1 - b := by
  have h : z + z = 0 := by
    unfold z
    rw [← HahnSeries.single_add]
    have hx : (X : S) + X = 0 := by
      ext i
      rw [map_add, CharTwo.add_self_eq_zero, map_zero]
    rw [hx, map_zero]
  unfold a b
  rw [add_mul, one_mul, mul_add, mul_one, ← add_assoc, add_assoc 1 z z, h]
  simp

lemma single_mem (i : ℤ) (x : S) (hx : coeff 1 x = 0) :
    HahnSeries.single i x ∈ inc.range := by
  refine ⟨HahnSeries.single i (⟨x, hx⟩ : R), ?_⟩
  exact HahnSeries.map_single cusp.subtype.toZeroHom

lemma b_mem : b ∈ inc.range := by
  apply inc.range.neg_mem
  unfold z
  rw [HahnSeries.single_mul_single]
  apply single_mem
  simp

lemma ab_mem : a * b ∈ inc.range := by
  rw [a, add_mul, one_mul]
  apply inc.range.add_mem b_mem
  rw [b, show z * -(z * z) = -(z * (z * z)) by ring]
  apply inc.range.neg_mem
  unfold z
  rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single]
  apply single_mem
  simp

/-- 若 u 可逆，u(1+x/h) 在比 u 的最低次数低一次处有非零的 x 一次项。 -/
lemma obstruction (u : B) (hu : IsUnit u) (h : u * a ∈ inc.range) : False := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hl := congrArg (fun t : B => t.leadingCoeff) hv
  rw [HahnSeries.leadingCoeff_mul, HahnSeries.leadingCoeff_one] at hl
  have hc := congrArg (constantCoeff (R := ZMod 2)) hl
  rw [map_mul, map_one] at hc
  obtain ⟨w, hw⟩ := h
  have hw' : coeff 1 ((u * a).coeff (u.order - 1)) = 0 := by
    rw [← hw]
    exact (w.coeff _).property
  rw [a, mul_add, mul_one, HahnSeries.coeff_add,
    HahnSeries.coeff_eq_zero_of_lt_order (by omega : u.order - 1 < u.order),
    zero_add, z, HahnSeries.coeff_mul_single, show u.order - 1 - -1 = u.order by omega,
    ← HahnSeries.leadingCoeff_eq, coeff_one_mul, constantCoeff_X, coeff_one_X,
    mul_zero, zero_add, one_mul] at hw'
  rw [hw', zero_mul] at hc
  exact zero_ne_one hc

abbrev I := Fin 2

def M : Matrix I I B := !![a, b; -b, a * (1 + b)]
def N : Matrix I I B := !![a * (1 + b), -b; b, a]

lemma det_eq : a * (a * (1 + b)) + b * b = 1 := by
  rw [← mul_assoc, aa]
  ring

lemma product_mem (i j k l : I) : M i j * N k l ∈ inc.range := by
  have h1 := inc.range.add_mem inc.range.one_mem b_mem
  have step (x : B) (ha : x * a ∈ inc.range) (hb : x * b ∈ inc.range) :
      ∀ p q, x * N p q ∈ inc.range := by
    intro p q
    fin_cases p <;> fin_cases q
    · change x * (a * (1 + b)) ∈ inc.range
      rw [← mul_assoc]
      exact inc.range.mul_mem ha h1
    · change x * (-b) ∈ inc.range
      rw [show x * (-b) = -(x * b) by ring]
      exact inc.range.neg_mem hb
    · exact hb
    · exact ha
  have ha : a * a ∈ inc.range := aa.symm ▸ inc.range.sub_mem inc.range.one_mem b_mem
  have hb : b * b ∈ inc.range := inc.range.mul_mem b_mem b_mem
  have hba : b * a ∈ inc.range := by rw [mul_comm]; exact ab_mem
  fin_cases i <;> fin_cases j
  · exact step a ha ab_mem k l
  · exact step b hba hb k l
  · change -b * N k l ∈ inc.range
    rw [show -b * N k l = -(b * N k l) by ring]
    exact inc.range.neg_mem (step b hba hb k l)
  · change a * (1 + b) * N k l ∈ inc.range
    rw [mul_right_comm]
    exact inc.range.mul_mem (step a ha ab_mem k l) h1

lemma mn (i l : I) : ∑ j, M i j * N j l = if i = l then 1 else 0 := by
  fin_cases i <;> fin_cases l <;> simp [Fin.sum_univ_two, M, N]
  all_goals first | ring1 | linear_combination det_eq

lemma nm (k j : I) : ∑ i, M i j * N k i = if k = j then 1 else 0 := by
  fin_cases k <;> fin_cases j <;> simp [Fin.sum_univ_two, M, N]
  all_goals first | ring1 | linear_combination det_eq

abbrev Coordinates := I → I → I → I → A

lemma point (T : Coordinates) (hT : ∀ i j k l, inc (T i j k l) = M i j * N k l) :
    IsPGLPoint T := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j k l p q r s
    apply inc_inj
    simp only [map_mul, hT]
    ring
  · intro i l
    apply inc_inj
    simp only [map_sum, hT, apply_ite inc, map_one, map_zero]
    exact mn i l
  · intro k j
    apply inc_inj
    simp only [map_sum, hT, apply_ite inc, map_one, map_zero]
    exact nm k j

/-- 仅取左上角对应的四个坐标，就能恢复两个分解之间的可逆标量。 -/
lemma no_factor (x y c d : B) (hx : x ∈ inc.range)
    (hxc : x * c = a * (a * (1 + b))) (hxd : x * d = a * b)
    (hyc : y * c = b * (a * (1 + b))) (hyd : y * d = b * b) : False := by
  let u := x * a + y
  let v := a * c + b * d
  have hab : a * a + b = 1 := by rw [aa]; ring
  have huc : u * c = a * (1 + b) := by
    dsimp [u]
    linear_combination a * hxc + hyc + (a * (1 + b)) * hab
  have hud : u * d = b := by
    dsimp [u]
    linear_combination a * hxd + hyd + b * hab
  have huv : u * v = 1 := by
    dsimp [v]
    linear_combination a * huc + b * hud + det_eq
  have hxv : x * v = a := by
    dsimp [v]
    linear_combination a * hxc + b * hxd + a * det_eq
  apply obstruction u (IsUnit.of_mul_eq_one v huv)
  have hua : u * a = x := by
    calc
      u * a = u * (x * v) := by rw [hxv]
      _ = x * (u * v) := by ring
      _ = x := by rw [huv, mul_one]
  rwa [hua]

lemma no_lift (T : Coordinates) (hT : ∀ i j k l, inc (T i j k l) = M i j * N k l)
    (f : R) (hf : IsUnit f) (h : LiftsAfterAway f T) : False := by
  obtain ⟨L, hL⟩ := h
  let back : Localization.Away f →+* R :=
    IsLocalization.Away.lift f (g := RingHom.id R) hf
  let φ := laurentSeriesMap back
  have back_eq (w : A) :
      φ (laurentSeriesMap (algebraMap R (Localization.Away f)) w) = w := by
    apply HahnSeries.ext
    funext t
    exact IsLocalization.Away.lift_eq (S := Localization.Away f) f
      (g := RingHom.id R) hf (w.coeff t)
  have eqn (i j k l : I) :
      inc (φ (L.val i j)) * inc (φ (L.inv k l)) = M i j * N k l := by
    rw [← map_mul, ← map_mul, ← hL, back_eq, hT]
  exact no_factor _ _ _ _ (RingHom.mem_range.mpr ⟨φ (L.val 0 0), rfl⟩)
    (eqn 0 0 0 0) (eqn 0 0 1 0) (eqn 0 1 0 0) (eqn 0 1 1 0)

end
end CuspExample

open CuspExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358820_c2.main) := by
  intro surj
  have desc (i j k l : I) : ∃ t : A, inc t = M i j * N k l :=
    RingHom.mem_range.mp (product_mem i j k l)
  choose T hT using desc
  obtain ⟨m, fs, hc, hl⟩ := surj R 2 (by decide) T (point T hT)
  obtain ⟨i, hi⟩ := cover_unit fs hc
  exact no_lift T hT (fs i) hi (hl i)
