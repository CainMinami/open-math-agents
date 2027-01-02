import OMAStatements.S_mo_446144_c2

open OMA.S_mo_446144_c2

namespace Dyadic446144

/- 每一项取自某层 i，代价为 2^i。Bill 记录有限分解的和与总代价。 -/
inductive Bill (A : Scale) : ℚ → ℝ → Prop where
  | nil : Bill A 0 0
  | cons {i : ℤ} {x y : ℚ} {r : ℝ} :
      x ∈ A.level i → Bill A y r → Bill A (x + y) (2 ^ i + r)

variable {A B : Scale} {x y : ℚ} {r s : ℝ} {i j : ℤ}

lemma Bill.nonneg (h : Bill A x r) : 0 ≤ r := by
  induction h with
  | nil => exact le_rfl
  | cons _ _ ih => exact add_nonneg (by positivity) ih

lemma Bill.single (hx : x ∈ A.level i) : Bill A x (2 ^ i) := by
  simpa only [add_zero] using Bill.cons hx Bill.nil

lemma Bill.add (hx : Bill A x r) (hy : Bill A y s) : Bill A (x + y) (r + s) := by
  induction hx with
  | nil => simpa using hy
  | cons ha _ ih =>
    rw [add_assoc, add_assoc]
    exact .cons ha ih

lemma Bill.scale (hx : x ∈ A.level i) (hy : Bill A y s) : Bill A (x * y) (2 ^ i * s) := by
  induction hy with
  | nil => simp only [mul_zero]; exact .nil
  | @cons j a b t ha _ ih =>
    rw [mul_add, mul_add, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact .cons (A.mul i j x hx a ha) ih

lemma Bill.mul (hx : Bill A x r) (hy : Bill A y s) : Bill A (x * y) (r * s) := by
  induction hx with
  | nil => simp only [zero_mul]; exact .nil
  | cons ha _ ih =>
    rw [add_mul, add_mul]
    exact (Bill.scale ha hy).add ih

/- 按层号递增排列，每层至多保留一项。下标 l 是允许的最小层号。 -/
inductive Packed (A : Scale) : ℤ → ℚ → ℝ → Prop where
  | nil {l} : Packed A l 0 0
  | cons {l i : ℤ} {x y : ℚ} {r : ℝ} :
      l ≤ i → x ∈ A.level i → Packed A (i + 1) y r → Packed A l (x + y) (2 ^ i + r)

lemma Packed.lower (h : Packed A i x r) (hj : j ≤ i) : Packed A j x r := by
  cases h with
  | nil => exact .nil
  | cons hi ha ht => exact .cons (hj.trans hi) ha ht

lemma Packed.nonneg (h : Packed A i x r) : 0 ≤ r := by
  induction h with
  | nil => exact le_rfl
  | cons _ _ _ ih => exact add_nonneg (by positivity) ih

/- 同层相加并向高一层进位。 -/
lemma Packed.insert (h : Packed A i y s) (hj : i ≤ j) (hx : x ∈ A.level j) :
    Packed A i (x + y) (2 ^ j + s) := by
  induction h generalizing j x with
  | nil => exact .cons hj hx .nil
  | @cons l k a b t hl ha ht ih =>
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact .cons hj hx (.cons (by omega) ha ht)
    · rw [← add_assoc, ← add_assoc, ← two_mul, mul_comm (2 : ℝ),
        ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      exact (ih le_rfl (A.add j x hx a ha)).lower (by omega)
    · rw [add_left_comm x, add_left_comm ((2 : ℝ) ^ j)]
      exact .cons hl ha (ih (by omega) hx)

lemma Bill.pack (h : Bill A x r) : ∃ l, Packed A l x r := by
  induction h with
  | nil => exact ⟨0, .nil⟩
  | @cons k a b t ha _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨min k l, (hl.lower (min_le_right k l)).insert (min_le_left k l) ha⟩

lemma Packed.absorb (h : Packed A i x r) (hij : i ≤ j) (hr : r < 2 ^ j)
    (hy : y ∈ A.level i) : y + x ∈ A.level j := by
  induction h generalizing y with
  | nil => rw [add_zero]; exact A.mono hij hy
  | @cons l k a b t hl ha ht ih =>
    have hk : k < j := by
      by_contra! hle
      have hp := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle
      linarith [ht.nonneg]
    have hp : 0 < (2 : ℝ) ^ k := by positivity
    rw [← add_assoc]
    exact ih (by omega) (by linarith) (A.add k y (A.mono hl hy) a ha)

lemma Bill.mem (h : Bill A x r) (hr : r < 2 ^ i) : x ∈ A.level i := by
  obtain ⟨l, hl⟩ := h.pack
  have ht := (hl.lower (min_le_left l i)).absorb (min_le_right l i) hr (A.zero _)
  simpa only [zero_add] using ht

noncomputable def gauge (A : Scale) (x : ℚ) : ℝ := sInf {r | Bill A x r}

lemma costs (A : Scale) (x : ℚ) : {r | Bill A x r}.Nonempty := by
  obtain ⟨k, hk⟩ := A.cover x
  exact ⟨_, Bill.single hk⟩

lemma Bill.bound (h : Bill A x r) : gauge A x ≤ r :=
  csInf_le (show BddBelow {t | Bill A x t} from ⟨0, fun _ ht => Bill.nonneg ht⟩) h

lemma gauge_nn (A : Scale) (x : ℚ) : 0 ≤ gauge A x :=
  le_csInf (costs A x) fun _ h => Bill.nonneg h

lemma gauge_fits (A : Scale) : Fits A (gauge A) where
  inside i x hx := by
    obtain ⟨r, hr, hlt⟩ := exists_lt_of_csInf_lt (costs A x) hx
    exact Bill.mem hr hlt
  outside i x hx := (Bill.single hx).bound

lemma le_mul_gauge {a b : ℝ} (hb : 0 ≤ b) (h : ∀ r, Bill A x r → a ≤ b * r) :
    a ≤ b * gauge A x := by
  rcases hb.eq_or_lt with h0 | hp
  · obtain ⟨r, hr⟩ := costs A x
    simpa only [← h0, zero_mul] using h r hr
  · exact (div_le_iff₀' hp).mp (le_csInf (costs A x) fun r hr =>
      (div_le_iff₀' hp).mpr (h r hr))

lemma gauge_norm (A : Scale) : IsRingNorm (gauge A) where
  nonneg := gauge_nn A
  definite x := by
    constructor
    · intro hx
      exact A.sep x fun i => (gauge_fits A).inside i x (by rw [hx]; positivity)
    · rintro rfl
      exact le_antisymm (Bill.nil.bound) (gauge_nn A 0)
  add x y := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨r, hr, hr'⟩ := exists_lt_of_csInf_lt (costs A x)
      (show gauge A x < gauge A x + ε / 2 by linarith)
    obtain ⟨s, hs, hs'⟩ := exists_lt_of_csInf_lt (costs A y)
      (show gauge A y < gauge A y + ε / 2 by linarith)
    apply (Bill.add hr hs).bound.trans
    change r < gauge A x + ε / 2 at hr'
    change s < gauge A y + ε / 2 at hs'
    linarith
  mul x y := by
    apply le_mul_gauge (gauge_nn A x)
    intro s hs
    rw [mul_comm (gauge A x) s]
    apply le_mul_gauge hs.nonneg
    intro r hr
    rw [mul_comm s r]
    exact (hr.mul hs).bound

variable {N M : ℚ → ℝ}

lemma positive (hN : IsRingNorm N) (hx : x ≠ 0) : 0 < N x :=
  lt_of_le_of_ne (hN.nonneg x) (fun he => hx ((hN.definite x).mp he.symm))

lemma dyadic (hN : IsRingNorm N) (x : ℚ) :
    ∃ i : ℤ, N x < (2 : ℝ) ^ i := by
  by_cases hx : x = 0
  · exact ⟨0, by rw [(hN.definite x).mpr hx]; norm_num⟩
  obtain ⟨k, _, hk⟩ := exists_mem_Ico_zpow (positive hN hx) (by norm_num : (1 : ℝ) < 2)
  exact ⟨k + 1, hk⟩

def balls (hN : IsRingNorm N) : Scale where
  level i := {x | N x ≤ (2 : ℝ) ^ i}
  zero i := by
    change N 0 ≤ _
    rw [(hN.definite 0).mpr rfl]
    positivity
  mono := fun _ _ hij _ hx => le_trans hx (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hij)
  cover x := by
    obtain ⟨i, hi⟩ := dyadic hN x
    exact ⟨i, hi.le⟩
  sep x hx := by
    by_contra h
    obtain ⟨k, hk, _⟩ := exists_mem_Ioc_zpow (positive hN h) (by norm_num : (1 : ℝ) < 2)
    exact (not_le.mpr hk) (hx k)
  add i x hx y hy := by
    change N x ≤ (2 : ℝ) ^ i at hx
    change N y ≤ (2 : ℝ) ^ i at hy
    change N (x + y) ≤ (2 : ℝ) ^ (i + 1)
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    linarith [hN.add x y]
  mul i j x hx y hy := by
    change N (x * y) ≤ (2 : ℝ) ^ (i + j)
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact (hN.mul x y).trans (mul_le_mul hx hy (hN.nonneg y) (by positivity))

lemma shift_iff (hN : IsRingNorm N) (hM : IsRingNorm M) (ha : Fits A N) (hb : Fits B M) :
    (∃ C : ℝ, 0 < C ∧ ∀ x, M x ≤ C * N x) ↔ Shift A B := by
  constructor
  · rintro ⟨C, hC, h⟩
    obtain ⟨k, _, hk⟩ := exists_mem_Ico_zpow hC (by norm_num : (1 : ℝ) < 2)
    refine ⟨k + 1, fun i x hx => hb.inside _ _ ?_⟩
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
    exact (h x).trans_lt ((mul_le_mul_of_nonneg_left (ha.outside i x hx) hC.le).trans_lt
      (mul_lt_mul_of_pos_right hk (by positivity)))
  · rintro ⟨k, h⟩
    refine ⟨2 * (2 : ℝ) ^ k, by positivity, fun x => ?_⟩
    by_cases hx : x = 0
    · rw [(hN.definite x).mpr hx, (hM.definite x).mpr hx, mul_zero]
    obtain ⟨i, hi, hi'⟩ := exists_mem_Ico_zpow (positive hN hx) (by norm_num : (1 : ℝ) < 2)
    apply (hb.outside _ _ (h (i + 1) (ha.inside _ _ hi'))).trans
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
    calc
      _ = 2 * (2 : ℝ) ^ k * 2 ^ i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)

def Control (N M : ℚ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, N x < δ → M x < ε

lemma control_open (h : Control N M) {U : Set ℚ} (hu : OpenFor M U) : OpenFor N U := by
  intro x hx
  obtain ⟨ε, hε, he⟩ := hu x hx
  obtain ⟨δ, hδ, hd⟩ := h ε hε
  exact ⟨δ, hδ, fun y hy => he y (hd _ hy)⟩

lemma open_control (hM : IsRingNorm M) (h : ∀ U, OpenFor M U → OpenFor N U) :
    Control N M := by
  intro ε hε
  let U := {x | M x < ε}
  have hu : OpenFor M U := by
    intro x hx
    refine ⟨ε - M x, sub_pos.mpr hx, fun y hy => ?_⟩
    change M y < ε
    have ha := hM.add (y - x) x
    rw [sub_add_cancel] at ha
    linarith
  obtain ⟨δ, hδ, hd⟩ := h U hu 0 (show M 0 < ε by rwa [(hM.definite 0).mpr rfl])
  exact ⟨δ, hδ, fun x hx => hd x (by rwa [sub_zero])⟩

lemma topology_iff (hN : IsRingNorm N) (hM : IsRingNorm M) :
    SameTopology N M ↔ Control N M ∧ Control M N :=
  ⟨fun h => ⟨open_control hM (fun U => (h U).mpr), open_control hN (fun U => (h U).mp)⟩,
    fun h _ => ⟨control_open h.2, control_open h.1⟩⟩

lemma half_bound (ha : Fits A N) (hx : x ∈ A.level (-1)) : N x ≤ 1 / 2 := by
  have hh := ha.outside _ _ hx
  norm_num at hh ⊢
  exact hh

lemma scale_small (hN : IsRingNorm N) (ha : Fits A N)
    (h : ∃ x : ℚ, x ≠ 0 ∧ x ∈ A.level (-1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, q ≠ 0 ∧ N q < ε := by
  obtain ⟨x, hx, hx'⟩ := h
  have hh := half_bound ha hx'
  have small : ∀ n : ℕ, ∃ q : ℚ, q ≠ 0 ∧ N q ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => exact ⟨x, hx, by rw [pow_zero]; linarith⟩
    | succ n ih =>
      obtain ⟨q, hq, hq'⟩ := ih
      refine ⟨q * x, mul_ne_zero hq hx, (hN.mul _ _).trans ?_⟩
      rw [pow_succ]
      exact mul_le_mul hq' hh (hN.nonneg _) (by positivity)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨q, hq, hq'⟩ := small n
  exact ⟨q, hq, hq'.trans_lt hn⟩

lemma dilate_iff (hN : IsRingNorm N) (hM : IsRingNorm M) (ha : Fits A N) (hb : Fits B M) :
    Control N M ↔ Dilate A B := by
  constructor
  · intro h
    by_cases hn : ∃ x : ℚ, x ≠ 0 ∧ x ∈ A.level (-1)
    · obtain ⟨δ, hδ, hd⟩ := h ((2 : ℝ) ^ (-1 : ℤ)) (by positivity)
      obtain ⟨q, hq, hs⟩ := scale_small hN ha hn hδ
      refine ⟨q, hq, fun x hx => hb.inside _ _ (hd _ ?_)⟩
      exact (hN.mul q x).trans_lt ((mul_le_of_le_one_right (hN.nonneg q)
        (show N x ≤ 1 by linarith [half_bound ha hx])).trans_lt hs)
    · refine ⟨1, one_ne_zero, fun x hx => ?_⟩
      have he : x = 0 := Classical.byContradiction fun hne => hn ⟨x, hne, hx⟩
      rw [he, mul_zero]
      exact B.zero _
  · rintro ⟨q, hq, h⟩ ε hε
    by_cases hm : ∃ x : ℚ, x ≠ 0 ∧ x ∈ B.level (-1)
    · obtain ⟨b, hb0, hs⟩ := scale_small hM hb hm hε
      have ht := positive hN (inv_ne_zero (mul_ne_zero hb0 hq))
      refine ⟨(2 : ℝ) ^ (-1 : ℤ) / N (b * q)⁻¹, by positivity, fun x hx => ?_⟩
      have hy := ha.inside (-1) _ ((hN.mul (b * q)⁻¹ x).trans_lt ((lt_div_iff₀' ht).mp hx))
      have hm' := half_bound hb (h _ hy)
      have hbound := (hM.mul b (q * ((b * q)⁻¹ * x))).trans
        (mul_le_of_le_one_right (hM.nonneg b) (by linarith))
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hb0 hq), one_mul] at hbound
      exact hbound.trans_lt hs
    · refine ⟨(2 : ℝ) ^ (-1 : ℤ), by positivity, fun x hx => ?_⟩
      have he : x = 0 := Classical.byContradiction fun hne => hm ⟨q * x, mul_ne_zero hq hne,
        h x (ha.inside _ _ hx)⟩
      rwa [(hM.definite x).mpr he]

/- 整数乘性通过清分母推出有理数乘性。 -/
lemma rat_mul (hN : IsRingNorm N) (hz : IntMultiplicative N) (a b : ℚ) :
    N (a * b) = N a * N b := by
  have hd : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have he : (a.den : ℚ) * a = a.num := by
    rw [mul_comm]
    exact ((div_eq_iff hd).mp a.num_div_den).symm
  have hm (t : ℚ) : N ((a.den : ℚ) * t) = N a.den * N t := by
    simpa only [Int.cast_natCast] using hz (a.den : ℤ) t
  apply mul_left_cancel₀ (positive hN hd).ne'
  rw [← hm, ← mul_assoc, he, hz, ← mul_assoc, ← hm, he]

def absolute (hN : IsRingNorm N) (hz : IntMultiplicative N) : AbsoluteValue ℚ ℝ where
  toFun := N
  map_mul' := rat_mul hN hz
  nonneg' := hN.nonneg
  eq_zero' := hN.definite
  add_le' := hN.add

lemma abs_norm (v : AbsoluteValue ℚ ℝ) : IsRingNorm v :=
  ⟨v.nonneg', v.eq_zero', v.add_le', fun x y => (v.map_mul x y).le⟩

variable {v w : AbsoluteValue ℚ ℝ}

lemma abs_le (h : ∃ C : ℝ, 0 < C ∧ ∀ x, w x ≤ C * v x) (x : ℚ) : w x ≤ v x := by
  obtain ⟨C, _, hc⟩ := h
  by_cases hx : x = 0
  · simp [hx]
  by_contra! hlt
  have hp := v.pos hx
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C ((one_lt_div hp).mpr hlt)
  rw [div_pow, lt_div_iff₀ (pow_pos hp n)] at hn
  have ht := hc (x ^ n)
  rw [v.map_pow, w.map_pow] at ht
  exact hn.not_ge ht

lemma abs_strong (v w : AbsoluteValue ℚ ℝ) : Strong v w ↔ v = w := by
  constructor
  · rintro ⟨h, h'⟩
    exact AbsoluteValue.ext fun x => le_antisymm (abs_le h' x) (abs_le h x)
  · rintro rfl
    have h : ∃ C : ℝ, 0 < C ∧ ∀ x, v x ≤ C * v x := ⟨1, one_pos, by simp⟩
    exact ⟨h, h⟩

lemma abs_lt_one (h : Control v w) (hx : v x < 1) : w x < 1 := by
  obtain ⟨δ, hδ, hd⟩ := h 1 one_pos
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hx
  have hw := hd (x ^ n) (by rwa [v.map_pow])
  rw [w.map_pow] at hw
  exact lt_of_not_ge fun hle => hw.not_ge (one_le_pow₀ hle)

lemma abs_control (h : v.IsEquiv w) : Control v w := by
  intro ε hε
  by_cases hw : w.IsNontrivial
  · obtain ⟨a, ha, ha'⟩ := hw.exists_abv_lt_one
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ha'
    refine ⟨v (a ^ n), v.pos (pow_ne_zero _ ha), fun x hx => ?_⟩
    exact (h.lt_iff_lt.mp hx).trans (by rwa [w.map_pow])
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    by_cases he : x = 0
    · rwa [he, w.map_zero]
    exact False.elim ((h.lt_one_iff.mp hx).ne (w.not_isNontrivial_iff.mp hw x he))

lemma abs_topology (v w : AbsoluteValue ℚ ℝ) : SameTopology v w ↔ v.IsEquiv w := by
  rw [topology_iff (abs_norm v) (abs_norm w)]
  exact ⟨fun h => AbsoluteValue.isEquiv_iff_lt_one_iff.mpr fun _ =>
    ⟨abs_lt_one h.1, abs_lt_one h.2⟩, fun h => ⟨abs_control h, abs_control h.symm⟩⟩

end Dyadic446144

open Dyadic446144

theorem OMA.solution : type_of% @OMA.S_mo_446144_c2.main := by
  refine ⟨fun A => ⟨gauge A, gauge_norm A, gauge_fits A⟩, ?_, ?_, ?_,
    fun v w => ⟨abs_strong v w, abs_topology v w⟩⟩
  · intro N hn
    exact ⟨balls hn, fun _ _ h => h.le, fun _ _ h => h⟩
  · intro A B N M hn hm ha hb
    exact ⟨and_congr (shift_iff hn hm ha hb) (shift_iff hm hn hb ha),
      (topology_iff hn hm).trans (and_congr (dilate_iff hn hm ha hb) (dilate_iff hm hn hb ha))⟩
  · intro N hn hz
    let v := absolute hn hz
    refine ⟨v, rfl, ?_⟩
    by_cases h : v.IsNontrivial
    · exact .inr (Rat.AbsoluteValue.equiv_real_or_padic v h)
    · exact .inl (v.not_isNontrivial_iff.mp h)
