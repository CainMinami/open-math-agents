import OMAStatements.S_mo_510372_c2

open Filter
open scoped Topology
noncomputable section
namespace OMA.S_mo_510372_c2

def Agree (u v : Stream) := ∀ᶠ n in atTop, u n = v n

def enc (z : ℤ) : Stream := fun _ => z

lemma stable_iff (u : Stream) : Stable u ↔ ∃ z, Agree u (enc z) := by
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨(a : ℤ) - b, ?_⟩
    filter_upwards [h] with n hn
    simp [enc, hn]
  · rintro ⟨z,h⟩
    refine ⟨z.toNat, (-z).toNat, ?_⟩
    filter_upwards [h] with n hn
    rw [hn]
    change (z : Stage n) = _
    have hz : z = (z.toNat : ℤ) - (-z).toNat := by omega
    exact (congrArg (fun k : ℤ => (k : Stage n)) hz).trans (by simp only [Int.cast_sub, Int.cast_natCast])

def decode (u : Stream) : ℤ := by
  classical
  exact if h : Stable u then ((stable_iff u).mp h).choose else 0

lemma rep {u : Stream} (h : Stable u) : Agree u (enc (decode u)) := by
  rw [decode, dif_pos h]
  exact ((stable_iff u).mp h).choose_spec

lemma unique {u : Stream} {a b : ℤ} (ha : Agree u (enc a)) (hb : Agree u (enc b)) :
    a = b := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).eventually
    (eventually_gt_atTop (a - b).natAbs)
  obtain ⟨n, h₁, h₂, hn⟩ := (ha.and (hb.and h)).exists
  have he : ((a - b : ℤ) : Stage n) = 0 := by
    rw [Int.cast_sub, sub_eq_zero]
    exact h₁.symm.trans h₂
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)
  simpa using hn

lemma ontoI (z : ℤ) : ∃ u, Stable u ∧ decode u = z := by
  have e : Agree (enc z) (enc z) := Eventually.of_forall fun _ => rfl
  have h := (stable_iff _).mpr ⟨z,e⟩
  exact ⟨_,h,unique (rep h) e⟩

def phase (u : Stream) (n : ℕ) : UnitAddCircle := ZMod.toAddCircle (u n)

lemma bounds (u : Stream) (n : ℕ) : 0 ≤ pos u n ∧ pos u n < 1 := by
  unfold pos
  refine ⟨by positivity, (div_lt_one (by positivity)).2 ?_⟩
  exact_mod_cast (u n).val_lt

lemma gap_eq (u v : Stream) (m n : ℕ) :
    gap u v m n = dist (phase u m) (phase v n) := by
  unfold phase
  rw [dist_eq_norm, ZMod.toAddCircle_apply, ZMod.toAddCircle_apply, ← AddCircle.coe_sub]
  let t := pos u m - pos v n
  change min |t| (abs (|t| - 1)) = ‖(t : UnitAddCircle)‖
  have ht : |t| ≤ 1 := by
    unfold t
    obtain ⟨a,b⟩ := bounds u m
    obtain ⟨c,d⟩ := bounds v n
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he : ‖(t : UnitAddCircle)‖ = ‖((|t| : ℝ) : UnitAddCircle)‖ := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, AddCircle.coe_neg, norm_neg]
  rw [he]
  have h0 := abs_nonneg t
  have h1 : |(|t| - 1)| = 1 - |t| := by rw [abs_of_nonpos (by linarith)]; ring

  by_cases h : |t| ≤ 1 / 2
  · rw [min_eq_left (by linarith), (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
      (by rw [abs_abs, abs_one]; exact h), abs_abs]
  · have e : ((|t| : ℝ) : UnitAddCircle) = ((|t| - 1 : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    rw [min_eq_right (by linarith), e, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
      (by rw [abs_one]; linarith)]

def evalC (u : Stream) := limUnder atTop (phase u)

lemma coh (u : Stream) : Coherent u ↔ CauchySeq (phase u) := by
  simp only [Coherent, gap_eq, Metric.cauchySeq_iff]

lemma conv {u : Stream} (h : Coherent u) : Tendsto (phase u) atTop (𝓝 (evalC u)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ((coh u).mp h))

lemma result {u : Stream} {x : UnitAddCircle} (h : Tendsto (phase u) atTop (𝓝 x)) :
    Coherent u ∧ evalC u = x := by
  have hu := (coh u).mpr h.cauchySeq
  exact ⟨hu, tendsto_nhds_unique (conv hu) h⟩

lemma ontoC (x : UnitAddCircle) : ∃ v, Coherent v ∧ evalC v = x := by
  obtain ⟨r⟩ := x
  let d (n : ℕ) : ℝ := ((2 ^ n : ℕ) : ℝ)
  let k (n : ℕ) := ⌊r * d n⌋
  have hd : Tendsto d atTop atTop := by
    simpa [d] using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hl : Tendsto (fun n => (k n : ℝ) / d n) atTop (𝓝 r) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (tendsto_inv_atTop_zero.comp hd)
    have hp : 0 < d n := by unfold d; positivity
    change dist _ _ ≤ (d n)⁻¹
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hp).mpr
      (Int.floor_le _))), neg_sub, ← one_div, sub_le_iff_le_add, ← add_div,
      le_div_iff₀ hp, add_comm]
    exact (Int.lt_floor_add_one _).le
  refine ⟨fun n => (k n : Stage n), result ?_⟩
  unfold phase
  simp only [ZMod.toAddCircle_intCast]
  exact ((AddCircle.continuous_mk' (1 : ℝ)).tendsto r).comp hl

lemma pairing {u v : Stream} (hu : Stable u) (hv : Coherent v) :
    Coherent (u * v) ∧ evalC (u * v) = decode u • evalC v := by
  apply result
  apply ((conv hv).const_smul (decode u)).congr'
  filter_upwards [rep hu] with n hn
  change decode u • ZMod.toAddCircle (v n) = ZMod.toAddCircle (u n * v n)
  rw [hn, enc, ← map_zsmul, zsmul_eq_mul]

def character (x : UnitAddCircle) : ContinuousAddMonoidHom ℤ UnitAddCircle where
  toFun n := n • x
  map_zero' := zero_smul ℤ x
  map_add' n m := add_smul n m x
  continuous_toFun := continuous_of_discreteTopology

def dual : UnitAddCircle ≃ₜ ContinuousAddMonoidHom ℤ UnitAddCircle where
  toFun := character
  invFun χ := χ 1
  left_inv x := one_smul ℤ x
  right_inv χ := by
    ext n
    change n • χ 1 = χ n
    rw [← map_zsmul, zsmul_eq_mul, mul_one, Int.cast_id]
  continuous_toFun := by
    apply ContinuousAddMonoidHom.continuous_of_continuous_uncurry
    exact continuous_prod_of_discrete_right.mpr fun n => continuous_zsmul n
  continuous_invFun := continuous_eval_const 1

lemma dual_add (x y : UnitAddCircle) : dual (x + y) = dual x + dual y := by
  ext n
  exact smul_add n x y

end OMA.S_mo_510372_c2

open OMA.S_mo_510372_c2

theorem OMA.solution : type_of% @OMA.S_mo_510372_c2.main := by
  refine ⟨decode, evalC, ontoI, ontoC, ?_, ?_, fun _ _ hu hv => pairing hu hv, ?_⟩
  · intro u v hu hv
    have e : Agree (u + v) (enc (decode u + decode v)) := by
      filter_upwards [rep hu, rep hv] with n h k
      simp only [Pi.add_apply, h, k, enc, Int.cast_add]
    have hs := (stable_iff _).mpr ⟨_,e⟩
    refine ⟨⟨?_, ?_⟩, hs, unique (rep hs) e⟩
    · intro he
      filter_upwards [rep hu, rep hv] with n h k
      rw [h,k,he]
    · intro he
      apply unique (rep hu)
      filter_upwards [he, rep hv] with n h k
      exact h.trans k
  · intro u v hu hv
    have hd : Tendsto (fun n => gap u v n n) atTop (𝓝 (dist (evalC u) (evalC v))) := by
      simp only [gap_eq]
      exact (conv hu).dist (conv hv)
    have hs : Tendsto (phase (u + v)) atTop (𝓝 (evalC u + evalC v)) := by
      apply ((conv hu).add (conv hv)).congr'
      exact Eventually.of_forall fun n => (map_add ZMod.toAddCircle (u n) (v n)).symm
    refine ⟨⟨?_, fun h => dist_eq_zero.mp (tendsto_nhds_unique hd h)⟩,
      (result hs).1, (result hs).2, hd⟩
    intro h
    rw [h, dist_self] at hd
    exact hd
  · exact ⟨dual, dual_add, fun _ _ hu hv => (pairing hu hv).2⟩
