import OMAStatements.S_mo_194272_c2
open MeasureTheory Filter Topology Metric OMA.S_mo_194272_c2
variable {n : ℕ}

private theorem properAdded (φ : Space n → ℚ) (v : Primitive n) :
    (added φ v).1 ≠ 0 := by
  intro h
  have hz : Finset.univ.gcd (fun i => (v.val i).natAbs) = 0 := by
    apply Finset.gcd_eq_zero_iff.mpr
    intro i _
    have hi := DFunLike.congr_fun h (Pi.single i 1)
    simp [added, Pi.single_apply] at hi
    simp [hi]
  exact one_ne_zero (v.property.symm.trans hz)

private theorem offWall (w : Wall n) (hw : w.1 ≠ 0) :
    ∀ᵐ x ∂volume, value w x ≠ 0 := by
  let S := AffineSubspace.comap w.1.toLinearMap.toAffineMap
    (affineSpan ℝ ({-w.2} : Set ℝ))
  have mem (x : Space n) : x ∈ S ↔ value w x = 0 := by
    simp [S, AffineSubspace.mem_comap, value, eq_neg_iff_add_eq_zero]
  have hS : S ≠ ⊤ := by
    intro ht
    have a (x : Space n) := (mem x).mp (by rw [ht]; trivial)
    have b := a 0
    simp [value] at b
    apply hw
    ext x
    simpa [value, b] using a x
  rw [ae_iff]
  have eq : (S : Set (Space n)) = {x | value w x = 0} := Set.ext mem
  simpa [eq] using (Measure.addHaar_affineSubspace volume S hS)

private theorem ray (w : Wall n) (x d : Space n) (r : ℝ) :
    value w x * value w (x + r • d) =
      value w x ^ 2 + r * (value w x * w.1 d) := by
  simp only [value, map_add, map_smul, smul_eq_mul]
  ring

private theorem necessary {A : Set (Wall n)} {x : Space n}
    (hx : x ∈ chamber A x) (hb : Bornology.IsBounded (chamber A x)) :
    x ∈ blocked A := by
  intro d hd
  by_contra! h
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_ball x).mp hb
  have rp : 0 < r := by simpa using (mem_ball.mp (hr hx))
  have hm : x + r • d ∈ chamber A x := by
    intro w hw
    rw [ray, pow_two]
    exact add_pos_of_pos_of_nonneg (hx w hw) (mul_nonneg rp.le (h w hw))
  have := mem_ball.mp (hr hm)
  simp [dist_eq_norm, norm_smul, hd, abs_of_pos rp] at this

private theorem sufficient (A : ℕ → Set (Wall n)) (ha : Monotone A)
    (x : Space n) (hx : x ∈ blocked (⋃ k, A k)) :
    ∃ k, Bornology.IsBounded (chamber (A k) x) := by
  let U := fun k : ℕ => {d : Space n | ∃ w ∈ A k,
    value w x ^ 2 + (k : ℝ) * (value w x * w.1 d) < 0}
  have op (k : ℕ) : IsOpen (U k) := by
    simp only [U, Set.ofPred_exists]
    apply isOpen_iUnion
    intro w
    by_cases hw : w ∈ A k
    · simp only [hw, true_and]
      exact isOpen_lt (continuous_const.add (continuous_const.mul
        (continuous_const.mul w.1.continuous))) continuous_const
    · simp [hw]
  have mono : Monotone U := by
    intro k l h d hd
    obtain ⟨w, hw, hn⟩ := hd
    refine ⟨w, ha h hw, ?_⟩
    have neg : value w x * w.1 d ≤ 0 := by
      by_contra! hp
      exact (not_lt.mpr (add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) hp.le))) hn
    exact lt_of_le_of_lt (add_le_add_right
      (mul_le_mul_of_nonpos_right (Nat.cast_le.mpr h) neg) _) hn
  have cov : sphere (0 : Space n) 1 ⊆ ⋃ k, U k := by
    intro d hd
    obtain ⟨w, hw, hn⟩ := hx d (by simpa using hd)
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hw
    obtain ⟨l, hl⟩ := exists_nat_gt (value w x ^ 2 / -(value w x * w.1 d))
    have h := (div_lt_iff₀ (neg_pos.mpr hn)).mp
      (hl.trans_le (Nat.cast_le.mpr (le_max_right k l)))
    exact Set.mem_iUnion.mpr ⟨max k l, w, ha (le_max_left _ _) hk, by linarith⟩
  obtain ⟨k, hk⟩ := (isCompact_sphere (0 : Space n) 1).elim_directed_cover U op cov mono.directed_le
  refine ⟨k, (isBounded_iff_subset_closedBall x).mpr ⟨k, ?_⟩⟩
  intro y hy
  rw [mem_closedBall, dist_eq_norm]
  by_contra! h
  have hp : 0 < ‖y - x‖ := lt_of_le_of_lt (by positivity) h
  let d := ‖y - x‖⁻¹ • (y - x)
  have hd : d ∈ sphere (0 : Space n) 1 := by
    rw [mem_sphere, dist_zero_right]
    simp [d, norm_smul, hp.ne']
  obtain ⟨w, hw, hn⟩ := hk hd
  have he : x + ‖y - x‖ • d = y := by
    simp [d, smul_smul, hp.ne']
  have ht := hy w hw
  have ht' := ray w x d ‖y - x‖
  rw [he] at ht'
  have neg : value w x * w.1 d ≤ 0 := by
    by_contra! hg
    exact (not_lt.mpr (add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) hg.le))) hn
  linarith [mul_le_mul_of_nonpos_right h.le neg]


private theorem limitVolume (A : ℕ → Set (Wall n)) (ha : Monotone A)
    (B : Set (Wall n)) (hu : (⋃ k, A k) = B) (hc : B.Countable)
    (hp : ∀ w ∈ B, w.1 ≠ 0) :
    Monotone (fun k => total (A k)) ∧
    Tendsto (fun k => total (A k)) atTop (𝓝 (volume (blocked B))) := by
  let T := fun k => {x : Space n | Bornology.IsBounded (chamber (A k) x)}
  have sub (k : ℕ) : A k ⊆ B := hu ▸ Set.subset_iUnion A k
  have mono : Monotone T := by
    intro k l h x hx
    change Bornology.IsBounded (chamber (A k) x) at hx
    change Bornology.IsBounded (chamber (A l) x)
    apply hx.subset
    intro y hy w hw
    exact hy w (ha h hw)
  have off : ∀ᵐ x ∂volume, ∀ k, x ∈ chamber (A k) x := by
    have := hc.to_subtype
    have hh : ∀ᵐ x ∂volume, ∀ w : B, value w.val x ≠ 0 :=
      ae_all_iff.mpr (fun w => offWall w.val (hp _ w.property))
    filter_upwards [hh] with x h k w hw
    exact mul_self_pos.mpr (h ⟨w, sub k hw⟩)
  have eq : (fun k => total (A k)) = volume ∘ T := by
    funext k
    apply measure_congr
    filter_upwards [off] with x h
    exact propext (and_iff_right (h k))
  have lim : volume (⋃ k, T k) = volume (blocked B) := by
    apply measure_congr
    filter_upwards [off] with x h
    apply propext
    change x ∈ (⋃ k, T k) ↔ x ∈ blocked B
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩ d hd
      obtain ⟨w, hw, hn⟩ := necessary (h k) hk d hd
      exact ⟨w, sub k hw, hn⟩
    · rw [← hu]
      exact sufficient A ha x
  rw [eq, ← lim]
  exact ⟨fun _ _ h => measure_mono (mono h), tendsto_measure_iUnion_atTop mono⟩

private theorem finiteTotal {A : Set (Wall n)} (ha : A.Finite) : total A ≠ ⊤ := by
  classical
  have := ha.to_subtype
  let C := fun s : Set A => {y : Space n | ∀ w : A,
    if w ∈ s then 0 < value w.val y else value w.val y < 0}
  let I := {s : Set A // Bornology.IsBounded (C s)}
  have hb : Bornology.IsBounded (⋃ i : I, C i.val) :=
    Bornology.isBounded_iUnion.mpr (fun i => i.property)
  apply ne_of_lt
  apply Bornology.IsBounded.measure_lt_top
  apply hb.subset
  rintro x ⟨hx, h⟩
  let s := {w : A | 0 < value w.val x}
  have eq : chamber A x = C s := by
    ext y
    constructor
    · intro hy w
      have hh := hy w.val w.property
      change if 0 < value w.val x then _ else _
      split <;> rcases mul_pos_iff.mp hh with hh | hh <;> linarith
    · intro hy w hw
      have hh := hy ⟨w, hw⟩
      change (if 0 < value w x then 0 < value w y else value w y < 0) at hh
      split at hh
      · exact mul_pos (by assumption) hh
      · have hn := mul_self_pos.mp (hx w hw)
        exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt (by assumption)) hn) hh
  rw [eq] at hx h
  exact Set.mem_iUnion.mpr ⟨⟨s, h⟩, hx⟩

theorem OMA.solution : type_of% @OMA.S_mo_194272_c2.main := by
  intro n H hf hp φ e he
  let A := stage H φ e
  let B := H ∪ Set.range (added φ)
  have ha : Monotone A := by
    intro k l h
    exact Set.union_subset_union (Set.Subset.refl H) (Set.image_mono (Set.Iio_subset_Iio h))
  have hu : (⋃ k, A k) = B := by
    ext w
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hw | ⟨i, _, rfl⟩⟩
      · exact Or.inl hw
      · exact Or.inr ⟨e i, rfl⟩
    · rintro (hw | ⟨v, rfl⟩)
      · exact ⟨0, Or.inl hw⟩
      · obtain ⟨i, rfl⟩ := he v
        exact ⟨i+1, Or.inr ⟨i, Nat.lt_succ_self _, rfl⟩⟩
  have proper : ∀ w ∈ B, w.1 ≠ 0 := by
    rintro w (hw | ⟨v, rfl⟩)
    · exact hp _ hw
    · exact properAdded φ v
  obtain ⟨hm, hl⟩ := limitVolume A ha B hu
    (hf.countable.union (Set.countable_range _)) proper
  have fin (k : ℕ) : total (A k) ≠ ⊤ :=
    finiteTotal (hf.union ((Set.finite_Iio k).image _))
  refine ⟨fin, hm, hl, ?_⟩
  constructor
  · rintro ⟨r, hr⟩
    have ht : Tendsto (fun k => total (A k)) atTop (𝓝 (ENNReal.ofReal r)) := by
      have eq : (fun k => ENNReal.ofReal (total (stage H φ e k)).toReal) =
          (fun k => total (A k)) := funext fun k => ENNReal.ofReal_toReal (fin k)
      rw [← eq]
      exact ENNReal.tendsto_ofReal hr
    exact (tendsto_nhds_unique hl ht).symm ▸ ENNReal.ofReal_ne_top
  · intro h
    exact ⟨_, (ENNReal.tendsto_toReal h).comp hl⟩
