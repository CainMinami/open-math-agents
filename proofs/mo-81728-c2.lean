import OMAStatements.S_mo_81728_c2

open MeasureTheory Filter Set OMA.S_mo_81728_c2
open scoped ENNReal

namespace Grid81728

variable {N m k : ℕ} {p : ℝ}

def cell (a : Fin N → Fin k) : Set (Fin N → ℝ) :=
  univ.pi fun i => Ico ((a i).val / (k : ℝ)) (((a i).val + 1 : ℝ) / k)

def covered (N m k : ℕ) (p : ℝ) :=
  ⋃ a ∈ successful N m k p, cell a

lemma uniqueBin {x : ℝ} {i j : Fin k}
    (hi : x ∈ Ico (i.val / (k : ℝ)) ((i.val + 1 : ℝ) / k))
    (hj : x ∈ Ico (j.val / (k : ℝ)) ((j.val + 1 : ℝ) / k)) : i ≤ j := by
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have h := (div_lt_div_iff_of_pos_right hk).mp (hi.1.trans_lt hj.2)
  have : i.val < j.val + 1 := by exact_mod_cast h
  exact Nat.le_of_lt_succ this

lemma mass (N m k : ℕ) (p : ℝ) :
    volume (covered N m k p) =
      ((successful N m k p).card : ℝ≥0∞) * ENNReal.ofReal (1 / (k : ℝ)) ^ N := by
  have hd : (↑(successful N m k p) : Set (Fin N → Fin k)).PairwiseDisjoint cell := by
    intro a _ b _ hab
    apply Set.disjoint_left.mpr
    intro x ha hb
    apply hab
    funext i
    exact le_antisymm (uniqueBin (ha i trivial) (hb i trivial))
      (uniqueBin (hb i trivial) (ha i trivial))
  have hm : ∀ a ∈ successful N m k p, MeasurableSet (cell a) := by
    intro a _
    exact MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ico)
  have hv (a : Fin N → Fin k) :
      volume (cell a) = ENNReal.ofReal (1 / (k : ℝ)) ^ N := by
    unfold cell
    rw [volume_pi, Measure.pi_pi]
    simp [Real.volume_Ico, ← sub_div]
  unfold covered
  rw [measure_biUnion_finset hd hm]
  simp [hv, nsmul_eq_mul]


lemma inside : covered N m k p ⊆ overlap N m p := by
  classical
  intro x hx
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
  obtain ⟨u, hu, s, hs, h⟩ := (Finset.mem_filter.mp ha).2
  refine ⟨fun i => ?_, u, hu, s, hs, ?_⟩
  · obtain ⟨hl, hr⟩ := hxa i trivial
    have hk : (0 : ℝ) < k := by exact_mod_cast Nat.zero_lt_of_lt (a i).isLt
    refine ⟨le_trans (by positivity) hl, hr.trans_le ?_⟩
    rw [div_le_iff₀ hk, one_mul]
    exact_mod_cast (a i).isLt
  · intro i hi
    obtain ⟨b, hb, he⟩ := h i hi
    exact ⟨b, (hxa i trivial).2.le.trans hb,
      he.trans_le (add_le_add (hxa i trivial).1 le_rfl)⟩

lemma existsCell {x : Fin N → ℝ} (hx : ∀ i, x i ∈ Ico (0 : ℝ) 1) (hk : 0 < k) :
    ∃ a : Fin N → Fin k, x ∈ cell a := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn (i) : 0 ≤ x i * k := mul_nonneg (hx i).1 hk'.le
  have hf (i) : ⌊x i * k⌋₊ < k := by
    rw [Nat.floor_lt (hn i)]
    simpa using mul_lt_mul_of_pos_right (hx i).2 hk'
  refine ⟨fun i => ⟨_, hf i⟩, fun i _ => ?_⟩
  exact ⟨(div_le_iff₀ hk').mpr (Nat.floor_le (hn i)),
    (lt_div_iff₀ hk').mpr (Nat.lt_floor_add_one _)⟩

lemma captured {x : Fin N → ℝ} (hx : x ∈ overlap N m p) :
    ∀ᶠ k in atTop, x ∈ covered N m k p := by
  classical
  obtain ⟨hc, u, hu, s, hs, h⟩ := hx
  have ht : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have margins : ∀ᶠ k : ℕ in atTop, ∀ i ∈ s, ∃ b : Fin 2,
      x i ≤ u + b.val ∧ u + b.val + 2 * (1 / (k : ℝ)) < x i + p := by
    rw [eventually_all_finset]
    intro i hi
    obtain ⟨b, h₁, h₂⟩ := h i hi
    filter_upwards [ht.eventually (gt_mem_nhds
      (show 0 < (x i + p - (u + b.val)) / 2 by linarith))] with k hk
    exact ⟨b, h₁, by linarith⟩
  filter_upwards [margins, ht.eventually (gt_mem_nhds (sub_pos.mpr hu.2)),
    eventually_gt_atTop 0] with k hm htime hk
  obtain ⟨a, ha⟩ := existsCell hc hk
  refine mem_iUnion₂.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ha⟩
  refine ⟨u + 1 / (k : ℝ), ⟨add_nonneg hu.1 (by positivity), ?_⟩, s, hs, ?_⟩
  · linarith
  · intro i hi
    obtain ⟨b, hb, he⟩ := hm i hi
    obtain ⟨hl, hr⟩ := ha i trivial
    rw [add_div] at hr
    refine ⟨b, ?_, ?_⟩
    · rw [add_div]
      linarith
    · linarith

lemma limit (N m : ℕ) (p : ℝ) :
    Tendsto (fun k => volume (covered N m k p)) atTop (nhds (volume (overlap N m p))) := by
  let tail (n : ℕ) := ⋂ k ≥ n, covered N m k p
  have mono : Monotone tail := by
    intro i j hij x hx
    exact mem_iInter₂.mpr fun k hk => mem_iInter₂.mp hx k (hij.trans hk)
  have sub (k) : tail k ⊆ covered N m k p := fun _ hx => mem_iInter₂.mp hx k le_rfl
  have eq : (⋃ n, tail n) = overlap N m p := by
    refine Subset.antisymm (iUnion_subset fun n => (sub n).trans inside) ?_
    intro x hx
    obtain ⟨n, hn⟩ := eventually_atTop.1 (captured hx)
    exact mem_iUnion.mpr ⟨n, mem_iInter₂.mpr hn⟩
  have ht := tendsto_measure_iUnion_atTop (μ := volume) mono
  rw [eq] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun k => measure_mono (sub k)) (fun _ => measure_mono inside)

end Grid81728

theorem OMA.solution : type_of% @OMA.S_mo_81728_c2.main := by
  intro N m t l _ _ _
  simpa only [Grid81728.mass] using Grid81728.limit N m (l / t)
