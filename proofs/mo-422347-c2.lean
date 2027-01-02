import OMAStatements.S_mo_422347_c2

open Filter Set Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422347_c2.main) := by
  classical
  intro h
  have hc : IsClosed {p : (ℝ → ℝ) × (ℝ → ℝ) | p.1 ≤ p.2} := by
    change IsClosed {p : (ℝ → ℝ) × (ℝ → ℝ) | ∀ i, p.1 i ≤ p.2 i}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le
      ((continuous_apply i).comp continuous_fst) ((continuous_apply i).comp continuous_snd)
  obtain ⟨s, _, total, _, strict, closed⟩ := h (ℝ → ℝ) hc
  let e : ℝ → ℝ → ℝ := fun i j => if i = j then 1 else 0
  have pos (i : ℝ) : (0 : ℝ → ℝ) < e i := by
    refine lt_of_le_not_ge (fun j => ?_) (fun he => ?_)
    · by_cases hij : i = j <;> norm_num [e, hij]
    · have bad := he i
      norm_num [e] at bad
  -- In each coordinate the family is zero outside a singleton.
  have lim : Tendsto e cofinite (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [show {j}ᶜ ∈ (cofinite : Filter ℝ) by simp] with i hi
    simp [e, show i ≠ j from hi]
  let up (i : ℝ) := {j : ℝ | s (e i) (e j)}
  have fin (i : ℝ) : (up i).Finite := by
    have ho : IsOpen {x : ℝ → ℝ | ¬ s (e i) x} :=
      closed.isOpen_compl.preimage (continuous_const.prodMk continuous_id)
    have hm := lim (ho.mem_nhds (show (0 : ℝ → ℝ) ∈ _ from strict _ _ (pos i)))
    change (e ⁻¹' {x : ℝ → ℝ | ¬ s (e i) x})ᶜ.Finite at hm
    simpa [up, Set.preimage, Set.compl_ofPred] using hm
  -- A point outside countably many upper sections dominates all their generators.
  have cnt := Set.countable_iUnion fun n : ℕ => (fin (n : ℝ)).countable
  obtain ⟨i, hi⟩ : ∃ i : ℝ, i ∉ ⋃ n : ℕ, up (n : ℝ) := by
    by_contra! hall
    exact Set.not_countable_univ (α := ℝ) (cnt.mono fun i _ => hall i)
  have sub : Set.range (fun n : ℕ => (n : ℝ)) ⊆ up i := by
    rintro _ ⟨n, rfl⟩
    exact (total _ _).resolve_right fun hn => hi (Set.mem_iUnion.mpr ⟨n, hn⟩)
  exact (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))) ((fin i).subset sub)
