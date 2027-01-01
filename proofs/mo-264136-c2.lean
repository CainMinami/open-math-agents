import OMAStatements.S_mo_264136_c2

open OMA.S_mo_264136_c2 Matrix Filter Topology

private theorem covers (q : ℚ) : ∀ᶠ b : ℕ in atTop, q ∈ alphabet b := by
  filter_upwards [eventually_ge_atTop q.num.natAbs, eventually_ge_atTop q.den] with b hn hd
  have hp := q.den_pos
  refine Finset.mem_image.mpr ⟨(q.num.toNat, (-q.num).toNat, q.den - 1), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    omega
  · dsimp
    rw [Nat.sub_add_cancel hp]
    have h : (↑q.num.toNat : ℚ) - ↑(-q.num).toNat = ↑q.num := by
      exact_mod_cast (show (q.num.toNat : ℤ) - (-q.num).toNat = q.num by omega)
    rw [h, Rat.num_div_den]

private theorem coversGrid {n k} (Q : QMat n k) : ∀ᶠ b in atTop, Q ∈ grid n k b := by
  have h : ∀ᶠ b in atTop, ∀ i j, Q i j ∈ alphabet b :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => covers (Q i j)
  filter_upwards [h] with b hb
  exact Finset.mem_image.mpr ⟨fun i j => ⟨Q i j, hb i j⟩, Finset.mem_univ _, rfl⟩

private theorem rationalBelow {n k m} (v : Fin m → Fin n → ℝ) (d : Fin m → Fin m → ℝ)
    (A : Mat n k) (ha : valid v A) (r : ℝ) (hr : loss v d A < r) :
    ∃ R : QMat n k, valid v (castMat R) ∧ loss v d (castMat R) < r := by
  have g : Continuous (gram (n := n) (k := k)) :=
    continuous_id.matrix_transpose.matrix_mul continuous_id
  have p (i : Fin m) : Continuous (fun B : Mat n k => imageVec B (v i)) :=
    ((continuous_id.matrix_mul g.matrix_adjugate).matrix_mul
      continuous_id.matrix_transpose).matrix_mulVec continuous_const
  have c (i j : Fin m) : Continuous (fun B : Mat n k =>
      dot (imageVec B (v i)) (imageVec B (v j))) := by
    unfold dot
    exact continuous_finsetSum _ fun t _ =>
      ((continuous_apply t).comp (p i)).mul ((continuous_apply t).comp (p j))
  have good : ∀ᶠ B in 𝓝 A, valid v B := by
    exact (g.matrix_det.continuousAt.eventually_ne ha.1).and
      (eventually_all.mpr fun i => continuousAt_const.eventually_lt
        (c i i).continuousAt (ha.2 i))
  have cont : ContinuousAt (loss v d (k := k)) A := by
    unfold loss ContinuousAt
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    have nz (t) := (Real.sqrt_pos.2 (ha.2 t)).ne'
    exact (((c i j).continuousAt.div ((c i i).sqrt.mul (c j j).sqrt).continuousAt
      (mul_ne_zero (nz i) (nz j))).sub continuousAt_const).pow 2
  have dense : DenseRange (castMat (n := n) (k := k)) :=
    DenseRange.piMap fun _ => DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨U, sub, op, mem⟩ := mem_nhds_iff.mp
    (good.and (cont.eventually_lt continuousAt_const hr))
  obtain ⟨R, hR⟩ := dense.exists_mem_open op ⟨A, mem⟩
  exact ⟨R, sub hR⟩

theorem OMA.solution : type_of% @OMA.S_mo_264136_c2.main := by
  intro n k m v d feasible ε hε
  let S := loss v d '' {A : Mat n k | valid v A}
  have ne : S.Nonempty := Set.Nonempty.image _ feasible
  obtain ⟨_, ⟨A, ha, rfl⟩, hr⟩ := exists_lt_of_csInf_lt ne (lt_add_of_pos_right _ hε)
  obtain ⟨R, hv, hl⟩ := rationalBelow v d A ha _ hr
  obtain ⟨N, hN⟩ := eventually_atTop.1 (coversGrid R)
  refine ⟨N, fun b hb => ?_⟩
  have mem (T : QMat n k) : T ∈ (candidates k b v).toList ↔
      T ∈ grid n k b ∧ valid v (castMat T) := by
    simp only [Finset.mem_toList, candidates, Finset.mem_filter]
  cases h : search k b v d with
  | none =>
    have empty := List.argmin_eq_none.mp (show
      (candidates k b v).toList.argmin (fun Q => loss v d (castMat Q)) = none from h)
    have hm := (mem R).2 ⟨hN b hb, hv⟩
    simp [empty] at hm
  | some Q =>
    have hm : Q ∈ (candidates k b v).toList.argmin (fun T => loss v d (castMat T)) := h
    obtain ⟨hg, hq⟩ := (mem Q).1 (List.argmin_mem hm)
    have best : ∀ T ∈ grid n k b, valid v (castMat T) →
        loss v d (castMat Q) ≤ loss v d (castMat T) :=
      fun T ht vt => List.le_of_mem_argmin (f := fun X => loss v d (castMat X))
        ((mem T).2 ⟨ht, vt⟩) hm
    have lower : BddBelow S := by
      refine ⟨0, ?_⟩
      rintro _ ⟨B, _, rfl⟩
      unfold loss
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact ⟨Q, rfl, hg, hq, best, csInf_le lower ⟨castMat Q, hq, rfl⟩,
      lt_of_le_of_lt (best R (hN b hb) hv) hl⟩
