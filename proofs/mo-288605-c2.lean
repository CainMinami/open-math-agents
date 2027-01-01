import OMAStatements.S_mo_288605_c2
open Matrix MeasureTheory OMA.S_mo_288605_c2

private theorem termAbs {s : ℕ} (B : Matrix (Fin s) (Fin s) ℝ)
    (h : ∀ i j, B i j = 1 ∨ B i j = -1) (σ : Equiv.Perm (Fin s)) :
    |∏ i, B (σ i) i| = 1 := by
  rw [Finset.abs_prod]
  apply Finset.prod_eq_one
  intro i _
  rcases h (σ i) i with e | e <;> simp [e]

private theorem detBound {s : ℕ} (B : Matrix (Fin s) (Fin s) ℝ)
    (h : ∀ i j, B i j = 1 ∨ B i j = -1) : |B.det| ≤ (s.factorial : ℝ) := by
  rw [det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have ht (σ : Equiv.Perm (Fin s)) :
      |Equiv.Perm.sign σ • ∏ i, B (σ i) i| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;>
      simp [e, termAbs B h σ]
  simp [ht, Fintype.card_perm]

private theorem counts {s : ℕ} (B : Matrix (Fin s) (Fin s) ℝ)
    (h : ∀ i j, B i j = 1 ∨ B i j = -1) : imbalance B = |B.permanent| := by
  classical
  unfold imbalance permanent
  congr 1
  rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (termAbs B h σ) with e | e <;>
    norm_num [e]

theorem OMA.solution : type_of% @OMA.S_mo_288605_c2.main := by
  classical
  intro m n A h r d p hr hd hp
  subst r
  have bd : d ≤ (A.rank.factorial : ℝ) := by
    obtain ⟨s,u,v,he⟩ := hd.1
    rw [← he]
    by_cases hz : (A.submatrix u v).det = 0
    · change |(A.submatrix u v).det| ≤ _
      rw [hz, abs_zero]
      positivity
    have hs := A.rank_submatrix_le u v
    rw [rank_of_det_ne_zero hz, Fintype.card_fin] at hs
    refine (detBound _ (fun i j => h (u i) (v j))).trans ?_
    exact_mod_cast Nat.factorial_le hs
  refine ⟨bd, ?_, ?_, ?_⟩
  · intro k hk
    have lt : 2^k * (k-1) < A.rank := by
      rcases hk with e | e
      · exact e
      by_contra! hn
      exact e.not_ge (bd.trans (by exact_mod_cast Nat.factorial_le hn))
    have km : 2^k * (k-1) < m := lt.trans_le (by simpa using A.rank_le_card_height)
    have kn : k ≤ n := by
      have hn : 2^k * (k-1) < n := lt.trans_le (by simpa using A.rank_le_card_width)
      have := Nat.le_mul_of_pos_left (k-1) (by positivity : 0 < 2^k)
      omega
    let v := Fin.castLEEmb kn
    let f : Fin m → Fin k → Bool := fun i j => decide (A i (v j) = 1)
    obtain ⟨b,hb⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f (n := k-1)
      (by simpa [Fintype.card_fun] using km)
    let S := Finset.univ.filter fun i => f i = b
    have hs : k ≤ S.card := by change k-1 < S.card at hb; omega
    obtain ⟨w⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin k) (β := ↥S) (by simpa using hs)
    let u : Fin k ↪ Fin m := w.trans (Function.Embedding.subtype _)
    let g : Fin k → ℝ := fun j => if b j then 1 else -1
    have entry (i j : Fin k) : A (u i) (v j) = g j := by
      have eq : f (u i) = b := (Finset.mem_filter.mp (w i).property).2
      unfold g
      rw [← eq]
      rcases h (u i) (v j) with e | e <;> norm_num [f,e]
    have hg : |∏ j, g j| = 1 := by
      rw [Finset.abs_prod]
      apply Finset.prod_eq_one
      intro j _
      unfold g
      split <;> norm_num
    refine le_trans ?_ (hp.2 (show |(A.submatrix u v).permanent| ∈
        values A (fun B => |B.permanent|) from ⟨k,u,v,rfl⟩))
    simp [permanent, submatrix_apply, entry, Fintype.card_perm, abs_mul, hg]
  · have eq : @boxVolume = (fun {s} (B : Matrix (Fin s) (Fin s) ℝ) => |B.det|) := by
      funext s B
      rw [boxVolume, Measure.addHaar_image_linearMap, LinearMap.det_toLin',
        Real.volume_Icc_pi]
      simp [ENNReal.toReal_ofReal (abs_nonneg _)]
    rw [eq]
    exact hd
  · have eq : values A imbalance = values A (fun B => |B.permanent|) := by
      ext x
      constructor <;> rintro ⟨s,u,v,rfl⟩ <;> refine ⟨s,u,v,?_⟩
      · exact (counts (A.submatrix u v) (fun i j => h (u i) (v j))).symm
      · exact counts (A.submatrix u v) (fun i j => h (u i) (v j))
    rw [eq]
    exact hp
