import OMAStatements.S_arxiv_2009_08444

/-!
The bound uses Shulga's argument on the parity classes of best approximations
(https://arxiv.org/abs/2608.01443, Sections 3 and 5). For repeated orbit points,
subtracting a period preserves the torus distance and gives a smaller offset.
The torus distance is the quotient norm of `ℝ³` by the lattice.
-/

noncomputable section

namespace Proof_S_arxiv_2009_08444

open OMA.S_arxiv_2009_08444

abbrev V := Fin 3 → ℝ
abbrev Z := Fin 3 → ℤ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Parity := ZMod 2 × (Fin 3 → ZMod 2)

variable (A : Mat) (α : V)

def lattice : Z →+ E :=
  (WithLp.addEquiv 2 V).symm.toAddMonoidHom.comp
    (A.mulVecLin.toAddMonoidHom.comp ((Int.castAddHom ℝ).compLeft _))

def proj : V →+ E ⧸ (lattice A).range :=
  (QuotientAddGroup.mk' _).comp (WithLp.addEquiv 2 V).symm.toAddMonoidHom

lemma torus_eq (v : V) : torusDist A v = ‖proj A v‖ := by
  refine Eq.trans ?_ (QuotientAddGroup.norm_mk _).symm
  rw [Metric.infDist_eq_iInf, AddMonoidHom.coe_range, iInf_range']
  unfold torusDist iInf
  congr
  funext z
  simp [euclidNorm, EuclideanSpace.dist_eq, lattice, Real.dist_eq]
  rfl

lemma lattice_closed (hA : IsUnit A.det) : IsClosed (Set.range (lattice A)) :=
  ((PiLp.homeomorph 2 _).symm.isClosedEmbedding.comp
    ((A.toLinearEquiv' (A.invertibleOfIsUnitDet hA)).toContinuousLinearEquiv.toHomeomorph.isClosedEmbedding.comp
      (Topology.IsClosedEmbedding.piMap fun _ => Int.isClosedEmbedding_coe_real))).isClosed_range

def rho (q : ℕ) : ℝ := ‖q • proj A α‖

def errorVec : ℤ × Z →+ E := (zmultiplesHom E (WithLp.toLp 2 α)).coprod (-lattice A)

lemma mk_error (u : ℤ × Z) : (errorVec A α u : E ⧸ (lattice A).range) = u.1 • proj A α := by
  simp [errorVec, proj]

lemma rho_attain (hA : IsUnit A.det) (q : ℕ) : ∃ z : Z, ‖errorVec A α (q, z)‖ = rho A α q := by
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (lattice_closed A hA).exists_infDist_eq_dist (Set.range_nonempty _)
    ((q : ℤ) • WithLp.toLp 2 α)
  have h := QuotientAddGroup.norm_mk (S := (lattice A).range) ((q : ℤ) • WithLp.toLp 2 α)
  rw [AddMonoidHom.coe_range, hz, dist_eq_norm, sub_eq_add_neg] at h
  refine ⟨z, ?_⟩
  rw [rho, ← natCast_zsmul]
  exact h.symm

lemma rho_sub_period {p q : ℕ} (hp : rho A α p = 0) (hpq : p ≤ q) : rho A α (q - p) = rho A α q := by
  refine eq_of_abs_sub_nonpos ((abs_norm_sub_norm_le _ _).trans_eq ?_)
  rw [sub_nsmul _ hpq, add_sub_cancel_left, norm_neg]
  exact hp

def Record (q : ℕ) : Prop :=
  0 < q ∧ 0 < rho A α q ∧ ∀ p, 0 < p → p < q → rho A α q < rho A α p

def parity : ℤ × Z →+ Parity := (Int.castAddHom _).prodMap ((Int.castAddHom _).compLeft _)

lemma lower_of_even (u : ℤ × Z) {q : ℕ} (hq : Record A α q) (hu : parity u = 0) (hpos : 0 < u.1)
    (hlt : u.1 < 2 * (q : ℤ)) : 2 * rho A α q < ‖errorVec A α u‖ := by
  have h := fun x : ℤ => (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp
  obtain ⟨a, ha⟩ := h u.1 (congrArg Prod.fst hu)
  choose z hz using fun i => h (u.2 i) (congrFun (congrArg Prod.snd hu) i)
  lift a to ℕ using by omega
  have hv : u = 2 • ((a : ℤ), z) := Prod.ext ha (funext hz)
  have hle := QuotientAddGroup.norm_mk_le_norm (S := (lattice A).range) (m := errorVec A α (a, z))
  rw [mk_error, natCast_zsmul] at hle
  rw [hv, map_nsmul, two_nsmul, ← two_smul ℝ, norm_smul, Real.norm_two]
  linarith [(hq.2.2 a (by omega) (by omega)).trans_le hle]

lemma sum_free_card (s : Finset Parity) (h : ∀ a ∈ s, ∀ b ∈ s, a + b ∉ s) : s.card ≤ 8 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have hd : Disjoint s (s.map (addLeftEmbedding a)) := by
    simp only [Finset.disjoint_right, Finset.mem_map]
    rintro _ ⟨b, hb, rfl⟩
    exact h a ha b hb
  have := (s.disjUnion _ hd).card_le_univ
  rw [Finset.card_disjUnion, Finset.card_map, show Fintype.card Parity = 16 from rfl] at this
  omega

-- A record in this interval yields a nonzero parity class of an optimal integer representative.
-- Halving a combination of representatives rules out duplicate classes and sums of two classes.
lemma card_records (hA : IsUnit A.det) (lo : ℕ) (s : Finset ℕ)
    (hs : ∀ q ∈ s, lo < q ∧ q < 2 * (lo + 1) ∧ Record A α q) : s.card ≤ 8 := by
  choose z hz using rho_attain A α hA
  let u (q : ℕ) : ℤ × Z := (q, z q)
  let b (q : ℕ) : Parity := parity (u q)
  have hx (q : ℕ) : ‖errorVec A α (u q)‖ = rho A α q := hz q
  have hnonzero (i : ℕ) (hi : i ∈ s) : b i ≠ 0 := fun h => by
    obtain ⟨hil, _, hir⟩ := hs i hi
    have hh := lower_of_even A α (u i) hir h (by dsimp [u]; omega) (by dsimp [u]; omega)
    rw [hx] at hh
    linarith [hir.2.1]
  have hordered (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) (hij : i < j) (h : b i = b j) : False := by
    obtain ⟨hil, _, hir⟩ := hs i hi
    obtain ⟨_, hju, hjr⟩ := hs j hj
    have hh := lower_of_even A α (u j - u i) hir (by rw [map_sub]; exact sub_eq_zero.2 h.symm)
      (by dsimp [u]; omega) (by dsimp [u]; omega)
    have ht := norm_sub_le (errorVec A α (u j)) (errorVec A α (u i))
    rw [← map_sub, hx, hx] at ht
    linarith [hjr.2.2 i hir.1 hij]
  have htriple (i j k : ℕ) (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) (hij : i < j)
      (hsum : b i + b j + b k = 0) : False := by
    obtain ⟨hil, hiu, hir⟩ := hs i hi
    obtain ⟨hjl, hju, hjr⟩ := hs j hj
    obtain ⟨hkl, hku, hkr⟩ := hs k hk
    have h0 (m) : 0 ≤ 2 * rho A α m := mul_nonneg zero_le_two (norm_nonneg _)
    have h₁ := pow_lt_pow_left₀ (lower_of_even A α (u i + u j - u k) hir
      (by simpa [b, ZModModule.sub_eq_add] using hsum) (by dsimp [u]; omega) (by dsimp [u]; omega))
      (h0 i) two_ne_zero
    have h₂ := pow_lt_pow_left₀ (lower_of_even A α (u i - u j + u k) hir
      (by simpa [b, ZModModule.sub_eq_add] using hsum) (by dsimp [u]; omega) (by dsimp [u]; omega))
      (h0 i) two_ne_zero
    have h₃ := pow_lt_pow_left₀ (lower_of_even A α (-u i + u j + u k) hkr
      (by simpa [b, ZModModule.neg_eq_self] using hsum) (by dsimp [u]; omega) (by dsimp [u]; omega))
      (h0 k) two_ne_zero
    have hj' := pow_lt_pow_left₀ (hjr.2.2 i hir.1 hij) (norm_nonneg _) two_ne_zero
    have h₄ := sq_nonneg ‖errorVec A α (u i) + errorVec A α (u j) + errorVec A α (u k)‖
    simp only [map_add, map_sub, map_neg, norm_add_sq_real, norm_sub_sq_real, norm_neg,
      inner_add_left, inner_sub_left, inner_neg_left, hx] at h₁ h₂ h₃ h₄
    linarith
  have hinj : Set.InjOn b s := fun i hi j hj h => by
    rcases lt_trichotomy i j with hij | hij | hij
    exacts [(hordered i j hi hj hij h).elim, hij, (hordered j i hj hi hij h.symm).elim]
  rw [← Finset.card_image_of_injOn hinj]
  refine sum_free_card _ ?_
  simp only [Finset.mem_image]
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ ⟨k, hk, heq⟩
  have hsum : b i + b j + b k = 0 := by rw [← heq, ZModModule.add_self]
  rcases lt_trichotomy i j with h | rfl | h
  · exact htriple i j k hi hj hk h hsum
  · exact hnonzero k hk (heq.trans (ZModModule.add_self _))
  · exact htriple j i k hj hi hk h (by rwa [add_comm (b j)])

def offsets (K : ℕ) : Finset ℕ := (Finset.Icc 1 K).filter fun q => 0 < rho A α q

lemma mem_offsets {K q : ℕ} : q ∈ offsets A α K ↔ 0 < q ∧ q ≤ K ∧ 0 < rho A α q := by
  simp [offsets, Nat.succ_le_iff, and_assoc]

-- An earlier zero offset is a period, so subtracting it would give an earlier minimizer.
lemma record_min (K : ℕ) (hne : (offsets A α K).Nonempty) :
    ∃ q ∈ offsets A α K, Record A α q ∧ ∀ p ∈ offsets A α K, rho A α q ≤ rho A α p := by
  obtain ⟨q, hq, hmin⟩ := (offsets A α K).exists_min_image (fun q => toLex (rho A α q, q)) hne
  simp only [Prod.Lex.toLex_le_toLex] at hmin
  obtain ⟨h1, hK, h3⟩ := (mem_offsets A α).1 hq
  refine ⟨q, hq, ⟨h1, h3, fun p hp hpq => ?_⟩, fun p hp => (hmin p hp).elim le_of_lt fun h => h.1.le⟩
  by_cases h : 0 < rho A α p
  · exact (hmin p ((mem_offsets A α).2 ⟨hp, by omega, h⟩)).resolve_right fun h' => hpq.not_ge h'.2
  · have hper := rho_sub_period A α (le_antisymm (not_lt.1 h) (norm_nonneg _)) hpq.le
    have := hmin (q - p) ((mem_offsets A α).2 ⟨by omega, by omega, hper ▸ h3⟩)
    rw [hper] at this
    have := (this.resolve_left (lt_irrefl _)).2
    omega

lemma offset (m n : ℕ) : torusDist A (((m : ℝ) - n) • α) = rho A α (Nat.dist m n) := by
  rw [rho, ← show ((m : ℤ) - n).natAbs = Nat.dist m n by unfold Nat.dist; omega,
    norm_natAbs_smul, ← map_zsmul, torus_eq, ← Int.cast_smul_eq_zsmul ℝ]
  simp

lemma distance_bound (hA : IsUnit A.det) (N : ℕ) : (distances A α N).encard ≤ 9 := by
  classical
  let records := (Finset.Icc 1 (N - 1)).filter fun q => N / 2 < q ∧ Record A α q
  let values := insert (sInf (rho A α '' offsets A α (N / 2))) (records.image (rho A α))
  have hcard : records.card ≤ 8 := by
    refine card_records A α hA (N / 2) _ fun q hq => ?_
    simp only [records, Finset.mem_filter, Finset.mem_Icc] at hq
    exact ⟨hq.2.1, by omega, hq.2.2⟩
  have hsubset : distances A α N ⊆ values := by
    rintro _ ⟨n, hn, ⟨m, hm, hpos⟩, rfl⟩
    rw [Finset.mem_Icc] at hn
    have hmem : ∀ m ∈ Finset.Icc 1 N, 0 < torusDist A (((m : ℝ) - n) • α) →
        Nat.dist m n ∈ offsets A α (max (n - 1) (N - n)) := fun m hm hp => by
      rw [offset] at hp
      rw [Finset.mem_Icc] at hm
      refine (mem_offsets A α).2 ⟨Nat.pos_of_ne_zero fun h => ?_, by unfold Nat.dist; omega, hp⟩
      simp [h, rho] at hp
    obtain ⟨q, hq, hr, hmin⟩ := record_min A α _ ⟨_, hmem m hm hpos⟩
    obtain ⟨h1, hK, hp⟩ := (mem_offsets A α).1 hq
    have hleast : nearestDist A α N n = rho A α q := by
      refine IsLeast.csInf_eq ⟨?_, ?_⟩
      · obtain ⟨m, hm, rfl⟩ : ∃ m ∈ Finset.Icc 1 N, Nat.dist m n = q :=
          ⟨if q ≤ N - n then n + q else n - q, by rw [Finset.mem_Icc, Nat.dist]; split <;> omega⟩
        exact ⟨m, hm, (offset A α m n).symm, hp⟩
      · rintro _ ⟨m, hm, rfl, hp⟩
        exact (hmin _ (hmem m hm hp)).trans_eq (offset A α m n).symm
    rw [hleast]
    by_cases h : q ≤ N / 2
    · exact Finset.mem_insert.2 (Or.inl (IsLeast.csInf_eq
        ⟨Set.mem_image_of_mem _ ((mem_offsets A α).2 ⟨h1, h, hp⟩), Set.forall_mem_image.2 fun p hp' =>
          hmin p (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (by omega)) hp')⟩).symm)
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h1, by omega⟩, by omega, hr⟩))
  refine (Set.encard_le_encard hsubset).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans hcard) 1)

end Proof_S_arxiv_2009_08444

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_08444.main := by
  exact fun A hA α N => Proof_S_arxiv_2009_08444.distance_bound A α
    (isUnit_iff_ne_zero.2 fun h => by simp [h] at hA) N
