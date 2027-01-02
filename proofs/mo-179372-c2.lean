import OMAStatements.S_mo_179372_c2

open Filter Finset OMA.S_mo_179372_c2

private noncomputable def block (H : Set ℕ) (a n : ℕ) : Finset ℕ := by
  classical
  exact (range n).filter fun i => a + i + 1 ∈ H

private lemma splitCount (H : Set ℕ) (a n : ℕ) :
    count H (a+n) = count H a + (block H a n).card := by
  classical
  simp only [count, block, card_filter, sum_range_add]

private lemma lower (H : Set ℕ) (N b : ℕ) (hN : 0 < N)
    (hb : ∀ a, b ≤ (block H a N).card) (x : ℝ)
    (hx : Tendsto (fun n : ℕ => (count H n : ℝ) / n) atTop (nhds x)) :
    (b : ℝ) / N ≤ x := by
  have hq (q : ℕ) : q*b ≤ count H (q*N) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Nat.succ_mul, splitCount]
      exact Nat.add_le_add ih (hb _)
  have ht : Tendsto (fun q : ℕ => q*N) atTop atTop :=
    tendsto_atTop_mono (fun q => Nat.le_mul_of_pos_right q hN) tendsto_id
  apply ge_of_tendsto (hx.comp ht)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with q h
  change (b : ℝ) / N ≤ (count H (q*N) : ℝ) / ↑(q*N)
  rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_mul]
  have hc : (q : ℝ)*b ≤ count H (q*N) := by exact_mod_cast hq q
  nlinarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) N)]

private lemma periodicDensity (P : ℕ) (hp : 0 < P) (S : Finset ℕ)
    (hs : S ⊆ range P) :
    Tendsto (fun n : ℕ => (count {a | (a-1)%P ∈ S} n : ℝ) / n)
      atTop (nhds ((S.card : ℝ) / P)) := by
  classical
  let H : Set ℕ := {a | (a-1)%P ∈ S}
  have exactCount (q : ℕ) : count H (q*P) = q*S.card := by
    induction q with
    | zero => simp [count]
    | succ q ih =>
      have he : block H (q*P) P = S := by
        ext i
        by_cases hi : i < P
        · simp [block, H, hi, Nat.mod_eq_of_lt hi]
        · have hn : i ∉ S := fun h => hi (mem_range.mp (hs h))
          simp [block, hi, hn]
      rw [Nat.succ_mul, splitCount, he, ih, Nat.succ_mul]
  have mono : Monotone (count H) := by
    intro a b hab
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [splitCount]
    omega
  have hz : Tendsto (fun n : ℕ => (S.card : ℝ) / n) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (S.card : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
  let x := (S.card : ℝ) / P
  have bounds : ∀ᶠ n : ℕ in atTop, x - (S.card : ℝ)/n ≤ (count H n : ℝ)/n ∧
      (count H n : ℝ)/n ≤ x + (S.card : ℝ)/n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    let q := n/P
    have l : q*P ≤ n := Nat.div_mul_le_self n P
    have u : n ≤ (q+1)*P := by
      have := Nat.mod_add_div n P
      have := Nat.mod_lt n hp
      dsimp [q]
      rw [add_mul, one_mul, mul_comm]
      omega
    have hl := mono l
    have hu := mono u
    rw [exactCount] at hl hu
    have L : (q : ℝ)*P ≤ n := by exact_mod_cast l
    have U : (n : ℝ) ≤ ((q : ℝ)+1)*P := by exact_mod_cast u
    have A : (q : ℝ)*S.card ≤ count H n := by exact_mod_cast hl
    have B : (count H n : ℝ) ≤ ((q : ℝ)+1)*S.card := by exact_mod_cast hu
    have cp := Nat.cast_nonneg (α := ℝ) P
    have cs := Nat.cast_nonneg (α := ℝ) S.card
    dsimp [x]
    constructor
    · field_simp
      nlinarith [mul_le_mul_of_nonneg_right U cs, mul_le_mul_of_nonneg_right A cp]
    · field_simp
      nlinarith [mul_le_mul_of_nonneg_right L cs, mul_le_mul_of_nonneg_right B cp]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := x)).sub hz)
    (by simpa using (tendsto_const_nhds (x := x)).add hz)
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

private lemma pad (k N : ℕ) (D R : Finset ℕ) (hk : 0 < k) (hm : 0 < D.sup id)
    (hr : Covers k D N R) :
    ∃ x ∈ densities k D, x ≤ ((R.card : ℝ) + D.sup id) / ((N : ℝ) + D.sup id) := by
  classical
  let M := D.sup id
  let P := N + M
  let S := R ∪ Ico N P
  have hp : 0 < P := by unfold P M; omega
  have hs : S ⊆ range P := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact mem_range.mpr (lt_of_lt_of_le (mem_range.mp (hr.1 h)) (Nat.le_add_right _ _))
    · exact mem_range.mpr (mem_Ico.mp h).2
  refine ⟨(S.card : ℝ) / P, ⟨{a | (a-1)%P ∈ S}, ?_, periodicDensity P hp S hs⟩, ?_⟩
  · intro a ha d hd
    let r := (a-1)%P
    have hrp : r < P := Nat.mod_lt _ hp
    have lift (j : ℕ) (hj : r+j*d ∈ S) : (a+j*d-1)%P ∈ S := by
      rw [show a+j*d-1 = a-1+j*d by omega, ← Nat.mod_add_mod,
        Nat.mod_eq_of_lt (show r+j*d < P from mem_range.mp (hs hj))]
      exact hj
    by_cases h : r+(k-1)*d < N
    · obtain ⟨j, hj, hm⟩ := hr.2 r d hd h
      exact ⟨j, hj, lift j (mem_union_left _ hm)⟩
    have hex : ∃ j : ℕ, N ≤ r+j*d := ⟨k-1, by omega⟩
    let j := Nat.find hex
    have hj : j ≤ k-1 := Nat.find_min' hex (show N ≤ r+(k-1)*d by omega)
    refine ⟨j, by omega, lift j (mem_union_right _ (mem_Ico.mpr ⟨Nat.find_spec hex, ?_⟩))⟩
    by_cases hj0 : j = 0
    · simpa [hj0] using hrp
    have prev : ¬ N ≤ r+(j-1)*d := Nat.find_min hex (show j-1 < j by omega)
    have hdM : d ≤ M := Finset.le_sup (f := id) hd
    rw [show j*d = (j-1)*d+d by rw [← Nat.succ_mul, show (j-1).succ = j by omega]]
    unfold P
    omega
  · have hc : S.card ≤ R.card + M := by
      apply (card_union_le _ _).trans
      simp [Nat.card_Ico, P]
    change _ ≤ ((R.card : ℝ) + M) / ((N : ℝ) + M)
    rw [← Nat.cast_add N M]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hc

theorem OMA.solution : type_of% @OMA.S_mo_179372_c2.main := by
  classical
  intro k D hk hD pos
  let m := D.min' hD
  have hd : m ∈ D := D.min'_mem hD
  have hm : 0 < m := pos m hd
  have hM : 0 < D.sup id := lt_of_lt_of_le hm (Finset.le_sup (f := id) hd)
  have base : 1 / (k : ℝ) ∈ lowerBounds (densities k D) := by
    rintro y ⟨H, hit, hy⟩
    have eq : 1 / (k : ℝ) = (m : ℝ) / ↑(k*m) := by
      rw [Nat.cast_mul]
      field_simp
    rw [eq]
    apply lower H (k*m) m (by positivity) _ y hy
    intro t
    have allHits (i : ℕ) := hit (t+i+1) (by omega) m hd
    choose j hj hjH using allHits
    let f := fun i => i + j i * m
    have rem (i : ℕ) (hi : i ∈ range m) : f i % m = i := by
      simp [f, Nat.mod_eq_of_lt (mem_range.mp hi)]
    have inj : Set.InjOn f (↑(range m) : Set ℕ) := by
      intro i hi l hl e
      exact (rem i hi).symm.trans ((congrArg (· % m) e).trans (rem l hl))
    have sub : (range m).image f ⊆ block H t (k*m) := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
      have hle := Nat.mul_le_mul_right m (hj i)
      rw [Nat.succ_mul] at hle
      have hi' := mem_range.mp hi
      unfold f
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
      rw [show t+(i+j i*m)+1 = t+i+1+j i*m by omega]
      exact hjH i
    simpa only [card_image_of_injOn inj, card_range] using card_le_card sub
  have empty : Covers k D ((k-1)*m) ∅ := by
    refine ⟨empty_subset _, ?_⟩
    intro a d hd' ha
    have hle := Nat.mul_le_mul_left (k-1) (D.min'_le d hd')
    change (k-1)*m ≤ (k-1)*d at hle
    omega
  obtain ⟨z, hz, hzu⟩ := pad k _ D _ hk hM empty
  refine ⟨le_csInf ⟨z, hz⟩ base, (csInf_le ⟨_, base⟩ hz).trans ?_, ?_⟩
  · simpa [m] using hzu
  intro N hn
  have hex : ∃ c : ℕ, ∃ R, Covers k D N R ∧ R.card = c := by
    refine ⟨_, range N, ⟨Subset.rfl, ?_⟩, rfl⟩
    intro a d _ h
    exact ⟨0, hk, mem_range.mpr (by simp; omega)⟩
  obtain ⟨R, hr, he⟩ := Nat.find_spec hex
  have least : IsLeast {c | ∃ T, Covers k D N T ∧ T.card = c} R.card := by
    refine ⟨⟨R, hr, rfl⟩, ?_⟩
    intro c hc
    rw [he]
    exact Nat.find_min' hex hc
  obtain ⟨x, hx, hux⟩ := pad k N D R hk hM hr
  have lb : (R.card : ℝ) / N ∈ lowerBounds (densities k D) := by
    rintro y ⟨H, hit, hy⟩
    apply lower H N R.card hn _ y hy
    intro t
    apply least.2
    refine ⟨block H t N, ⟨filter_subset _ _, ?_⟩, rfl⟩
    intro a d hd h
    obtain ⟨j, hj, hjH⟩ := hit (t+a+1) (by omega) d hd
    have hle := Nat.mul_le_mul_right d (show j ≤ k-1 by omega)
    refine ⟨j, hj, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩
    rwa [show t+(a+j*d)+1 = t+a+1+j*d by omega]
  exact ⟨R.card, least, le_csInf ⟨x, hx⟩ lb, (csInf_le ⟨_, lb⟩ hx).trans hux⟩
