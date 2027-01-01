import OMAStatements.S_mo_300048_c2

open OMA.S_mo_300048_c2

private lemma balance (u v s : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hu' : u < 2*s) (hv' : v < 2*s) :
    u*v < v*s + u*s := by
  nlinarith [mul_lt_mul_of_pos_left hu' hv, mul_lt_mul_of_pos_left hv' hu]

theorem OMA.solution : type_of% @OMA.S_mo_300048_c2.main := by
  intro V inst dec M a b S p F T s r hr separation short cover gap i j
  have hp := T.onSurface
  constructor
  · intro e
    let u := S.n (p i) (p i) - S.n (p i) (p j)
    let v := S.n (p j) (p j) - S.n (p j) (p i)
    have pos (x y : V) (h : x ≠ y) :
        0 < S.n (p x) (p x) - S.n (p x) (p y) :=
      lt_of_lt_of_le (mul_pos S.positive (sq_pos_of_pos
        (dist_pos.mpr (T.injective.ne h)))) (S.lower _ (hp x) _ (hp y))
    have hu : 0 < u := pos i j e.1
    have hv : 0 < v := pos j i e.1.symm
    have hu' : u < 2*s := lt_of_le_of_lt (S.upper _ (hp i) _ (hp j)) (short i j e)
    have hv' : v < 2*s := by
      apply lt_of_le_of_lt (S.upper _ (hp j) _ (hp i))
      rw [dist_comm]
      exact short i j e
    let L : Dual3 := v • S.n (p i) + u • S.n (p j)
    have strict (k : V) (ki : k ≠ i) (kj : k ≠ j) : L (p k) < L (p i) := by
      have hi := mul_le_mul_of_nonneg_left
        ((separation i k ki.symm).trans (S.lower _ (hp i) _ (hp k))) hv.le
      have hj := mul_le_mul_of_nonneg_left
        ((separation j k kj.symm).trans (S.lower _ (hp j) _ (hp k))) hu.le
      have eq : u*v = u * (S.n (p j) (p j) - S.n (p j) (p i)) := rfl
      simp only [L, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      linarith only [hi, hj, eq, balance u v s hu hv hu' hv']
    refine ⟨e.1, L, ?_, ?_, strict⟩
    · obtain ⟨f, hf, _, _⟩ := e.2
      have h : ¬ f ⊆ ({i,j} : Finset V) := by
        intro sub
        have hc := Finset.card_le_card sub
        rw [T.triangles f hf] at hc
        simp [e.1] at hc
      obtain ⟨k, _, hk⟩ := Finset.not_subset.mp h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      intro hz
      have bad := strict k hk.1 hk.2
      simp [hz] at bad
    · simp only [L, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, u, v]
      ring
  · rintro ⟨hne, l, hl, eq, maximal⟩
    obtain ⟨x, hx, c, hc, rfl⟩ := S.gauss l hl
    obtain ⟨w, hw, rfl⟩ := T.realizes.surjOn hx
    obtain ⟨f, hf, hwf⟩ := Set.mem_iUnion₂.mp hw
    obtain ⟨k, _, hk⟩ := cover f hf w hwf
    have hmax : (c • S.n (T.chart w)) (p k) ≤ (c • S.n (T.chart w)) (p i) := by
      by_cases ki : k = i
      · exact le_of_eq (congrArg _ (congrArg p ki))
      by_cases kj : k = j
      · rw [kj, eq]
      exact (maximal k ki kj).le
    have near (m : V) (hm : (c • S.n (T.chart w)) (p k) ≤
        (c • S.n (T.chart w)) (p m)) : dist (T.chart w) (p m) ≤ r := by
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul] at hm
      have h := le_of_mul_le_mul_left hm hc
      have bounds := (S.lower _ hx _ (hp m)).trans
        ((sub_le_sub_left h (S.n (T.chart w) (T.chart w))).trans
          ((S.upper _ hx _ (hp k)).trans hk))
      have hs := le_of_mul_le_mul_left bounds S.positive
      nlinarith
    by_contra h
    have tri := dist_triangle (p i) (T.chart w) (p j)
    rw [dist_comm (p i) (T.chart w)] at tri
    linarith [near i hmax, near j (hmax.trans_eq eq), gap i j hne h]
