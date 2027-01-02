import OMAStatements.S_mo_321007_c2

section
open OMA.S_mo_321007_c2
variable {m : ℕ} {s : ℚ} {A : Mat m}

def tot (U : Core m) := ∑ i, ∑ j, U i j

def up (f : Edge m → ℚ) : Core m := fun i j => if h : i < j then f ⟨(i,j),h⟩ else 0

lemma tot_reflect (U : Core m) : tot (reflect s U) = (1 + s) * tot U := by
  simp only [tot, reflect, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => U j i)]
  ring

lemma build (U : Core m) (hu : ∀ i j, j ≤ i → U i j = 0) (hs : s * s = 1)
    (ht : (1 + s) * tot U = 0) :
    Block s (extend (reflect s U)) ∧ ∀ e, entry (extend (reflect s U)) e = U e.1.1 e.1.2 := by
  refine ⟨?_, fun e => by simp [entry, extend, reflect, hu _ _ e.2.le]⟩
  rw [← tot_reflect, tot] at ht
  have h i j : reflect s U j i = s * reflect s U i j := by
    simp only [reflect, mul_add, ← mul_assoc, hs, one_mul, add_comm]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  iterate 2
    rintro (_|i) <;>
      simp [Fintype.sum_option, extend, ht, Finset.sum_comm (f := fun i j => reflect s U j i)]
  · rintro (_|i) (_|j) <;> simp [extend, Finset.mul_sum, ← h]
  · rintro (_|i) <;> simp [extend, reflect, hu]

lemma recov (ha : Block s A) : extend (reflect s (up (entry A))) = A := by
  rw [show reflect s (up (entry A)) = fun i j => A (some i) (some j) by
    ext i j
    rcases lt_trichotomy i j with h|h|h <;>
      simp [reflect, up, entry, h, h.not_gt, ha.2.2, ← ha.2.1 (some j)]]
  ext (_|i) (_|j)
  · exact (ha.2.2 _).symm
  · exact neg_eq_of_add_eq_zero_left ((Fintype.sum_option _).symm.trans (ha.1.2 _))
  · exact neg_eq_of_add_eq_zero_left ((Fintype.sum_option _).symm.trans (ha.1.1 _))
  · rfl

lemma balance (ha : Block 1 A) : tot (up (entry A)) = 0 := by
  have h := ha.1.2 none
  rw [← recov ha] at h
  have t : tot (reflect 1 (up (entry A))) = 0 := by
    simpa [Fintype.sum_option, extend, tot] using h
  rw [tot_reflect] at t
  linarith

lemma spikeLow (p : Edge m) (i j : Fin m) (h : j ≤ i) : spike p i j = 0 := by
  simp [spike]
  rintro rfl rfl
  exact absurd p.2 h.not_gt

lemma spikeEnt (p q : Edge m) : spike p q.1.1 q.1.2 = if q = p then 1 else 0 := by
  simp [spike, Subtype.ext_iff, Prod.ext_iff, ite_and, eq_comm]

lemma natSym (c : ℚ) (v : V m → ℚ) (i j : V m) : naturalPart c v j i = naturalPart c v i j := by
  simp only [naturalPart, eq_comm (a := j)]
  split_ifs <;> subst_vars <;> ring

lemma natTen (c : ℚ) {v : V m → ℚ} (hv : ∑ i, v i = 0) : Tensor (naturalPart c v) := by
  have h i : ∑ j, naturalPart c v i j = 0 := by
    have e j : naturalPart c v i j = c + v i + v j - if i = j then (m + 1) * (c + v i) else 0 := by
      unfold naturalPart; split_ifs <;> subst_vars <;> ring
    simp [e, Finset.sum_add_distrib, hv, V]
    ring
  exact ⟨h, fun j => by simpa only [natSym c v j] using h j⟩

lemma permBl (g : Equiv.Perm (V m)) (h : Block s A) : Block s (relabel g A) :=
  ⟨⟨fun _ => (g.symm.sum_comp _).trans (h.1.1 _),
    fun j => (g.symm.sum_comp (A · (g.symm j))).trans (h.1.2 _)⟩,
    fun _ _ => h.2.1 _ _, fun _ => h.2.2 _⟩

theorem OMA.solution : type_of% @OMA.S_mo_321007_c2.main := by
  intro m hm p
  have : (3 : ℚ) ≤ m := mod_cast hm
  have hm0 : (m : ℚ) ≠ 0 := by linarith
  have hm1 : (m : ℚ) - 1 ≠ 0 := by linarith
  refine ⟨⟨?_, ?_, ?_⟩, ⟨fun _ _ => trivial, fun A ha B hb h => ?_, fun f _ => ?_⟩,
    ⟨fun _ _ => trivial, fun A ha B hb h => ?_, fun f _ => ?_⟩, fun e _ => ?_,
    fun g K c v R ⟨hk,hv,hr⟩ => ⟨⟨permBl g hk, (g.symm.sum_comp v).trans hv, permBl g hr⟩,
      by ext; simp [assemble, relabel, naturalPart]⟩⟩
  · rintro ⟨K,c,v,R⟩ ⟨hk,hv,hr⟩
    have hn := natTen c hv
    constructor <;> intro i <;>
      simp [assemble, Finset.sum_add_distrib, hk.1.1, hk.1.2, hr.1.1, hr.1.2, hn.1, hn.2]
  · rintro ⟨K,c,v,R⟩ ⟨hk,hv,hr⟩ ⟨L,d,w,S⟩ ⟨hl,hw,hs⟩ he
    dsimp only at *
    have e i j : K i j + naturalPart c v i j + R i j = L i j + naturalPart d w i j + S i j :=
      congr_fun₂ he i j
    have diag i : -m * c - (m - 1) * v i = -m * d - (m - 1) * w i := by
      simpa [hk.2.2, hr.2.2, hl.2.2, hs.2.2, naturalPart] using e i i
    have t := Fintype.sum_congr _ _ diag
    simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hv, hw, V, hm0, Nat.cast_add_one_ne_zero] at t
    subst t
    obtain rfl : v = w := funext fun i => mul_left_cancel₀ hm1 (by linarith [diag i])
    obtain rfl : K = L := by
      ext i j
      have := e j i
      rw [hk.2.1, hl.2.1, hr.2.1, hs.2.1] at this
      linarith [e i j]
    obtain rfl : R = S := by ext i j; exact add_left_cancel (e i j)
    rfl
  · intro A ⟨h1, h2⟩
    let c : ℚ := -(∑ i, A i i) / ((m + 1) * m)
    let v i := (-m * c - A i i) / (m - 1)
    have hv : ∑ i, v i = 0 := by
      simp [v, ← Finset.sum_div, V, c]
      field_simp
      simp
    have hn := natTen c hv
    let K : Mat m := fun i j => (A i j - A j i) / 2
    have hk : Block (-1) K := by
      refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun i j => ?_, fun i => ?_⟩ <;>
        simp [K, ← Finset.sum_div, h1, h2] <;> ring
    refine ⟨(K, c, v, A - K - naturalPart c v),
      ⟨hk, hv, ⟨fun i => ?_, fun i => ?_⟩, fun i j => ?_, fun i => ?_⟩, ?_⟩
    iterate 2 simp [Finset.sum_sub_distrib, h1, h2, hk.1.1, hk.1.2, hn.1, hn.2]
    · simp [K, natSym c v i j]
      ring
    · simp [K, naturalPart, v]
      field_simp
      ring
    · ext
      simp [assemble]
  · rw [← recov ha, ← recov hb, h]
  · have b := build (s := -1) (up f) (fun i j h => dif_neg h.not_gt) (by norm_num) (by ring)
    exact ⟨_, b.1, funext fun e => (b.2 e).trans (dif_pos e.2)⟩
  · have h' : up (entry A) = up (entry B) + (entry A p - entry B p) • spike p := by
      ext i j
      by_cases c : i < j
      · obtain rfl | e := eq_or_ne (⟨(i,j),c⟩ : Edge m) p
        · simp [up, c, spike]
        · simpa [up, c, spikeEnt p ⟨(i,j),c⟩, e] using congrFun h ⟨_,e⟩
      · simp [up, c, spikeLow p i j (not_lt.1 c)]
    have t := congrArg tot h'
    have a := balance ha
    have b := balance hb
    simp [tot, spike, Finset.sum_add_distrib] at t a b
    have : entry A = entry B := funext fun e => by
      obtain rfl | n := eq_or_ne e p
      exacts [by linarith, congrFun h ⟨e,n⟩]
    rw [← recov ha, ← recov hb, this]
  · let U := up fun e => if h : e ≠ p then f ⟨e,h⟩ else 0
    have b := build (s := 1) (U - tot U • spike p)
      (fun i j h => by simp [U, up, h.not_gt, spikeLow p i j h]) (by norm_num)
      (by simp [tot, spike, Finset.sum_sub_distrib])
    refine ⟨_, b.1, funext fun ⟨e, n⟩ => (b.2 e).trans ?_⟩
    simp [U, up, e.2, n, spikeEnt]
  · have b := build (s := 1) (spike e - spike p) (fun i j h => by simp [spikeLow _ i j h])
      (by norm_num) (by simp [tot, spike, Finset.sum_sub_distrib])
    refine ⟨b.1, fun q n => (b.2 q).trans ?_⟩
    simp [spikeEnt, n]
end
