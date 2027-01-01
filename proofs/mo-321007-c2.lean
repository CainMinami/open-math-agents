import OMAStatements.S_mo_321007_c2

open OMA.S_mo_321007_c2
namespace AdaptedProof
variable {m : ℕ} {s : ℚ} {A B : Mat m}

def total (U : Core m) := ∑ i, ∑ j, U i j

def upper (f : Edge m → ℚ) : Core m :=
  fun i j => if h : i < j then f ⟨(i,j),h⟩ else 0

lemma total_reflect (U : Core m) :
    total (reflect s U) = total U + s * total U := by
  simp only [total, reflect, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => U j i)]

lemma buildBlock (U : Core m) (hu : ∀ i j, j ≤ i → U i j = 0)
    (hs : s * s = 1) (ht : total U + s * total U = 0) :
    Block s (extend (reflect s U)) := by
  let D := reflect s U
  have hd : total D = 0 := (total_reflect U).trans ht
  have h : ∀ i j, D j i = s * D i j := by
    intro i j
    simp only [D, reflect, mul_add, ← mul_assoc, hs, one_mul, add_comm]
  change Block s (extend D)
  unfold total at hd
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro (_ | i) <;> rw [Fintype.sum_option]
    · simp only [extend, Finset.sum_neg_distrib, Finset.sum_comm (f := fun i j => D j i), hd]
      ring
    · simp [extend]
  · rintro (_ | j) <;> rw [Fintype.sum_option] <;> simp [extend, hd]
  · rintro (_ | i) (_ | j)
    · simp [extend]
    · simp only [extend, mul_neg, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => h k j
    · simp only [extend, mul_neg, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => h i k
    · exact h i j
  · rintro (_ | i)
    · rfl
    · simp [extend, D, reflect, hu]

lemma inside (ha : Block s A) (i j : Fin m) :
    reflect s (upper (entry A)) i j = A (some i) (some j) := by
  rcases lt_trichotomy i j with h|h|h
  · simp [reflect, upper, h, not_lt.mpr h.le, entry]
  · subst j
    simp [reflect, upper, ha.2.2]
  · simp [reflect, upper, h, not_lt.mpr h.le, entry]
    exact (ha.2.1 _ _).symm

lemma block_ext (ha : Block s A) (hb : Block s B) (he : entry A = entry B) :
    A = B := by
  have h (i j : Fin m) : A (some i) (some j) = B (some i) (some j) := by
    rw [← inside ha, ← inside hb, he]
  have hn (i : Fin m) : A (some i) none = B (some i) none := by
    have a := ha.1.1 (some i)
    have b := hb.1.1 (some i)
    rw [Fintype.sum_option, show (∑ j, A (some i) (some j)) =
      ∑ j, B (some i) (some j) from Finset.sum_congr rfl fun j _ => h i j] at a
    rw [Fintype.sum_option] at b
    exact add_right_cancel (a.trans b.symm)
  funext i j
  cases i <;> cases j
  · rw [ha.2.2, hb.2.2]
  · rw [ha.2.1, hb.2.1, hn]
  · apply hn
  · apply h

lemma balance (ha : Block 1 A) : total (upper (entry A)) = 0 := by
  have t : total (reflect 1 (upper (entry A))) = 0 := by
    have h := ha.1.2 none
    rw [Fintype.sum_option, ha.2.2, zero_add] at h
    unfold total
    simp_rw [inside ha]
    have hr (i : Fin m) : ∑ j, A (some i) (some j) = -A (some i) none := by
      have a := ha.1.1 (some i)
      rw [Fintype.sum_option] at a
      exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans a)
    simp_rw [hr, Finset.sum_neg_distrib, h, neg_zero]
  rw [total_reflect] at t
  linarith

lemma wedge : Set.BijOn (@entry m) {A | Block (-1) A} Set.univ := by
  refine ⟨fun _ _ => trivial, fun _ ha _ hb he => block_ext ha hb he, ?_⟩
  intro f _
  refine ⟨extend (reflect (-1) (upper f)), buildBlock _ ?_ (by norm_num) (by ring), ?_⟩
  · intro i j h
    simp [upper, not_lt.mpr h]
  · funext e
    rcases e with ⟨⟨i,j⟩,h⟩
    change i < j at h
    simp [entry, extend, reflect, upper, h, not_lt.mpr h.le]

lemma spikeTotal (p : Edge m) : total (spike p) = 1 := by
    unfold total
    rw [Fintype.sum_eq_single p.val.1]
    · simp [spike]
    · intro i hi
      simp [spike, Ne.symm hi]

lemma spikeLower (p : Edge m) (i j : Fin m) (h : j ≤ i) : spike p i j = 0 := by
  unfold spike
  split_ifs with a b
  · subst i
    subst j
    exact (not_lt.mpr h p.property).elim
  all_goals rfl

lemma spikeEntry (p q : Edge m) :
    spike p q.val.1 q.val.2 = if q = p then 1 else 0 := by
  by_cases h : q = p
  · subst q; simp [spike]
  rw [if_neg h]
  unfold spike
  split_ifs with a b
  · exact (h (Subtype.ext (Prod.ext a.symm b.symm))).elim
  all_goals rfl

lemma vector (p e : Edge m) (_hne : e ≠ p) : Block 1 (twoRowVector p e) ∧
    ∀ q : Edge m, q ≠ p → entry (twoRowVector p e) q = if q = e then 1 else 0 := by
  constructor
  · apply buildBlock
    · intro i j h
      rw [spikeLower e i j h, spikeLower p i j h, sub_zero]
    · norm_num
    · have t : total (fun i j => spike e i j - spike p i j) = total (spike e) - total (spike p) := by
        simp only [total, Finset.sum_sub_distrib]
      rw [t, spikeTotal, spikeTotal]; norm_num
  · intro q h
    simp only [entry, twoRowVector, extend, reflect, spikeLower e _ _ q.property.le,
      spikeLower p _ _ q.property.le, spikeEntry, if_neg h, sub_zero, mul_zero, add_zero]

lemma twoRow (p : Edge m) :
    Set.BijOn (fun A (e : {e : Edge m // e ≠ p}) => entry A e.val)
      {A | Block 1 A} Set.univ := by
  have ts := spikeTotal p
  refine ⟨fun _ _ => trivial, ?_, ?_⟩
  · intro A ha B hb he
    apply block_ext ha hb
    have hd : upper (entry A) = fun i j => upper (entry B) i j +
        (entry A p - entry B p) * spike p i j := by
      funext i j
      by_cases h : p.val = (i,j)
      · have a := congrArg Prod.fst h
        have b := congrArg Prod.snd h
        change p.val.1 = i at a
        change p.val.2 = j at b
        subst i
        subst j
        simp [upper, p.property, spike]
      · have hz : spike p i j = 0 := by
          unfold spike
          split_ifs with a b
          · exact (h (Prod.ext a b)).elim
          all_goals rfl
        rw [hz, mul_zero, add_zero]
        by_cases hij : i < j
        · have ne : (⟨(i,j),hij⟩ : Edge m) ≠ p := fun e => h (congrArg Subtype.val e.symm)
          simpa [upper, hij] using congrFun he ⟨_,ne⟩
        · simp [upper,hij]
    have t := balance ha
    rw [hd] at t
    simp only [total, Finset.sum_add_distrib, ← Finset.mul_sum] at t
    unfold total at ts
    have b := balance hb
    unfold total at b
    rw [ts, b] at t
    funext e
    by_cases h : e = p
    · subst e
      linarith
    · exact congrFun he ⟨e,h⟩
  · intro f _
    let U := upper (fun e => if h : e ≠ p then f ⟨e,h⟩ else 0)
    let W : Core m := fun i j => U i j - total U * spike p i j
    have hw : ∀ i j, j ≤ i → W i j = 0 := by
      intro i j h
      have hz := spikeLower p i j h
      simp [W,U,upper,not_lt.mpr h,hz]
    have tw : total W = 0 := by
      unfold total at ts
      simp only [W, total, Finset.sum_sub_distrib, ← Finset.mul_sum, ts, mul_one, sub_self]
    refine ⟨extend (reflect 1 W), buildBlock W hw (by norm_num) (by rw [tw]; ring), ?_⟩
    funext e
    rcases e with ⟨⟨⟨i,j⟩,h⟩,ne⟩
    change i < j at h
    have hz : spike p i j = 0 := by
      unfold spike
      split_ifs with a b
      · exact (ne (Subtype.ext (Prod.ext a.symm b.symm))).elim
      all_goals rfl
    change W i j + 1 * W j i = _
    rw [hw j i h.le]
    simp [W,U,upper,h,ne,hz]

lemma natSym (c : ℚ) (v : V m → ℚ) (i j : V m) :
    naturalPart c v j i = naturalPart c v i j := by
  by_cases h : i = j
  · subst j; rfl
  · simp [naturalPart, h, Ne.symm h]; ring

lemma natTensor (c : ℚ) {v : V m → ℚ} (hv : ∑ i, v i = 0) :
    Tensor (naturalPart c v) := by
  have h (i : V m) : ∑ j, naturalPart c v i j = 0 := by
    have eqn (j : V m) : naturalPart c v i j = c + v i + v j -
        (if i = j then (m + 1 : ℚ) * (c + v i) else 0) := by
      by_cases e : i = j
      · subst j; simp [naturalPart]; ring
      · simp [naturalPart, e]
    simp_rw [eqn]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hv]
    simp [V, Fintype.card_option]
    ring
  exact ⟨h, fun j => (Finset.sum_congr rfl (fun i _ => natSym c v j i)).trans (h j)⟩

lemma decomposition (hm : 3 ≤ m) :
    Set.BijOn (@assemble m) {x | adapted x} {A | Tensor A} := by
  have hm' : (3 : ℚ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℚ) ≠ 0 := by linarith
  have hm1 : (m : ℚ) - 1 ≠ 0 := by linarith
  have hp : (m : ℚ) + 1 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨K,c,v,R⟩ ⟨hk,hv,hr⟩
    have hn := natTensor c hv
    constructor
    · intro i
      simp only [assemble, Finset.sum_add_distrib, hk.1.1, hn.1, hr.1.1, add_zero]
    · intro j
      simp only [assemble, Finset.sum_add_distrib, hk.1.2, hn.2, hr.1.2, add_zero]
  · rintro ⟨K,c,v,R⟩ ⟨hk,hv,hr⟩ ⟨L,d,w,S⟩ ⟨hl,hw,hs⟩ he
    change Block (-1) K at hk
    change Block (-1) L at hl
    change Block 1 R at hr
    change Block 1 S at hs
    change ∑ i, v i = 0 at hv
    change ∑ i, w i = 0 at hw
    have e (i j : V m) : K i j + naturalPart c v i j + R i j =
        L i j + naturalPart d w i j + S i j := congrFun (congrFun he i) j
    have diag (i : V m) : -(m : ℚ) * c - (m - 1 : ℚ) * v i =
        -(m : ℚ) * d - (m - 1 : ℚ) * w i := by
      simpa only [hk.2.2,hr.2.2,hl.2.2,hs.2.2,zero_add,add_zero,naturalPart,if_true] using e i i
    have t := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => diag i)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hv, hw, mul_zero,
      sub_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at t
    have card : (Fintype.card (V m) : ℚ) = m + 1 := by simp [V]
    rw [card] at t
    have cd := mul_left_cancel₀ hp (mul_left_cancel₀ (neg_ne_zero.mpr hm0) t)
    subst d
    have vw : v = w := by
      funext i
      apply mul_left_cancel₀ hm1
      linarith [diag i]
    subst w
    have kl : K = L := by
      funext i j
      have rev := e j i
      rw [hk.2.1, hl.2.1, hr.2.1, hs.2.1] at rev
      linarith [e i j]
    subst L
    have rs : R = S := by
      funext i j
      exact add_left_cancel (e i j)
    subst S
    rfl
  · intro A ha
    change Tensor A at ha
    let c : ℚ := -(∑ i, A i i) / ((m + 1 : ℚ) * m)
    let v : V m → ℚ := fun i => (-(m : ℚ) * c - A i i) / (m - 1 : ℚ)
    have hv : ∑ i, v i = 0 := by
      simp only [v, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      have card : (Fintype.card (V m) : ℚ) = m + 1 := by simp [V]
      rw [card]
      unfold c
      field_simp
      ring
    have hn := natTensor c hv
    let K : Mat m := fun i j => (A i j - A j i) / 2
    have hk : Block (-1) K := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro i
        simp [K, ← Finset.sum_div, Finset.sum_sub_distrib, ha.1, ha.2]
      · intro j
        simp [K, ← Finset.sum_div, Finset.sum_sub_distrib, ha.1, ha.2]
      · intro i j; unfold K; ring
      · intro i; simp [K]
    let R : Mat m := fun i j => A i j - K i j - naturalPart c v i j
    refine ⟨(K,c,v,R), ⟨hk,hv,?_⟩, ?_⟩
    · change Block 1 R
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · intro i
        simp only [R, Finset.sum_sub_distrib, ha.1, hk.1.1, hn.1, sub_zero]
      · intro j
        simp only [R, Finset.sum_sub_distrib, ha.2, hk.1.2, hn.2, sub_zero]
      · intro i j
        unfold R K
        rw [natSym c v i j]
        ring
      · intro i
        simp only [R, hk.2.2, naturalPart, if_true, v, sub_zero]
        field_simp
        ring
    · funext i j
      simp only [assemble, R]
      ring

lemma permBlock (g : Equiv.Perm (V m)) (h : Block s A) : Block s (relabel g A) := by
  refine ⟨⟨?_,?_⟩, fun i j => h.2.1 _ _, fun i => h.2.2 _⟩
  · intro i
    exact (g.symm.sum_comp (A (g.symm i))).trans (h.1.1 _)
  · intro j
    exact (g.symm.sum_comp (fun i => A i (g.symm j))).trans (h.1.2 _)

end AdaptedProof

theorem OMA.solution : type_of% @OMA.S_mo_321007_c2.main := by
  intro m hm p
  refine ⟨AdaptedProof.decomposition hm, AdaptedProof.wedge, AdaptedProof.twoRow p, AdaptedProof.vector p, ?_⟩
  rintro g K c v R ⟨hk,hv,hr⟩
  refine ⟨⟨AdaptedProof.permBlock g hk, (g.symm.sum_comp v).trans hv,
    AdaptedProof.permBlock g hr⟩, ?_⟩
  funext i j
  simp [assemble, relabel, naturalPart]
