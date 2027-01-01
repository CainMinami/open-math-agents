import OMAStatements.S_mo_440501_c2

open OMA.S_mo_440501_c2
open scoped BigOperators Real
namespace QuiverComparison

noncomputable section
variable {V : Type} [Fintype V] {k : Type} [Field k] {d : V → ℕ}

/- 相位之差介于 -π 与 π 之间，其正弦的符号由行列式给出。 -/
def cross (x y : ℂ) : ℝ := x.im * y.re - x.re * y.im

lemma compareArg {x y : ℂ} (hx : 0 < x.arg) (hy : 0 < y.arg) :
    x.arg < y.arg ↔ cross x y < 0 := by
  have nx : x ≠ 0 := by rintro rfl; simp at hx
  have ny : y ≠ 0 := by rintro rfl; simp at hy
  have hp := mul_pos (norm_pos_iff.mpr nx) (norm_pos_iff.mpr ny)
  have he : -cross x y = ‖x‖ * ‖y‖ * Real.sin (y.arg - x.arg) := by
    rw [Real.sin_sub, cross]
    linear_combination
      -y.im * (Complex.norm_mul_cos_arg x) - ‖x‖ * Real.cos x.arg * (Complex.norm_mul_sin_arg y) +
      y.re * (Complex.norm_mul_sin_arg x) + ‖x‖ * Real.sin x.arg * (Complex.norm_mul_cos_arg y)
  rw [← neg_pos, he, mul_pos_iff_of_pos_left hp]
  constructor
  · intro h
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Complex.arg_le_pi y])
  · intro h
    by_contra! hn
    exact h.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
      (by linarith [Complex.arg_le_pi x]))

omit [Fintype V] in
lemma dimMono {U W : Family k d} (h : U ≤ W) : dimVec U ≤ dimVec W :=
  fun i => Submodule.finrank_mono (h i)

omit [Fintype V] in
lemma dimStrict {U W : Family k d} (h : U < W) : dimVec U < dimVec W := by
  obtain ⟨i, hi⟩ := (Pi.lt_def.mp h).2
  exact Pi.lt_def.mpr ⟨dimMono h.le, i, Submodule.finrank_lt_finrank_of_lt hi⟩

omit [Fintype V] in
lemma dimBound (U : Family k d) : dimVec U ≤ d := by
  intro i
  simpa [dimVec] using (Submodule.finrank_le (U i))

def size (e : V → ℕ) := ∑ i, e i

lemma sizeMono {e f : V → ℕ} (h : e ≤ f) : size e ≤ size f :=
  Finset.sum_le_sum fun i _ => h i

lemma sizeStrict {e f : V → ℕ} (h : e < f) : size e < size f := by
  obtain ⟨i, hi⟩ := (Pi.lt_def.mp h).2
  exact Finset.sum_lt_sum (fun j _ => h.le j) ⟨i, Finset.mem_univ _, hi⟩

lemma factorPos {z : V → ℂ} (hz : Upper z) {U W : Family k d} (h : U < W) :
    0 < angle z U W :=
  hz _ (by
    intro he
    exact (dimStrict h).not_ge (tsub_eq_zero_iff_le.mp he))

lemma nextAngle {z : V → ℂ} (hz : Upper z) {U B W : Family k d}
    (h : U < B) (g : B < W) (hlt : angle z U W < angle z U B) :
    angle z B W < angle z U B := by
  have hd : dimVec W - dimVec U = (dimVec W - dimVec B) + (dimVec B - dimVec U) := by
    funext i
    have h₁ : dimVec U i ≤ dimVec B i := dimMono h.le i
    have h₂ : dimVec B i ≤ dimVec W i := dimMono g.le i
    simp only [Pi.sub_apply, Pi.add_apply]
    omega
  have ha : charge z (dimVec W - dimVec U) =
      charge z (dimVec W - dimVec B) + charge z (dimVec B - dimVec U) := by
    rw [hd]
    simp only [charge, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hc := (compareArg (factorPos hz (h.trans g)) (factorPos hz h)).mp hlt
  apply (compareArg (factorPos hz g) (factorPos hz h)).mpr
  rw [ha] at hc
  simp only [cross, Complex.add_im, Complex.add_re] at *
  linarith

lemma crossSum (z : V → ℂ) (y : ℂ) (e : V → ℕ) :
    cross (charge z e) y = ∑ i, e i • cross (z i) y := by
  simp only [cross, charge, Complex.im_sum, Complex.re_sum, nsmul_eq_mul, Complex.mul_im,
    Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero, sub_zero,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/- 取一个实线性泛函，使它在每个顶点的中心荷上至少为 1。
   先处理负实轴上的顶点，再同时处理虚部为正的顶点。 -/
lemma uniformBound (f : V → ℝ) : ∃ M : ℝ, 0 < M ∧ ∀ i, f i ≤ M := by
  obtain ⟨b, hb⟩ := (Set.finite_range f).bddAbove
  exact ⟨max 1 b, zero_lt_one.trans_le (le_max_left _ _),
    fun i => (hb (Set.mem_range_self i)).trans (le_max_right _ _)⟩

lemma support {z : V → ℂ} (hz : Upper z) : SupportBound z := by
  classical
  have hv (i : V) : 0 < (z i).arg := by
    let e : V → ℕ := fun j => if i = j then 1 else 0
    have he : e ≠ 0 := fun h => by simpa [e] using congrFun h i
    simpa [charge, e, ite_smul] using hz e he
  obtain ⟨D, hd, hd'⟩ := uniformBound (fun i => 1 / (-(z i).re))
  obtain ⟨C, hc, hc'⟩ := uniformBound (fun i => (1 + (z i).re * D) / (z i).im)
  let y : ℂ := ⟨C, D⟩
  have h (i : V) : 1 ≤ cross (z i) y := by
    change 1 ≤ (z i).im * C - (z i).re * D
    rcases (Complex.arg_nonneg_iff.mp (hv i).le).eq_or_lt with he | hi
    · have hn : (z i).re < 0 := by
        by_contra! hn
        exact (hv i).ne' (Complex.arg_eq_zero_iff.mpr ⟨hn, he.symm⟩)
      rw [← he, zero_mul]
      linarith [(div_le_iff₀ (neg_pos.mpr hn)).mp (hd' i)]
    · linarith [(div_le_iff₀ hi).mp (hc' i)]
  refine ⟨C + D, add_pos hc hd, fun e => ?_⟩
  calc
    _ = ∑ i, (e i : ℝ) := by simp
    _ ≤ cross (charge z e) y := by
      rw [crossSum]
      apply Finset.sum_le_sum
      intro i _
      rw [nsmul_eq_mul]
      exact le_mul_of_one_le_right (by positivity) (h i)
    _ ≤ _ := by
      let w := charge z e
      change w.im * C - w.re * D ≤ (C + D) * ‖w‖
      have h₁ := mul_le_mul_of_nonneg_right
        ((le_abs_self w.im).trans (Complex.abs_im_le_norm w)) hc.le
      have h₂ := mul_le_mul_of_nonneg_right
        ((neg_le_abs w.re).trans (Complex.abs_re_le_norm w)) hd.le
      linarith

variable [Quiver.{0} V]

/- 在所有可能的商维数中先最大化相位，再最大化维数之和。 -/
lemma leading {z : V → ℂ} (hz : Upper z) (A : Rep k d) (U : Family k d) (hu : U < ⊤) :
    ∃ B : Family k d, Subrep A B ∧ U < B ∧
      (∀ W, Subrep A W → U < W → angle z U W ≤ angle z U B) ∧
      (∀ W, Subrep A W → B < W → angle z B W < angle z U B) := by
  classical
  let S : Set (V → ℕ) := {e | ∃ W, Subrep A W ∧ U < W ∧ dimVec W = e}
  let f := fun e => (charge z (e - dimVec U)).arg
  have hs : S.Finite := (Set.finite_Iic d).subset (by
    rintro e ⟨W, _, _, rfl⟩
    exact dimBound W)
  have ht : Subrep A ⊤ := by intro i j a x _; exact Submodule.mem_top
  obtain ⟨e, he, hm⟩ := Set.exists_max_image S f hs ⟨_, ⊤, ht, hu, rfl⟩
  let T := {b ∈ S | f b = f e}
  have hT : T.Finite := hs.subset fun _ hb => hb.1
  obtain ⟨b, ⟨⟨B, hb, hub, rfl⟩, hbe⟩, hbig⟩ :=
    Set.exists_max_image T size hT ⟨e, he, rfl⟩
  have hm' (W) (hw : Subrep A W) (huw : U < W) : angle z U W ≤ angle z U B :=
    (hm _ ⟨W, hw, huw, rfl⟩).trans_eq hbe.symm
  refine ⟨B, hb, hub, hm', ?_⟩
  intro W hw hbw
  have huw := hub.trans hbw
  apply nextAngle hz hub hbw
  refine (hm' W hw huw).lt_of_ne ?_
  intro heq
  exact (sizeStrict (dimStrict hbw)).not_ge
    (hbig _ ⟨⟨W, hw, huw, rfl⟩, heq.trans hbe⟩)

lemma buildHN {z : V → ℂ} (hz : Upper z) (A : Rep k d) (U : Family k d) (r : ℝ)
    (hs : Subrep A U) (hr : ∀ W, Subrep A W → U < W → angle z U W < r) :
    ∃ t : ℝ, Relation.ReflTransGen (HNStep z A) (U,r) (⊤,t) := by
  by_cases h : U = ⊤
  · subst U
    exact ⟨r, .refl⟩
  obtain ⟨B, hb, hub, hm, hn⟩ := leading hz A U (lt_top_iff_ne_top.mpr h)
  obtain ⟨t, ht⟩ := buildHN hz A B (angle z U B) hb hn
  exact ⟨t, .head ⟨hs, hb, hub, rfl, hr B hb hub, fun W hw huw _ => hm W hw huw⟩ ht⟩
termination_by size d - size (dimVec U)
decreasing_by
  have := sizeStrict (dimStrict hub)
  have := sizeMono (dimBound B)
  omega

lemma heart (k : Type) [Field k] {z : V → ℂ} (hz : Upper z) : HeartCondition k z := by
  refine ⟨hz, support hz, fun e A => buildHN hz A ⊥ _ ?_ ?_⟩
  · intro i j a x hx
    have : x = 0 := hx
    rw [this, map_zero]
    exact Submodule.zero_mem _
  · intro W _ _
    exact lt_of_le_of_lt (Complex.arg_le_pi _) (by linarith)

section
omit [Quiver V]

lemma kingReal (θ : V → ℤ) (e : V → ℕ) :
    (charge (kingCharge θ) e).re = -(weight θ e : ℝ) := by
  simp [charge, kingCharge, weight, Complex.re_sum, nsmul_eq_mul, Finset.sum_neg_distrib]

lemma kingImag (θ : V → ℤ) (e : V → ℕ) :
    (charge (kingCharge θ) e).im = (size e : ℝ) := by
  simp [charge, kingCharge, size, Complex.im_sum, nsmul_eq_mul]

lemma sizePos (hd : d ≠ 0) : 0 < (size d : ℝ) := by
  have h := sizeStrict (show (0 : V → ℕ) < d from lt_of_le_of_ne
    (fun i => Nat.zero_le _) (Ne.symm hd))
  have h0 : size (0 : V → ℕ) = 0 := by simp [size]
  rw [h0] at h
  exact_mod_cast h

lemma kingUpper (θ : V → ℤ) : Upper (kingCharge θ) := by
  intro e he
  have h : 0 < (charge (kingCharge θ) e).im := (kingImag θ e).symm ▸ sizePos he
  exact lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le) fun h0 =>
    h.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2

omit [Fintype V] in
lemma dimNonzero {U : Family k d} (hu : ⊥ < U) : dimVec U ≠ 0 := by
  intro h
  apply hu.ne'
  funext i
  exact Submodule.finrank_eq_zero.mp (congrFun h i)

/- 有限个实数可以同时保号地映入有理数，且保持全部有理线性关系。
   在 ℚ 基上作稠密逼近，有限个严格不等式给出开邻域。 -/
lemma rationalSigns (S : Set ℝ) (hs : S.Finite) :
    ∃ L : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ S, L x < 0 ↔ x < 0 := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℚ ℝ
  let b : Module.Basis ι ℚ ℝ := Module.Free.chooseBasis ℚ ℝ
  let T := S \ {0}
  let O : ℝ → Set (ι → ℝ) := fun x => {f | 0 < x * (b.constr ℚ f) x}
  have ho : IsOpen (⋂ x ∈ T, O x) := by
    apply (hs.sdiff (t := {0})).isOpen_biInter
    intro x _
    apply isOpen_lt continuous_const
    apply continuous_const.mul
    simp only [Module.Basis.constr_apply, Finsupp.sum]
    exact continuous_finsetSum _ fun i _ =>
      (show Continuous (fun p : ι → ℝ => p i) from continuous_apply i).const_smul ((b.repr x) i)
  have hid : b.constr ℚ (fun i => b i) = (LinearMap.id : ℝ →ₗ[ℚ] ℝ) := by
    apply b.ext
    intro i
    rw [Module.Basis.constr_basis]
    rfl
  have hn : (⋂ x ∈ T, O x).Nonempty := by
    refine ⟨fun i => b i, Set.mem_iInter₂.mpr ?_⟩
    intro x hx
    change 0 < x * (b.constr ℚ (fun i => b i)) x
    rw [hid]
    exact mul_self_pos.mpr hx.2
  have hd : DenseRange (Pi.map (fun _ : ι => fun r : ℚ => (r : ℝ))) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨f, hf⟩ := hd.exists_mem_open ho hn
  refine ⟨b.constr ℚ f, ?_⟩
  intro x hx
  by_cases h : x = 0
  · simp [h]
  have hp := Set.mem_iInter₂.mp hf x ⟨hx, h⟩
  change 0 < x * (b.constr ℚ (fun i => (f i : ℝ))) x at hp
  have he : (b.constr ℚ (fun i => (f i : ℝ))) x = ((b.constr ℚ f) x : ℝ) := by
    simp [Module.Basis.constr_apply, Finsupp.sum, ← Rat.cast_smul_eq_qsmul ℝ, smul_eq_mul]
  rw [he] at hp
  rcases mul_pos_iff.mp hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have h₃ : 0 < b.constr ℚ f x := by exact_mod_cast h₂
    simp [h₁.not_gt, h₃.not_gt]
  · have h₃ : b.constr ℚ f x < 0 := by exact_mod_cast h₂
    simp [h₁, h₃]

lemma integralize (q : V → ℚ) :
    ∃ (θ : V → ℤ) (N : ℚ), 0 < N ∧ ∀ e : V → ℕ,
      (weight θ e : ℚ) = N * ∑ i, e i • q i := by
  classical
  let a := fun i => ((q i).den : ℤ)
  let N := ∏ i, a i
  let θ := fun i => (∏ j ∈ Finset.univ.erase i, a j) * (q i).num
  have hN : 0 < N := Finset.prod_pos fun i _ => by
    unfold a
    exact_mod_cast (q i).den_pos
  refine ⟨θ, N, by exact_mod_cast hN, ?_⟩
  have he (i : V) : (θ i : ℚ) = (N : ℚ) * q i := by
    have hi : (a i : ℚ) * q i = ((q i).num : ℚ) := by
      simp only [a, Int.cast_natCast, mul_comm _ (q i)]
      exact (eq_div_iff (by exact_mod_cast (q i).den_ne_zero : ((q i).den : ℚ) ≠ 0)).mp
        (Rat.num_div_den _).symm
    unfold N θ
    rw [← Finset.prod_erase_mul Finset.univ a (Finset.mem_univ i), Int.cast_mul, Int.cast_mul,
      mul_assoc, hi]
  intro e
  simp only [weight, Int.cast_sum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, he,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma matchingWeight (z : V → ℂ) (d : V → ℕ) :
    ∃ θ : V → ℤ, weight θ d = 0 ∧
      ∀ e ≤ d, weight θ e < 0 ↔ cross (charge z e) (charge z d) < 0 := by
  classical
  let f := fun e => cross (charge z e) (charge z d)
  obtain ⟨L, hL⟩ := rationalSigns _ ((Set.finite_Iic d).image f)
  obtain ⟨θ, N, hN, ht⟩ := integralize (fun i => L (cross (z i) (charge z d)))
  have he (e : V → ℕ) : (weight θ e : ℚ) = N * L (f e) := by
    rw [ht]
    unfold f
    rw [crossSum, map_sum]
    simp only [map_nsmul]
  refine ⟨θ, ?_, ?_⟩
  · have hzero : f d = 0 := by unfold f cross; ring
    have h := he d
    rw [hzero, map_zero, mul_zero] at h
    exact_mod_cast h
  · intro e h
    have hs : L (f e) < 0 ↔ f e < 0 := hL _ ⟨e, h, rfl⟩
    rw [← Int.cast_lt_zero (R := ℚ), he, mul_neg_iff]
    simp [hN, hN.not_gt, hs, f]
end

lemma agree (hd : d ≠ 0) (θ : V → ℤ) (ht : weight θ d = 0) (z : V → ℂ) (hz : Upper z)
    (h : ∀ e ≤ d, weight θ e < 0 ↔ cross (charge z e) (charge z d) < 0) :
    LociAgree k d θ z := by
  intro A
  have he (U : Family k d) (hu : ⊥ < U) :
      weight θ (dimVec U) < 0 ↔ (charge z (dimVec U)).arg < (charge z d).arg :=
    (h _ (dimBound U)).trans (compareArg (hz _ (dimNonzero hu)) (hz _ hd)).symm
  exact ⟨fun g => ⟨hd, fun U hs hu hp => (he U hu).mp (g.2.2 U hs hu hp)⟩,
    fun s => ⟨hd, ht, fun U hs hu hp => (he U hu).mpr (s.2 U hs hu hp)⟩⟩

lemma kingAgree (hd : d ≠ 0) (θ : V → ℤ) (ht : weight θ d = 0) :
    LociAgree k d θ (kingCharge θ) := by
  apply agree hd θ ht _ (kingUpper θ)
  intro e _
  rw [cross, kingReal, kingReal, ht, Int.cast_zero, neg_zero, mul_zero, zero_sub,
    neg_mul, neg_neg, kingImag, mul_neg_iff]
  simp [sizePos hd, (sizePos hd).not_gt]

end
end QuiverComparison

open QuiverComparison

theorem OMA.solution : type_of% @OMA.S_mo_440501_c2.main := by
  constructor
  · intro V _ _ _ k _ d hd
    constructor
    · intro θ ht
      exact ⟨heart k (kingUpper θ), kingAgree hd θ ht⟩
    · intro z hz
      obtain ⟨θ, ht, h⟩ := matchingWeight z d
      exact ⟨heart k hz, θ, ht, agree hd θ ht z hz h⟩
  · -- 单箭头 0 → 1，映射为恒等，唯一非零真子表示支撑在终点。
    let : Quiver.{0} Bool := ⟨fun i j => if i = false ∧ j = true then Unit else Empty⟩
    have hf : ∀ i j : Bool, Finite (i ⟶ j) := by
      intro i j
      change Finite (if i = false ∧ j = true then Unit else Empty)
      split <;> infer_instance
    let d : Bool → ℕ := fun _ => 1
    let A : Rep ℂ d := fun _ _ _ => LinearMap.id
    let θ : Bool → ℤ := fun i => if i then -1 else 1
    let z := kingCharge (0 : Bool → ℤ)
    refine ⟨Bool, inferInstance, inferInstance, hf, d, θ, z, A, ?_,
      heart ℂ (kingUpper _), ?_⟩
    · refine ⟨fun h => by simpa [d] using congrFun h true, by simp [weight, θ, d], ?_⟩
      intro U hs hu hp
      have ha : false ⟶ true := by
        change (if false = false ∧ true = true then Unit else Empty)
        simp
        exact ()
      have hab : U false ≤ U true := fun x hx => hs false true ha x hx
      have hle : dimVec U false ≤ dimVec U true := Submodule.finrank_mono hab
      have hlt : dimVec U false < dimVec U true := by
        by_contra! h
        have e := hle.antisymm h
        have hn := dimNonzero hu
        obtain ⟨i, hi⟩ := (Pi.lt_def.mp (dimStrict hp)).2
        have ht : dimVec U i < 1 := hi.trans_le (dimBound ⊤ i)
        apply hn
        funext j
        change dimVec U j = 0
        cases i <;> cases j <;> omega
      simp [weight, θ]
      omega
    · let W : Family ℂ d := fun i => if i then ⊤ else ⊥
      have hw : Subrep A W := by
        intro i j a x _
        change (if i = false ∧ j = true then Unit else Empty) at a
        cases j
        · simp at a
          exact a.elim
        · exact Submodule.mem_top
      have hbot : ⊥ < W := by
        apply lt_of_le_of_ne bot_le
        intro h
        have he : (⊥ : Submodule ℂ (Fin 1 → ℂ)) = ⊤ := congrFun h true
        exact bot_ne_top he
      have htop : W < ⊤ := by
        apply lt_of_le_of_ne le_top
        intro h
        have he : (⊥ : Submodule ℂ (Fin 1 → ℂ)) = ⊤ := congrFun h false
        exact bot_ne_top he
      intro h
      have hc := (compareArg ((kingUpper 0) _ (dimNonzero hbot)) ((kingUpper 0) _ h.1)).mp
        (h.2 W hw hbot htop)
      simp [cross, kingReal, weight] at hc
