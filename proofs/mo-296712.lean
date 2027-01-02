import OMAStatements.S_mo_296712

namespace OMA.S_mo_296712
open MeasureTheory Metric Filter Finset
open scoped Topology

variable {n : ℕ} {A : M n} {a : Fin n → ℝ} {r : ℝ}

private theorem bnd {i : Fin n} {c : ℝ} (hr : 0≤r) (h : r*‖row A i‖≤c) (x : E n) :
    r*|inner ℝ (row A i) x|≤c*‖x‖ :=
  (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hr).trans (by rw [←mul_assoc]; gcongr)

private theorem ae_norm (hn : 0<n) : ∀ᵐ x : E n, x≠0 ∧ ‖x‖≠1 := by
  let : NeZero n := ⟨hn.ne'⟩
  filter_upwards [volume.ae_ne (0 : E n),
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume (0 : E n) 1)] with x hx hs
  exact ⟨hx,mt mem_sphere_zero_iff_norm.2 hs⟩

private theorem signed_null (v : E n) {a r : ℝ} (ha : 0≤a) (hr : 0<r) (h : a<r*‖v‖) :
    ∀ᵐ x : E n, a*‖x‖≠r*inner ℝ v x := by
  have hC : Convex ℝ {x : E n | a*‖x‖≤r*inner ℝ v x} := by
    simpa [sub_nonpos] using (((convexOn_norm convex_univ).smul ha).sub
      (((innerₛₗ ℝ v).concaveOn convex_univ).smul hr.le)).convex_le 0
  refine ae_iff.2 (measure_mono_null (fun x hx => ?_) (hC.addHaar_frontier volume))
  replace hx : a*‖x‖=r*inner ℝ v x := not_not.1 hx
  refine (mem_frontier_iff_notMem_interior (by exact hx.le)).2 fun hi => ?_
  have hv := pos_of_mul_pos_right (ha.trans_lt h) hr.le
  have ht : Tendsto (fun t : ℝ => x-t • v) (𝓝[>] 0) (𝓝 x) :=
    (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨c,hin,hc : 0<c⟩ :=
    ((ht.eventually (mem_interior_iff_mem_nhds.1 hi)).and self_mem_nhdsWithin).exists
  replace hin : a*‖x-c • v‖≤r*inner ℝ v (x-c • v) := hin
  have hn := norm_sub_norm_le x (x-c • v)
  rw [sub_sub_cancel,norm_smul,Real.norm_of_nonneg hc.le] at hn
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_mul_norm] at hin
  nlinarith [mul_le_mul_of_nonneg_left hn ha,mul_lt_mul_of_pos_right h (mul_pos hc hv)]

private theorem vol_lim (hc : ∀ i, 0≤r*‖row A i‖+a i) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (h : ∀ᵐ x : E n, (∀ k, 0≤f k) ∨ ‖x‖≠1 ∧ ∀ i, r*|inner ℝ (row A i) x|≠a i*‖x‖) :
    Tendsto (fun k => volume (relaxed A a r (f k))) atTop (𝓝 (volume (relaxed A a r 0))) := by
  have hm (e : ℝ) : MeasurableSet (relaxed A a r e) := by unfold relaxed; measurability
  refine tendsto_measure_of_ae_tendsto_indicator atTop (hm 0) (fun _ => hm _)
    (measurableSet_closedBall (x := 0) (ε := 2)) measure_closedBall_lt_top.ne ?_ ?_
  · filter_upwards [hf.eventually_le_const one_pos] with k hk x hx
    simpa using hx.1.trans (by linarith : 1+f k≤2)
  filter_upwards [h] with x hx
  have ev {p q c : ℝ} (hc : 0≤c) (h : (∀ k, 0≤f k) ∨ p≠q) : ∀ᶠ k in atTop, p≤q+c*f k ↔ p≤q := by
    have ht : Tendsto (fun k => q+c*f k) atTop (𝓝 q) := by simpa using (hf.const_mul c).const_add q
    rcases lt_trichotomy p q with hp|hp|hp
    · exact (ht.eventually_const_lt hp).mono fun _ hk => iff_of_true hk.le hp.le
    · exact .of_forall fun k => iff_of_true
        (hp.le.trans (le_add_of_nonneg_right (mul_nonneg hc (h.resolve_right (not_not.2 hp) k)))) hp.le
    · exact (ht.eventually_lt_const hp).mono fun _ hk => iff_of_false hk.not_ge hp.not_ge
  filter_upwards [ev zero_le_one (hx.imp_right And.left),
    eventually_all.2 fun i => ev (hc i) (hx.imp_right (·.2 i))] with k h₁ h₂
  simp only [relaxed,Set.mem_ofPred_eq,mul_zero,add_zero]
  exact and_congr (by simpa using h₁) (forall_congr' h₂)

private def cell {m : ℕ} (g : Grid n m) : Set (E n) :=
  WithLp.ofLp ⁻¹' Set.univ.pi fun i => Set.Ico (low (g i)) (low (g i)+step m)

private theorem cell_close {m : ℕ} {x : E n} {g : Grid n m} (hx : x∈cell g) : ‖x-corner g‖≤err n m := by
  have h (i : Fin n) : 0≤x i-low (g i) ∧ x i-low (g i)≤ step m := by
    obtain ⟨h₁,h₂⟩ := hx i trivial
    constructor <;> linarith
  refine le_of_sq_le_sq ?_ (by unfold err step; positivity)
  rw [EuclideanSpace.real_norm_sq_eq]
  refine (sum_sq_le_sq_sum_of_nonneg fun i _ => (h i).1).trans
    (pow_le_pow_left₀ (sum_nonneg fun i _ => (h i).1) ?_ 2)
  exact (sum_le_sum fun i _ => (h i).2).trans_eq (by simp [err])

private theorem enlarge (hr : 0≤r) (ha : ∀ i, 0≤a i) {x y : E n} {e h : ℝ} (hx : x∈relaxed A a r e)
    (hd : ‖x-y‖≤h) : y∈relaxed A a r (e+h) := by
  rw [norm_sub_rev] at hd
  have h₁ := abs_le.1 ((abs_norm_sub_norm_le y x).trans hd)
  refine ⟨by linarith [hx.1,h₁.2],fun i => ?_⟩
  have hz : |inner ℝ (row A i) y|-|inner ℝ (row A i) x|≤‖row A i‖*h := by
    refine (abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [←inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  nlinarith [hx.2 i,mul_le_mul_of_nonneg_left hz hr,mul_le_mul_of_nonneg_left h₁.1 (ha i)]

private theorem counts_at (hr : 0≤r) (ha : ∀ i, 0≤a i) {m : ℕ} {e : ℝ} (he : e≤err n m)
    (s : Finset (Grid n m)) (hs : ∀ g, g∈s ↔ corner g∈relaxed A a r e) :
    volume (relaxed A a r (e-err n m)) ≤ s.card*ENNReal.ofReal (step m)^n ∧
      s.card*ENNReal.ofReal (step m)^n ≤ volume (relaxed A a r (e+err n m)) := by
  have h0 : 0<step m := by unfold step; positivity
  have hu : volume (⋃ g∈s, cell g) = s.card*ENNReal.ofReal (step m)^n := by
    have hm (g : Grid n m) : MeasurableSet (Set.univ.pi fun i => Set.Ico (low (g i)) (low (g i)+step m)) :=
      .univ_pi fun _ => measurableSet_Ico
    have hv (g : Grid n m) : volume (cell g) = ENNReal.ofReal (step m)^n := by
      rw [cell,(PiLp.volume_preserving_ofLp _).measure_preimage (hm g).nullMeasurableSet]
      simp [Real.volume_pi_Ico]
    rw [measure_biUnion_finset (f := cell) (fun g _ h _ hne => ?_) fun g _ => (hm g).preimage (by fun_prop),
      sum_congr rfl fun g _ => hv g,sum_const,nsmul_eq_mul]
    obtain ⟨i,hi⟩ := Function.ne_iff.1 hne
    have mono : Monotone fun j : ℕ => (j:ℝ)*step m-2 := fun _ _ _ => by dsimp only; gcongr
    refine (Set.disjoint_univ_pi.2 ⟨i,?_⟩).preimage _
    simpa [low,add_mul,sub_add_eq_add_sub,Function.onFun] using
      mono.pairwise_disjoint_on_Ico_succ (Fin.val_injective.ne hi)
  rw [←hu]
  refine ⟨measure_mono fun x hx => ?_,measure_mono (Set.iUnion₂_subset fun g hg x hc =>
    enlarge hr ha ((hs g).1 hg) ((norm_sub_rev _ _).trans_le (cell_close hc)))⟩
  have h2 (i : Fin n) := abs_le.1 ((PiLp.norm_apply_le x i).trans (by linarith [hx.1] : ‖x‖≤1))
  have h3 (i : Fin n) : 0≤(x i+2)/step m := div_nonneg (by linarith [(h2 i).1]) h0.le
  have lim (i : Fin n) : ⌊(x i+2)/step m⌋₊<4*(m+1) := by
    rw [Nat.floor_lt (h3 i),step,div_inv_eq_mul]
    push_cast
    exact mul_lt_mul_of_pos_right (by linarith [(h2 i).2]) (by positivity)
  have hg : x∈cell (fun i => ⟨_,lim i⟩) := fun i _ => by
    have h₁ := (le_div_iff₀ h0).1 (Nat.floor_le (h3 i))
    have h₂ := (div_lt_iff₀ h0).1 (Nat.lt_floor_add_one ((x i+2)/step m))
    dsimp only [low]
    constructor <;> linarith
  exact Set.mem_biUnion ((hs _).2 (by simpa using enlarge hr ha hx (cell_close hg))) hg

end OMA.S_mo_296712

open OMA.S_mo_296712 Filter MeasureTheory Topology in
theorem OMA.solution : type_of% @OMA.S_mo_296712.main := by
  intro n hn A a r hr ha
  have b0 (i) : 0≤padded A a r i := by unfold padded; split <;> linarith [ha i]
  have he : Tendsto (fun k => err n k) atTop (𝓝 0) := by
    simpa [err,step] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (n:ℝ)
  have e0 (k) : 0≤err n k := by unfold err step; positivity
  have out (k) := counts_at (A := A) hr.le ha (le_refl (err n k)) (kept A a r k) (by classical simp [kept])
  have inn (k) := counts_at (A := A) hr.le b0 (neg_le_self (e0 k)) (innerKept A a r k)
    (by classical simp [innerKept])
  have hp : relaxed A (padded A a r) r 0 = relaxed A a r 0 := by
    ext x
    simp only [relaxed,Set.mem_ofPred_eq,add_zero,mul_zero]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    unfold padded
    split_ifs with h
    · exact iff_of_true (by linarith [bnd hr.le h x,norm_nonneg x]) (bnd hr.le h x)
    · rfl
  simp only [sub_self] at out
  simp only [neg_add_cancel,hp] at inn
  have hl := vol_lim (A := A) (a := padded A a r) (r := r) (fun i => by have := b0 i; positivity)
    (f := fun k => -err n k-err n k) (by simpa using he.neg.sub he) (by
      have hi (i : Fin n) : ∀ᵐ x : E n, r*|inner ℝ (row A i) x|≠padded A a r i*‖x‖ := by
        unfold padded
        split_ifs with h
        · filter_upwards [ae_norm hn] with x hx
          exact ((bnd hr.le h x).trans_lt
            (mul_lt_mul_of_pos_right (lt_add_one _) (norm_pos_iff.2 hx.1))).ne
        · replace h := lt_of_not_ge h
          filter_upwards [signed_null (row A i) (ha i) hr h,
            signed_null (-row A i) (ha i) hr (by simpa)] with x hx hy
          rcases abs_choice (inner ℝ (row A i) x) with e|e <;> rw [e,ne_comm]
          exacts [hx,by simpa using hy]
      filter_upwards [ae_norm hn,ae_all_iff.2 hi] with x hx h
      exact .inr ⟨hx.2,h⟩)
  rw [hp] at hl
  have hc : area A a r = ENNReal.ofReal r^(n-1)*n*volume (relaxed A a r 0) := by
    let : NeZero n := ⟨hn.ne'⟩
    rw [area,Measure.toSphere_apply' _ (by unfold directions; measurability),←mul_assoc,
      finrank_euclideanSpace_fin]
    congr 1
    refine measure_congr ?_
    filter_upwards [ae_norm hn] with x hx
    have hp := norm_pos_iff.2 hx.1
    refine propext ⟨?_,fun h => ?_⟩
    · rintro ⟨c,hc,_,⟨u,hu,rfl⟩,rfl⟩
      have e : ‖c • (u : E n)‖=c := by simp [norm_smul,abs_of_pos hc.1]
      refine ⟨by linarith [hc.2],fun i => ?_⟩
      rw [e,real_inner_smul_right,abs_mul,abs_of_pos hc.1]
      linarith [mul_le_mul_of_nonneg_left (hu i) hc.1.le]
    · refine ⟨‖x‖,⟨hp,lt_of_le_of_ne (by simpa using h.1) hx.2⟩,_,
        ⟨⟨‖x‖⁻¹ • x,by simp [norm_smul,hx.1]⟩,fun i => ?_,rfl⟩,smul_inv_smul₀ hp.ne' x⟩
      change r*|inner ℝ (row A i) (‖x‖⁻¹ • x)|≤a i
      rw [real_inner_smul_right,abs_mul,abs_inv,abs_norm,mul_left_comm,inv_mul_le_iff₀ hp,mul_comm ‖x‖]
      simpa using h.2 i
  rw [hc]
  refine ⟨⟨fun h i => ?_,fun h => Set.eq_univ_of_forall fun u i => by simpa using bnd hr.le (h i) (u : E n)⟩,
    fun k => ⟨mul_le_mul_right (inn k).2 _,mul_le_mul_right (out k).1 _⟩,?_,?_⟩
  · by_cases hy : row A i=0
    · simp [hy,ha i]
    have := Set.eq_univ_iff_forall.1 h ⟨‖row A i‖⁻¹ • row A i,by simp [norm_smul,hy]⟩ i
    simpa [real_inner_smul_right,sq,hy] using this
  · exact ENNReal.Tendsto.const_mul (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (vol_lim (fun i => by have := ha i; positivity) (f := fun k => err n k+err n k)
        (by simpa using he.add he) (ae_of_all _ fun _ => .inl fun k => add_nonneg (e0 k) (e0 k)))
      (fun k => (out k).1) fun k => (out k).2) (.inr (by finiteness))
  · exact ENNReal.Tendsto.const_mul (tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun k => (inn k).1) fun k => (inn k).2) (.inr (by finiteness))
