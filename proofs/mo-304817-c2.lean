import OMAStatements.S_mo_304817_c2

open MeasureTheory Finset
namespace OMA.S_mo_304817_c2
variable {n B : ℕ} {r : ℝ}

lemma coord {z : Grid n} (h : energy z ≤ B) (i : Fin n) :
    -(B : ℤ) ≤ z i ∧ z i ≤ B := by
  have h₁ : (z i).natAbs ^ 2 ≤ energy z :=
    single_le_sum (f := fun j => (z j).natAbs ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have h₂ : (z i).natAbs ≤ (z i).natAbs ^ 2 := by
    exact Nat.le_self_pow (by decide) _
  omega

lemma mem_points (z : Grid n) :
    z ∈ points n ⌊r^2⌋₊ ↔ feasible r z := by
  simp only [points, mem_filter, mem_Icc, feasible, Nat.le_floor_iff (sq_nonneg r)]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hb := (Nat.le_floor_iff (sq_nonneg r)).mpr h.2
  exact ⟨fun i => (coord hb i).1, fun i => (coord hb i).2⟩

lemma available [NeZero n] (hr : 1 ≤ r) : ∃ z : Grid n, feasible r z := by
  let z : Grid n := fun i => if i = 0 then 1 else 0
  have h : energy z = 1 := by simp [energy, z, apply_ite]
  refine ⟨z, ?_⟩
  simp only [feasible, h, Nat.cast_one]
  exact ⟨by decide, by nlinarith⟩

lemma pick_mem {f : Grid n → ℝ} {s : Finset (Grid n)} {z : Grid n}
    (hz : z ∈ pick f s) : z ∈ s := by
  unfold pick at hz
  split at hz
  next h =>
    rw [mem_singleton] at hz
    exact hz.symm ▸ (s.exists_max_image f h).choose_spec.1
  next => simp at hz

lemma pick_best (f : Grid n → ℝ) {s : Finset (Grid n)} (h : s.Nonempty) :
    ∃ y ∈ pick f s, ∀ z ∈ s, f z ≤ f y := by
  rw [pick, dif_pos h]
  exact ⟨_, mem_singleton_self _, (s.exists_max_image f h).choose_spec.2⟩

lemma row_bound (B : ℕ) (x : Fin n → ℝ) :
    (row B x).card ≤ B + 1 := by
  cases n with
  | zero => simp [row]
  | succ n =>
    rw [row]
    refine card_biUnion_le.trans ?_
    apply le_trans (b := ∑ _i ∈ range (B+1), (1 : ℕ))
    · apply sum_le_sum
      intro i hi
      unfold pick
      split <;> simp
    · simp

lemma extend_bound (B : ℕ) (x : Fin n → ℝ) :
    (extend B (row B x)).card ≤ (2*B+1)*(B+1) := by
  unfold extend
  refine card_image_le.trans ?_
  rw [card_product, Int.card_Icc]
  exact Nat.mul_le_mul (by omega) (row_bound B x)

lemma sound (x : Fin n → ℝ) {z : Grid n} (hz : z ∈ row B x) : energy z ≤ B := by
  cases n with
  | zero => simp [energy]
  | succ n =>
    rw [row] at hz
    obtain ⟨k,hk,h⟩ := mem_biUnion.mp hz
    have he := (mem_filter.mp (pick_mem h)).2
    rw [he]
    exact Nat.le_of_lt_succ (mem_range.mp hk)

lemma dominates (x : Fin n → ℝ) (z : Grid n) (hz : energy z ≤ B) :
    ∃ y ∈ row B x, energy y = energy z ∧ dot x z ≤ dot x y := by
  induction n with
  | zero => exact ⟨0, by simp [row], by simp [energy], by simp [dot]⟩
  | succ n ih =>
    let w : Grid n := fun i => z i.succ
    let v : Fin n → ℝ := fun i => x i.succ
    have ez : energy z = (z 0).natAbs ^ 2 + energy w := by
      simp only [energy, Fin.sum_univ_succ, w]
    obtain ⟨y,hy,ey,dy⟩ := ih v w (by omega)
    let a : Grid (n+1) := Fin.cons (z 0) y
    have ea : energy a = energy z := by
      rw [ez, ← ey]
      simp [energy, a, Fin.sum_univ_succ]
    have da : dot x z ≤ dot x a := by
      simpa [dot, a, Fin.sum_univ_succ, v, w] using dy
    have ha : a ∈ (extend B (row B v)).filter (fun q => energy q = energy z) := by
      exact mem_filter.mpr ⟨mem_image.mpr ⟨(z 0,y),
        mem_product.mpr ⟨mem_Icc.mpr (coord hz 0),hy⟩,rfl⟩, ea⟩
    obtain ⟨b,hb,db⟩ := pick_best (dot x) ⟨a,ha⟩
    refine ⟨b, ?_, (mem_filter.mp (pick_mem hb)).2, da.trans (db a ha)⟩
    rw [row]
    exact mem_biUnion.mpr ⟨energy z, mem_range.mpr (Nat.lt_succ_of_le hz), hb⟩

lemma loss_eq (x : Sphere n) (z : Grid n) (hz : 0 < energy z) :
    loss x.val z = 2 - 2 * dot x.val z / Real.sqrt (energy z) := by
  have hx : x.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := x.property
  rw [EuclideanSpace.sphere_zero_eq (n := Fin n) 1 (by norm_num)] at hx
  have hx' : ∑ i, x.val i ^ 2 = 1 := by simpa using hx
  have he : (∑ i, (z i : ℝ)^2) = (energy z : ℝ) := by
    unfold energy
    push_cast
    apply sum_congr rfl
    intro i _
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  have hp : (0 : ℝ) < energy z := by exact_mod_cast hz
  calc
    _ = ∑ i, (x.val i ^ 2 - 2 * (x.val i * (z i : ℝ)) / Real.sqrt (energy z)
          + (z i : ℝ)^2 / Real.sqrt (energy z)^2) := by
      unfold loss
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, hx', ← sum_div, ← sum_div,
        ← mul_sum, he, Real.sq_sqrt hp.le, div_self hp.ne']
      unfold dot
      ring

lemma optimal [NeZero n] (hr : 1 ≤ r) (x : Sphere n) :
    ∃ y ∈ solve ⌊r^2⌋₊ x.val, feasible r y ∧
        ∀ z, feasible r z → loss x.val y ≤ loss x.val z := by
  let B := ⌊r^2⌋₊
  let s := (row B x.val).filter fun z => 0 < energy z
  have rep (z : Grid n) (hz : feasible r z) :
      ∃ a ∈ s, loss x.val a ≤ loss x.val z := by
    obtain ⟨a,ha,ea,da⟩ := dominates x.val z ((Nat.le_floor_iff (sq_nonneg r)).mpr hz.2)
    have pa : 0 < energy a := ea.symm ▸ hz.1
    refine ⟨a, mem_filter.mpr ⟨ha,pa⟩, ?_⟩
    rw [loss_eq x a pa, loss_eq x z hz.1, ea]
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left da (by norm_num)) (Real.sqrt_nonneg _)) _
  obtain ⟨z,hz⟩ := available (n := n) hr
  obtain ⟨a,ha,_⟩ := rep z hz
  obtain ⟨y,hy,hbest⟩ := pick_best (fun b => -loss x.val b) ⟨a,ha⟩
  obtain ⟨hm,hp⟩ := mem_filter.mp (pick_mem hy)
  refine ⟨y,hy,⟨hp,(Nat.le_floor_iff (sq_nonneg r)).mp (sound _ hm)⟩, ?_⟩
  intro b hb
  obtain ⟨c,hc,lc⟩ := rep b hb
  exact (neg_le_neg_iff.mp (hbest c hc)).trans lc

lemma cap_iff (x : Sphere n) (z : Grid n) (hz : 0 < energy z) (t : ℝ) :
    x ∈ cap t z ↔ loss x.val z ≤ t := by
  change (1 - t / 2) * Real.sqrt (energy z) ≤ dot x.val z ↔ _
  have hp : 0 < Real.sqrt (energy z) := by positivity
  rw [loss_eq x z hz, sub_le_comm, le_div_iff₀ hp]
  constructor <;> intro h <;> linarith

lemma cap_meas (t : ℝ) (z : Grid n) : MeasurableSet (cap t z) := by
  unfold cap
  refine (isClosed_le continuous_const ?_).measurableSet
  unfold dot
  fun_prop

lemma event [NeZero n] (hr : 1 ≤ r) (t : ℝ) :
    {x : Sphere n | minimumLoss r x ≤ t} = ⋃ z ∈ points n ⌊r^2⌋₊, cap t z := by
  ext x
  obtain ⟨y,_,hy,hbest⟩ := optimal hr x
  have h : IsLeast (loss x.val '' {z | feasible r z}) (loss x.val y) := by
    refine ⟨⟨y,hy,rfl⟩, ?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hbest z hz
  simp only [Set.mem_ofPred_eq, minimumLoss, h.csInf_eq, Set.mem_iUnion, exists_prop, mem_points]
  constructor
  · exact fun le => ⟨y,hy,(cap_iff x y hy.1 t).mpr le⟩
  · rintro ⟨z,hz,hcap⟩
    exact (hbest z hz).trans ((cap_iff x z hz.1 t).mp hcap)

end OMA.S_mo_304817_c2
open OMA.S_mo_304817_c2

theorem OMA.solution : type_of% @OMA.S_mo_304817_c2.main := by
  intro n inst r hr
  refine ⟨?_, ?_, fun m x => ⟨row_bound _ x, extend_bound _ x⟩⟩
  · rintro h ⟨z,hz,hb⟩
    have h1 : (1 : ℝ) ≤ energy z := by exact_mod_cast hz
    nlinarith
  · intro h
    refine ⟨?_, optimal h⟩
    intro t
    rw [event h t]
    congr 1
    let : IsFiniteMeasure (area n) := by unfold area; infer_instance
    have eq := integral_biUnion_eq_sum_powerset
      (μ := area n) (f := fun _ => (1 : ℝ)) (t := points n ⌊r^2⌋₊)
      (s := cap t) (fun z _ => cap_meas t z) (fun _ _ => (integrable_const _).integrableOn)
    simpa only [setIntegral_one_eq_measureReal, smul_eq_mul] using eq
