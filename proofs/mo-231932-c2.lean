import OMAStatements.S_mo_231932_c2

open OMA.S_mo_231932_c2 MeasureTheory ProbabilityTheory MeasurableSpace Set Filter
open scoped ENNReal symmDiff

namespace TreeParity

noncomputable section

def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
abbrev coin := bernoulliMeasure true false half
abbrev fair := target half
abbrev c : ℝ≥0∞ := unitInterval.toNNReal half

instance : IsProbabilityMeasure fair := by unfold fair target; infer_instance
instance : IsProbabilityMeasure source := by unfold source; infer_instance

lemma mirror : unitInterval.symm half = half := by
  ext
  change (1 : ℝ) - 1 / 2 = 1 / 2
  norm_num

lemma mass (b : Bool) : coin {b} = c := by
  classical
  rw [bernoulliMeasure_apply half (measurableSet_singleton b)]
  cases b <;> simp [mirror, c]

lemma twice : c + c = 1 := by
  unfold c
  conv_lhs => rhs; rw [← mirror]
  rw [← ENNReal.coe_add, unitInterval.toNNReal_add_toNNReal_symm, ENNReal.coe_one]

def bit (u : unitInterval) := decide (u < half)

lemma bit_mp : MeasurePreserving bit volume coin := by
  have hb : Measurable bit := by
    rw [show bit = fun u => if u < half then true else false by
      funext u; by_cases h : u < half <;> simp [bit, h]]
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const
  refine ⟨hb, Measure.ext_of_singleton fun b => ?_⟩
  rw [Measure.map_apply hb (measurableSet_singleton b), mass, c, ENNReal.coe_nnreal_eq,
    unitInterval.coe_toNNReal]
  cases b
  · rw [show bit ⁻¹' {false} = Ici half by ext; simp [bit], unitInterval.volume_Ici]
    change ENNReal.ofReal (1 - 1 / 2) = ENNReal.ofReal (1 / 2)
    norm_num
  · rw [show bit ⁻¹' {true} = Iio half by ext; simp [bit], unitInterval.volume_Iio]

def bits (x : X) : Y := fun i => bit (x i)

lemma bits_mp : MeasurePreserving bits source fair := by
  refine ⟨measurable_pi_lambda _ fun i => bit_mp.measurable.comp (measurable_pi_apply i), ?_⟩
  unfold bits source fair target
  rw [Measure.infinitePi_map_pi _ (f := fun _ => bit) (fun _ => bit_mp.measurable)]
  simp only [bit_mp.map_eq, coin]

def turn (i j : E) (b : Bool) := if j = i then !b else b
def flipAt (i : E) (y : Y) : Y := fun j => turn i j (y j)

lemma turn_mp (i j : E) : MeasurePreserving (turn i j) coin coin := by
  have hm := measurable_of_countable (turn i j)
  refine ⟨hm, Measure.ext_of_singleton fun b => ?_⟩
  rw [Measure.map_apply hm (measurableSet_singleton b), mass]
  have he : turn i j ⁻¹' {b} = {turn i j b} := by
    ext a
    by_cases h : j = i <;> cases a <;> cases b <;> simp [turn, h]
  rw [he, mass]

lemma flip_mp (i : E) : MeasurePreserving (flipAt i) fair fair := by
  refine ⟨measurable_pi_lambda _ fun j => (turn_mp i j).measurable.comp
    (measurable_pi_apply j), ?_⟩
  change (Measure.infinitePi (fun _ : E => coin)).map (fun x j => turn i j (x j)) = _
  rw [Measure.infinitePi_map_pi _ (fun j => (turn_mp i j).measurable)]
  simp only [(turn_mp i _).map_eq]
  rfl

local instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

def spin (y : Y) (v : V) := (incident v).fold Bool.xor false y
def grad (y : Y) : Y := fun e => spin y e ^^ spin y (up e)

lemma spin_eq (y : Y) (v : V) :
    spin y v = (y v ^^ (y (leftChild v) ^^ y (rightChild v))) := by
  have a : v ≠ leftChild v := by simp [leftChild, Prod.ext_iff]
  have b : v ≠ rightChild v := by simp [rightChild, Prod.ext_iff]
  have d : leftChild v ≠ rightChild v := by simp [leftChild, rightChild]
  simp [spin, incident, a, b, d]

lemma xor_meas {Z : Type} [MeasurableSpace Z] {f g : Z → Bool}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun z => f z ^^ g z :=
  (measurable_of_countable (fun p : Bool × Bool => p.1 ^^ p.2)).comp (hf.prodMk hg)

lemma spin_meas (v : V) : Measurable fun y => spin y v := by
  simp only [spin_eq]
  exact xor_meas (measurable_pi_apply v)
    (xor_meas (measurable_pi_apply (leftChild v)) (measurable_pi_apply (rightChild v)))

lemma grad_meas : Measurable grad := by
  exact measurable_pi_lambda _ fun e => xor_meas (spin_meas e) (spin_meas (up e))

lemma spin_shift (g : Aut) (y : Y) (v : V) :
    spin (shift g y) v = spin y (g.vert v) := by
  rw [spin, spin, ← g.stars, Finset.fold_map]
  rfl

lemma equivariant (g : Aut) (x : X) :
    grad (bits (shift g x)) = shift g (grad (bits x)) := by
  change grad (shift g (bits x)) = _
  funext e
  simp only [grad, spin_shift, shift]
  rcases g.ends e with ⟨h,k⟩ | ⟨h,k⟩
  · rw [k, h]
  · rw [k, h, Bool.xor_comm]

lemma toggle (v w : V) (hw : w.1 ≤ v.1) (y : Y) :
    grad (flipAt (leftChild v) y) w = turn v w (grad y w) := by
  have a : w ≠ leftChild v := by simp [Prod.ext_iff, leftChild]; omega
  have b : up w ≠ leftChild v := by simp [Prod.ext_iff, up, leftChild]; omega
  have d : leftChild (up w) ≠ leftChild v := by simp [Prod.ext_iff, up, leftChild]; omega
  have e : rightChild (up w) ≠ leftChild v := by
    simp [Prod.ext_iff, up, rightChild, leftChild]; omega
  have f : rightChild w ≠ leftChild v := by simp [Prod.ext_iff, rightChild, leftChild]; omega
  have l : leftChild w = leftChild v ↔ w = v := by simp [Prod.ext_iff, leftChild]
  by_cases h : w = v <;> simp only [grad, spin_eq, flipAt, turn, a,b,d,e,f,l,h,
    if_false, if_true]; grind

/- 在有限边集中选一条高度最大的边。翻转其左子边的输入，只改变所选边的输出，
因此该输出为真和为假的两个截面具有相同测度。 -/
def box (s : Finset E) (t : E → Set Bool) : Set Y := grad ⁻¹' (Set.pi (↑s : Set E) t)

lemma box_meas (s : Finset E) (t : E → Set Bool) : MeasurableSet (box s t) :=
  grad_meas (.pi s.countable_toSet fun i _ => (t i).to_countable.measurableSet)

lemma box_step (s : Finset E) (v : E) (hv : v ∉ s) (hm : ∀ w ∈ s, w.1 ≤ v.1)
    (t : E → Set Bool) :
    fair (box (insert v s) t) = coin (t v) * fair (box s t) := by
  let D (b : Bool) := {y | grad y v = b} ∩ box s t
  have md (b : Bool) : MeasurableSet (D b) :=
    (measurableSet_eq_fun ((measurable_pi_apply v).comp grad_meas)
      measurable_const).inter (box_meas s t)
  have hinv (y : Y) : flipAt (leftChild v) y ∈ box s t ↔ y ∈ box s t := by
    change (∀ w ∈ s, grad (flipAt (leftChild v) y) w ∈ t w) ↔ ∀ w ∈ s, grad y w ∈ t w
    apply forall_congr'
    intro w
    apply forall_congr'
    intro hw
    have hn : w ≠ v := by rintro rfl; contradiction
    rw [toggle v w (hm w hw), turn, if_neg hn]
  have he : flipAt (leftChild v) ⁻¹' D true = D false := by
    ext y
    simp only [D, mem_preimage, mem_inter_iff, mem_ofPred_eq, hinv, toggle v v le_rfl]
    simp [turn]
  have hd : fair (D false) = fair (D true) := by
    rw [← he, (flip_mp _).measure_preimage (md true).nullMeasurableSet]
  have hu : D false ∪ D true = box s t := by
    ext y
    cases hh : grad y v <;> simp [D, hh]
  have hdis : Disjoint (D false) (D true) := by
    rw [Set.disjoint_left]
    intro y ha hb
    exact Bool.false_ne_true (ha.1.symm.trans hb.1)
  have hhalf (b : Bool) : fair (D b) = c * fair (box s t) := by
    rw [← hu, measure_union hdis (md true), hd, mul_add, ← add_mul, twice, one_mul]
    cases b <;> simp [hd]
  have hbox : box (insert v s) t = {y | grad y v ∈ t v} ∩ box s t := by
    ext y
    simp [box, Set.mem_pi]
  rw [hbox]
  by_cases hf : false ∈ t v <;> by_cases ht : true ∈ t v
  · have h : t v = univ := by ext b; cases b <;> simp [hf, ht]
    simp [h]
  · have h : t v = {false} := by ext b; cases b <;> simp [hf, ht]
    rw [h, mass]
    exact hhalf false
  · have h : t v = {true} := by ext b; cases b <;> simp [hf, ht]
    rw [h, mass]
    exact hhalf true
  · have h : t v = ∅ := by ext b; cases b <;> simp [hf, ht]
    simp [h]

lemma grad_mp : MeasurePreserving grad fair fair := by
  refine ⟨grad_meas, Measure.eq_infinitePi (fun _ : E => coin) ?_⟩
  intro s t ht
  rw [Measure.map_apply grad_meas (.pi s.countable_toSet fun i _ => ht i)]
  change fair (box s t) = ∏ i ∈ s, coin (t i)
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [box]
    obtain ⟨v, hv, hm⟩ := Finset.exists_max_image s Prod.fst hs
    have h := ih (s.erase v) (Finset.erase_ssubset hv)
    have hn := Finset.notMem_erase v s
    have hx := box_step (s.erase v) v hn (fun w hw => hm w (Finset.mem_of_mem_erase hw)) t
    rw [h, ← Finset.prod_insert (f := fun i => coin (t i)) hn, Finset.insert_erase hv] at hx
    exact hx

def slide (n : ℤ) : Equiv.Perm V where
  toFun v := (v.1 + n, v.2)
  invFun v := (v.1 - n, v.2)
  left_inv v := by simp
  right_inv v := by simp

def spineShift (n : ℤ) : Aut where
  vert := slide n
  edge := slide n
  ends e := Or.inl ⟨rfl, by simp [up, slide]; omega⟩
  stars v := by simp [incident, leftChild, rightChild, slide, add_right_comm]

lemma shift_mp {B : Type} [MeasurableSpace B] (μ : Measure B) [IsProbabilityMeasure μ]
    (g : Aut) : MeasurePreserving (shift g) (Measure.infinitePi (fun _ : E => μ))
      (Measure.infinitePi (fun _ : E => μ)) := by
  refine ⟨measurable_pi_lambda _ fun i => measurable_pi_apply _, ?_⟩
  have h : @shift B g = ⇑(MeasurableEquiv.piCongrLeft (fun _ : E => B) g.edge.symm) := by
    funext x i
    have a := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : E => B)
      g.edge.symm x (g.edge i)
    rw [Equiv.symm_apply_apply] at a
    exact a.symm
  rw [h]
  exact Measure.infinitePi_map_piCongrLeft (fun _ : E => μ) g.edge.symm

/- 乘积空间上的任意可测事件都可以用只依赖有限个 Bernoulli 坐标
和整个辅助坐标的事件逼近。这里无需假设辅助可测空间具有额外的正则性。 -/
variable {Z : Type} [MeasurableSpace Z]

def localEvents (Z : Type) [MeasurableSpace Z] : Set (Set (Y × Z)) :=
  {D | MeasurableSet D ∧ ∃ s : Finset E, ∀ w w' : Y × Z, w.2 = w'.2 →
    (∀ i ∈ s, w.1 i = w'.1 i) → (w ∈ D ↔ w' ∈ D)}

lemma localRing : IsSetRing (localEvents Z) where
  empty_mem := ⟨MeasurableSet.empty, ∅, by simp⟩
  union_mem := by
    rintro a b ⟨ma,s,ha⟩ ⟨mb,t,hb⟩
    refine ⟨ma.union mb, s ∪ t, fun w w' hw h => ?_⟩
    exact or_congr (ha w w' hw fun i hi => h i (Finset.mem_union_left t hi))
      (hb w w' hw fun i hi => h i (Finset.mem_union_right s hi))
  sdiff_mem := by
    rintro a b ⟨ma,s,ha⟩ ⟨mb,t,hb⟩
    refine ⟨ma.diff mb, s ∪ t, fun w w' hw h => ?_⟩
    exact and_congr (ha w w' hw fun i hi => h i (Finset.mem_union_left t hi))
      (not_congr (hb w w' hw fun i hi => h i (Finset.mem_union_right s hi)))

lemma localGen : (inferInstance : MeasurableSpace (Y × Z)) = generateFrom (localEvents Z) := by
  refine le_antisymm ?_ (generateFrom_le fun _ h => h.1)
  have hspan : IsCountablySpanning (measurableCylinders (fun _ : E => Bool)) :=
    ⟨fun _ => univ, fun _ => univ_mem_measurableCylinders _, iUnion_const _⟩
  refine (generateFrom_eq_prod generateFrom_measurableCylinders generateFrom_measurableSet
    hspan (isCountablySpanning_measurableSet (α := Z))).ge.trans (generateFrom_mono ?_)
  rintro _ ⟨a, ha, b, hb, rfl⟩
  obtain ⟨s, S, mS, rfl⟩ := (mem_measurableCylinders _).mp ha
  refine ⟨mS.cylinder.prod hb, s, fun w w' hz h => ?_⟩
  have he : s.restrict w.1 = s.restrict w'.1 := funext fun i => h i i.2
  change (s.restrict w.1 ∈ S ∧ w.2 ∈ b) ↔ (s.restrict w'.1 ∈ S ∧ w'.2 ∈ b)
  rw [he, hz]

lemma approx_event (μ : Measure (Y × Z)) [IsProbabilityMeasure μ]
    {D : Set (Y × Z)} (hD : MeasurableSet D) :
    ∃ B ∈ localEvents Z, μ.real (B ∆ D) < 1 / 4 := by
  have cover : ∃ U : Set (Set (Y × Z)), U.Countable ∧ U ⊆ localEvents Z ∧ μ (⋃₀ U)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr
      ⟨MeasurableSet.univ, ∅, by simp⟩, by simp⟩
  obtain ⟨B, hB, h⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing localRing
    cover localGen hD (show 0 < ENNReal.ofReal (1 / 4) by positivity)
  exact ⟨B, hB, ENNReal.toReal_lt_of_lt_ofReal h⟩

lemma far (s : Finset E) : ∃ n : ℕ, 0 < n ∧ ∀ i ∈ s, -(n : ℤ) < i.1 ∧ i.1 < n := by
  refine ⟨(∑ i ∈ s, i.1.natAbs) + 1, Nat.succ_pos _, fun i hi => ?_⟩
  have h := Finset.single_le_sum (f := fun j : E => j.1.natAbs) (fun _ _ => Nat.zero_le _) hi
  omega

/-- 如果两个序列的相邻异或值只在原点不同，那么在跨过原点的区间上，
两个序列不可能同时在左右端点取值相同。 -/
lemma incompatible (a b : ℤ → Bool)
    (h : ∀ i, ((a i ^^ a (i-1)) = (b i ^^ b (i-1))) ↔ i ≠ 0)
    (n : ℕ) (hn : 0 < n) : a n ≠ b n ∨ a (-(n : ℤ)) ≠ b (-(n : ℤ)) := by
  have step (i : ℤ) (hi : i ≠ 0) : a i = b i ↔ a (i-1) = b (i-1) := by
    have := (h i).mpr hi
    revert this
    generalize a i = u, a (i-1) = v, b i = w, b (i-1) = z
    decide +revert
  have pos (k : ℕ) : a k = b k ↔ a 0 = b 0 := by
    induction k with
    | zero => simp
    | succ k ih => simpa using (step (↑k+1) (by omega)).trans (by simpa using ih :
        a ((k : ℤ)+1-1) = b ((k : ℤ)+1-1) ↔ a 0 = b 0)
  have neg (k : ℕ) : a (-↑k-1) = b (-↑k-1) ↔ a (-1) = b (-1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show -(↑(k+1 : ℕ) : ℤ)-1 = -(k : ℤ)-1-1 by omega]
      exact (step _ (by omega)).symm.trans ih
  by_contra! hh
  have p := (pos n).mp hh.1
  have q := (neg (n-1)).mp (by rw [show -(↑(n-1 : ℕ) : ℤ)-1 = -(n : ℤ) by omega]; exact hh.2)
  exact (h 0).mp (by simp [p, q]) rfl

variable {A : Type} [MeasurableSpace A]
abbrev W (A : Type) := Y × (E → A)

def switch (w : W A) : W A := (flipAt (0,0) w.1, w.2)

lemma cost (μ : Measure (W A)) [IsProbabilityMeasure μ] (S : W A → Bool)
    {B : Set (W A)} (hB : MeasurableSet B) (hS : Measurable S)
    (hsmall : μ.real (B ∆ {w | S w = true}) < 1 / 4)
    (u v : W A → W A) (hu : MeasurePreserving u μ μ) (hv : MeasurePreserving v μ μ)
    (he : ∀ w, u w ∈ B ↔ v w ∈ B) :
    μ.real {w | S (u w) ≠ S (v w)} < 1 / 2 := by
  let D := B ∆ {w | S w = true}
  have md : NullMeasurableSet D μ :=
    (hB.symmDiff (measurableSet_eq_fun hS measurable_const)).nullMeasurableSet
  have sub : {w | S (u w) ≠ S (v w)} ⊆ (u ⁻¹' D) ∪ (v ⁻¹' D) := by
    intro w
    simp only [mem_ofPred_eq, mem_union, mem_preimage, D, mem_symmDiff]
    have := he w
    cases S (u w) <;> cases S (v w) <;> simp <;> tauto
  refine lt_of_le_of_lt ((measureReal_mono sub).trans (measureReal_union_le _ _)) ?_
  rw [hu.measureReal_preimage md, hv.measureReal_preimage md]
  change μ.real D < 1 / 4 at hsmall
  linarith

/-- 在假设的乘积空间上，不存在这样的可测顶点标记，使其沿主轴平移后
相邻两项的异或恰为对应的 Bernoulli 边坐标。 -/
lemma noLift (m : Measure (E → A)) [IsProbabilityMeasure m]
    (inv : ∀ g : Aut, MeasurePreserving (shift g) m m)
    (S : W A → Bool) (hS : Measurable S)
    (he : ∀ᵐ w ∂fair.prod m, ∀ i : ℤ,
      (S (diag (spineShift i) w) ^^ S (diag (spineShift (i-1)) w)) = w.1 (i,0)) : False := by
  let μ := fair.prod m
  have mp : MeasurePreserving switch μ μ :=
    (flip_mp (0,0)).prod (MeasurePreserving.id m)
  have md (i : ℤ) : MeasurePreserving (diag (spineShift i)) μ μ :=
    (shift_mp coin (spineShift i)).prod (inv (spineShift i))
  obtain ⟨B, ⟨mB,s,hs⟩, hsmall⟩ := approx_event μ (measurableSet_eq_fun hS
    (measurable_const (a := true)))
  obtain ⟨n, hn, hs'⟩ := far s
  let bad (i : ℤ) := {w : W A | S (diag (spineShift i) w) ≠ S (diag (spineShift i) (switch w))}
  /- 翻转原点边时，远处的有限坐标近似保持不变。每一端的标记若改变，
  至少有一次近似出错，故改变的概率小于 1/2。 -/
  have bound (i : ℤ) (hi : i = n ∨ i = -(n : ℤ)) : μ.real (bad i) < 1 / 2 := by
    apply cost μ S mB hS hsmall _ _ (md i) ((md i).comp mp)
    intro w
    apply hs (diag (spineShift i) w) (diag (spineShift i) (switch w)) rfl
    intro j hj
    have h := hs' j hj
    have hne : (spineShift i).edge j ≠ (0,0) := by
      change (j.1 + i, j.2) ≠ ((0 : ℤ), (0 : ℕ))
      rw [Ne, Prod.mk.injEq]
      omega
    exact (if_neg hne : turn (0,0) ((spineShift i).edge j) (w.1 ((spineShift i).edge j)) =
      w.1 ((spineShift i).edge j)).symm
  /- 然而区间内恰有一条边翻转，故几乎处处至少一端的标记改变。 -/
  have cover : (bad n ∪ bad (-↑n) : Set (W A)) =ᵐ[μ] (univ : Set (W A)) := by
    filter_upwards [he, mp.quasiMeasurePreserving.ae he] with w hw hw'
    apply propext
    change w ∈ bad n ∪ bad (-↑n) ↔ w ∈ (univ : Set (W A))
    simp only [mem_univ, iff_true, mem_union, bad, mem_ofPred_eq]
    refine incompatible (fun i => S (diag (spineShift i) w))
      (fun i => S (diag (spineShift i) (switch w))) ?_ n hn
    intro i
    rw [hw i, hw' i]
    by_cases hi : i = 0
    · subst i
      simp [switch, flipAt, turn]
    · simp [switch, flipAt, turn, hi]
  have h := measureReal_union_le (μ := μ) (bad n) (bad (-↑n))
  rw [measureReal_congr cover, probReal_univ] at h
  linarith [bound n (.inl rfl), bound (-↑n) (.inr rfl)]

end

end TreeParity

open TreeParity

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231932_c2.main) := by
  intro claim
  have hp : 0 < half := by change (0 : ℝ) < 1 / 2; norm_num
  have hq : half < 1 := by change (1 : ℝ) / 2 < 1; norm_num
  obtain ⟨A, mA, m, hm, inv, h, k, hh, hk, hkh, _, equiv, proj⟩ :=
    claim half hp hq (grad ∘ bits) (grad_mp.comp bits_mp)
      (fun g => ae_of_all _ (equivariant g))
  let S : W A → Bool := fun w => spin (bits (k w)) (0,0)
  have hS : Measurable S := (spin_meas _).comp (bits_mp.measurable.comp hk)
  have along (i : ℤ) : ∀ᵐ x ∂source,
      S (diag (spineShift i) (h x)) = spin (bits x) (i,0) := by
    have mp : MeasurePreserving (shift (spineShift i)) source source :=
      shift_mp volume (spineShift i)
    filter_upwards [equiv (spineShift i), mp.quasiMeasurePreserving.ae hkh] with x hx hi
    unfold S
    rw [← hx, hi]
    change spin (shift (spineShift i) (bits x)) (0,0) = _
    rw [spin_shift]
    simp [spineShift, slide]
  apply noLift m inv S hS
  rw [ae_all_iff]
  intro i
  have md (j : ℤ) : Measurable (diag (spineShift j) : W A → W A) :=
    ((shift_mp coin (spineShift j)).prod (inv (spineShift j))).measurable
  rw [← hh.map_eq]
  apply (ae_map_iff hh.aemeasurable (p := fun w =>
    (S (diag (spineShift i) w) ^^ S (diag (spineShift (i-1)) w)) = w.1 (i,0)) (measurableSet_eq_fun
    (xor_meas (hS.comp (md i)) (hS.comp (md (i-1))))
    ((measurable_pi_apply (i,0)).comp measurable_fst))).mpr
  filter_upwards [along i, along (i-1), proj] with x hi hj hx
  rw [hi, hj, ← hx]
  simp [grad, up]
