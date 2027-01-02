import OMAStatements.S_mo_141970_c2

open Matrix Set Topology Filter OMA.S_mo_141970_c2
namespace Optimization
variable {n s : ℕ} {T : ℝ} {R : Test n} {K : Set (Mat n)} {f : Mat n → ℝ}

structure Good (R : Test n) (K : Set (Mat n)) : Prop where
  compact : IsCompact K
  ne : K.Nonempty
  near : ∀ x ∈ K, ∀ k, ∀ᶠ y in 𝓝 x, R k y
  bound : ∃ D : Set (Mat n), IsCompact D ∧ ∀ k x, R k x → x ∈ D
  limit : ∀ (u : ℕ → Mat n) (φ : ℕ → ℕ) (x : Mat n), StrictMono φ →
    Tendsto u atTop (𝓝 x) → (∀ i, R (φ i) (u i)) → x ∈ K

lemma denseRat : DenseRange (liftRat (n := n)) := by
  exact DenseRange.piMap (X := fun _ : Fin n => Fin n → ℚ)
    (Y := fun _ => Fin n → ℝ) (f := fun _ => Pi.map (fun _ : Fin n => (Rat.cast : ℚ → ℝ)))
    fun _ => DenseRange.piMap (X := fun _ : Fin n => ℚ) (Y := fun _ => ℝ)
      (f := fun _ => Rat.cast) fun _ => Rat.denseRange_cast

lemma epsLim : Tendsto eps atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma epsPos (k : ℕ) : 0 < eps k := by unfold eps; positivity

local instance : FirstCountableTopology (Mat n) := inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℝ))

lemma Good.opt (h : Good R K) (hf : ∀ x ∈ K, ContinuousAt f x) :
    (∃ x ∈ K, f x = cut R f) ∧ ∀ x ∈ K, f x ≤ cut R f := by
  obtain ⟨x,hx,hm⟩ := h.compact.exists_isMaxOn h.ne
    (show ContinuousOn f K from fun y hy => (hf y hy).continuousWithinAt)
  have below : ∀ r < f x, ∀ k, ∃ B, R k (liftRat B) ∧ r < f (liftRat B) := by
    intro r hr k
    have hd := mem_closure_iff_frequently.mp (denseRat x)
    obtain ⟨y,⟨B,rfl⟩,hy⟩ := (hd.and_eventually ((h.near x hx k).and
      ((hf x hx).eventually (lt_mem_nhds hr)))).exists
    exact ⟨B,hy⟩
  have eq : cut R f = f x := by
    apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
    · exact ⟨f x - 1, below _ (by linarith)⟩
    · intro r hr
      change ∀ k, ∃ B, R k (liftRat B) ∧ r < f (liftRat B) at hr
      choose b hb hv using hr
      obtain ⟨D,hD,hbnd⟩ := h.bound
      obtain ⟨a,_,φ,hφ,ha⟩ := hD.tendsto_subseq
        (x := fun k => liftRat (b k)) (fun k => hbnd k _ (hb k))
      have hak := h.limit _ φ a hφ ha (fun i => hb (φ i))
      exact le_trans (ge_of_tendsto ((hf a hak).tendsto.comp ha)
        (Eventually.of_forall fun i => (hv (φ i)).le)) (hm hak)
    · intro w hw
      obtain ⟨r,h1,h2⟩ := exists_between hw
      exact ⟨r,below r h2,h1⟩
  rw [eq]
  exact ⟨⟨x,hx,rfl⟩,fun _ hy => hm hy⟩

lemma Good.step (h : Good R K) (hf : ∀ x ∈ K, ContinuousAt f x) :
    Good (refineTest R f) {x | x ∈ K ∧ f x = cut R f} := by
  refine ⟨h.compact.of_isClosed_subset (h.compact.isClosed.isClosed_eq
    (fun x hx => (hf x hx).continuousWithinAt) continuousOn_const) (fun _ hx => hx.1),
    (h.opt hf).1, ?_, ?_, ?_⟩
  · rintro x ⟨hx,he⟩ k
    apply (h.near x hx k).and
    exact ((hf x hx).sub continuousAt_const).abs.eventually
      (gt_mem_nhds (show |f x - cut R f| < eps k by simpa [he] using epsPos k))
  · obtain ⟨D,hd,hb⟩ := h.bound
    exact ⟨D,hd,fun k x hx => hb k x hx.1⟩
  · intro u φ x hφ hu hr
    have hx := h.limit u φ x hφ hu (fun i => (hr i).1)
    refine ⟨hx, sub_eq_zero.mp (abs_nonpos_iff.mp ?_)⟩
    exact le_of_tendsto_of_tendsto (((hf x hx).tendsto.comp hu).sub
      (tendsto_const_nhds (x := cut R f))).abs (epsLim.comp hφ.tendsto_atTop)
      (Eventually.of_forall fun i => (hr i).2.le)

lemma entryCont (p : Fin n × Fin n) (x : Mat n) : ContinuousAt (entry p) x :=
  (continuous_id.matrix_elem p.1 p.2).continuousAt

lemma Good.tie (l : List (Fin n × Fin n)) (h : Good R K) :
    ∃ L ⊆ K, Good (select R l) L ∧
      ∀ p ∈ l, ∀ x ∈ L, ∀ y ∈ L, entry p x = entry p y := by
  induction l generalizing R K with
  | nil => exact ⟨K,Subset.rfl,h,by simp⟩
  | cons p l ih =>
    obtain ⟨L,hL,hg,he⟩ := ih (h.step (f := entry p) (fun x _ => entryCont p x))
    refine ⟨L,fun _ hx => (hL hx).1,hg,?_⟩
    intro q hq x hx y hy
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (hL hx).2.trans (hL hy).2.symm
    · exact he q hq x hx y hy

lemma existsFeas (hn : 2 ≤ n) (hT : (n : ℝ) ≤ T) : ∃ A : Mat n, feasible T A := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let c := (T - n) / ((n : ℝ) * (n - 1))
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hT) (by
    exact mul_nonneg (by positivity) (by linarith))
  let A : Mat n := Matrix.of fun i j => (if i = j then 1 + n * c else 0) - c
  refine ⟨A, IsSymm.ext ?_, ?_, ?_, ?_⟩
  · intro i j
    simp [A,eq_comm]
  · intro i j hij
    simp [A,hij,hc]
  · intro j
    simp [A, Finset.sum_sub_distrib]
  · simp [A, Matrix.trace]
    unfold c
    have h1 : (n : ℝ) ≠ 0 := by linarith
    have h2 : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring

lemma col {A : Mat n} (h : feasible T A) (j : Fin n) :
    (∑ i ∈ Finset.univ.erase j, |A i j|) + 1 = A j j := by
  rw [Finset.sum_congr rfl (g := fun i => -A i j)
    (fun i hi => abs_of_nonpos (h.2.1 i j (Finset.mem_erase.mp hi).1)),
    Finset.sum_neg_distrib, Finset.sum_erase_eq_sub (Finset.mem_univ j), h.2.2.1 j]
  ring

lemma invDet {A : Mat n} (h : feasible T A) : A.det ≠ 0 := by
  apply det_ne_zero_of_sum_col_lt_diag
  intro j
  simp only [Real.norm_eq_abs]
  linarith [col h j, le_abs_self (A j j)]

lemma boundFeas {A : Mat n} (h : feasible T A) (i j : Fin n) : |A i j| ≤ T := by
  have hd (k : Fin n) : 0 ≤ A k k := by
    rw [← col h k]
    positivity
  have ht : A j j ≤ T := by
    rw [← h.2.2.2]
    exact Finset.single_le_sum (f := fun k => A k k) (fun k _ => hd k) (Finset.mem_univ j)
  by_cases hij : i = j
  · simpa [hij,abs_of_nonneg (hd j)] using ht
  have hs := Finset.single_le_sum (f := fun k => |A k j|) (fun k _ => abs_nonneg _)
    (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ i⟩ : i ∈ Finset.univ.erase j)
  linarith [col h j]

lemma scoreCont (P : Matrix (Fin n) (Fin s) ℝ) {A : Mat n} (h : feasible T A) :
    ContinuousAt (score P) A := by
  have hi : ContinuousAt (fun X : Mat n => X⁻¹) A := by
    apply continuousAt_matrix_inv
    simp_rw [funext (Ring.inverse_eq_inv (G₀ := ℝ))]
    exact continuousAt_inv₀ (invDet h)
  have hq (i : Fin n) (k : Fin s) :
      ContinuousAt (fun X : Mat n => (X⁻¹ * P) i k) A :=
    ((continuous_id.matrix_mul (continuous_const (y := P))).matrix_elem i k).continuousAt.comp hi
  by_cases hp : (pairs n).Nonempty
  · let d := fun (p : Fin n × Fin n) (X : Mat n) =>
      Real.sqrt (∑ k, ((X⁻¹ * P) p.1 k - (X⁻¹ * P) p.2 k)^2)
    have he : score P = (pairs n).inf' hp d := by
      funext X
      simp [score,hp,Finset.inf'_apply,d]
    rw [he]
    apply ContinuousAt.finset_inf' hp
    intro p _
    exact ContinuousAt.sqrt (tendsto_finsetSum _ fun k _ =>
      ((hq p.1 k).sub (hq p.2 k)).pow 2)
  · simp [show score P = fun _ => 0 by ext; simp [score,hp], continuousAt_const]

lemma resCont : Continuous (OMA.S_mo_141970_c2.residual (n := n) T) := by
  unfold OMA.S_mo_141970_c2.residual
  simp only [Matrix.trace, Matrix.diag_apply]
  apply Continuous.add
  · fun_prop
  apply continuous_finsetSum
  intro j _
  apply Continuous.add
  · fun_prop
  apply continuous_finsetSum
  intro i _
  by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> fun_prop

lemma resZero {A : Mat n} : OMA.S_mo_141970_c2.residual T A ≤ 0 ↔ feasible T A := by
  let b := fun i j => |A i j - A j i| + if i = j then 0 else max (A i j) 0
  let c := fun j => |(∑ i, A i j) - 1| + ∑ i, b i j
  have hb (i j) : 0 ≤ b i j := by
    unfold b
    split <;> positivity
  have hc (j) : 0 ≤ c j := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => hb i j)
  change |A.trace - T| + ∑ j, c j ≤ 0 ↔ _
  constructor
  · intro h
    have hs := Finset.sum_nonneg (s := Finset.univ) (fun j _ => hc j)
    have hj (j) : c j ≤ 0 := by
      exact (Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ j)).trans
        (by linarith [abs_nonneg (A.trace - T)])
    have he (i j) : b i j ≤ 0 := by
      apply (Finset.single_le_sum (fun i _ => hb i j) (Finset.mem_univ i)).trans
      have := hj j
      unfold c at this
      linarith [abs_nonneg ((∑ i, A i j) - 1)]
    refine ⟨IsSymm.ext ?_,?_,?_,by linarith [le_abs_self (A.trace - T), neg_le_abs (A.trace - T)]⟩
    · intro i j
      by_cases hij : j = i
      · rw [hij]
      have := he j i
      simp only [b,if_neg hij] at this
      linarith [le_max_right (A j i) 0, le_abs_self (A j i - A i j), neg_le_abs (A j i - A i j)]
    · intro i j hij
      have := he i j
      simp only [b,if_neg hij] at this
      linarith [le_max_left (A i j) 0, abs_nonneg (A i j - A j i)]
    · intro j
      have := hj j
      unfold c at this
      apply sub_eq_zero.mp
      apply abs_nonpos_iff.mp
      linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hb i j)]
  · intro h
    have he (i j) : b i j = 0 := by
      unfold b
      rw [h.1.apply i j, sub_self, abs_zero, zero_add]
      split
      · rfl
      · exact max_eq_right (h.2.1 i j (by assumption))
    simp [c,he,h.2.2.1,h.2.2.2]

lemma initGood (hn : 2 ≤ n) (ht : (n : ℝ) ≤ T) :
    Good (start n T) {A | feasible T A} := by
  let D : Set (Mat n) := {A | ∀ i j, A i j ∈ Set.Icc (-(T+1)) (T+1)}
  have hd : IsCompact D := by
    exact isCompact_pi_infinite (ι := Fin n) (X := fun _ => Fin n → ℝ)
      (s := fun _ => {v | ∀ j, v j ∈ Set.Icc (-(T+1)) (T+1)})
      (fun _ => isCompact_pi_infinite (ι := Fin n) (X := fun _ => ℝ)
        (s := fun _ => Set.Icc (-(T+1)) (T+1)) (fun _ => isCompact_Icc))
  have hb (A : Mat n) (ha : feasible T A) (i j) : |A i j| < T + 1 :=
    lt_of_le_of_lt (boundFeas ha i j) (by linarith)
  refine ⟨hd.of_isClosed_subset ?_ ?_, existsFeas hn ht, ?_, ⟨D,hd,?_⟩, ?_⟩
  · simp_rw [← resZero]
    exact isClosed_le resCont continuous_const
  · exact fun A ha i j => abs_le.mp (hb A ha i j).le
  · intro A ha k
    apply Filter.Eventually.and
    · apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      exact (continuous_id.matrix_elem i j).abs.continuousAt.eventually
        (gt_mem_nhds (hb A ha i j))
    · exact resCont.continuousAt.eventually
        (gt_mem_nhds (lt_of_le_of_lt (resZero.mpr ha) (epsPos k)))
  · exact fun k A ha i j => abs_le.mp (ha.1 i j).le
  · intro u φ A hφ hu hr
    exact resZero.mp (le_of_tendsto_of_tendsto (resCont.continuousAt.tendsto.comp hu)
      (epsLim.comp hφ.tendsto_atTop) (Eventually.of_forall fun i => (hr i).2.le))

end Optimization
open Optimization

theorem OMA.solution : type_of% @OMA.S_mo_141970_c2.main := by
  intro n s hn P _ T ht
  have h := initGood hn ht
  have hc : ∀ A ∈ {A : Mat n | feasible T A}, ContinuousAt (score P) A :=
    fun _ ha => scoreCont P ha
  let l : List (Fin n × Fin n) := Finset.univ.toList
  obtain ⟨L,hs,hg,he⟩ := (h.step hc).tie l
  obtain ⟨A,ha⟩ := hg.ne
  have eq : answer P T = A := by
    ext i j
    obtain ⟨B,hb,hv⟩ := (hg.opt (f := entry (i,j)) (fun x _ => entryCont _ x)).1
    exact hv.symm.trans (he (i,j) (by simp [l]) B hb A ha)
  rw [eq]
  obtain ⟨hf,hv⟩ := hs ha
  exact ⟨hf,isUnit_iff_ne_zero.mpr (invDet hf),fun B hb => ((h.opt hc).2 B hb).trans_eq hv.symm⟩
