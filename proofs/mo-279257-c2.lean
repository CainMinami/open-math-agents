import OMAStatements.S_mo_279257_c2

/-!
基本矩阵、截断极限和耦合集紧性证明改编自 mo-279257 的对应部分。
后续的价格迭代、势函数估计与边际修正适用于任意有限非负成本矩阵。
-/
noncomputable section
open Matrix Set Filter
open scoped Topology

namespace OMA.S_mo_279257_c2
section
theorem hasCoupling {V : Type} [Fintype V] (p q : V → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ y, q y = 1) :
    ∃ γ, Coupled p q γ := by
  refine ⟨fun x y => p x * q y, fun x y => mul_nonneg (hp x) (hq y), ?_, ?_⟩
  · intro x
    simp [← Finset.mul_sum, hq₁]
  · intro y
    simp [← Finset.sum_mul, hp₁]

theorem compactCouplings {V : Type} [Fintype V] (p q : V → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp₁ : ∑ x, p x = 1) :
    IsCompact {γ | Coupled p q γ} := by
  classical
  have bounds : {γ | Coupled p q γ} ⊆
      Set.Icc (fun _ _ => (0 : ℝ)) (fun _ _ => (1 : ℝ)) := by
    intro γ h
    change Coupled p q γ at h
    refine ⟨h.1, ?_⟩
    intro x y
    have m : γ x y ≤ ∑ j, γ x j :=
      Finset.single_le_sum (f := γ x) (fun j _ => h.1 x j) (Finset.mem_univ y)
    have n : p x ≤ ∑ j, p j :=
      Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_univ x)
    rw [h.2.1] at m
    rw [hp₁] at n
    exact m.trans n
  have nonnegative : IsClosed {γ : V → V → ℝ | ∀ x y, 0 ≤ γ x y} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le continuous_const (by fun_prop)
  have rows : IsClosed {γ : V → V → ℝ | ∀ x, ∑ y, γ x y = p x} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
  have columns : IsClosed {γ : V → V → ℝ | ∀ y, ∑ x, γ x y = q y} := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_eq (by fun_prop) continuous_const
  exact IsCompact.of_isClosed_subset isCompact_Icc (nonnegative.inter (rows.inter columns)) bounds

theorem exists_min_cost {V : Type} [Fintype V] (p q : V → ℝ) (c : V → V → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ y, q y = 1) :
    ∃ γ, Coupled p q γ ∧ ∀ μ, Coupled p q μ → cost c γ ≤ cost c μ := by
  have nonempty : ({γ | Coupled p q γ} : Set (V → V → ℝ)).Nonempty :=
    hasCoupling p q hp hq hp₁ hq₁
  have cont : Continuous (cost c) := by unfold cost; fun_prop
  obtain ⟨γ, hγ, hmin⟩ := (compactCouplings p q hp hp₁).exists_isMinOn nonempty cont.continuousOn
  exact ⟨γ, hγ, fun _ hm => hmin hm⟩

variable {State : Type} [Fintype State] [DecidableEq State]

omit [DecidableEq State] in
private theorem constant_average (P : Matrix State State ℝ)
    (hrow : ∀ i, ∑ j, P i j = 1) (c : ℝ) :
    P *ᵥ (fun _ => c) = fun _ => c := by
  funext i
  change (∑ k, P i k * c) = c
  rw [← Finset.sum_mul, hrow i, one_mul]

omit [DecidableEq State] in
private theorem max_propagates (P : Matrix State State ℝ)
    (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (v : State → ℝ) (m : ℝ) (hbound : ∀ i, v i ≤ m)
    (hharmonic : ∀ i, v i = m → (P *ᵥ v) i = v i)
    {i j : State} (hpath : Relation.ReflTransGen (fun x y => 0 < P x y) i j)
    (hmax : v i = m) : v j = m := by
  induction hpath with
  | refl => exact hmax
  | @tail k l _ hkl ih =>
    have hterm (a : State) : 0 ≤ P k a * (m - v a) :=
      mul_nonneg (hnonneg k a) (sub_nonneg.mpr (hbound a))
    have hsum : (∑ a, P k a * (m - v a)) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hrow k, one_mul]
      change m - (P *ᵥ v) k = 0
      rw [hharmonic k ih, ih, sub_self]
    have hz : P k l * (m - v l) = 0 := by
      refine le_antisymm ?_ (hterm l)
      rw [← hsum]
      exact Finset.single_le_sum (fun a _ => hterm a) (Finset.mem_univ l)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hkl.ne')).symm

omit [DecidableEq State] in
private theorem average_mono (P : Matrix State State ℝ) (hnonneg : ∀ i j, 0 ≤ P i j)
    {v w : State → ℝ} (hvw : v ≤ w) (i : State) : (P *ᵥ v) i ≤ (P *ᵥ w) i := by
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hvw k) (hnonneg i k)

omit [DecidableEq State] in
private theorem subharmonic_constant [Nonempty State] (P : Matrix State State ℝ)
    (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hir : Irreducible P)
    (v : State → ℝ) (hv : v ≤ P *ᵥ v) : ∃ c, v = fun _ => c := by
  obtain ⟨i, _, hi⟩ := (Finset.univ : Finset State).exists_max_image v Finset.univ_nonempty
  refine ⟨v i, funext fun j => ?_⟩
  have havg : P *ᵥ v ≤ fun _ => v i := by
    have h := average_mono P hnonneg (v := v) (w := fun _ => v i)
      (fun k => hi k (Finset.mem_univ k))
    rwa [constant_average P hrow] at h
  apply max_propagates P hnonneg hrow v (v i) (fun k => hi k (Finset.mem_univ k))
    _ (hir i j) rfl
  intro k hk
  exact le_antisymm ((havg k).trans_eq hk.symm) (hv k)

omit [DecidableEq State] in
private theorem harmonic_boundary_le (P : Matrix State State ℝ)
    (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hir : Irreducible P)
    (j : State) (v : State → ℝ) (hvj : v j = 0)
    (hv : ∀ i, i ≠ j → (P *ᵥ v) i = v i) (i : State) : v i ≤ 0 := by
  have huniv : (Finset.univ : Finset State).Nonempty := ⟨j, Finset.mem_univ j⟩
  obtain ⟨k, _, hk⟩ := (Finset.univ : Finset State).exists_max_image v huniv
  have hbound (l : State) : v l ≤ v k := hk l (Finset.mem_univ l)
  by_contra! h
  have hpos : 0 < v k := h.trans_le (hbound i)
  have hmax (l : State) (hl : v l = v k) : (P *ᵥ v) l = v l := by
    refine hv l fun hlj => ?_
    rw [hlj, hvj] at hl
    exact hpos.ne' hl.symm
  have hz := max_propagates P hnonneg hrow v (v k) hbound hmax (hir k j) rfl
  rw [hvj] at hz
  exact hpos.ne' hz.symm

omit [DecidableEq State] in
theorem hitting_unique (P : Matrix State State ℝ)
    (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hir : Irreducible P)
    (j : State) (v w : State → ℝ) (hv : IsHittingTime P j v) (hw : IsHittingTime P j w) :
    v = w := by
  let d := v - w
  have hdj : d j = 0 := by change v j - w j = 0; rw [hv.1, hw.1, sub_self]
  have hd (i : State) (hij : i ≠ j) : (P *ᵥ d) i = d i := by
    change (P *ᵥ (v - w)) i = v i - w i
    rw [Matrix.mulVec_sub, Pi.sub_apply]
    linarith only [hv.2 i hij, hw.2 i hij]
  have hnj : (-d) j = 0 := by simp [hdj]
  have hn (i : State) (hij : i ≠ j) : (P *ᵥ (-d)) i = (-d) i := by
    simp only [Matrix.mulVec_neg, Pi.neg_apply, hd i hij]
  funext i
  have hupper := harmonic_boundary_le P hnonneg hrow hir j d hdj hd i
  have hlower := harmonic_boundary_le P hnonneg hrow hir j (-d) hnj hn i
  change v i - w i ≤ 0 at hupper
  change -(v i - w i) ≤ 0 at hlower
  linarith only [hupper, hlower]

private theorem kernel_apply (P : Matrix State State ℝ) (v : State → ℝ) :
    kernel P *ᵥ v = v - P *ᵥ v + fun _ => ∑ i, v i := by
  rw [kernel, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  congr 1
  funext i
  change ∑ k, 1 * v k = ∑ k, v k
  simp

theorem kernel_isUnit [Nonempty State] (P : Matrix State State ℝ)
    (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hir : Irreducible P) :
    IsUnit (kernel P) := by
  have htrivial (v : State → ℝ) (hv : kernel P *ᵥ v = 0) : v = 0 := by
    rw [kernel_apply] at hv
    have eq (i : State) : v i - (P *ᵥ v) i + (∑ k, v k) = 0 := congrFun hv i
    have hconst : ∃ c, v = fun _ => c := by
      rcases le_total 0 (∑ i, v i) with h | h
      · apply subharmonic_constant P hnonneg hrow hir
        intro i
        linarith only [eq i, h]
      · have hn : -v ≤ P *ᵥ (-v) := by
          intro i
          rw [Matrix.mulVec_neg, Pi.neg_apply, Pi.neg_apply]
          linarith only [eq i, h]
        obtain ⟨c, hc⟩ := subharmonic_constant P hnonneg hrow hir (-v) hn
        exact ⟨-c, by rw [← neg_neg v, hc]; rfl⟩
    obtain ⟨c, hc⟩ := hconst
    have hz := eq (Classical.arbitrary State)
    rw [hc, constant_average P hrow, sub_self, zero_add, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hz
    have hcz := (mul_eq_zero.mp hz).resolve_left (by positivity)
    rw [hc, hcz]
    rfl
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w h
  apply sub_eq_zero.mp (htrivial (v - w) ?_)
  rwa [Matrix.mulVec_sub, sub_eq_zero]

theorem hitting_formula [Nonempty State] (P : Matrix State State ℝ)
    (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hir : Irreducible P)
    (j : State) : IsHittingTime P j (fun i => hitting P i j) := by
  let Z := fundamental P
  let col : State → ℝ := fun i => Z i j
  let delta : State → ℝ := fun i => (1 : Matrix State State ℝ) i j
  have hinvert := kernel_isUnit P hnonneg hrow hir
  have hinv : kernel P * Z = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hinvert)
  have hcol : kernel P *ᵥ col = delta := by
    funext i
    exact congrFun (congrFun hinv i) j
  let m := ∑ k, col k
  rw [kernel_apply] at hcol
  have eq (i : State) : col i - (P *ᵥ col) i + m = (1 : Matrix State State ℝ) i j :=
    congrFun hcol i
  have hm : 0 < m := by
    by_contra! h
    have hn : -col ≤ P *ᵥ (-col) := by
      intro i
      rw [Matrix.mulVec_neg, Pi.neg_apply, Pi.neg_apply]
      have hi : 0 ≤ (1 : Matrix State State ℝ) i j := by
        rw [Matrix.one_apply]
        split <;> norm_num
      linarith only [eq i, h, hi]
    obtain ⟨c, hc⟩ := subharmonic_constant P hnonneg hrow hir (-col) hn
    have hconst : col = fun _ => -c := by rw [← neg_neg col, hc]; rfl
    have hj := eq j
    rw [hconst, constant_average P hrow, Matrix.one_apply_eq] at hj
    linarith only [hj, h]
  refine ⟨by simp [hitting], ?_⟩
  intro i hij
  have hsolve : col i - (P *ᵥ col) i + m = 0 := by
    simpa [Matrix.one_apply, hij] using eq i
  let base : State → ℝ := fun _ => Z j j
  have hdef : (fun i => hitting P i j) = (m)⁻¹ • (base - col) := by
    funext k
    change (Z j j - Z k j) / m = (m)⁻¹ * (Z j j - Z k j)
    rw [div_eq_mul_inv, mul_comm]
  have hbase : P *ᵥ base = base := constant_average P hrow _
  change (fun k => hitting P k j) i = 1 + (P *ᵥ (fun k => hitting P k j)) i
  rw [hdef, Matrix.mulVec_smul, Matrix.mulVec_sub, hbase]
  change (m)⁻¹ * (base i - col i) = 1 + (m)⁻¹ * (base i - (P *ᵥ col) i)
  field_simp [hm.ne']
  linarith only [hsolve]

omit [DecidableEq State] in
theorem hitting_nonnegative (P : Matrix State State ℝ)
    (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (j : State) (v : State → ℝ) (hv : IsHittingTime P j v) (i : State) : 0 ≤ v i := by
  have huniv : (Finset.univ : Finset State).Nonempty := ⟨j, Finset.mem_univ j⟩
  obtain ⟨k, _, hk⟩ := (Finset.univ : Finset State).exists_min_image v huniv
  by_contra! h
  have hnegative : v k < 0 := (hk i (Finset.mem_univ i)).trans_lt h
  have hkj : k ≠ j := by
    intro heq
    rw [heq, hv.1] at hnegative
    exact (lt_irrefl 0) hnegative
  have havg : v k ≤ (P *ᵥ v) k := by
    calc
      v k = ∑ l, P k l * v k := by rw [← Finset.sum_mul, hrow k, one_mul]
      _ ≤ (P *ᵥ v) k := Finset.sum_le_sum fun l hl =>
        mul_le_mul_of_nonneg_left (hk l hl) (hnonneg k l)
  linarith only [hv.2 k hkj, havg]

@[simp] theorem truncated_target (P : Matrix State State ℝ) (j : State) (n : ℕ) :
    truncated P j n j = 0 := by
  cases n <;> simp [truncated]

private theorem truncated_mono (P : Matrix State State ℝ) (hnonneg : ∀ i j, 0 ≤ P i j)
    (j : State) (i : State) : Monotone (fun n => truncated P j n i) := by
  have hstep (n : ℕ) : truncated P j n ≤ truncated P j (n + 1) := by
    induction n with
    | zero =>
      intro k
      by_cases hkj : k = j <;> simp [truncated, hkj]
    | succ n ih =>
      intro k
      by_cases hkj : k = j
      · simp [hkj]
      · simp only [truncated, if_neg hkj, add_le_add_iff_left]
        exact average_mono P hnonneg ih k
  exact monotone_nat_of_le_succ fun n => hstep n i

private theorem truncated_le (P : Matrix State State ℝ)
    (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (j : State) (v : State → ℝ) (hv : IsHittingTime P j v) (n : ℕ) :
    truncated P j n ≤ v := by
  induction n with
  | zero => exact hitting_nonnegative P hnonneg hrow j v hv
  | succ n ih =>
    intro k
    by_cases hkj : k = j
    · subst k
      rw [truncated_target, hv.1]
    · simp only [truncated, if_neg hkj]
      rw [hv.2 k hkj]
      exact add_le_add_right (average_mono P hnonneg ih k) 1

theorem truncated_tendsto_of_equations (P : Matrix State State ℝ)
    (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hir : Irreducible P)
    (j : State) (v : State → ℝ) (hv : IsHittingTime P j v) (i : State) :
    Tendsto (fun n => truncated P j n i) atTop (𝓝 (v i)) := by
  let limit : State → ℝ := fun k => ⨆ n, truncated P j n k
  have hlim (k : State) : Tendsto (fun n => truncated P j n k) atTop (𝓝 (limit k)) := by
    apply tendsto_atTop_ciSup (truncated_mono P hnonneg j k)
    exact ⟨v k, fun _ ⟨n, hn⟩ => hn ▸ truncated_le P hnonneg hrow j v hv n k⟩
  have htarget : limit j = 0 := by
    have hzero : Tendsto (fun n => truncated P j n j) atTop (𝓝 0) := by
      simpa only [truncated_target] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    exact tendsto_nhds_unique (hlim j) hzero
  have hrec (k : State) (hkj : k ≠ j) : limit k = 1 + (P *ᵥ limit) k := by
    have hleft : Tendsto (fun n => truncated P j (n + 1) k) atTop (𝓝 (limit k)) :=
      (hlim k).comp (tendsto_add_atTop_nat 1)
    have havg : Tendsto (fun n => (P *ᵥ truncated P j n) k) atTop (𝓝 ((P *ᵥ limit) k)) := by
      exact tendsto_finsetSum Finset.univ fun l _ => (hlim l).const_mul (P k l)
    have hright : Tendsto (fun n => 1 + (P *ᵥ truncated P j n) k) atTop
        (𝓝 (1 + (P *ᵥ limit) k)) := tendsto_const_nhds.add havg
    exact tendsto_nhds_unique hleft (by simpa only [truncated, if_neg hkj] using hright)
  rw [← hitting_unique P hnonneg hrow hir j limit v ⟨htarget, hrec⟩ hv]
  exact hlim i

theorem truncated_tendsto_fundamental [Nonempty State] (P : Matrix State State ℝ)
    (hnonneg : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1) (hir : Irreducible P)
    (i j : State) : Tendsto (fun n => truncated P j n i) atTop (𝓝 (hitting P i j)) :=
  truncated_tendsto_of_equations P hnonneg hrow hir j _
    (hitting_formula P hnonneg hrow hir j) i

end

variable {V : Type} [Fintype V]

private theorem col_sum (B : V → V → ℝ) :
    ∑ j, col B j = ∑ i, ∑ j, B i j := Finset.sum_comm

private theorem col_add (B A : V → V → ℝ) (j : V) :
    col (B + A) j = col B j + col A j := by
  simp [col, Finset.sum_add_distrib]

private theorem cost_add (c B A : V → V → ℝ) :
    cost c (B + A) = cost c B + cost c A := by
  simp [cost, add_mul, Finset.sum_add_distrib]

private theorem charge (c A : V → V → ℝ) (v : V → ℝ) :
    cost (fun i j => c i j + v j) A = cost c A + ∑ j, v j * col A j := by
  simp only [cost, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp only [col, ← Finset.sum_mul, mul_comm]

private theorem unit_bound (r : V → ℝ) (hr : ∀ j, 0 ≤ r j)
    (hs : ∑ j, r j = 1) (j : V) : r j ≤ 1 := by
  rw [← hs]
  exact Finset.single_le_sum (fun i _ => hr i) (Finset.mem_univ j)

private theorem imbalance_bound (r q : V → ℝ) (hr : ∀ j, 0 ≤ r j)
    (hq : ∀ j, 0 ≤ q j) (rs : ∑ j, r j = 1) (qs : ∑ j, q j = 1) :
    ∑ j, (r j - q j)^2 ≤ 2 := by
  calc
    _ ≤ ∑ j, (r j + q j) := by
      apply Finset.sum_le_sum
      intro j _
      nlinarith [hr j, hq j, unit_bound r hr rs j, unit_bound q hq qs j,
        mul_nonneg (hr j) (hq j)]
    _ = 2 := by rw [Finset.sum_add_distrib, rs, qs]; norm_num

section
variable [Nonempty V] [DecidableEq V]

private theorem dispatch_rows (c : V → V → ℝ) (p v : V → ℝ) (i : V) :
    ∑ j, dispatch c p v i j = p i := by simp [dispatch]

private theorem dispatch_nn (c : V → V → ℝ) (p v : V → ℝ) (hp : ∀ i, 0 ≤ p i)
    (i j : V) : 0 ≤ dispatch c p v i j := by
  unfold dispatch
  split
  · exact hp i
  · exact le_rfl

private theorem dual_le (c μ : V → V → ℝ) (p q v : V → ℝ) (hm : Coupled p q μ) :
    dualValue c (dispatch c p v) q v ≤ cost c μ := by
  have h : cost (fun i j => c i j + v j) (dispatch c p v) ≤
      cost (fun i j => c i j + v j) μ := by
    apply Finset.sum_le_sum
    intro i _
    have hmin : ∀ j, c i (cheapest c v i) + v (cheapest c v i) ≤ c i j + v j :=
      fun j => (Finset.univ.exists_min_image (fun k => c i k + v k)
        Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ j)
    simp only [dispatch, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← hm.2.1 i, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmin j) (hm.1 i j)
  have hc : col μ = q := funext hm.2.2
  rw [charge, charge, hc] at h
  simp only [dualValue, mul_sub, Finset.sum_sub_distrib]
  linarith only [h]

private theorem run_lower (c μ : V → V → ℝ) (p q : V → ℝ) (η : ℝ)
    (hm : Coupled p q μ) (t : ℕ) : (run c p q η t).2 ≤ t * cost c μ := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [run, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih (dual_le c μ p q _ hm)

private theorem run_mass (c : V → V → ℝ) (p q : V → ℝ) (η : ℝ)
    (hp : ∀ i, 0 ≤ p i) (t : ℕ) :
    (∀ i j, 0 ≤ (run c p q η t).1 i j) ∧
    (∀ i, ∑ j, (run c p q η t).1 i j = t * p i) := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [run]
    constructor
    · exact fun i j => add_nonneg (ih.1 i j) (dispatch_nn c p _ hp i j)
    · intro i
      simp only [Pi.add_apply, Finset.sum_add_distrib, ih.2, dispatch_rows,
        Nat.cast_succ, add_mul, one_mul]


omit [Nonempty V] [DecidableEq V] in
/-- 一轮价格更新的平方和估计。 -/
private theorem step_energy (B A : V → V → ℝ) (q : V → ℝ) (η : ℝ) (t : ℕ)
    (hb : ∑ j, (col A j - q j)^2 ≤ 2) :
    ∑ j, (price q η (t+1) (B+A) j)^2 ≤
      (∑ j, (price q η t B j)^2) +
        2 * η * (∑ j, price q η t B j * (col A j - q j)) + 2 * η^2 := by
  have upd (j : V) : price q η (t+1) (B+A) j =
      price q η t B j + η * (col A j - q j) := by
    rw [price, price, col_add, Nat.cast_succ]
    ring
  calc
    _ = ∑ j, ((price q η t B j)^2 + 2 * η * (price q η t B j * (col A j - q j)) +
        η^2 * (col A j - q j)^2) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [upd]
      ring
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg η)]

private theorem energy (c : V → V → ℝ) (p q : V → ℝ) (η : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (ps : ∑ i, p i = 1) (qs : ∑ j, q j = 1) (t : ℕ) :
    2 * η * (cost c (run c p q η t).1 - (run c p q η t).2) +
      (∑ j, (price q η t (run c p q η t).1 j)^2) ≤ 2 * η^2 * t := by
  induction t with
  | zero => simp [run, cost, price, col]
  | succ t ih =>
    let B := (run c p q η t).1
    let L := (run c p q η t).2
    let v := price q η t B
    let A := dispatch c p v
    have ann (j : V) : 0 ≤ col A j :=
      Finset.sum_nonneg fun i _ => dispatch_nn c p v hp i j
    have asum : ∑ j, col A j = 1 := by
      rw [col_sum]
      simp only [A, dispatch_rows, ps]
    have step := step_energy B A q η t (imbalance_bound (col A) q ann hq asum qs)
    change 2 * η * (cost c B - L) + (∑ j, (v j)^2) ≤ 2 * η^2 * t at ih
    rw [run]
    change 2 * η * (cost c (B + A) - (L + dualValue c A q v)) +
      (∑ j, (price q η (t+1) (B+A) j)^2) ≤ 2 * η^2 * (↑(t+1 : ℕ) : ℝ)
    rw [cost_add, dualValue, Nat.cast_succ]
    dsimp only [v] at ih ⊢
    linarith only [step, ih]

end


private theorem keep_spec (B : V → V → ℝ) (q : V → ℝ)
    (hn : ∀ i j, 0 ≤ B i j) (hq : ∀ j, 0 ≤ q j) :
    (∀ i j, 0 ≤ keep B q i j) ∧ (∀ i j, keep B q i j ≤ B i j) ∧
    (∀ j, col (keep B q) j = min (col B j) (q j)) := by
  have hc (j : V) : 0 ≤ col B j := Finset.sum_nonneg fun i _ => hn i j
  refine ⟨fun i j => mul_nonneg (hn i j)
    (div_nonneg (le_min (hc j) (hq j)) (hc j)), ?_, ?_⟩
  · intro i j
    apply mul_le_of_le_one_right (hn i j)
    rcases (hc j).eq_or_lt with h | h
    · simp [← h]
    · exact (div_le_one h).mpr (min_le_left _ _)
  · intro j
    change (∑ i, B i j * (min (col B j) (q j) / col B j)) = _
    rw [← Finset.sum_mul]
    change col B j * (min (col B j) (q j) / col B j) = _
    rcases (hc j).eq_or_lt with h | h
    · simp [← h, min_eq_left (hq j)]
    · field_simp

private theorem fill_spec (a b : V → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hs : ∑ i, a i = ∑ j, b j) :
    Coupled a b (fun i j => a i * b j / (∑ y, b y)) := by
  have ht : 0 ≤ ∑ y, b y := Finset.sum_nonneg fun j _ => hb j
  refine ⟨fun i j => div_nonneg (mul_nonneg (ha i) (hb j)) ht, ?_, ?_⟩
  · intro i
    rw [← Finset.sum_div, ← Finset.mul_sum]
    rcases ht.eq_or_lt with h | h
    · have z := Finset.single_le_sum (f := a) (fun j _ => ha j) (Finset.mem_univ i)
      rw [hs, ← h] at z
      rw [← h, div_zero, le_antisymm (ha i) z]
    · exact mul_div_cancel_right₀ _ h.ne'
  · intro j
    rw [← Finset.sum_div, ← Finset.sum_mul, hs, mul_comm]
    rcases ht.eq_or_lt with h | h
    · have z := Finset.single_le_sum (f := b) (fun i _ => hb i) (Finset.mem_univ j)
      rw [← h] at z
      rw [← h, div_zero, le_antisymm (hb j) z]
    · exact mul_div_cancel_right₀ _ h.ne'

/-- 补回的质量等于被移除的质量，单位成本至多为 D。 -/
private theorem repair_spec (c B : V → V → ℝ) (p q : V → ℝ) (D : ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (hd : ∀ i j, c i j ≤ D)
    (hn : ∀ i j, 0 ≤ B i j) (hr : ∀ i, ∑ j, B i j = p i)
    (hq : ∀ j, 0 ≤ q j) (ps : ∑ i, p i = 1) (qs : ∑ j, q j = 1) :
    Coupled p q (repair B p q) ∧
    cost c (repair B p q) ≤ cost c B + (∑ j, (col B j - min (col B j) (q j))) * D := by
  let K := keep B q
  let a := fun i => p i - ∑ j, K i j
  let b := fun j => q j - col K j
  let F := fun i j => a i * b j / (∑ y, b y)
  obtain ⟨kn, kb, kc⟩ := keep_spec B q hn hq
  have ha (i : V) : 0 ≤ a i := sub_nonneg.mpr
    ((Finset.sum_le_sum fun j _ => kb i j).trans_eq (hr i))
  have hb (j : V) : 0 ≤ b j := sub_nonneg.mpr
    ((kc j).trans_le (min_le_right _ _))
  have hs : ∑ i, a i = ∑ j, b j := by
    simp only [a, b, Finset.sum_sub_distrib, ps, qs, col_sum]
  have hf : Coupled a b F := fill_spec a b ha hb hs
  change Coupled p q (K + F) ∧ cost c (K + F) ≤ _
  constructor
  · refine ⟨fun i j => add_nonneg (kn i j) (hf.1 i j), ?_, ?_⟩
    · intro i
      simp only [Pi.add_apply, Finset.sum_add_distrib, hf.2.1, a, add_sub_cancel]
    · intro j
      simp only [Pi.add_apply, Finset.sum_add_distrib, hf.2.2, b, col, add_sub_cancel]
  · rw [cost_add]
    apply add_le_add
    · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (kb i j) (hc i j)
    · have hmass : (∑ i, ∑ j, F i j) = ∑ j, (col B j - min (col B j) (q j)) := by
        simp only [hf.2.1, a, Finset.sum_sub_distrib, ← kc, col_sum, hr, K]
      rw [← hmass, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hd i j) (hf.1 i j)


private theorem excess_bound (B : V → V → ℝ) (q : V → ℝ) (ε D : ℝ) (T : ℕ)
    (hT : 0 < (T : ℝ)) :
    ε * T * ((∑ j, (col (average B T) j - min (col (average B T) j) (q j))) * D) ≤
      (∑ j, (price q (ε / 2) T B j)^2) + (Fintype.card V : ℝ) * D^2 := by
  have each (j : V) :
      ε * T * ((col (average B T) j - min (col (average B T) j) (q j)) * D) ≤
        (price q (ε / 2) T B j)^2 + D^2 := by
    rcases le_total (col (average B T) j) (q j) with h | h
    · rw [min_eq_left h, sub_self, zero_mul, mul_zero]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    · rw [min_eq_right h]
      have eq : col (average B T) j = col B j / T := by
        simp only [col, average, Finset.sum_div]
      rw [eq]
      have e : ε * T * ((col B j / T - q j) * D) =
          2 * price q (ε / 2) T B j * D := by
        unfold price
        field_simp
      rw [e]
      nlinarith only [sq_nonneg (price q (ε / 2) T B j - D)]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] using h

private theorem gap_of_energy {ε t x l E m d : ℝ} (he : 0 < ε) (ht : 0 < t)
    (h₁ : 2 * (ε / 2) * (x - l) + E ≤ 2 * (ε / 2)^2 * t)
    (h₂ : ε * t * m ≤ E + d) (h₃ : 2 * d ≤ t * ε^2) :
    x / t + m ≤ l / t + ε := by
  apply (mul_le_mul_iff_of_pos_left (mul_pos he ht)).mp
  rw [mul_add, mul_add, mul_assoc ε t (x / t), mul_assoc ε t (l / t),
    mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ ht.ne']
  linarith only [h₁, h₂, h₃]

private theorem cost_avg (B c : V → V → ℝ) (T : ℕ) :
    cost c (average B T) = cost c B / T := by
  simp only [average, cost, div_mul_eq_mul_div, Finset.sum_div]

private theorem certificate [DecidableEq V] [Nonempty V] (c : V → V → ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (p q : V → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (ps : ∑ i, p i = 1) (qs : ∑ j, q j = 1)
    (ε : ℝ) (he : 0 < ε) (T : ℕ) (ht : 0 < T)
    (hsize : 2 * (Fintype.card V : ℝ) * diameter c ^ 2 ≤ T * ε ^ 2) :
    Coupled p q (plan c p q ε T) ∧
    cost c (plan c p q ε T) ≤ lower c p q ε T + ε := by
  let B := (run c p q (ε / 2) T).1
  have hT : 0 < (T : ℝ) := by exact_mod_cast ht
  have hd (i j : V) : c i j ≤ diameter c :=
    (Finset.le_sup' (c i) (Finset.mem_univ j)).trans
      (Finset.le_sup' (fun x => Finset.univ.sup' Finset.univ_nonempty (c x))
        (Finset.mem_univ i))
  obtain ⟨hn, hr⟩ := run_mass c p q (ε / 2) hp T
  have an (i j : V) : 0 ≤ average B T i j := div_nonneg (hn i j) hT.le
  have ar (i : V) : ∑ j, average B T i j = p i := by
    simp only [average, B, ← Finset.sum_div, hr]
    rw [mul_comm, mul_div_cancel_right₀ _ hT.ne']
  obtain ⟨hf, hw⟩ := repair_spec c (average B T) p q (diameter c) hc hd an ar hq ps qs
  refine ⟨hf, hw.trans ?_⟩
  rw [cost_avg]
  rw [mul_assoc] at hsize
  exact gap_of_energy he hT (energy c p q (ε / 2) hp hq ps qs T)
    (excess_bound B q ε (diameter c) T hT) hsize


end OMA.S_mo_279257_c2

open OMA.S_mo_279257_c2

theorem OMA.solution : type_of% @OMA.S_mo_279257_c2.main := by
  intro S _ _ _ P chain
  refine ⟨kernel_isUnit P chain.nonnegative chain.rows chain.irreducible,
    truncated_tendsto_fundamental P chain.nonnegative chain.rows chain.irreducible, ?_⟩
  intro p q hp hq ps qs
  let c := commute P
  have ht (i j : S) : 0 ≤ hitting P i j :=
    hitting_nonnegative P chain.nonnegative chain.rows j _
      (hitting_formula P chain.nonnegative chain.rows chain.irreducible j) i
  have hc (i j : S) : 0 ≤ c i j := add_nonneg (ht i j) (ht j i)
  obtain ⟨γ, hg, opt⟩ := exists_min_cost p q c hp hq ps qs
  have bounds (ε : ℝ) (he : 0 < ε) (T : ℕ) (hT : rounds c ε ≤ T) :
      Coupled p q (plan c p q ε T) ∧
      lower c p q ε T ≤ cost c γ ∧
      cost c γ ≤ cost c (plan c p q ε T) ∧
      cost c (plan c p q ε T) ≤ lower c p q ε T + ε := by
    have ht' : 0 < T := (le_max_left 1 _).trans hT
    have hsize : 2 * (Fintype.card S : ℝ) * diameter c ^ 2 ≤ T * ε ^ 2 := by
      apply (div_le_iff₀ (sq_pos_of_pos he)).mp
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hT))
    obtain ⟨hf, hw⟩ := certificate c hc p q hp hq ps qs ε he T ht' hsize
    refine ⟨hf, ?_, opt _ hf, hw⟩
    have hpos : 0 < (T : ℝ) := by exact_mod_cast ht'
    apply (div_le_iff₀ hpos).mpr
    rw [mul_comm]
    exact run_lower c γ p q (ε / 2) hg T
  refine ⟨γ, hg, opt, ?_, bounds⟩
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl : Tendsto (fun ε : ℝ => cost c γ - ε) (𝓝[>] 0) (𝓝 (cost c γ)) := by
    simpa using (tendsto_const_nhds (x := cost c γ)).sub hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε he
    have h := bounds ε he (rounds c ε) le_rfl
    exact sub_le_iff_le_add.mpr (h.2.2.1.trans h.2.2.2)
  · filter_upwards [self_mem_nhdsWithin] with ε he
    exact (bounds ε he (rounds c ε) le_rfl).2.1

end

