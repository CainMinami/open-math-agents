import OMAStatements.S_mo_363006_c2

open scoped ContDiff Matrix.Norms.Elementwise
open Filter Topology Set
open OMA.S_mo_363006_c2
noncomputable section

/- Only the coordinate reflections are needed. In a local equivariant chart
a common sign space contains a symplectic pair. On a small arc joining opposite
vectors of this plane, equivariance confines the moment map to a single
skew coordinate, with opposite values at the endpoints. -/
namespace Reflections

variable {n : ℕ}

def signAt (i j : Fin n) : ℝ := if j = i then -1 else 1

def R (i : Fin n) : Mat n := Matrix.diagonal (signAt i)

lemma trR (i : Fin n) : (R i).transpose = R i := by
  ext j k
  by_cases h : j = k
  · subst k
    rfl
  · simp [R, h, Ne.symm h]

lemma sqR (i : Fin n) : R i * R i = 1 := by
  rw [R, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  unfold signAt
  split <;> norm_num

lemma orthR (i : Fin n) : R i ∈ orth n := by
  change (R i).transpose * R i = 1 ∧ R i * (R i).transpose = 1
  rw [trR, sqR]
  exact ⟨rfl, rfl⟩

lemma commR (i j : Fin n) : R i * R j = R j * R i := by
  simp only [R, Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  exact mul_comm _ _

variable (H : Hamiltonian n)

def A (i : Fin n) := H.act (R i)

def D (i : Fin n) := fderiv ℝ (A H i) 0

lemma smoothA (i : Fin n) : ContDiff ℝ ∞ (A H i) := by
  exact H.smooth_act.comp_contDiff (f := fun x : V n => (R i, x))
    (contDiff_const.prodMk contDiff_id) (fun _ => ⟨orthR i, mem_univ _⟩)

lemma derA (i : Fin n) : HasFDerivAt (A H i) (D H i) 0 :=
  ((smoothA H i).differentiable (by simp) 0).hasFDerivAt

lemma sqA (i : Fin n) (x : V n) : A H i (A H i x) = x := by
  unfold A
  rw [← H.mul_act _ (orthR i) _ (orthR i), sqR, H.identity_act]

lemma commA (i j : Fin n) (x : V n) : A H i (A H j x) = A H j (A H i x) := by
  unfold A
  rw [← H.mul_act _ (orthR i) _ (orthR j), commR, H.mul_act _ (orthR j) _ (orthR i)]

lemma muA (i j k : Fin n) (x : V n) :
    H.mu (A H i x) j k = signAt i j * H.mu x j k * signAt i k := by
  rw [A, H.equivariant _ (orthR i), trR, R, Matrix.mul_diagonal, Matrix.diagonal_mul]

variable (fix : ∀ i, A H i 0 = 0)
include fix

lemma derAA (i j : Fin n) :
    HasFDerivAt (A H i ∘ A H j) ((D H i).comp (D H j)) 0 := by
  exact HasFDerivAt.comp 0 (by rw [fix]; exact derA H i) (derA H j)

lemma sqD (i : Fin n) (x : V n) : D H i (D H i x) = x := by
  have h := derAA H fix i i
  rw [show A H i ∘ A H i = id from funext (sqA H i)] at h
  exact DFunLike.congr_fun (h.unique (hasFDerivAt_id _)) x

lemma commD (i j : Fin n) (x : V n) : D H i (D H j x) = D H j (D H i x) := by
  have h := derAA H fix i j
  rw [show A H i ∘ A H j = A H j ∘ A H i from funext (commA H i j)] at h
  exact DFunLike.congr_fun (h.unique (derAA H fix j i)) x

/-- Average a chart successively over the commuting involutions, keeping
the derivative at the origin equal to the identity at every step. -/
lemma average (s : Finset (Fin n)) :
    ∃ f : V n → V n, f 0 = 0 ∧ ContDiff ℝ ∞ f ∧
      HasFDerivAt f (ContinuousLinearMap.id ℝ (V n)) 0 ∧
      ∀ i ∈ s, ∀ x, f (A H i x) = D H i (f x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨id, rfl, contDiff_id, hasFDerivAt_id _, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨f, f0, fs, fd, fe⟩ := ih
    let g := D H i ∘ f ∘ A H i
    have gd : HasFDerivAt g (ContinuousLinearMap.id ℝ (V n)) 0 := by
      have fa : HasFDerivAt (f ∘ A H i) ((ContinuousLinearMap.id ℝ (V n)).comp (D H i)) 0 :=
        HasFDerivAt.comp 0 (by rw [fix]; exact fd) (derA H i)
      have h := (D H i).hasFDerivAt.comp 0 fa
      have eq : (D H i).comp ((ContinuousLinearMap.id ℝ (V n)).comp (D H i)) =
          ContinuousLinearMap.id ℝ (V n) := by
        apply ContinuousLinearMap.ext
        exact sqD H fix i
      rw [eq] at h
      exact h
    have gs : ContDiff ℝ ∞ g := (D H i).contDiff.comp (fs.comp (smoothA H i))
    refine ⟨fun x => (2 : ℝ)⁻¹ • (f x + g x), ?_, (fs.add gs).const_smul _, ?_, ?_⟩
    · simp [g, fix, f0]
    · have h := (fd.add gd).const_smul (2 : ℝ)⁻¹
      rw [← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] at h
      exact h
    · intro j hj x
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp only [g, Function.comp_apply, sqA, map_smul, map_add, sqD H fix]
        rw [add_comm]
      · simp only [g, Function.comp_apply, commA H i j, fe j hj, commD H fix i j,
          map_smul, map_add]

lemma chart :
    ∃ e : OpenPartialHomeomorph (V n) (V n), e 0 = 0 ∧
      0 ∈ e.source ∧ ∀ i x, e (A H i x) = D H i (e x) := by
  obtain ⟨f, f0, fs, fd, fe⟩ := average H fix Finset.univ
  have hd : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ (V n)) : V n →L[ℝ] V n) 0 := fd
  have hs : ContDiffAt ℝ ∞ f 0 := fs.contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨hs.toOpenPartialHomeomorph f hd hn, f0, hs.mem_toOpenPartialHomeomorph_source hd hn,
    fun i => fe i (Finset.mem_univ i)⟩

/-- The inverse chart intertwines each reflection throughout one common
neighborhood. -/
lemma inverseChart :
    ∃ (g : V n → V n) (r : ℝ), 0 < r ∧ ContinuousOn g (Metric.ball 0 r) ∧
      ∀ x ∈ Metric.ball (0 : V n) r, (x ≠ 0 → g x ≠ 0) ∧
        ∀ i, A H i (g x) = g (D H i x) := by
  obtain ⟨e, e0, es, eq⟩ := chart H fix
  have et : (0 : V n) ∈ e.target := e0 ▸ e.map_source es
  have ei : e.symm 0 = 0 := by simpa only [e0] using e.left_inv es
  have hev : ∀ᶠ x in 𝓝 (0 : V n), ∀ i, A H i (e.symm x) ∈ e.source := by
    rw [eventually_all]
    intro i
    have hc := (smoothA H i).continuous.continuousAt.comp (e.continuousAt_symm et)
    exact hc.preimage_mem_nhds (e.open_source.mem_nhds (by simp [ei, fix, es]))
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp
    ((e.open_target.eventually_mem et).and hev)
  have sub : Metric.ball (0 : V n) r ⊆ e.target := fun _ hx => (hb hx).1
  refine ⟨e.symm, r, hr, e.continuousOn_symm.mono sub, ?_⟩
  intro x hx
  have h := e.right_inv (sub hx)
  constructor
  · intro hn he
    rw [he, e0] at h
    exact hn h.symm
  · intro i
    have hi := e.left_inv ((hb hx).2 i)
    rw [eq, h] at hi
    exact hi.symm

omit fix

lemma om_add (u v w : V n) : omega (u + v) w = omega u w + omega v w := by
  simp [omega, add_mul, Finset.sum_add_distrib]

lemma om_add' (u v w : V n) : omega u (v + w) = omega u v + omega u w := by
  simp [omega, mul_add, Finset.sum_add_distrib]

lemma om_neg (u v : V n) : omega (-u) v = -omega u v := by
  simp only [omega, Pi.neg_apply, star_neg, neg_mul, Complex.neg_im, Finset.sum_neg_distrib]

lemma om_neg' (u v : V n) : omega u (-v) = -omega u v := by
  simp only [omega, Pi.neg_apply, mul_neg, Complex.neg_im, Finset.sum_neg_distrib]

lemma om_smul (t : ℝ) (u v : V n) : omega (t • u) v = t * omega u v := by
  simp [omega, Complex.real_smul, mul_assoc, Finset.mul_sum]

lemma om_self (u : V n) : omega u u = 0 := by
  simp [omega, mul_comm]

lemma om_D (i : Fin n) (u v : V n) : omega (D H i u) (D H i v) = omega u v :=
  H.symplectic _ (orthR i) 0 u v

def SameSign (i : Fin n) (u v : V n) : Prop :=
  (D H i u = u ∧ D H i v = v) ∨ (D H i u = -u ∧ D H i v = -v)

include fix

lemma project (i j : Fin n) (u v : V n) (h : SameSign H j u v) :
    SameSign H j (u + D H i u) (v + D H i v) ∧
    SameSign H j (u + -D H i u) (v + -D H i v) := by
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · constructor <;> left <;>
      simp only [map_add, map_neg, commD H fix j i, hu, hv, and_self]
  · constructor <;> right <;>
      simp only [map_add, map_neg, commD H fix j i, hu, hv, neg_add, neg_neg, and_self]

/-- The plus and minus projections split the symplectic pairing. At least
one of them keeps the pairing nonzero. -/
lemma plane (hn : 2 ≤ n) (s : Finset (Fin n)) :
    ∃ u v : V n, omega u v ≠ 0 ∧ ∀ i ∈ s, SameSign H i u v := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, fun _ => Complex.I, ?_, by simp⟩
    have hn' : n ≠ 0 := by omega
    simp [omega, hn']
  | @insert i s _ ih =>
    obtain ⟨u, v, h, hs⟩ := ih
    by_cases hp : omega (u + D H i u) (v + D H i v) = 0
    · refine ⟨u + -D H i u, v + -D H i v, ?_, ?_⟩
      · intro hm
        simp only [om_add, om_add', om_neg, om_neg', om_D] at hp hm
        exact h (by linarith)
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · right
          simp only [map_add, map_neg, sqD H fix, neg_add, neg_neg]
          constructor <;> apply add_comm
        · exact (project H fix i j u v (hs j hj)).2
    · refine ⟨u + D H i u, v + D H i v, hp, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · left
        simp only [map_add, sqD H fix]
        constructor <;> apply add_comm
      · exact (project H fix i j u v (hs j hj)).1

omit fix

/-- A parabolic arc from -u to u, scaled radially to stay inside the
inverse chart. Its pairing with v detects the parameter away from zero. -/
lemma arc (u v : V n) (huv : omega u v ≠ 0) (hs : ∀ i, SameSign H i u v)
    (r : ℝ) (hr : 0 < r) :
    ∃ p : ℝ → V n, Continuous p ∧ (∀ t, p t ∈ Metric.ball (0 : V n) r) ∧
      (∀ t, p t ≠ 0) ∧ p (-1) = -p 1 ∧
      ∀ i, (∀ t, D H i (p t) = p t) ∨ (∀ t, D H i (p t) = -p t) := by
  let q := fun t : ℝ => t • u + (1 - t * t) • v
  have hq : Continuous q := by unfold q; fun_prop
  have nq : ∀ t, q t ≠ 0 := by
    intro t ht
    have hv : omega (q t) v = 0 := by rw [ht]; simp [omega]
    simp only [q, om_add, om_smul, om_self, mul_zero, add_zero] at hv
    have hz := (mul_eq_zero.mp hv).resolve_right huv
    subst t
    have hv0 : v = 0 := by simpa [q] using ht
    exact huv (by rw [hv0]; simp [omega])
  let a := fun t => r / (‖q t‖ + 1)
  have ha : ∀ t, 0 < a t := by intro t; unfold a; positivity
  refine ⟨fun t => a t • q t, ?_, ?_, ?_, ?_, ?_⟩
  · have hac : Continuous a := by
      unfold a
      apply Continuous.div continuous_const (hq.norm.add continuous_const)
      intro t
      change ‖q t‖ + 1 ≠ 0
      positivity
    exact hac.smul hq
  · intro t
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (ha t)]
    calc
      _ < a t * (‖q t‖ + 1) := mul_lt_mul_of_pos_left (by linarith) (ha t)
      _ = r := div_mul_cancel₀ _ (by positivity)
  · exact fun t => smul_ne_zero (ha t).ne' (nq t)
  · simp [a, q]
  · intro i
    rcases hs i with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · left
      intro t
      simp only [q, map_smul, map_add, hu, hv]
    · right
      intro t
      simp only [q, map_smul, map_add, hu, hv, smul_add, smul_neg, neg_add]

include fix in
lemma reflectedArc (hn : 2 ≤ n) :
    ∃ z w : ℝ → V n, Continuous z ∧ (∀ t, z t ≠ 0) ∧ z (-1) = w 1 ∧
      ∀ i, (∀ t, A H i (z t) = z t) ∨ (∀ t, A H i (z t) = w t) := by
  obtain ⟨g, r, hr, gc, hg⟩ := inverseChart H fix
  obtain ⟨u, v, huv, hs⟩ := plane H fix hn Finset.univ
  obtain ⟨p, pc, pb, pn, pe, pd⟩ := arc H u v huv (fun i => hs i (Finset.mem_univ i)) r hr
  refine ⟨g ∘ p, fun t => g (-p t), gc.comp_continuous pc pb,
    fun t => (hg _ (pb t)).1 (pn t), congrArg g pe, ?_⟩
  intro i
  rcases pd i with h | h
  · left
    intro t
    rw [Function.comp_apply, (hg _ (pb t)).2, h]
  · right
    intro t
    rw [Function.comp_apply, (hg _ (pb t)).2, h]

lemma skewEntry (x : V n) (i j : Fin n) : H.mu x j i = -H.mu x i j := by
  exact congrArg (fun M : Mat n => M i j) (H.skew x)

lemma nonzeroEntry (x : V n) (h : H.mu x ≠ 0) :
    ∃ i j, i ≠ j ∧ H.mu x i j ≠ 0 := by
  by_contra! hh
  apply h
  ext i j
  change H.mu x i j = 0
  by_cases hij : i = j
  · subst j
    linarith [skewEntry H x i i]
  · exact hh i j hij

variable {z w : ℝ → V n}
  (hz : ∀ i, (∀ t, A H i (z t) = z t) ∨ (∀ t, A H i (z t) = w t))

include hz in
lemma moves {i j : Fin n} (hij : i ≠ j) {s : ℝ} (hne : H.mu (z s) i j ≠ 0) :
    ∀ t, A H i (z t) = w t := by
  rcases hz i with h | h
  · have he := muA H i i j (z s)
    rw [h] at he
    simp [signAt, hij.symm] at he
    exact (hne (by linarith)).elim
  · exact h

include hz in
/-- A reflection moving the arc to its opposite must negate the same
nonzero coordinate as every other reflection doing so. -/
lemma support {i j : Fin n} (hij : i ≠ j) (hne : H.mu (z 1) i j ≠ 0)
    {k l : Fin n} (hkl : k ≠ l) {t : ℝ} (ht : H.mu (z t) k l ≠ 0) :
    k = i ∨ k = j := by
  by_contra! h
  have e := muA H i i j (z 1)
  have f := muA H k i j (z 1)
  rw [moves H hz hij hne] at e
  rw [moves H hz hkl ht] at f
  simp [signAt, hij.symm] at e
  simp [signAt, Ne.symm h.1, Ne.symm h.2] at f
  exact hne (by linarith)

lemma crosses (f : ℝ → ℝ) (hf : Continuous f) (he : f (-1) = -f 1) :
    ∃ t, f t = 0 := by
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  rcases le_total 0 (f 1) with h | h
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f (-1)) (f 1) from ⟨by linarith, h⟩)
    exact ⟨t, ht⟩
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc' hab hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f 1) (f (-1)) from ⟨h, by linarith⟩)
    exact ⟨t, ht⟩

lemma impossible (hn : 2 ≤ n) (h0 : ∀ x, H.mu x = 0 ↔ x = 0) : False := by
  have hf : ∀ i, A H i 0 = 0 := by
    intro i
    apply (h0 _).mp
    rw [A, H.equivariant _ (orthR i), (h0 _).mpr rfl, mul_zero, zero_mul]
  obtain ⟨z, w, zc, zn, ze, hz⟩ := reflectedArc H hf hn
  have nz : ∀ t, H.mu (z t) ≠ 0 := fun t h => zn t ((h0 _).mp h)
  obtain ⟨i, j, hij, hne⟩ := nonzeroEntry H _ (nz 1)
  have he : H.mu (z (-1)) i j = -H.mu (z 1) i j := by
    rw [ze, ← moves H hz hij hne 1, muA]
    simp [signAt, hij.symm]
  obtain ⟨t, ht⟩ := crosses (fun t => H.mu (z t) i j)
    ((H.smooth_mu.continuous.comp zc).matrix_elem i j) he
  change H.mu (z t) i j = 0 at ht
  obtain ⟨k, l, hkl, hne'⟩ := nonzeroEntry H _ (nz t)
  have hlk : H.mu (z t) l k ≠ 0 := by rw [skewEntry]; exact neg_ne_zero.mpr hne'
  have hk := support H hz hij hne hkl hne'
  have hl := support H hz hij hne hkl.symm hlk
  have ht' : H.mu (z t) j i = 0 := by rw [skewEntry, ht, neg_zero]
  rcases hk with rfl | rfl <;> rcases hl with h | h <;> subst_vars <;> contradiction

end Reflections

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363006_c2.main) := by
  rintro ⟨n, hn, H, h⟩
  exact Reflections.impossible H hn h

