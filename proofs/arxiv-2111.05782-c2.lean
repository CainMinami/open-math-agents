import OMAStatements.S_arxiv_2111_05782_c2
import Mathlib

/-!
Proof of arxiv-2111.05782-c2. The result is the completeness (uniqueness) theorem of S. Abenda and P. G. Grinevich,
https://arxiv.org/abs/2111.05782, Section 6; the strategy (degenerate the weights to a single path or cycle, read off
the sign, conclude with the parity criterion) is theirs. The details here are different: Lam's system is reduced to a
square system on the vertices, `(1 - N) q = b`, whose determinant is positive for positive weights, because it does not
vanish and equals 1 at zero weights. Degenerating the weights to one simple cycle then fixes the sign of each simple
cycle, and degenerating to one simple path from a source to a sink makes one maximal minor equal to minus the sign of
the path times a determinant independent of the signature. So two admissible signatures have the same parity on all
walks from a source to a sink, which gives the gauge transformation.
-/

open OMA.S_arxiv_2111_05782_c2 Matrix Filter Topology

namespace OMA.LamUnique

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {n : ℕ}

/-- sign of a parity -/
noncomputable def sg (a : ZMod 2) : ℝ := (-1 : ℝ) ^ a.val

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma sg_zero : sg 0 = 1 := by simp [sg]

lemma sg_one : sg 1 = -1 := by
  have : (1 : ZMod 2).val = 1 := by decide
  simp [sg, this]

lemma sg_add (a b : ZMod 2) : sg (a + b) = sg a * sg b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sg_zero, sg_one, h11]

lemma sg_sq (a : ZMod 2) : sg a * sg a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [sg_zero, sg_one]

lemma sg_inj {a b : ZMod 2} (h : sg a = sg b) : a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sg_zero, sg_one] at h ⊢ <;> norm_num at h

/-- colour sign: `-1` at white vertices, `1` elsewhere -/
noncomputable def col (G : PerfectGraph V E n) : V ⊕ Fin n → ℝ :=
  Sum.elim (fun v => if G.white v = true then -1 else 1) (fun _ => 1)

lemma col_sq (G : PerfectGraph V E n) (u : V ⊕ Fin n) : col G u * col G u = 1 := by
  rcases u with v | j
  · by_cases h : G.white v = true <;> simp [col, h]
  · simp [col]

/-- the vertex matrix `1 - N` -/
noncomputable def MM (G : PerfectGraph V E n) (ε : E → ZMod 2) (w : E → ℝ) :
    Matrix (V ⊕ Fin n) (V ⊕ Fin n) ℝ :=
  fun u v => (if u = v then 1 else 0) -
    ∑ f, if G.src f = u ∧ G.tgt f = v then col G u * (sg (ε f) * w f) else 0

lemma MM_mulVec (G : PerfectGraph V E n) (ε : E → ZMod 2) (w : E → ℝ) (q : V ⊕ Fin n → ℝ)
    (u : V ⊕ Fin n) : (MM G ε w *ᵥ q) u =
      q u - ∑ f, if G.src f = u then col G u * (sg (ε f) * w f) * q (G.tgt f) else 0 := by
  simp only [Matrix.mulVec, dotProduct, MM, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1
  · simp
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases h : G.src f = u
    · simp [h, ite_mul]
    · simp [h]

/-- boundary datum: canonical basis at the sinks, component `j` -/
noncomputable def bv (G : PerfectGraph V E n) (j : Fin n) : V ⊕ Fin n → ℝ :=
  fun u => if u = Sum.inr j ∧ ∀ e, G.src e ≠ Sum.inr j then 1 else 0

/-- half-edge vectors from vertex vectors -/
noncomputable def zof (G : PerfectGraph V E n) (ε : E → ZMod 2) (w : E → ℝ)
    (q : Fin n → V ⊕ Fin n → ℝ) : HalfEdgeVectors E n :=
  ⟨fun e j => sg (ε e) * w e * q j (G.tgt e), fun e j => q j (G.tgt e)⟩

lemma lam_zof (G : PerfectGraph V E n) (ε : E → ZMod 2) (w : E → ℝ)
    (q : Fin n → V ⊕ Fin n → ℝ) (h : ∀ j v, (MM G ε w *ᵥ q j) (Sum.inl v) = 0) :
    G.LamRelations w ε (zof G ε w q) := by
  refine ⟨fun e => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · funext j; simp [zof, sg]
  · obtain ⟨e0, he0, hu⟩ := G.white_perfect v hv
    have hf : (Finset.univ.filter fun e => G.tgt e = Sum.inl v) = {e0} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hu e h, fun h => h ▸ he0⟩
    funext j
    have := h j v
    rw [MM_mulVec] at this
    rw [hf]
    simp only [zof, Finset.sum_singleton, Pi.add_apply, Finset.sum_apply, Pi.zero_apply, he0]
    rw [Finset.sum_filter]
    have h2 : (∑ f, if G.src f = Sum.inl v then
        col G (Sum.inl v) * (sg (ε f) * w f) * q j (G.tgt f) else 0) =
        - ∑ f, if G.src f = Sum.inl v then sg (ε f) * w f * q j (G.tgt f) else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      split_ifs
      · simp [col, hv]
      · simp
    rw [h2] at this
    linarith
  · obtain ⟨e0, he0, hu⟩ := G.black_perfect v hv
    have key : ∀ e, G.src e = Sum.inl v → ∀ j, sg (ε e) * w e * q j (G.tgt e) = q j (Sum.inl v) := by
      intro e he j
      have := h j v
      rw [MM_mulVec, Finset.sum_eq_single e0] at this
      · rw [hu e he]
        simp [he0, col, hv] at this
        linarith
      · intro f _ hf
        rw [if_neg]
        exact fun hh => hf (hu f hh)
      · simp
    refine ⟨fun e f he hf => ?_, fun e f he hf => ?_, fun e f he hf => ?_⟩
    · funext j; simp only [zof]; rw [key e he, key f hf]
    · funext j; simp only [zof]; rw [key e he, hf]
    · funext j; simp only [zof]; rw [he, hf]

lemma lam_add (G : PerfectGraph V E n) (ε : E → ZMod 2) (w : E → ℝ) (z y : HalfEdgeVectors E n)
    (hz : G.LamRelations w ε z) (hy : G.LamRelations w ε y) :
    G.LamRelations w ε ⟨fun e => z.atStart e + y.atStart e, fun e => z.atEnd e + y.atEnd e⟩ := by
  obtain ⟨z1, z2, z3⟩ := hz
  obtain ⟨y1, y2, y3⟩ := hy
  refine ⟨fun e => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · simp only [smul_add]; rw [← z1, ← y1]
  · simp only [Finset.sum_add_distrib]
    have a := z2 v hv
    have b := y2 v hv
    calc _ = ((∑ e with G.src e = Sum.inl v, z.atStart e) + ∑ e with G.tgt e = Sum.inl v, z.atEnd e)
        + ((∑ e with G.src e = Sum.inl v, y.atStart e) + ∑ e with G.tgt e = Sum.inl v, y.atEnd e) := by
          abel
      _ = 0 := by rw [a, b, add_zero]
  · obtain ⟨p1, p2, p3⟩ := z3 v hv
    obtain ⟨r1, r2, r3⟩ := y3 v hv
    refine ⟨fun e f he hf => ?_, fun e f he hf => ?_, fun e f he hf => ?_⟩
    · simp only; rw [p1 e f he hf, r1 e f he hf]
    · simp only; rw [p2 e f he hf, r2 e f he hf]
    · simp only; rw [p3 e f he hf, r3 e f he hf]

lemma no_out_of_in (G : PerfectGraph V E n) {e : E} {j : Fin n} (h : G.tgt e = Sum.inr j) :
    ∀ f, G.src f ≠ Sum.inr j := by
  rcases G.boundary_degree_one j with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact absurd h (h2 e)
  · exact h2

lemma det_ne_zero (G : PerfectGraph V E n) (hG : G.IsPBDTP) (ε : E → ZMod 2)
    (hε : G.IsAdmissible ε) (w : E → ℝ) (hw : ∀ e, 0 < w e) : (MM G ε w).det ≠ 0 := by
  intro hdet
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hex : ∃ e, u (G.tgt e) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hu0
    funext v
    have := congrFun hu v
    rw [MM_mulVec] at this
    simp only [hcon, mul_zero, ite_self, Finset.sum_const_zero, sub_zero] at this
    simpa using this
  obtain ⟨e, he⟩ := hex
  obtain ⟨j0, -, -⟩ := hG e
  obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := (hε w hw).1
  let q : Fin n → V ⊕ Fin n → ℝ := fun j => if j = j0 then u else 0
  have hq : ∀ j v, (MM G ε w *ᵥ q j) v = 0 := by
    intro j v
    by_cases hj : j = j0
    · simp only [q, hj, if_true, hu, Pi.zero_apply]
    · simp only [q, hj, if_false, Matrix.mulVec_zero, Pi.zero_apply]
  have hL := lam_add G ε w z _ hz1 (lam_zof G ε w q fun j v => hq j _)
  have hS : G.SinkCondition
      (⟨fun e => z.atStart e + (zof G ε w q).atStart e, fun e => z.atEnd e + (zof G ε w q).atEnd e⟩ :
        HalfEdgeVectors E n) := by
    intro f j hf
    have h0 : (zof G ε w q).atEnd f = 0 := by
      funext i
      have := hq i (Sum.inr j)
      rw [MM_mulVec, Finset.sum_eq_zero] at this
      · simp only [zof, hf, Pi.zero_apply]; linarith
      · intro g _
        rw [if_neg (no_out_of_in G hf g)]
    simp only [h0, add_zero]
    exact hz2 f j hf
  have h1 := hz3 _ ⟨hL, hS⟩
  have h2 := congrFun (congrFun (congrArg HalfEdgeVectors.atEnd h1) e) j0
  simp only [zof, q, if_true, Pi.add_apply] at h2
  exact he (by linarith)

lemma continuous_MM (G : PerfectGraph V E n) (ε : E → ZMod 2) : Continuous (MM G ε) := by
  refine continuous_matrix fun u v => ?_
  unfold MM
  refine continuous_const.sub (continuous_finsetSum _ fun f _ => ?_)
  split_ifs
  · fun_prop
  · exact continuous_const

lemma MM_zero (G : PerfectGraph V E n) (ε : E → ZMod 2) : MM G ε 0 = 1 := by
  ext u v
  simp [MM, Matrix.one_apply]

lemma det_pos (G : PerfectGraph V E n) (hG : G.IsPBDTP) (ε : E → ZMod 2)
    (hε : G.IsAdmissible ε) (w : E → ℝ) (hw : ∀ e, 0 < w e) : 0 < (MM G ε w).det := by
  by_contra hneg
  push Not at hneg
  have hc : Continuous fun t : ℝ => (MM G ε (t • w)).det :=
    ((continuous_MM G ε).comp (by fun_prop)).matrix_det
  have h0 : (MM G ε ((0 : ℝ) • w)).det = 1 := by rw [zero_smul, MM_zero, Matrix.det_one]
  have := intermediate_value_Icc' (zero_le_one (α := ℝ)) hc.continuousOn
  obtain ⟨t, ht, ht0⟩ := this (show (0 : ℝ) ∈ _ by
    simp only [h0, one_smul]; exact ⟨hneg, zero_le_one⟩)
  simp only at ht0
  have htne : t ≠ 0 := by
    rintro rfl
    rw [h0] at ht0
    exact one_ne_zero ht0
  have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htne)
  exact det_ne_zero G hG ε hε (t • w) (fun e => mul_pos htp (hw e)) ht0

lemma nonneg_closure (g : (E → ℝ) → ℝ) (w0 : E → ℝ) (hw0 : ∀ e, 0 ≤ w0 e) (hg : ContinuousAt g w0)
    (h : ∀ w : E → ℝ, (∀ e, 0 < w e) → 0 ≤ g w) : 0 ≤ g w0 := by
  have h1 : Tendsto (fun t : ℝ => fun e => w0 e + t) (𝓝[>] 0) (𝓝 w0) := by
    have : Continuous fun t : ℝ => fun e => w0 e + t := by fun_prop
    have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h2
  refine ge_of_tendsto (hg.tendsto.comp h1) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h _ fun e => add_pos_of_nonneg_of_pos (hw0 e) ht

lemma det_nonneg (G : PerfectGraph V E n) (hG : G.IsPBDTP) (ε : E → ZMod 2)
    (hε : G.IsAdmissible ε) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) : 0 ≤ (MM G ε w).det :=
  nonneg_closure (fun w => (MM G ε w).det) w hw (continuous_MM G ε).matrix_det.continuousAt
    fun w hw => (det_pos G hG ε hε w hw).le

/-- the boundary matrix computed from the vertex system -/
noncomputable def AA (G : PerfectGraph V E n) (ε : E → ZMod 2) (w : E → ℝ) :
    Matrix (Fin G.sources.card) (Fin n) ℝ :=
  fun r j => (Pi.single (G.sources.orderEmbOfFin rfl r) 1 : Fin n → ℝ) j -
    ((MM G ε w)⁻¹ *ᵥ bv G j) (Sum.inr (G.sources.orderEmbOfFin rfl r))

lemma source_mem (G : PerfectGraph V E n) (r : Fin G.sources.card) :
    ∃ e, G.src e = Sum.inr (G.sources.orderEmbOfFin rfl r) := by
  have := Finset.orderEmbOfFin_mem G.sources rfl r
  simpa [PerfectGraph.sources] using this

lemma solve_eq (G : PerfectGraph V E n) (ε : E → ZMod 2) (w : E → ℝ) (hd : (MM G ε w).det ≠ 0)
    (b : V ⊕ Fin n → ℝ) : MM G ε w *ᵥ ((MM G ε w)⁻¹ *ᵥ b) = b := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]

lemma minors_nonneg (G : PerfectGraph V E n) (hG : G.IsPBDTP) (ε : E → ZMod 2)
    (hε : G.IsAdmissible ε) (w : E → ℝ) (hw : ∀ e, 0 < w e) (c : Fin G.sources.card ↪o Fin n) :
    0 ≤ ((AA G ε w).submatrix id c).det := by
  have hd := det_ne_zero G hG ε hε w hw
  let q : Fin n → V ⊕ Fin n → ℝ := fun j => (MM G ε w)⁻¹ *ᵥ bv G j
  have hq : ∀ j, MM G ε w *ᵥ q j = bv G j := fun j => solve_eq G ε w hd _
  have hL : G.LamRelations w ε (zof G ε w q) := by
    refine lam_zof G ε w q fun j v => ?_
    rw [hq]; simp [bv]
  have hS : G.SinkCondition (zof G ε w q) := by
    intro f j hf
    funext i
    have := congrFun (hq i) (Sum.inr j)
    rw [MM_mulVec, Finset.sum_eq_zero] at this
    · simp only [zof, hf]
      rw [sub_zero] at this
      rw [this]
      have hno := no_out_of_in G hf
      by_cases hij : i = j
      · subst hij; simp [bv, hno]
      · have : ¬ j = i := fun h => hij h.symm
        simp [bv, hij, this]
    · intro g _
      rw [if_neg (no_out_of_in G hf g)]
  have hT := ((hε w hw).2 _ hL hS).2 c
  have hA : G.boundaryMatrix (zof G ε w q) = AA G ε w := by
    ext r j
    simp only [PerfectGraph.boundaryMatrix, AA, Pi.sub_apply, Finset.sum_apply]
    congr 1
    have := congrFun (hq j) (Sum.inr (G.sources.orderEmbOfFin rfl r))
    rw [MM_mulVec] at this
    have hb : bv G j (Sum.inr (G.sources.orderEmbOfFin rfl r)) = 0 := by
      obtain ⟨e, he⟩ := source_mem G r
      unfold bv
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact h2 e (he.trans h1)
    rw [hb, sub_eq_zero] at this
    change _ = q j _
    rw [this, Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp [zof, col]
  rw [hA] at hT
  exact hT

lemma minors_nonneg_closure (G : PerfectGraph V E n) (hG : G.IsPBDTP) (ε : E → ZMod 2)
    (hε : G.IsAdmissible ε) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (hd : (MM G ε w).det ≠ 0)
    (c : Fin G.sources.card ↪o Fin n) : 0 ≤ ((AA G ε w).submatrix id c).det := by
  refine nonneg_closure (fun w => ((AA G ε w).submatrix id c).det) w hw ?_
    fun w hw => minors_nonneg G hG ε hε w hw c
  have hinv : ContinuousAt (fun w => (MM G ε w)⁻¹) w := by
    have : (fun w => (MM G ε w)⁻¹) = fun w => ((MM G ε w).det)⁻¹ • (MM G ε w).adjugate := by
      funext w
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [this]
    exact ((continuous_MM G ε).matrix_det.continuousAt.inv₀ hd).smul
      (continuous_MM G ε).matrix_adjugate.continuousAt
  have hA : ContinuousAt (fun w => (AA G ε w).submatrix id c) w := by
    refine continuousAt_pi.mpr fun r => continuousAt_pi.mpr fun m => ?_
    simp only [Matrix.submatrix_apply, AA, Matrix.mulVec, dotProduct]
    refine continuousAt_const.sub (tendsto_finsetSum _ fun x _ => ?_)
    refine ContinuousAt.mul ?_ continuousAt_const
    exact continuousAt_pi.mp (continuousAt_pi.mp hinv _) _
  exact (Continuous.matrix_det continuous_id).continuousAt.comp hA

/-! Walks. -/

/-- `l` is a directed walk from `a` to `b` -/
def IsWalk (G : PerfectGraph V E n) : V ⊕ Fin n → List E → V ⊕ Fin n → Prop
  | a, [], b => a = b
  | a, e :: l, b => G.src e = a ∧ IsWalk G (G.tgt e) l b

lemma walk_append (G : PerfectGraph V E n) (l1 l2 : List E) (a b : V ⊕ Fin n) :
    IsWalk G a (l1 ++ l2) b ↔ ∃ c, IsWalk G a l1 c ∧ IsWalk G c l2 b := by
  induction l1 generalizing a with
  | nil => simp [IsWalk]
  | cons e l ih =>
    simp only [List.cons_append, IsWalk, ih]
    constructor
    · rintro ⟨h, c, h1, h2⟩; exact ⟨c, ⟨h, h1⟩, h2⟩
    · rintro ⟨c, ⟨h, h1⟩, h2⟩; exact ⟨h, c, h1, h2⟩

lemma walk_of_reaches (G : PerfectGraph V E n) {a b : V ⊕ Fin n} (h : G.Reaches a b) :
    ∃ l, IsWalk G a l b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], rfl⟩
  | head h _ ih =>
    obtain ⟨e, h1, h2⟩ := h
    obtain ⟨l, hl⟩ := ih
    exact ⟨e :: l, h1, h2 ▸ hl⟩

/-- signed weight of a walk -/
noncomputable def pr (G : PerfectGraph V E n) (ε : E → ZMod 2) (l : List E) : ℝ :=
  (l.map fun e => col G (G.src e) * sg (ε e)).prod

lemma pr_append (G : PerfectGraph V E n) (ε : E → ZMod 2) (l1 l2 : List E) :
    pr G ε (l1 ++ l2) = pr G ε l1 * pr G ε l2 := by simp [pr]

lemma pr_cons (G : PerfectGraph V E n) (ε : E → ZMod 2) (e : E) (l : List E) :
    pr G ε (e :: l) = col G (G.src e) * sg (ε e) * pr G ε l := by simp [pr]

lemma pr_sq (G : PerfectGraph V E n) (ε : E → ZMod 2) (l : List E) : pr G ε l * pr G ε l = 1 := by
  induction l with
  | nil => simp [pr]
  | cons e l ih =>
    rw [pr_cons]
    calc _ = (col G (G.src e) * col G (G.src e)) * (sg (ε e) * sg (ε e)) * (pr G ε l * pr G ε l) := by ring
      _ = 1 := by rw [col_sq, sg_sq, ih]; norm_num

lemma row_eq (G : PerfectGraph V E n) (ε : E → ZMod 2) (w : E → ℝ) (L : List E)
    (hnd : (L.map G.src).Nodup) (hw : ∀ f, f ∉ L → w f = 0) (q : V ⊕ Fin n → ℝ) {e : E} (he : e ∈ L) :
    (MM G ε w *ᵥ q) (G.src e) = q (G.src e) - col G (G.src e) * (sg (ε e) * w e) * q (G.tgt e) := by
  rw [MM_mulVec, Finset.sum_eq_single e]
  · simp
  · intro f _ hf
    split_ifs with h
    · by_cases hfL : f ∈ L
      · exact absurd (List.inj_on_of_nodup_map hnd hfL he h) hf
      · simp [hw f hfL]
    · rfl
  · simp

lemma row_eq_zero (G : PerfectGraph V E n) (ε : E → ZMod 2) (w : E → ℝ) (L : List E)
    (hw : ∀ f, f ∉ L → w f = 0) (q : V ⊕ Fin n → ℝ) {u : V ⊕ Fin n} (hu : u ∉ L.map G.src) :
    (MM G ε w *ᵥ q) u = q u := by
  rw [MM_mulVec, Finset.sum_eq_zero, sub_zero]
  intro f _
  split_ifs with h
  · have : f ∉ L := fun hf => hu (List.mem_map.mpr ⟨f, hf, h⟩)
    simp [hw f this]
  · rfl

lemma propagate (G : PerfectGraph V E n) (ε : E → ZMod 2) (q : V ⊕ Fin n → ℝ) (l : List E)
    (a b : V ⊕ Fin n) (hl : IsWalk G a l b)
    (h : ∀ e ∈ l, q (G.src e) = col G (G.src e) * sg (ε e) * q (G.tgt e)) :
    q a = pr G ε l * q b := by
  induction l generalizing a with
  | nil => simp only [IsWalk] at hl; subst hl; simp [pr]
  | cons e l ih =>
    obtain ⟨h1, h2⟩ := hl
    rw [pr_cons, mul_assoc, ← ih _ h2 fun f hf => h f (List.mem_cons_of_mem _ hf), ← h1]
    exact h e List.mem_cons_self

/-- indicator weight -/
noncomputable def ind (l : List E) : E → ℝ := fun e => if e ∈ l then 1 else 0

lemma ind_nonneg (l : List E) (e : E) : 0 ≤ ind l e := by
  unfold ind; split_ifs <;> norm_num

lemma ind_out (l : List E) (f : E) (h : f ∉ l) : ind l f = 0 := by simp [ind, h]

/-- solution of the system supported on a simple walk -/
lemma simple_solve (G : PerfectGraph V E n) (ε : E → ZMod 2) (l : List E) (a b : V ⊕ Fin n)
    (hl : IsWalk G a l b) (hnd : (l.map G.src).Nodup) (q r : V ⊕ Fin n → ℝ)
    (hb : b ∉ l.map G.src)
    (hq : MM G ε (ind l) *ᵥ q = r) (hr : ∀ e ∈ l, r (G.src e) = 0) : q a = pr G ε l * r b := by
  have h1 : q b = r b := by rw [← hq, row_eq_zero G ε _ l (ind_out l) q hb]
  rw [← h1]
  refine propagate G ε q l a b hl fun e he => ?_
  have := row_eq G ε _ l hnd (ind_out l) q he
  rw [hq, hr e he] at this
  simp only [ind, he, if_true, mul_one] at this
  linarith

lemma simple_det (G : PerfectGraph V E n) (ε : E → ZMod 2) (l : List E) (a b : V ⊕ Fin n)
    (hl : IsWalk G a l b) (hnd : (l.map G.src).Nodup) (hb : b ∉ l.map G.src) :
    (MM G ε (ind l)).det ≠ 0 := by
  intro hdet
  obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hu0
  funext v
  by_cases hv : v ∈ l.map G.src
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    obtain ⟨l1, l2, hl12⟩ := List.append_of_mem he
    have hw := hl
    rw [hl12, walk_append] at hw
    obtain ⟨c, -, hc⟩ := hw
    have hc' : IsWalk G (G.src e) (e :: l2) b := ⟨rfl, hc.2⟩
    have hub : u b = 0 := by
      have := row_eq_zero G ε _ l (ind_out l) u hb
      rw [hu] at this; exact this.symm
    have := propagate G ε u (e :: l2) _ b hc' fun f hf => ?_
    · rw [this, hub, mul_zero]; rfl
    · have hfl : f ∈ l := by rw [hl12]; exact List.mem_append_right _ hf
      have := row_eq G ε _ l hnd (ind_out l) u hfl
      rw [hu] at this
      simp only [ind, hfl, if_true, mul_one, Pi.zero_apply] at this
      linarith
  · have := row_eq_zero G ε _ l (ind_out l) u hv
    rw [hu] at this; exact this.symm

lemma eq_or_neg (x : ℝ) (h : x * x = 1) : x = 1 ∨ x = -1 := mul_self_eq_one_iff.mp h

/-- an admissible signature gives sign `-1` to each simple cycle -/
lemma cycle_sign (G : PerfectGraph V E n) (hG : G.IsPBDTP) (ε : E → ZMod 2)
    (hε : G.IsAdmissible ε) (e0 : E) (l : List E) (hl : IsWalk G (G.src e0) (e0 :: l) (G.src e0))
    (hnd : ((e0 :: l).map G.src).Nodup) : pr G ε (e0 :: l) = -1 := by
  rcases eq_or_neg _ (pr_sq G ε (e0 :: l)) with h1 | h1
  swap
  · exact h1
  exfalso
  have hl2 := hl.2
  rw [List.map_cons, List.nodup_cons] at hnd
  obtain ⟨ha, hnd'⟩ := hnd
  have he0 : e0 ∉ l := fun h => ha (List.mem_map.mpr ⟨e0, h, rfl⟩)
  let W : ℝ → E → ℝ := fun t f => if f = e0 then t else ind l f
  have hW0 : W 0 = ind l := by
    funext f
    by_cases hf : f = e0
    · subst hf; simp [W, ind, he0]
    · simp [W, hf]
  let R : V ⊕ Fin n → ℝ := fun v => if G.tgt e0 = v then -(col G (G.src e0) * sg (ε e0)) else 0
  have hdetW : ∀ t, (MM G ε (W t)).det = (MM G ε (ind l)).det +
      t * ((MM G ε (ind l)).updateRow (G.src e0) R).det := by
    intro t
    have : MM G ε (W t) = (MM G ε (ind l)).updateRow (G.src e0) (MM G ε (ind l) (G.src e0) + t • R) := by
      ext u v
      have hs : ∀ u v, MM G ε (W t) u v = MM G ε (ind l) u v -
          if G.src e0 = u ∧ G.tgt e0 = v then col G u * (sg (ε e0) * t) else 0 := by
        intro u v
        unfold MM
        rw [sub_sub]
        congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e0),
          ← Finset.sum_erase_add (f := fun f => if G.src f = u ∧ G.tgt f = v then
            col G u * (sg (ε f) * ind l f) else 0) _ (Finset.mem_univ e0)]
        have hi : ind l e0 = 0 := ind_out l e0 he0
        simp only [hi, mul_zero, ite_self, add_zero]
        congr 1
        · refine Finset.sum_congr rfl fun f hf => ?_
          simp [W, Finset.ne_of_mem_erase hf]
        · simp [W]
      rw [hs]
      by_cases hu : u = G.src e0
      · subst hu
        rw [Matrix.updateRow_self]
        simp only [true_and, Pi.add_apply, Pi.smul_apply, smul_eq_mul, R]
        split_ifs <;> ring
      · rw [Matrix.updateRow_ne hu, if_neg, sub_zero]
        exact fun h => hu h.1.symm
    rw [this, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  have hd0 : (MM G ε (ind l)).det ≠ 0 := simple_det G ε l _ _ hl2 hnd' ha
  have hWnn : ∀ t, 0 ≤ t → ∀ e, 0 ≤ W t e := by
    intro t ht e
    simp only [W]
    split_ifs
    · exact ht
    · exact ind_nonneg l e
  let b : V ⊕ Fin n → ℝ := fun v => if v = G.src e0 then 1 else 0
  let u := (MM G ε (ind l))⁻¹ *ᵥ b
  have hu : MM G ε (ind l) *ᵥ u = b := solve_eq G ε _ hd0 b
  have hbl : ∀ e ∈ l, b (G.src e) = 0 := by
    intro e he
    simp only [b]
    rw [if_neg]
    intro h
    exact ha (List.mem_map.mpr ⟨e, he, h⟩)
  have hu1 : u (G.tgt e0) = pr G ε l := by
    have := simple_solve G ε l _ _ hl2 hnd' u b ha hu hbl
    rw [this]; simp [b]
  have hua : u (G.src e0) = 1 := by
    have := row_eq_zero G ε _ l (ind_out l) u ha
    rw [hu] at this; rw [← this]; simp [b]
  have hker : MM G ε (W 1) *ᵥ u = 0 := by
    have hnd2 : ((e0 :: l).map G.src).Nodup := by
      rw [List.map_cons, List.nodup_cons]; exact ⟨ha, hnd'⟩
    have hout : ∀ f, f ∉ e0 :: l → W 1 f = 0 := by
      intro f hf
      rw [List.mem_cons, not_or] at hf
      simp [W, hf.1, ind, hf.2]
    funext v
    by_cases hv : v ∈ (e0 :: l).map G.src
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
      rw [row_eq G ε _ (e0 :: l) hnd2 hout u he]
      rcases List.mem_cons.mp he with rfl | he'
      · rw [hua, hu1]
        rw [pr_cons] at h1
        simp only [W, if_true, mul_one, Pi.zero_apply]
        linarith
      · have h3 := row_eq G ε _ l hnd' (ind_out l) u he'
        rw [hu, hbl e he'] at h3
        have hne : e ≠ e0 := fun h => he0 (h ▸ he')
        simp only [W, hne, if_false, Pi.zero_apply]
        linarith
    · rw [row_eq_zero G ε _ (e0 :: l) hout u hv]
      have hv' : v ∉ l.map G.src := fun h => hv (by
        rw [List.map_cons]; exact List.mem_cons_of_mem _ h)
      have hv0 : v ≠ G.src e0 := fun h => hv (by rw [List.map_cons, h]; exact List.mem_cons_self)
      have := row_eq_zero G ε _ l (ind_out l) u hv'
      rw [hu] at this
      rw [← this]; simp [b, hv0]
  have hf1 : (MM G ε (W 1)).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, ?_, hker⟩
    intro h
    rw [h] at hua
    simp at hua
  have hp0 := det_nonneg G hG ε hε _ (hWnn 0 le_rfl)
  have hp2 := det_nonneg G hG ε hε _ (hWnn 2 (by norm_num))
  rw [hW0] at hp0
  rw [hdetW] at hf1 hp2
  apply hd0
  linarith

lemma no_in_of_out (G : PerfectGraph V E n) {e : E} {j : Fin n} (h : G.src e = Sum.inr j) :
    ∀ f, G.tgt f ≠ Sum.inr j := by
  rcases G.boundary_degree_one j with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact h2
  · exact absurd h (h2 e)

/-- in a walk, each starting vertex other than the first one is the end of an edge -/
lemma walk_in (G : PerfectGraph V E n) (l : List E) (a b u : V ⊕ Fin n) (hl : IsWalk G a l b)
    (hu : u ∈ l.map G.src) (hua : u ≠ a) : ∃ f, G.tgt f = u := by
  induction l generalizing a with
  | nil => simp at hu
  | cons e l ih =>
    obtain ⟨h1, h2⟩ := hl
    rw [List.map_cons, List.mem_cons] at hu
    rcases hu with hu | hu
    · exact absurd (hu.trans h1) hua
    · by_cases h : u = G.tgt e
      · exact ⟨e, h.symm⟩
      · exact ih _ h2 hu h

/-- two admissible signatures agree on simple walks from a source to a sink -/
lemma path_sign (G : PerfectGraph V E n) (hG : G.IsPBDTP) (ε₁ ε₂ : E → ZMod 2)
    (h₁ : G.IsAdmissible ε₁) (h₂ : G.IsAdmissible ε₂) (i j : Fin n)
    (hi : ∃ e, G.src e = Sum.inr i) (hj : ∀ e, G.src e ≠ Sum.inr j) (l : List E)
    (hl : IsWalk G (Sum.inr i) l (Sum.inr j)) (hnd : (l.map G.src).Nodup) :
    pr G ε₁ l = pr G ε₂ l := by
  have hij : i ≠ j := by
    rintro rfl
    obtain ⟨e, he⟩ := hi
    exact hj e he
  have hiI : i ∈ G.sources := by simpa [PerfectGraph.sources] using hi
  have hjI : j ∉ G.sources := by simpa [PerfectGraph.sources] using hj
  have hjl : (Sum.inr j : V ⊕ Fin n) ∉ l.map G.src := by
    intro h
    obtain ⟨e, -, he⟩ := List.mem_map.mp h
    exact hj e he
  obtain ⟨r0, hr0⟩ : ∃ r0, G.sources.orderEmbOfFin rfl r0 = i := by
    have : i ∈ Set.range (G.sources.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hiI
    exact this
  let S : Finset (Fin n) := insert j (G.sources.erase i)
  have hScard : S.card = G.sources.card := by
    rw [Finset.card_insert_of_notMem (fun h => hjI (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hiI]
    have : 0 < G.sources.card := Finset.card_pos.mpr ⟨i, hiI⟩
    omega
  let c : Fin G.sources.card ↪o Fin n := S.orderEmbOfFin hScard
  have hcmem : ∀ m, c m ∈ S := fun m => Finset.orderEmbOfFin_mem S hScard m
  have hci : ∀ m, c m ≠ i := by
    intro m h
    have := hcmem m
    rw [h] at this
    rcases Finset.mem_insert.mp this with h | h
    · exact hij h
    · exact (Finset.notMem_erase i _) h
  let g : Fin G.sources.card → Fin n := fun r => if r = r0 then j else G.sources.orderEmbOfFin rfl r
  have hgS : ∀ r, ∃ m, c m = g r := by
    intro r
    have : g r ∈ Set.range c := by
      change g r ∈ Set.range (S.orderEmbOfFin hScard)
      rw [Finset.range_orderEmbOfFin]
      simp only [g, S, Finset.coe_insert]
      split_ifs with h
      · exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨?_, Finset.orderEmbOfFin_mem _ _ _⟩))
        intro h2
        rw [← hr0] at h2
        exact h ((G.sources.orderEmbOfFin rfl).injective h2)
    exact this
  have hginj : Function.Injective g := by
    intro r r' h
    simp only [g] at h
    split_ifs at h with a b b
    · rw [a, b]
    · exact absurd (h ▸ Finset.orderEmbOfFin_mem G.sources rfl r') hjI
    · exact absurd (h ▸ Finset.orderEmbOfFin_mem G.sources rfl r) hjI
    · exact (G.sources.orderEmbOfFin rfl).injective h
  let D : Matrix (Fin G.sources.card) (Fin G.sources.card) ℝ := fun r m => if c m = g r then 1 else 0
  have hDD : D * Dᵀ = 1 := by
    ext r r'
    rw [Matrix.mul_apply, Matrix.one_apply]
    obtain ⟨m, hm⟩ := hgS r
    rw [Finset.sum_eq_single m]
    · have hDt : ∀ m r, Dᵀ m r = if c m = g r then 1 else 0 := fun _ _ => rfl
      have hDm : D r m = 1 := if_pos hm
      rw [hDt, hDm, hm, one_mul]
      by_cases h : r = r'
      · subst h; simp
      · rw [if_neg h, if_neg fun h2 => h (hginj h2)]
    · intro m' _ hm'
      have : c m' ≠ g r := fun h => hm' (c.injective (h.trans hm.symm))
      simp [D, this]
    · simp
  have hDne : D.det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hDD
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have key : ∀ ε : E → ZMod 2, G.IsAdmissible ε → 0 ≤ -(pr G ε l) * D.det := by
    intro ε hε
    have hd := simple_det G ε l _ _ hl hnd hjl
    have h := minors_nonneg_closure G hG ε hε (ind l) (ind_nonneg l) hd c
    have hA : (AA G ε (ind l)).submatrix id c =
        Matrix.of fun r m => (if r = r0 then -(pr G ε l) else 1) * D r m := by
      ext r m
      simp only [Matrix.submatrix_apply, id, AA, Matrix.of_apply, D, g]
      have hsol := solve_eq G ε _ hd (bv G (c m))
      by_cases hr : r = r0
      · have hgen : ∀ x : Fin n, x = i → (Pi.single x 1 : Fin n → ℝ) (c m) -
            ((MM G ε (ind l))⁻¹ *ᵥ bv G (c m)) (Sum.inr x) = -(pr G ε l) * if c m = j then 1 else 0 := by
          intro x hx
          subst hx
          have hz : ∀ e ∈ l, bv G (c m) (G.src e) = 0 := by
            intro e _
            unfold bv
            rw [if_neg]
            rintro ⟨h1, h2⟩
            exact h2 e h1
          have hs := simple_solve G ε l _ _ hl hnd _ _ hjl hsol hz
          rw [hs]
          by_cases hcm : c m = j
          · rw [hcm]
            have hji : j ≠ x := fun h => hij h.symm
            have hb : bv G j (Sum.inr j) = 1 := if_pos ⟨rfl, hj⟩
            rw [hb, Pi.single_eq_of_ne hji, if_pos rfl]; ring
          · have hb : bv G (c m) (Sum.inr j) = 0 :=
              if_neg fun h => hcm (Sum.inr_injective h.1).symm
            rw [hb, Pi.single_eq_of_ne (hci m), if_neg hcm]; ring
        rw [hgen _ (by rw [hr]; exact hr0), if_pos hr]
        simp only [if_pos hr]
      · have hne : G.sources.orderEmbOfFin rfl r ≠ i := by
          intro h2
          rw [← hr0] at h2
          exact hr ((G.sources.orderEmbOfFin rfl).injective h2)
        obtain ⟨e, he⟩ := source_mem G r
        have hnot : (Sum.inr (G.sources.orderEmbOfFin rfl r) : V ⊕ Fin n) ∉ l.map G.src := by
          intro h
          obtain ⟨f, hf⟩ := walk_in G l _ _ _ hl h (fun h => hne (Sum.inr_injective h))
          exact no_in_of_out G he f hf
        have h3 := row_eq_zero G ε _ l (ind_out l) ((MM G ε (ind l))⁻¹ *ᵥ bv G (c m)) hnot
        rw [hsol] at h3
        rw [← h3]
        have hb : bv G (c m) (Sum.inr (G.sources.orderEmbOfFin rfl r)) = 0 := by
          unfold bv
          rw [if_neg]
          rintro ⟨h1, h2⟩
          exact h2 e (he.trans h1)
        rw [hb]
        simp [hr, Pi.single_apply]
    rw [hA, Matrix.det_mul_column] at h
    simpa [Finset.prod_ite_eq'] using h
  have k1 := key ε₁ h₁
  have k2 := key ε₂ h₂
  rcases eq_or_neg _ (pr_sq G ε₁ l) with a | a <;> rcases eq_or_neg _ (pr_sq G ε₂ l) with b | b <;>
    rw [a, b] <;> rw [a] at k1 <;> rw [b] at k2 <;> exfalso <;> apply hDne <;> linarith

lemma exists_dup (G : PerfectGraph V E n) (l : List E) (h : ¬ (l.map G.src).Nodup) :
    ∃ l1 e l2 f l3, l = l1 ++ (e :: l2) ++ (f :: l3) ∧ G.src e = G.src f := by
  induction l with
  | nil => simp at h
  | cons e l ih =>
    by_cases h2 : (l.map G.src).Nodup
    · rw [List.map_cons, List.nodup_cons] at h
      have h3 : G.src e ∈ l.map G.src := by
        by_contra h4; exact h ⟨h4, h2⟩
      obtain ⟨f, hf, hfe⟩ := List.mem_map.mp h3
      obtain ⟨l2, l3, rfl⟩ := List.append_of_mem hf
      exact ⟨[], e, l2, f, l3, by simp, hfe.symm⟩
    · obtain ⟨l1, e', l2, f, l3, rfl, h5⟩ := ih h2
      exact ⟨e :: l1, e', l2, f, l3, by simp, h5⟩

lemma all_walks (G : PerfectGraph V E n) (hG : G.IsPBDTP) (ε₁ ε₂ : E → ZMod 2)
    (h₁ : G.IsAdmissible ε₁) (h₂ : G.IsAdmissible ε₂) (N : ℕ) : ∀ (l : List E) (a b : V ⊕ Fin n),
    l.length ≤ N → IsWalk G a l b →
    (a = b ∨ ∃ i j, a = Sum.inr i ∧ b = Sum.inr j ∧ (∃ e, G.src e = Sum.inr i) ∧
      ∀ e, G.src e ≠ Sum.inr j) → pr G ε₁ l = pr G ε₂ l := by
  induction N with
  | zero =>
    intro l a b hlen _ _
    have : l = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    subst this; simp [pr]
  | succ N ih =>
    intro l a b hlen hl hab
    by_cases hnd : (l.map G.src).Nodup
    · rcases hab with rfl | ⟨i, j, rfl, rfl, hi, hj⟩
      · cases l with
        | nil => simp [pr]
        | cons e l =>
          have h1 := hl.1
          subst h1
          rw [cycle_sign G hG ε₁ h₁ e l hl hnd, cycle_sign G hG ε₂ h₂ e l hl hnd]
      · exact path_sign G hG ε₁ ε₂ h₁ h₂ i j hi hj l hl hnd
    · obtain ⟨l1, e, l2, f, l3, rfl, hef⟩ := exists_dup G l hnd
      rw [walk_append] at hl
      obtain ⟨d, hl, hd⟩ := hl
      rw [walk_append] at hl
      obtain ⟨c, hl1, hc⟩ := hl
      have hc1 := hc.1
      have hd1 := hd.1
      have hcd : c = d := by rw [← hc1, ← hd1, hef]
      subst hcd
      simp only [List.length_append, List.length_cons] at hlen
      have a1 := ih (e :: l2) c c (by simp only [List.length_cons]; omega) hc (Or.inl rfl)
      have a2 := ih (l1 ++ (f :: l3)) a b
        (by simp only [List.length_append, List.length_cons]; omega)
        ((walk_append G _ _ _ _).mpr ⟨c, hl1, hd⟩) hab
      rw [pr_append] at a2 ⊢
      rw [pr_append] at a2 ⊢
      rw [pr_append, pr_append, a1]
      linear_combination (pr G ε₂ (e :: l2)) * a2

lemma pr_eq (G : PerfectGraph V E n) (ε : E → ZMod 2) (l : List E) :
    pr G ε l = (l.map fun e => col G (G.src e)).prod * sg (l.map ε).sum := by
  induction l with
  | nil => simp [pr, sg_zero]
  | cons e l ih => rw [pr_cons, ih]; simp only [List.map_cons, List.prod_cons, List.sum_cons, sg_add]; ring

lemma sum_eq_of_pr (G : PerfectGraph V E n) (ε₁ ε₂ : E → ZMod 2) (l : List E)
    (h : pr G ε₁ l = pr G ε₂ l) : (l.map fun e => ε₁ e + ε₂ e).sum = 0 := by
  have h0 := pr_sq G ε₁ l
  rw [pr_eq, pr_eq] at h
  have hne : (l.map fun e => col G (G.src e)).prod ≠ 0 := by
    intro h1
    rw [pr_eq, h1] at h0
    simp at h0
  have := sg_inj (mul_left_cancel₀ hne h)
  rw [List.sum_map_add, this]
  exact CharTwo.add_self_eq_zero _

lemma gauge_of_admissible (G : PerfectGraph V E n) (hG : G.IsPBDTP) (ε₁ ε₂ : E → ZMod 2)
    (h₁ : G.IsAdmissible ε₁) (h₂ : G.IsAdmissible ε₂) : G.GaugeEquivalent ε₁ ε₂ := by
  classical
  let δ : List E → ZMod 2 := fun l => (l.map fun e => ε₁ e + ε₂ e).sum
  have δapp : ∀ l1 l2, δ (l1 ++ l2) = δ l1 + δ l2 := by
    intro l1 l2; simp only [δ, List.map_append, List.sum_append]
  have hδ : ∀ (i j : Fin n) (l : List E), (∃ e, G.src e = Sum.inr i) → (∀ e, G.src e ≠ Sum.inr j) →
      IsWalk G (Sum.inr i) l (Sum.inr j) → δ l = 0 := fun i j l hi hj hl =>
    sum_eq_of_pr G ε₁ ε₂ l (all_walks G hG ε₁ ε₂ h₁ h₂ l.length l _ _ le_rfl hl
      (Or.inr ⟨i, j, rfl, rfl, hi, hj⟩))
  have two : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  let P : V → ZMod 2 → Prop := fun v x => ∃ (i : Fin n) (l : List E),
    (∃ e, G.src e = Sum.inr i) ∧ IsWalk G (Sum.inr i) l (Sum.inl v) ∧ δ l = x
  let η : V → ZMod 2 := fun v => if h : ∃ x, P v x then h.choose else 0
  have hη : ∀ v x, P v x → P v (η v) := by
    intro v x hx
    have h : ∃ x, P v x := ⟨x, hx⟩
    simp only [η, dif_pos h]
    exact h.choose_spec
  /- the parity of a walk from a source to a vertex from which a sink is reachable -/
  have hpot : ∀ (v : V ⊕ Fin n) (i j : Fin n) (l r : List E), (∃ e, G.src e = Sum.inr i) →
      (∀ e, G.src e ≠ Sum.inr j) → IsWalk G (Sum.inr i) l v → IsWalk G v r (Sum.inr j) →
      δ l = Sum.elim η (fun _ => 0) v := by
    intro v i j l r hi hj hl hr
    have e1 : δ l + δ r = 0 := by
      rw [← δapp]; exact hδ i j _ hi hj ((walk_append G _ _ _ _).mpr ⟨v, hl, hr⟩)
    rcases v with v | j'
    · obtain ⟨i', l', hi', hl', he'⟩ := hη v _ ⟨i, l, hi, hl, rfl⟩
      have e2 : δ l' + δ r = 0 := by
        rw [← δapp]; exact hδ i' j _ hi' hj ((walk_append G _ _ _ _).mpr ⟨_, hl', hr⟩)
      simp only [Sum.elim_inl]
      rw [← he', two _ _ e1, two _ _ e2]
    · simp only [Sum.elim_inr]
      by_cases hs : ∀ e, G.src e ≠ Sum.inr j'
      · exact hδ i j' l hi hs hl
      · push Not at hs
        obtain ⟨e, he⟩ := hs
        rcases List.eq_nil_or_concat l with rfl | ⟨l', f, rfl⟩
        · simp [δ]
        · rw [List.concat_eq_append, walk_append] at hl
          obtain ⟨d, -, hd⟩ := hl
          exact absurd hd.2 (no_in_of_out G he f)
  refine ⟨η, fun e => ?_⟩
  obtain ⟨i, j, hi, hj⟩ := hG e
  obtain ⟨l, hl⟩ := walk_of_reaches G hi
  obtain ⟨r, hr⟩ := walk_of_reaches G hj
  have his : ∃ e, G.src e = Sum.inr i := by
    cases l with
    | nil => exact ⟨e, hl.symm⟩
    | cons f l => exact ⟨f, hl.1⟩
  have hjs : ∀ e, G.src e ≠ Sum.inr j := by
    rcases List.eq_nil_or_concat r with rfl | ⟨r', f, rfl⟩
    · exact no_out_of_in G hr
    · rw [List.concat_eq_append, walk_append] at hr
      obtain ⟨d, -, hd⟩ := hr
      exact no_out_of_in G hd.2
  have a1 := hpot (G.src e) i j l (e :: r) his hjs hl ⟨rfl, hr⟩
  have a2 := hpot (G.tgt e) i j (l ++ [e]) r his hjs
    ((walk_append G _ _ _ _).mpr ⟨_, hl, rfl, rfl⟩) hr
  rw [δapp] at a2
  have a3 : δ [e] = ε₁ e + ε₂ e := by simp [δ]
  rw [a3, a1] at a2
  rw [← a2]
  generalize Sum.elim η (fun _ => 0) (G.src e) = x
  generalize ε₁ e = y
  generalize ε₂ e = t
  revert x y t
  decide

/-! The easy direction. -/

/-- gauge transformation of half-edge vectors -/
noncomputable def tw (G : PerfectGraph V E n) (η : V → ZMod 2) (z : HalfEdgeVectors E n) :
    HalfEdgeVectors E n :=
  ⟨fun e => sg (Sum.elim η (fun _ => 0) (G.src e)) • z.atStart e,
   fun e => sg (Sum.elim η (fun _ => 0) (G.tgt e)) • z.atEnd e⟩

lemma tw_tw (G : PerfectGraph V E n) (η : V → ZMod 2) (z : HalfEdgeVectors E n) :
    tw G η (tw G η z) = z := by
  cases z
  simp only [tw, smul_smul, sg_sq, one_smul]

lemma tw_lam (G : PerfectGraph V E n) (η : V → ZMod 2) (w : E → ℝ) (ε₁ ε₂ : E → ZMod 2)
    (h : ∀ e, ε₂ e = ε₁ e + Sum.elim η (fun _ => 0) (G.src e) + Sum.elim η (fun _ => 0) (G.tgt e))
    (z : HalfEdgeVectors E n) (hz : G.LamRelations w ε₁ z) : G.LamRelations w ε₂ (tw G η z) := by
  obtain ⟨z1, z2, z3⟩ := hz
  refine ⟨fun e => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · simp only [tw]
    rw [z1, smul_smul, smul_smul]
    congr 1
    change _ = sg (ε₂ e) * w e * _
    rw [h e, sg_add, sg_add]
    have := sg_sq (Sum.elim η (fun _ => 0) (G.tgt e))
    change _ * (sg (ε₁ e) * w e) = _
    linear_combination (-(sg (Sum.elim η (fun _ => 0) (G.src e)) * sg (ε₁ e) * w e)) * this
  · have h1 : ∑ e with G.src e = Sum.inl v, (tw G η z).atStart e =
        sg (η v) • ∑ e with G.src e = Sum.inl v, z.atStart e := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      simp only [tw, (Finset.mem_filter.mp he).2, Sum.elim_inl]
    have h2 : ∑ e with G.tgt e = Sum.inl v, (tw G η z).atEnd e =
        sg (η v) • ∑ e with G.tgt e = Sum.inl v, z.atEnd e := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      simp only [tw, (Finset.mem_filter.mp he).2, Sum.elim_inl]
    rw [h1, h2, ← smul_add, z2 v hv, smul_zero]
  · obtain ⟨p1, p2, p3⟩ := z3 v hv
    refine ⟨fun e f he hf => ?_, fun e f he hf => ?_, fun e f he hf => ?_⟩
    · simp only [tw, he, hf]; rw [p1 e f he hf]
    · simp only [tw, he, hf]; rw [p2 e f he hf]
    · simp only [tw, he, hf]; rw [p3 e f he hf]

lemma tw_sink (G : PerfectGraph V E n) (η : V → ZMod 2) (z : HalfEdgeVectors E n)
    (hz : G.SinkCondition z) : G.SinkCondition (tw G η z) := by
  intro e j he
  simp only [tw, he, Sum.elim_inr, sg_zero, one_smul]
  exact hz e j he

lemma tw_boundary (G : PerfectGraph V E n) (η : V → ZMod 2) (z : HalfEdgeVectors E n) :
    G.boundaryMatrix (tw G η z) = G.boundaryMatrix z := by
  funext r
  simp only [PerfectGraph.boundaryMatrix]
  congr 1
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [tw, (Finset.mem_filter.mp he).2, Sum.elim_inr, sg_zero, one_smul]

lemma admissible_of_gauge (G : PerfectGraph V E n) (ε₁ ε₂ : E → ZMod 2)
    (h₁ : G.IsAdmissible ε₁) (h : G.GaugeEquivalent ε₁ ε₂) : G.IsAdmissible ε₂ := by
  obtain ⟨η, hη⟩ := h
  have hη' : ∀ e, ε₁ e = ε₂ e + Sum.elim η (fun _ => 0) (G.src e) +
      Sum.elim η (fun _ => 0) (G.tgt e) := by
    intro e
    rw [hη e]
    generalize Sum.elim η (fun _ => 0) (G.src e) = x
    generalize Sum.elim η (fun _ => 0) (G.tgt e) = y
    generalize ε₁ e = t
    revert x y t
    decide
  intro w hw
  obtain ⟨⟨z, ⟨hz1, hz2⟩, hz3⟩, hT⟩ := h₁ w hw
  refine ⟨⟨tw G η z, ⟨tw_lam G η w ε₁ ε₂ hη z hz1, tw_sink G η z hz2⟩, fun y hy => ?_⟩,
    fun y hy1 hy2 => ?_⟩
  · have := hz3 (tw G η y) ⟨tw_lam G η w ε₂ ε₁ hη' y hy.1, tw_sink G η y hy.2⟩
    rw [← this, tw_tw]
  · rw [← tw_boundary G η y]
    exact hT _ (tw_lam G η w ε₂ ε₁ hη' y hy1) (tw_sink G η y hy2)

end OMA.LamUnique

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05782_c2.main := by
  intro V E _ _ _ _ n G hG ε hε ε'
  exact ⟨fun h => OMA.LamUnique.gauge_of_admissible G hG ε ε' hε h,
    fun h => OMA.LamUnique.admissible_of_gauge G ε ε' hε h⟩
