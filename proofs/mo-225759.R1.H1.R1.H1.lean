import OMAReductions.R_mo_225759_R1_H1_R1

/-
The number of affine lines is a topological invariant of their complement.
Source: https://mathoverflow.net/questions/225759/exotic-line-arrangements
The imported reduction mo-225759.R1.H1.R1 supplies elementary line
coordinates, basic logarithm lifting and uniqueness of increments.
Classical background on meridians: https://arxiv.org/abs/1301.4851

We work directly with changes in continuous logarithms around loops.
For any finite list of loops these vectors lie in a subspace of dimension
at most the number of lines. Delete one line at a time, extending a
nonvanishing function across that line after removing a power of its
equation and an exponential factor. Conversely small transverse circles
give as many independent vectors as there are lines.
-/

namespace OMA.LineCount

open OMA.S_mo_225759 OMA.R_mo_225759_R1_H1_R1
open Set Filter Topology
open scoped Classical
noncomputable section

abbrev E := ℂ × ℂ
abbrev Line := AffineSubspace ℂ E
abbrev Starred := {z : ℂ // z ≠ 0}
abbrev period : ℂ := 2 * Real.pi * Complex.I

def expNZ (z : ℂ) : Starred := ⟨Complex.exp z, Complex.exp_ne_zero _⟩

lemma cont_expNZ : Continuous expNZ := Complex.continuous_exp.subtype_mk _

lemma surj_expNZ : Function.Surjective expNZ := fun z =>
  ⟨Complex.log z.1, Subtype.ext (Complex.exp_log z.2)⟩

section Cylinder

variable {B : Type} [TopologicalSpace B]

/-- Logarithm after unwinding the second coordinate. Dividing out the
value at 1 gives a lift at time 0 even on a multiply connected base. -/
lemma unwind (g : B × Starred → ℂ) (hg : Continuous g) (ng : ∀ x, g x ≠ 0) :
    ∃ u : B × ℂ → ℂ, Continuous u ∧
      ∀ b z, Complex.exp (u (b,z)) = g (b,expNZ z) / g (b,expNZ 0) := by
  let a : unitInterval × (B × ℂ) → B × Starred :=
    fun x => (x.2.1, expNZ ((x.1.val : ℂ) * x.2.2))
  let b : unitInterval × (B × ℂ) → B × Starred := fun x => (x.2.1,expNZ 0)
  have ca : Continuous a := by
    exact continuous_snd.fst.prodMk (cont_expNZ.comp (by fun_prop))
  have cb : Continuous b := continuous_snd.fst.prodMk continuous_const
  let H : C(unitInterval × (B × ℂ), Starred) :=
    ⟨fun x => ⟨g (a x) / g (b x), div_ne_zero (ng _) (ng _)⟩,
      ((hg.comp ca).div (hg.comp cb) (fun _ => ng _)).subtype_mk _⟩
  let Z : C(B × ℂ, ℂ) := 0
  have start (x : B × ℂ) : H (0,x) = expNZ (Z x) := by
    apply Subtype.ext
    change g (x.1,expNZ (((0 : unitInterval).val : ℂ) * x.2)) /
      g (x.1,expNZ 0) = Complex.exp 0
    simp [div_self (ng _)]
  let F := Complex.isCoveringMap_exp.liftHomotopy H Z start
  refine ⟨fun x => F (1,x), F.continuous.comp (continuous_const.prodMk continuous_id), ?_⟩
  intro y z
  have e := congrArg Subtype.val
    (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H Z start) (1,(y,z)))
  change Complex.exp (F (1,(y,z))) = g (y,expNZ (((1 : unitInterval).val : ℂ) * z)) /
    g (y,expNZ 0) at e
  simpa using e

/-- A connected family of functions on the punctured complex plane has
one common integer winding. The residual logarithm depends continuously
on both variables. -/
lemma cylinder [ConnectedSpace B] (g : B × Starred → ℂ)
    (hg : Continuous g) (ng : ∀ x, g x ≠ 0) :
    ∃ k : ℤ, ∃ H : B × Starred → ℂ, Continuous H ∧
      ∀ b z, Complex.exp (H (b,z)) = g (b,z) / g (b,expNZ 0) / z.val ^ k := by
  obtain ⟨u,hu,eu⟩ := unwind g hg ng
  let T : B × ℂ → B × ℂ := fun x => (x.1,x.2 + period)
  have ht : Continuous T := continuous_fst.prodMk (continuous_snd.add continuous_const)
  have eq (p : B × ℂ) : Complex.exp (u (T p)) = Complex.exp (u p) := by
    obtain ⟨y,z⟩ := p
    change Complex.exp (u (y,z+period)) = _
    rw [eu,eu,show expNZ (z+period) = expNZ z from Subtype.ext (Complex.exp_periodic z)]
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (eq (b₀,0))
  change u (T (b₀,0)) = u (b₀,0) + k*period at hk
  let L : B × ℂ → ℂ := fun x => u x - k*x.2
  have hL : Continuous L := hu.sub (continuous_const.mul continuous_snd)
  have per (b : B) : Function.Periodic (fun z => L (b,z)) period := by
    intro z
    have h := increment (hu.comp ht) hu eq (b₀,0) (b,z)
    change u (T (b,z)) - u (T (b₀,0)) = u (b,z) - u (b₀,0) at h
    change u (T (b,z)) - k*(z+period) = u (b,z) - k*z
    rw [hk] at h
    linear_combination h
  let H : B × Starred → ℂ := fun x => L (x.1,Complex.log x.2.val)
  have value (b : B) (z : ℂ) : H (b,expNZ z) = L (b,z) := by
    obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (Complex.exp_log (Complex.exp_ne_zero z))
    change L (b,Complex.log (Complex.exp z)) = L (b,z)
    rw [hj]
    exact (per b).int_mul j z
  have op : IsOpenMap (@id B) := fun s hs => by simpa using hs
  have quo : IsQuotientMap (Prod.map (@id B) expNZ) :=
    (op.prodMap Complex.isCoveringMap_exp.isOpenMap).isQuotientMap
      (continuous_id.prodMap cont_expNZ) (Function.surjective_id.prodMap surj_expNZ)
  refine ⟨k,H,quo.continuous_iff.mpr ?_,?_⟩
  · rwa [show H ∘ Prod.map (@id B) expNZ = L from funext fun x => value x.1 x.2]
  intro b z
  obtain ⟨w,rfl⟩ := surj_expNZ z
  rw [value]
  change Complex.exp (u (b,w) - k*w) = _ / Complex.exp w ^ k
  rw [Complex.exp_sub, eu, Complex.exp_int_mul]

end Cylinder

/-- A defining equation and a transverse direction. -/
structure Coord (L : Line) where
  q : E → ℂ
  cont : Continuous q
  zero : ∀ x, q x = 0 ↔ x ∈ L
  v : E
  shift : ∀ (x : E) (z : ℂ), q (x + z • v) = q x + z

lemma coordinate {L : Line} (h : IsComplexLine L) : Nonempty (Coord L) := by
  obtain ⟨p,hp⟩ := line_point h
  obtain ⟨f,hf⟩ := equation L h p hp
  obtain ⟨v,hv⟩ := unit_vector h p f hf
  refine ⟨fun x => f (x-p), f.continuous_of_finiteDimensional.comp
    (continuous_id.sub continuous_const), hf, v, ?_⟩
  intro x z
  rw [add_sub_right_comm, map_add, map_smul, hv, smul_eq_mul, mul_one]

section Geometry

variable {S : Finset Line} {L : Line}

lemma mem_insert {x : E} :
    x ∈ complement (insert L S) ↔ x ∈ complement S ∧ x ∉ L := by
  simp [outside,and_comm]

/-- On a complex affine path with at least one endpoint outside each
line, only finitely many parameter values are forbidden. -/
lemma forbidden (h : ∀ M ∈ S, IsComplexLine M) (x y : E)
    (ok : ∀ M ∈ S, x ∉ M ∨ y ∉ M) :
    {z : ℂ | x + z • (y-x) ∉ complement S}.Finite := by
  let bad := fun M : Line => {z : ℂ | x + z • (y-x) ∈ M}
  have sub (M) (hM : M ∈ S) : (bad M).Subsingleton := by
    obtain ⟨p,hp⟩ := line_point (h M hM)
    obtain ⟨f,hf⟩ := equation M (h M hM) p hp
    have e (z : ℂ) (hz : z ∈ bad M) : f (x-p) + z*f (y-x) = 0 := by
      have := (hf (x + z • (y-x))).mpr hz
      rwa [add_sub_right_comm, map_add, map_smul, smul_eq_mul] at this
    intro z hz w hw
    by_contra ne
    have zero : f (y-x) = 0 :=
      (mul_eq_zero.mp (show (z-w)*f (y-x) = 0 by linear_combination e z hz - e w hw)).resolve_left
        (sub_ne_zero.mpr ne)
    have fx : f (x-p) = 0 := by simpa [zero] using e z hz
    have fy : f (y-p) = 0 := by
      rw [← sub_add_sub_cancel y x p, map_add, zero, fx, add_zero]
    exact (ok M hM).elim (fun hx => hx ((hf _).mp fx)) (fun hy => hy ((hf _).mp fy))
  apply (S.finite_toSet.biUnion (t := bad) (fun M hm => (sub M hm).finite)).subset
  intro z hz
  apply Set.mem_iUnion₂.mpr
  change ¬ x + z • (y-x) ∈ complement S at hz
  rw [outside] at hz
  push Not at hz
  obtain ⟨M,hm,hmz⟩ := hz
  exact ⟨M,hm,hmz⟩

/-- There is a point on the chosen line away from all the others. -/
lemma clean_point (hL : IsComplexLine L) (h : ∀ M ∈ S, IsComplexLine M) (new : L ∉ S) :
    ∃ x ∈ L, x ∈ complement S := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := line_point hL
    exact ⟨x,hx,by simp [outside]⟩
  | @insert M S _ ih =>
    obtain ⟨x,hx,safe⟩ := ih (fun K hk => h K (Finset.mem_insert_of_mem hk))
      (fun hl => new (Finset.mem_insert_of_mem hl))
    obtain ⟨y,hy,miss⟩ := separate hL (h M (Finset.mem_insert_self _ _))
      (fun e => new (Finset.mem_insert.mpr (Or.inl e)))
    have ok (K) (hk : K ∈ insert M S) : x ∉ K ∨ y ∉ K := by
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact Or.inr miss
      exact Or.inl (outside.mp safe K hk)
    obtain ⟨z,hz⟩ := (forbidden h x y ok).exists_notMem
    exact ⟨_,by simpa only [vsub_eq_sub,vadd_eq_add,add_comm] using
      L.smul_vsub_vadd_mem z hy hx hx, not_not.mp hz⟩

/-- The punctured base of the tube is connected. -/
lemma connected_base (hL : IsComplexLine L) (h : ∀ M ∈ S, IsComplexLine M)
    (new : L ∉ S) : ConnectedSpace {x : E // x ∈ L ∧ x ∈ complement S} := by
  let B := {x : E | x ∈ L ∧ x ∈ complement S}
  change ConnectedSpace B
  apply isConnected_iff_connectedSpace.mp
  apply IsPathConnected.isConnected
  obtain ⟨x,hx,safe⟩ := clean_point hL h new
  refine ⟨x,⟨hx,safe⟩,fun y hy => ?_⟩
  let a : ℂ → E := fun z => x + z • (y-x)
  let bad := {z : ℂ | a z ∉ complement S}
  have fin : bad.Finite := forbidden h x y (fun M hm => .inl (outside.mp safe M hm))
  have cp := fin.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  have a₀ : a 0 = x := by simp [a]
  have a₁ : a 1 = y := by simp [a]
  have ok₀ : (0 : ℂ) ∈ badᶜ := by simp [bad,a₀,safe]
  have ok₁ : (1 : ℂ) ∈ badᶜ := by simp [bad,a₁,hy.2]
  have ca : Continuous a := by unfold a; fun_prop
  have sub : a '' badᶜ ⊆ B := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨?_,not_not.mp hz⟩
    simpa only [a,vsub_eq_sub,vadd_eq_add,add_comm] using L.smul_vsub_vadd_mem z hy.1 hx hx
  simpa only [a₀,a₁] using ((cp.joinedIn _ ok₀ _ ok₁).map ca).mono sub

end Geometry

/-- Radii for closed transverse disks contained in an open set. -/
lemma tube_radius (U : Set E) (op : IsOpen U) (v : E) :
    ∃ R : E → ℝ, Continuous R ∧ (∀ y, 0 < R y ↔ y ∈ U) ∧
      ∀ y ∈ U, ∀ z : ℂ, ‖z‖ ≤ R y → y + z • v ∈ U := by
  by_cases ne : Uᶜ.Nonempty
  · let R := fun y => Metric.infDist y Uᶜ / (‖v‖ + 1)
    have h : 0 < ‖v‖ + 1 := by positivity
    have pos (y) : 0 < R y ↔ y ∈ U := by
      unfold R
      rw [div_pos_iff_of_pos_right h, ← Metric.infDist_pos_iff_notMem_closure ne,
        op.isClosed_compl.closure_eq, Set.notMem_compl_iff]
    refine ⟨R,(Metric.continuous_infDist_pt _).div_const _,pos,?_⟩
    intro y hy z hz
    by_contra out
    have bd : Metric.infDist y Uᶜ ≤ dist y (y + z • v) :=
      Metric.infDist_le_dist_of_mem (show y + z • v ∈ Uᶜ from out)
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul] at bd
    have posy := (pos y).mpr hy
    have eq : R y * (‖v‖ + 1) = Metric.infDist y Uᶜ := div_mul_cancel₀ _ h.ne'
    nlinarith [mul_le_mul_of_nonneg_right hz (norm_nonneg v)]
  have full (x : E) : x ∈ U := by by_contra h; exact ne ⟨x,h⟩
  exact ⟨fun _ => 1,continuous_const,fun y => iff_of_true one_pos (full y),
    fun _ _ _ _ => full _⟩

/-- Radial retraction onto the disk. Only used at strictly positive radii. -/
def clip (r : ℝ) (z : ℂ) := (r / max r ‖z‖) • z

lemma clip_ne {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) : clip r z ≠ 0 :=
  smul_ne_zero (div_ne_zero hr.ne' (lt_of_lt_of_le hr (le_max_left _ _)).ne') hz

lemma clip_mem {r : ℝ} (hr : 0 < r) (z : ℂ) : ‖clip r z‖ ≤ r := by
  have h := lt_of_lt_of_le hr (le_max_left r ‖z‖)
  rw [clip,norm_smul, Real.norm_eq_abs,abs_of_pos (div_pos hr h)]
  calc
    _ ≤ r / max r ‖z‖ * max r ‖z‖ :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (div_pos hr h).le
    _ = _ := div_mul_cancel₀ _ h.ne'

lemma clip_of_le {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ r) : clip r z = z := by
  rw [clip,max_eq_left hz,div_self hr.ne',one_smul]

/-- Remove the part of a logarithm supported near the missing line.
No bound on the logarithm as we approach that line is needed. -/
lemma cutoff {V : Set E} {q : E → ℂ} (cq : Continuous q)
    (nq : ∀ x ∈ V, q x ≠ 0) {r : E → ℝ} (cr : Continuous r)
    {H : E → ℂ} (ch : ContinuousOn H {x | 0 < r x ∧ q x ≠ 0}) :
    ∃ h : E → ℂ, ContinuousOn h V ∧ ∀ x ∈ V, 2 * ‖q x‖ ≤ r x → h x = H x := by
  let χ (x : E) := max 0 (min 1 ((r x - ‖q x‖) / ‖q x‖))
  have small (x : E) (hx : x ∈ V) (l : 2 * ‖q x‖ ≤ r x) : χ x = 1 := by
    have u : 1 ≤ (r x - ‖q x‖) / ‖q x‖ :=
      (le_div_iff₀ (norm_pos_iff.mpr (nq x hx))).mpr (by linarith)
    unfold χ
    rw [min_eq_left u, max_eq_right zero_le_one]
  refine ⟨fun x => χ x • H x, ?_, fun x hx l => by simp only [small x hx l,one_smul]⟩
  intro x hx
  apply ContinuousAt.continuousWithinAt
  have hn := norm_pos_iff.mpr (nq x hx)
  by_cases hr : 0 < r x
  · have cχ : ContinuousAt χ x := by
      unfold χ
      exact continuousAt_const.max (continuousAt_const.min
        ((cr.continuousAt.sub cq.norm.continuousAt).div cq.norm.continuousAt hn.ne'))
    have op : IsOpen {x | 0 < r x ∧ q x ≠ 0} :=
      (isOpen_lt continuous_const cr).inter (isOpen_ne_fun cq continuous_const)
    exact cχ.smul (ch.continuousAt (op.mem_nhds ⟨hr,nq x hx⟩))
  apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
  filter_upwards [cr.continuousAt.eventually_lt cq.norm.continuousAt
    ((le_of_not_gt hr).trans_lt hn)] with y hy
  have u : min 1 ((r y - ‖q y‖) / ‖q y‖) ≤ 0 :=
    min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.le) (norm_nonneg _))
  dsimp only [χ]
  rw [max_eq_left u, zero_smul]

/-- Gluing across the line. On a smaller tube the corrected function is
exactly the function A that was defined even on the missing line. -/
lemma glue {U V : Set E} (op : IsOpen U) (ov : IsOpen V)
    {q : E → ℂ} (cq : Continuous q) (defV : ∀ x, x ∈ V ↔ x ∈ U ∧ q x ≠ 0)
    {f : E → ℂ} (cf : ContinuousOn f V) (nf : ∀ x ∈ V, f x ≠ 0)
    {r : E → ℝ} (cr : Continuous r) (pos : ∀ x ∈ U, q x = 0 → 0 < r x)
    {A H : E → ℂ} (cA : ContinuousOn A {x | 0 < r x})
    (nA : ∀ x, 0 < r x → A x ≠ 0)
    (cH : ContinuousOn H {x | 0 < r x ∧ q x ≠ 0})
    (k : ℤ) (eh : ∀ x ∈ V, ‖q x‖ ≤ r x →
      Complex.exp (H x) = f x / A x / q x ^ k) :
    ∃ g h : E → ℂ, ContinuousOn g U ∧ (∀ x ∈ U, g x ≠ 0) ∧ ContinuousOn h V ∧
      ∀ x ∈ V, g x = f x / q x ^ k / Complex.exp (h x) := by
  have nq (x) (hx : x ∈ V) := ((defV x).mp hx).2
  obtain ⟨h,ch,same⟩ := cutoff cq nq cr cH
  let F (x) := f x / q x ^ k / Complex.exp (h x)
  have cF : ContinuousOn F V :=
    (cf.div (cq.continuousOn.zpow₀ k (fun x hx => .inl (nq x hx)))
      (fun x hx => zpow_ne_zero _ (nq x hx))).div
      (Complex.continuous_exp.comp_continuousOn ch) (fun _ _ => Complex.exp_ne_zero _)
  let g (x) := if q x = 0 then A x else F x
  have equal (x) (hx : x ∈ V) : g x = F x := if_neg (nq x hx)
  refine ⟨g,h,?_,?_,ch,equal⟩
  · refine op.continuousOn_iff.mpr fun {x} hx => ?_
    by_cases e : q x = 0
    · have ha := pos x hx e
      apply (cA.continuousAt ((isOpen_lt continuous_const cr).mem_nhds ha)).congr_of_eventuallyEq
      have ct : Continuous fun y => 2 * ‖q y‖ := continuous_const.mul cq.norm
      have lt : 2 * ‖q x‖ < r x := by simpa [e] using ha
      filter_upwards [op.mem_nhds hx,ct.continuousAt.eventually_lt cr.continuousAt lt] with y hy l
      by_cases ey : q y = 0
      · exact if_pos ey
      have vy := (defV y).mpr ⟨hy,ey⟩
      have rp : 0 < r y := lt_of_le_of_lt (by positivity) l
      rw [equal y vy]
      unfold F
      rw [same y vy l.le, eh y vy (by linarith [norm_nonneg (q y)])]
      have af := nA y rp
      have ff := nf y vy
      have nz := zpow_ne_zero k ey
      field_simp
    have vx := (defV x).mpr ⟨hx,e⟩
    apply (cF.continuousAt (ov.mem_nhds vx)).congr_of_eventuallyEq
    filter_upwards [ov.mem_nhds vx] with y hy using equal y hy
  · intro x hx
    by_cases e : q x = 0
    · unfold g
      rw [if_pos e]
      exact nA x (pos x hx e)
    unfold g
    rw [if_neg e]
    exact div_ne_zero (div_ne_zero (nf x ((defV x).mpr ⟨hx,e⟩)) (zpow_ne_zero _ e))
      (Complex.exp_ne_zero _)

/-- Extend by zero outside the domain. Continuity is asserted only on
the domain, never across its boundary. -/
def raw {s : Set E} (f : s → ℂ) (x : E) := if h : x ∈ s then f ⟨x,h⟩ else 0

lemma raw_val {s : Set E} (f : s → ℂ) (x : E) (h : x ∈ s) :
    raw f x = f ⟨x,h⟩ := dif_pos h

lemma raw_cont {s : Set E} {f : s → ℂ} (hf : Continuous f) : ContinuousOn (raw f) s := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  rwa [show s.domRestrict (raw f) = f from funext fun x => raw_val f x x.2]

namespace Coord

variable {L : Line} (D : Coord L)

/-- Projection onto the line, parallel to the transverse vector. -/
def foot (x : E) := x - D.q x • D.v

lemma cont_foot : Continuous D.foot :=
  continuous_id.sub (D.cont.smul continuous_const)

lemma back (x : E) : D.foot x + D.q x • D.v = x := sub_add_cancel _ _

lemma foot_mem (x : E) : D.foot x ∈ L := by
  apply (D.zero _).mp
  have h := D.shift (D.foot x) (D.q x)
  rw [D.back] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

lemma foot_of_eq {x : E} (h : D.q x = 0) : D.foot x = x := by simp [foot,h]

lemma space (S : Finset Line) (x : E) :
    x ∈ complement (insert L S) ↔ x ∈ complement S ∧ D.q x ≠ 0 := by
  rw [mem_insert, Ne, D.zero]

/-- The complement of one additional line adds at most one independent
winding. In fact this gives a factorization of every continuous map
to the punctured plane up to an exponential. -/
theorem remove {S : Finset Line} (hL : IsComplexLine L) (hs : ∀ K ∈ S, IsComplexLine K)
    (new : L ∉ S) {f : E → ℂ} (cf : ContinuousOn f (complement (insert L S)))
    (nf : ∀ x ∈ complement (insert L S), f x ≠ 0) :
    ∃ (k : ℤ) (g h : E → ℂ), ContinuousOn g (complement S) ∧
      (∀ x ∈ complement S, g x ≠ 0) ∧ ContinuousOn h (complement (insert L S)) ∧
      ∀ x ∈ complement (insert L S), g x = f x / D.q x ^ k / Complex.exp (h x) := by
  let B := {x : E // x ∈ L ∧ x ∈ complement S}
  let : ConnectedSpace B := connected_base hL hs new
  obtain ⟨R,cR,rpos,disk⟩ := tube_radius _ (complement S).isOpen D.v
  let ρ : B × Starred → ℝ := fun p => R p.1.val
  let z : B × Starred → ℂ := fun p => p.2.val
  have cρ : Continuous ρ := cR.comp (continuous_subtype_val.comp continuous_fst)
  have cz : Continuous z := continuous_subtype_val.comp continuous_snd
  have pρ (p) : 0 < ρ p := (rpos _).mpr p.1.property.2
  let a (p : B × Starred) := p.1.val + clip (ρ p) (z p) • D.v
  have ca : Continuous a := by
    have hclip : Continuous fun p => clip (ρ p) (z p) :=
      (cρ.div (cρ.max cz.norm) (fun p => ((pρ p).trans_le (le_max_left _ _)).ne')).smul cz
    exact (continuous_subtype_val.comp continuous_fst).add (hclip.smul continuous_const)
  have inside (p) : a p ∈ complement (insert L S) := by
    apply (D.space S _).mpr
    refine ⟨disk _ p.1.property.2 _ (clip_mem (pρ p) (z p)),?_⟩
    unfold a
    rw [D.shift, (D.zero _).mpr p.1.property.1, zero_add]
    exact clip_ne (pρ p) p.2.property
  obtain ⟨k,H,cH,eH⟩ := cylinder (f ∘ a) (cf.comp_continuous ca inside)
    (fun p => nf _ (inside p))
  let r : E → ℝ := R ∘ D.foot
  have cr : Continuous r := cR.comp D.cont_foot
  let W := {x | 0 < r x}
  let P := {x | 0 < r x ∧ D.q x ≠ 0}
  let b : W → B := fun x => ⟨D.foot x.val,D.foot_mem _,(rpos _).mp x.property⟩
  have cb : Continuous b := (D.cont_foot.comp continuous_subtype_val).subtype_mk _
  let proj : P → W := fun x => ⟨x.val,x.property.1⟩
  have cproj : Continuous proj := continuous_subtype_val.subtype_mk _
  let t : P → B × Starred := fun x => (b (proj x), ⟨D.q x.val,x.property.2⟩)
  have ct : Continuous t := (cb.comp cproj).prodMk
    ((D.cont.comp continuous_subtype_val).subtype_mk _)
  let ref : W → B × Starred := fun x => (b x,expNZ 0)
  have cref : Continuous ref := cb.prodMk continuous_const
  let A := f ∘ a ∘ ref
  have cA : Continuous A := cf.comp_continuous (ca.comp cref) (fun _ => inside _)
  refine ⟨k,glue (complement S).isOpen (complement (insert L S)).isOpen D.cont
    (D.space S) cf nf cr ?_ (raw_cont cA) ?_ (raw_cont (cH.comp ct)) k ?_⟩
  · intro x hx e
    change 0 < R (D.foot x)
    rw [D.foot_of_eq e]
    exact (rpos x).mpr hx
  · intro x h
    rw [raw_val A x h]
    exact nf _ (inside _)
  · intro x hx l
    have ne := ((D.space S x).mp hx).2
    have rp : 0 < r x := (norm_pos_iff.mpr ne).trans_le l
    let xp : P := ⟨x,rp,ne⟩
    have back : a (t xp) = x := by
      change D.foot x + clip (r x) (D.q x) • D.v = x
      rw [clip_of_le rp l, D.back]
    rw [raw_val (H ∘ t) x xp.property, raw_val A x rp]
    have val := eH (b (proj xp)) (t xp).2
    change Complex.exp (H (t xp)) = f (a (t xp)) / A (proj xp) / D.q x ^ k at val
    rw [back] at val
    exact val

end Coord

/-- Fix one defining equation for each line. -/
def eqn (L : Line) : E → ℂ :=
  if h : IsComplexLine L then (Classical.choice (coordinate h)).q else fun _ => 1

lemma chosen {L : Line} (h : IsComplexLine L) : ∃ D : Coord L, D.q = eqn L :=
  ⟨Classical.choice (coordinate h), by simp [eqn,h]⟩

lemma eqn_cont (L : Line) : Continuous (eqn L) := by
  unfold eqn
  split
  · exact Coord.cont _
  exact continuous_const

lemma nonvanishing {S : Finset Line} (h : ∀ M ∈ S, IsComplexLine M)
    {L : Line} (hl : L ∈ S) {x : E} (hx : x ∈ complement S) : eqn L x ≠ 0 := by
  obtain ⟨D,eq⟩ := chosen (h L hl)
  rw [← eq,Ne,D.zero]
  exact outside.mp hx L hl

/-- An exponent vector for f, extended by zero off the arrangement. -/
def Normal (S : Finset Line) (f : E → ℂ) (m : Line → ℤ) : Prop :=
  (∀ L ∉ S, m L = 0) ∧
    ∃ h : E → ℂ, ContinuousOn h (complement S) ∧
      ∀ x ∈ complement S, f x = (∏ L ∈ S, eqn L x ^ m L) * Complex.exp (h x)

theorem normal_exists (S : Finset Line) (hs : ∀ M ∈ S, IsComplexLine M)
    (f : E → ℂ) (cf : ContinuousOn f (complement S)) (nf : ∀ x ∈ complement S, f x ≠ 0) :
    ∃ m, Normal S f m := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    have full : (complement ∅ : Set E) = univ := by ext x; simp [outside]
    rw [full] at cf
    obtain ⟨h,ch,e⟩ := log_all (continuousOn_univ.mp cf) (fun x => nf x (by simp [outside]))
    exact ⟨fun _ => 0,fun _ _ => rfl,h,ch.continuousOn,fun x _ => by simp [e]⟩
  | @insert L S new ih =>
    have hL := hs L (Finset.mem_insert_self _ _)
    have ok (M) (hM : M ∈ S) := hs M (Finset.mem_insert_of_mem hM)
    obtain ⟨D,eq⟩ := chosen hL
    obtain ⟨k,g,h,cg,ng,ch,eg⟩ := D.remove hL ok new cf nf
    obtain ⟨m,off,H,cH,eg'⟩ := ih ok g cg ng
    let b : Line → ℤ := fun M => if M = L then k else m M
    have eb (M) (hm : M ∈ S) : b M = m M :=
      if_neg (show M ≠ L from fun e => new (e ▸ hm))
    have sub : (complement (insert L S) : Set E) ⊆ complement S :=
      fun _ hx => (mem_insert.mp hx).1
    refine ⟨b,?_,fun x => H x + h x,(cH.mono sub).add ch,?_⟩
    · intro M hm
      simp only [Finset.mem_insert, not_or] at hm
      simp [b,hm.1,off M hm.2]
    intro x hx
    have ep : (∏ M ∈ S, eqn M x ^ b M) = ∏ M ∈ S, eqn M x ^ m M :=
      Finset.prod_congr rfl fun M hm => by rw [eb M hm]
    have nz := zpow_ne_zero k ((D.space S x).mp hx).2
    rw [Finset.prod_insert new,ep,show b L = k from if_pos rfl,← eq,Complex.exp_add]
    have e := (eg x hx).symm.trans (eg' x (sub hx))
    rw [div_eq_iff (Complex.exp_ne_zero _),div_eq_iff nz] at e
    rw [e]
    ring

/-- A loop is parametrized on the reals. Only the two indicated values
are required to agree. -/
structure Circuit (S : Finset Line) (p : ℝ → E) : Prop where
  cont : Continuous p
  mem : ∀ t, p t ∈ complement S
  close : p (2*Real.pi) = p 0

/-- The change of a continuous logarithm from 0 to 2π. -/
def Change (f : ℝ → ℂ) (a : ℂ) : Prop :=
  ∃ u : ℝ → ℂ, Continuous u ∧ (∀ t, Complex.exp (u t) = f t) ∧ u (2*Real.pi) - u 0 = a

namespace Change

variable {f g : ℝ → ℂ} {a b : ℂ}

lemma unique (fa : Change f a) (fb : Change f b) : a = b := by
  obtain ⟨u,hu,eu,rfl⟩ := fa
  obtain ⟨v,hv,ev,rfl⟩ := fb
  exact increment hu hv (fun t => (eu t).trans (ev t).symm) _ _

lemma mul (fa : Change f a) (gb : Change g b) : Change (fun t => f t * g t) (a+b) := by
  obtain ⟨u,hu,eu,rfl⟩ := fa
  obtain ⟨v,hv,ev,rfl⟩ := gb
  exact ⟨fun t => u t + v t,hu.add hv,fun t => by rw [Complex.exp_add,eu,ev],by ring⟩

lemma pow (fa : Change f a) (k : ℤ) : Change (fun t => f t ^ k) ((k:ℂ)*a) := by
  obtain ⟨u,hu,eu,rfl⟩ := fa
  exact ⟨fun t => k*u t, continuous_const.mul hu,
    fun t => by rw [Complex.exp_int_mul,eu], by ring⟩

lemma prod {F : Line → ℝ → ℂ} {v : Line → ℂ} {S : Finset Line}
    (hv : ∀ L ∈ S, Change (F L) (v L)) :
    Change (fun t => ∏ L ∈ S, F L t) (∑ L ∈ S, v L) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,continuous_const,by simp,by simp⟩
  | @insert L S ne ih =>
    simp only [Finset.sum_insert ne,Finset.prod_insert ne]
    exact (hv L (Finset.mem_insert_self _ _)).mul
      (ih fun M hm => hv M (Finset.mem_insert_of_mem hm))

end Change

lemma changes {S : Finset Line} (hs : ∀ M ∈ S, IsComplexLine M)
    {p : ℝ → E} (cp : Circuit S p) :
    ∃ v : Line → ℂ, ∀ L ∈ S, Change (eqn L ∘ p) (v L) := by
  have ex (L) : ∃ z, L ∈ S → Change (eqn L ∘ p) z := by
    by_cases h : L ∈ S
    · obtain ⟨u,hu,eu⟩ := log_all ((eqn_cont L).comp cp.cont)
        (fun t => nonvanishing hs h (cp.mem t))
      exact ⟨_,fun _ => ⟨u,hu,eu,rfl⟩⟩
    exact ⟨0,fun a => False.elim (h a)⟩
  exact ⟨fun L => (ex L).choose,fun L => (ex L).choose_spec⟩

lemma Normal.change {S : Finset Line} {f : E → ℂ} {m : Line → ℤ}
    (hf : Normal S f m) {p : ℝ → E} (cp : Circuit S p) {v : Line → ℂ}
    (hv : ∀ L ∈ S, Change (eqn L ∘ p) (v L)) :
    Change (f ∘ p) (∑ L ∈ S, (m L : ℂ)*v L) := by
  obtain ⟨_,h,ch,form⟩ := hf
  have hz : Change (fun t => Complex.exp (h (p t))) 0 :=
    ⟨h ∘ p,ch.comp_continuous cp.cont cp.mem,fun _ => rfl,
      by simp [Function.comp_apply,cp.close]⟩
  have hc := Change.prod (S := S) (F := fun L t => eqn L (p t) ^ m L)
    (v := fun L => (m L : ℂ)*v L) (fun L hl => (hv L hl).pow _)
  have e : f ∘ p = fun t => (∏ L ∈ S, eqn L (p t) ^ m L) * Complex.exp (h (p t)) :=
    funext fun t => form (p t) (cp.mem t)
  rw [e]
  simpa only [add_zero] using hc.mul hz

lemma period_ne : period ≠ 0 := by
  unfold period
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

def turn (r : ℝ) (t : ℝ) : ℂ := r * Complex.exp (t * Complex.I)

lemma turn_cont (r : ℝ) : Continuous (turn r) := by unfold turn; fun_prop

lemma turn_close (r : ℝ) : turn r (2*Real.pi) = turn r 0 := by
  simp [turn,Complex.exp_two_pi_mul_I]

lemma turn_norm {r : ℝ} (hr : 0 < r) (t : ℝ) : ‖turn r t‖ = r := by
  rw [turn, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr]

lemma turn_change {r : ℝ} (hr : 0 < r) : Change (turn r) period := by
  refine ⟨fun t => Complex.log r + t * Complex.I,by fun_prop,?_,?_⟩
  · intro t
    rw [Complex.exp_add,Complex.exp_log (Complex.ofReal_ne_zero.mpr hr.ne')]
    rfl
  simp [period]

/-- Each line has a transverse circle that detects its exponent and
none of the others. Clipping the whole complex plane into the disk
allows us to use the ordinary simply connected lifting theorem. -/
theorem transverse {S : Finset Line} (hs : ∀ M ∈ S, IsComplexLine M)
    {L : Line} (hl : L ∈ S) :
    ∃ p : ℝ → E, Circuit S p ∧
      ∀ M ∈ S, Change (eqn M ∘ p) (if M = L then period else 0) := by
  let T := S.erase L
  have ht (M) (hm : M ∈ T) := hs M (Finset.mem_of_mem_erase hm)
  obtain ⟨x,hx,safe⟩ := clean_point (hs L hl) ht (Finset.notMem_erase _ _)
  obtain ⟨D,eD⟩ := chosen (hs L hl)
  obtain ⟨R,_,pos,disk⟩ := tube_radius _ (complement T).isOpen D.v
  let r := R x
  have hr : 0 < r := (pos x).mpr safe
  let p : ℝ → E := fun t => x + turn r t • D.v
  have cp : Continuous p := continuous_const.add ((turn_cont r).smul continuous_const)
  have self (t) : D.q (p t) = turn r t := by
    unfold p
    rw [D.shift,(D.zero x).mpr hx,zero_add]
  have inside (t) : p t ∈ complement S := by
    have i : p t ∈ complement (insert L T) := by
      apply (D.space T _).mpr
      refine ⟨disk x safe _ (turn_norm hr t).le,?_⟩
      rw [self]
      exact norm_pos_iff.mp (by rw [turn_norm hr]; exact hr)
    rwa [show insert L T = S from Finset.insert_erase hl] at i
  refine ⟨p,⟨cp,inside,by simp only [p,turn_close]⟩,?_⟩
  intro M hm
  by_cases eq : M = L
  · subst M
    rw [if_pos rfl,← eD,show D.q ∘ p = turn r from funext self]
    exact turn_change hr
  rw [if_neg eq]
  have hm' : M ∈ T := Finset.mem_erase.mpr ⟨eq,hm⟩
  let a := fun z : ℂ => x + clip r z • D.v
  have ca : Continuous a := by
    have cc : Continuous (clip r) :=
      (continuous_const.div (continuous_const.max continuous_id.norm)
        (fun z => (hr.trans_le (le_max_left r ‖z‖)).ne')).smul continuous_id
    exact continuous_const.add (cc.smul continuous_const)
  obtain ⟨u,cu,eu⟩ := log_all ((eqn_cont M).comp ca)
    (fun z => nonvanishing ht hm' (disk x safe _ (clip_mem hr z)))
  refine ⟨u ∘ turn r,cu.comp (turn_cont r),?_,by simp only [Function.comp_apply,turn_close,sub_self]⟩
  intro t
  change Complex.exp (u (turn r t)) = eqn M (x + turn r t • D.v)
  rw [eu]
  simp only [Function.comp_apply,a,clip_of_le hr (turn_norm hr t).le]

lemma Normal.read {S : Finset Line} {f : E → ℂ} {m : Line → ℤ} (hf : Normal S f m)
    {L : Line} (hl : L ∈ S) {p : ℝ → E} (cp : Circuit S p)
    (hv : ∀ M ∈ S, Change (eqn M ∘ p) (if M = L then period else 0)) :
    Change (f ∘ p) ((m L : ℂ) * period) := by
  have e := hf.change (v := fun M => if M = L then period else 0) cp hv
  simpa only [mul_ite,mul_zero,Finset.sum_ite_eq',if_pos hl] using e

/-- Continuous nonvanishing functions on the complement have unique
integer exponents in the defining equations, modulo exponentials. -/
theorem factorization (S : Finset Line) (hs : ∀ M ∈ S, IsComplexLine M)
    (f : E → ℂ) (cf : ContinuousOn f (complement S)) (nf : ∀ x ∈ complement S, f x ≠ 0) :
    ∃! m, Normal S f m := by
  obtain ⟨m,hm⟩ := normal_exists S hs f cf nf
  refine ⟨m,hm,fun n hn => ?_⟩
  funext L
  by_cases h : L ∈ S
  · obtain ⟨p,cp,hp⟩ := transverse hs h
    have e := (hn.read h cp hp).unique (hm.read h cp hp)
    exact_mod_cast mul_right_cancel₀ period_ne e
  rw [hm.1 L h,hn.1 L h]

/-- A matrix with a right inverse up to a nonzero factor has at
least as many columns as rows. -/
lemma count_rows {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    (R V : A → B → ℂ)
    (test : ∀ i j, (∑ k, R i k * V j k) = if i = j then period else 0) :
    Fintype.card A ≤ Fintype.card B := by
  have ind : LinearIndependent ℂ R := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg j
    have e : g j * period = 0 := by
      calc
        _ = ∑ i, g i * (∑ k, R i k * V j k) := by
          simp only [test,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
        _ = ∑ k, (∑ i, g i • R i) k * V j k := by
          simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum,
            mul_assoc]
          rw [Finset.sum_comm]
        _ = 0 := by rw [hg]; simp
    exact (mul_eq_zero.mp e).resolve_right period_ne
  simpa only [Module.finrank_pi] using ind.fintype_card_le_finrank

/-- Pull the equations and the testing circles back through the given
homeomorphism. The exponents of the pulled-back equations form the
first matrix. Changes along the pulled-back circles form the second. -/
theorem card_le {S T : Finset Line} (hs : ∀ M ∈ S, IsComplexLine M)
    (ht : ∀ M ∈ T, IsComplexLine M) (e : complement S ≃ₜ complement T) :
    T.card ≤ S.card := by
  let F : T → complement S → ℂ := fun i x => eqn i.val (e x).val
  let f : T → E → ℂ := fun i => raw (s := (complement S : Set E)) (F i)
  have cf (i : T) : ContinuousOn (f i) (complement S) :=
    raw_cont ((eqn_cont i.val).comp (continuous_subtype_val.comp e.continuous))
  have nf (i : T) (x : E) (hx : x ∈ complement S) : f i x ≠ 0 := by
    unfold f
    rw [raw_val (F i) x hx]
    exact nonvanishing ht i.property (e ⟨x,hx⟩).property
  choose m hm using fun i => normal_exists S hs (f i) (cf i) (nf i)
  have test (j : T) :
      ∃ v : Line → ℂ, ∀ i : T,
        (∑ L ∈ S, (m i L : ℂ)*v L) = if i = j then period else 0 := by
    obtain ⟨p,cp,hp⟩ := transverse ht j.property
    let P : ℝ → complement T := fun t => ⟨p t,cp.mem t⟩
    let a : ℝ → E := fun t => (e.symm (P t)).val
    have ca : Circuit S a := by
      have cP : Continuous P := cp.cont.subtype_mk _
      have h : P (2*Real.pi) = P 0 := Subtype.ext cp.close
      exact ⟨continuous_subtype_val.comp (e.symm.continuous.comp cP),
        fun t => (e.symm (P t)).property, by simp only [a,h]⟩
    obtain ⟨v,hv⟩ := changes hs ca
    refine ⟨v,fun i => ?_⟩
    have key : f i ∘ a = eqn i.val ∘ p := by
      funext t
      change raw (F i) (a t) = eqn i.val (p t)
      rw [raw_val (F i) (a t) (ca.mem t)]
      change eqn i.val (e (e.symm (P t))).val = _
      rw [e.apply_symm_apply]
    have z := (hm i).change ca hv
    rw [key] at z
    have eq := z.unique (hp i.val i.property)
    simpa only [Subtype.val_inj] using eq
  choose v hv using test
  have h := count_rows (A := T) (B := S) (fun i k => m i k.val)
    (fun j k => v j k.val) (by
      intro i j
      rw [Finset.univ_eq_attach]
      exact (Finset.sum_attach S (fun L => (m i L : ℂ)*v j L)).trans (hv j i))
  simpa using h

theorem card_eq {S T : Finset Line} (hs : ∀ M ∈ S, IsComplexLine M)
    (ht : ∀ M ∈ T, IsComplexLine M) (e : complement S ≃ₜ complement T) :
    S.card = T.card :=
  le_antisymm (card_le ht hs e.symm) (card_le hs ht e)

end
end OMA.LineCount

theorem OMA.solution : OMA.R_mo_225759_R1_H1_R1.H1 := by
  rintro S T _ lt hs ht ⟨e⟩
  exact lt.ne (OMA.LineCount.card_eq hs ht e)

