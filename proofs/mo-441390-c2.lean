import OMAStatements.S_mo_441390_c2

open OMA.S_mo_441390_c2 Matrix
namespace TraceRigidity

variable {Γ : Type} [Group Γ] {A B : Γ → Mat}

private lemma adj_formula (X : Mat) : X.adjugate = X.trace • (1 : Mat) - X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]

private lemma inverse_left (h : FaithfulPSL A) (x : Γ) :
    (A x).adjugate * A x = 1 := by
  rw [Matrix.adjugate_mul, h.special, one_smul]

private lemma inverse_right (h : FaithfulPSL A) (x : Γ) :
    A x * (A x).adjugate = 1 := by
  rw [Matrix.mul_adjugate, h.special, one_smul]

private lemma trace_pos (hΓ : ∀ x : Γ, x * x = 1 → x = 1)
    (h : FaithfulPSL A) (x : Γ) : 0 < (A x).trace := by
  refine lt_of_le_of_ne (h.normalized x) fun hz => ?_
  have e := inverse_right h x
  rw [adj_formula, ← hz, zero_smul, zero_sub, mul_neg] at e
  have ex : x * x = 1 := by
    apply h.faithful
    rw [h.identity]
    rcases h.product x x with p | p
    · right
      rw [← p, ← e, neg_neg]
    · left
      rwa [p, neg_neg] at e
  rw [hΓ x ex, h.identity, Matrix.trace_one, Fintype.card_fin] at hz
  norm_num at hz

private lemma sq_product (h : FaithfulPSL A) (x y : Γ) :
    (A x * A y).trace ^ 2 = (A (x * y)).trace ^ 2 := by
  rcases h.product x y with p | p <;> simp [p]

private lemma sq_difference (h : FaithfulPSL A) (x y : Γ) :
    ((A x).trace * (A y).trace - (A x * A y).trace) ^ 2 =
      (A (x * y⁻¹)).trace ^ 2 := by
  have he : (A x).trace * (A y).trace - (A x * A y).trace =
      (A x * (A y).adjugate).trace := by
    rw [adj_formula, mul_sub, Matrix.mul_smul, mul_one, trace_sub, trace_smul,
      smul_eq_mul, mul_comm]
  rw [he, ← sq_product h]
  have hi := h.product y y⁻¹
  rw [mul_inv_cancel, h.identity] at hi
  have he' : A y⁻¹ = (A y).adjugate ∨ A y⁻¹ = -(A y).adjugate := by
    rcases hi with hi | hi
    · left
      simpa only [← mul_assoc, inverse_left h, one_mul, mul_one] using
        congrArg (fun Z => (A y).adjugate * Z) hi
    · right
      simpa only [← mul_assoc, inverse_left h, one_mul, mul_neg, mul_one] using
        congrArg (fun Z => (A y).adjugate * Z) hi
  rcases he' with e | e <;> simp [e]

/- Both tr(XY)² and (tr(X)tr(Y) - tr(XY))² are known. -/
private lemma recover (hΓ : ∀ x : Γ, x * x = 1 → x = 1)
    (ha : FaithfulPSL A) (hb : FaithfulPSL B)
    (sq : ∀ x, (A x).trace ^ 2 = (B x).trace ^ 2) :
    ∀ x y, (A x * A y).trace = (B x * B y).trace := by
  have ht (x : Γ) : (A x).trace = (B x).trace := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ (sq x) with e | e
    · exact e
    · linarith [ha.normalized x, hb.normalized x]
  intro x y
  have e := sq_difference ha x y
  rw [sq, ← sq_difference hb, ht, ht] at e
  have f := sq_product ha x y
  rw [sq, ← sq_product hb] at f
  apply mul_left_cancel₀ (mul_pos (trace_pos hΓ hb x) (trace_pos hΓ hb y)).ne'
  linarith only [e, f]

private lemma matched (hΓ : ∀ x : Γ, x * x = 1 → x = 1)
    (ha : FaithfulPSL A) (hb : FaithfulPSL B)
    (ht : ∀ x y, (A x * A y).trace = (B x * B y).trace) (x y : Γ) :
    (A x * A y = A (x*y) ∧ B x * B y = B (x*y)) ∨
    (A x * A y = -A (x*y) ∧ B x * B y = -B (x*y)) := by
  have e := ht x y
  rcases ha.product x y with p | p <;> rcases hb.product x y with q | q
  · exact .inl ⟨p, q⟩
  · rw [p, q, trace_neg] at e
    linarith [trace_pos hΓ ha (x*y), trace_pos hΓ hb (x*y)]
  · rw [p, q, trace_neg] at e
    linarith [trace_pos hΓ ha (x*y), trace_pos hΓ hb (x*y)]
  · exact .inr ⟨p, q⟩

/- The trace pairing separates the image. A nonzero orthogonal X would
force all projective commutators to have lifts fixing X on both sides. -/
private def PM (X Y : Mat) : Prop := X = Y ∨ X = -Y

private lemma PM.symm {X Y : Mat} (h : PM X Y) : PM Y X := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (neg_neg _).symm

private lemma PM.trans {X Y Z : Mat} (h : PM X Y) (k : PM Y Z) : PM X Z := by
  rcases h with rfl | rfl <;> rcases k with rfl | rfl <;> simp [PM]

private lemma PM.mul {U V X Y : Mat} (h : PM U V) (k : PM X Y) :
    PM (U * X) (V * Y) := by
  rcases h with rfl | rfl <;> rcases k with rfl | rfl <;> simp [PM]

private lemma adj_orth {X Y : Mat} (hx : X.trace = 0) (hy : (X * Y).trace = 0) :
    X * Y = Y.adjugate * X := by
  have e := Matrix.adjugate_mul_distrib X Y
  rw [adj_formula (X * Y), hy, zero_smul, zero_sub, adj_formula X, hx,
    zero_smul, zero_sub, mul_neg, neg_inj] at e
  exact e

private lemma fixed_comm (h : FaithfulPSL A) {X : Mat} (hx : X.trace = 0)
    (ho : ∀ x, (X * A x).trace = 0) (x y : Γ) :
    ∃ U : Mat, PM U (A (commWord x y)) ∧ X * U = X ∧ U * X = X := by
  have ht : (X * (A y * A x)).trace = 0 := by
    rcases h.product y x with e | e <;> simp [e, ho]
  have swap : X * (A x * A y) = X * (A y * A x) := by
    calc
      _ = (A x).adjugate * (A y).adjugate * X := by
        rw [← mul_assoc, adj_orth hx (ho x), mul_assoc, adj_orth hx (ho y), mul_assoc]
      _ = _ := by rw [adj_orth hx ht, adjugate_mul_distrib]
  have p : PM (A (commWord x y) * (A y * A x)) (A x * A y) := by
    have q : PM (A (commWord x y) * (A y * A x)) (A (commWord x y * (y*x))) :=
      (PM.mul (Or.inl rfl) (h.product y x)).trans (h.product _ _)
    rw [commWord, inv_mul_cancel_right] at q
    exact q.trans (PM.symm (h.product _ _))
  obtain ⟨U, hu, eu⟩ : ∃ U : Mat, PM U (A (commWord x y)) ∧
      U * (A y * A x) = A x * A y := by
    rcases p with p | p
    · exact ⟨_, Or.inl rfl, p⟩
    · exact ⟨-A (commWord x y), Or.inr rfl, by rw [neg_mul, p, neg_neg]⟩
  have du := congrArg Matrix.det eu
  simp only [det_mul, h.special, mul_one] at du
  have xu : X * U = X := by
    have e : X * U * (A y * A x) = X * (A y * A x) := by
      rw [mul_assoc, eu, swap]
    have r : (A y * A x) * (A y * A x).adjugate = 1 := by
      rw [mul_adjugate, det_mul, h.special, h.special, mul_one, one_smul]
    simpa only [mul_assoc (X * U) (A y * A x), mul_assoc X (A y * A x), r, mul_one] using
      congrArg (fun Z => Z * (A y * A x).adjugate) e
  refine ⟨U, hu, xu, ?_⟩
  have u : U.adjugate * X = X := (adj_orth hx (Y := U) (by rw [xu, hx])).symm.trans xu
  calc
    U * X = U * (U.adjugate * X) := by rw [u]
    _ = X := by rw [← mul_assoc, mul_adjugate, du, one_smul, one_mul]

private lemma annihilate {X U V : Mat} (hx : X.trace = 0) (hn : X ≠ 0)
    (hu : U * X = X) (hv : X * V = X) : (U - 1) * (V - 1) = 0 := by
  obtain ⟨Z, hz⟩ : ∃ Z : Mat, (X * Z).trace ≠ 0 := by
    by_contra! he
    exact hn (Matrix.ext_iff_trace_mul_right.mpr fun Z => by simp [he])
  have e : (X * Z).trace • (1 : Mat) = X * Z - Z.adjugate * X := by
    have f := Matrix.adjugate_mul_distrib X Z
    rw [adj_formula (X * Z), adj_formula X, hx, zero_smul, zero_sub, mul_neg] at f
    rw [sub_eq_iff_eq_add.mp f, add_comm, sub_eq_add_neg]
  have h : (X * Z).trace • ((U - 1) * (V - 1)) = 0 := by
    calc
      _ = (U - 1) * ((X * Z).trace • (1 : Mat)) * (V - 1) := by
        rw [Matrix.mul_smul, mul_one, Matrix.smul_mul]
      _ = 0 := by
        rw [e, mul_sub (U - 1), ← mul_assoc (U - 1) X, sub_mul U, hu, one_mul, sub_self,
          zero_mul, zero_sub, neg_mul, mul_assoc (U - 1), mul_assoc Z.adjugate,
          mul_sub X, hv, mul_one, sub_self, mul_zero, mul_zero, neg_zero]
  exact (smul_eq_zero.mp h).resolve_left hz

private def Rich (Γ : Type) [Group Γ] : Prop :=
  ∃ a b c d : Γ, commWord a b * commWord c d ≠ commWord c d * commWord a b

private lemma separates (hg : Rich Γ) (h : FaithfulPSL A) (X : Mat)
    (ho : ∀ x, (X * A x).trace = 0) : X = 0 := by
  by_contra hn
  have hx : X.trace = 0 := by simpa [h.identity] using ho 1
  obtain ⟨a,b,c,d,ne⟩ := hg
  obtain ⟨U, pu, xu, ux⟩ := fixed_comm h hx ho a b
  obtain ⟨V, pv, xv, vx⟩ := fixed_comm h hx ho c d
  have eq : U * V = V * U := by
    have e := annihilate hx hn ux xv
    have f := annihilate hx hn vx xu
    simp only [sub_mul, mul_sub, one_mul, mul_one] at e f
    exact sub_eq_zero.mp (by linear_combination (norm := abel) e - f)
  apply ne
  apply h.faithful
  have p := (pu.mul pv).trans (h.product _ _)
  rw [eq] at p
  exact p.symm.trans ((pv.mul pu).trans (h.product _ _))

private noncomputable def pairing : Mat →ₗ[ℝ] Module.Dual ℝ Mat :=
  (Matrix.traceLinearMap (Fin 2) ℝ ℝ).compRight ℝ |>.comp (LinearMap.mul ℝ Mat)

private lemma spans (hg : Rich Γ) (h : FaithfulPSL A) :
    Submodule.span ℝ (Set.range A) = ⊤ := by
  have inj : Function.Injective pairing := by
    intro X Y e
    exact Matrix.ext_iff_trace_mul_right.mpr fun Z => DFunLike.congr_fun e Z
  have surj : Function.Surjective pairing :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp inj
  by_contra hn
  obtain ⟨f, hf, ker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  obtain ⟨X, rfl⟩ := surj f
  have e : X = 0 := separates hg h X fun x =>
    LinearMap.mem_ker.mp (ker (Submodule.subset_span (Set.mem_range_self x)))
  exact hf (e ▸ map_zero pairing)

/- Pair X with Y if their trace coordinates relative to A and B agree.
Spanning gives existence and separation gives uniqueness. -/
private def Related (A B : Γ → Mat) (X Y : Mat) : Prop :=
  ∀ g, (X * A g).trace = (Y * B g).trace

private lemma transfer (hg : Rich Γ) (ha : FaithfulPSL A)
    (ht : ∀ x y, (A x * A y).trace = (B x * B y).trace) (X : Mat) :
    ∃ Y, Related A B X Y := by
  have hx : X ∈ Submodule.span ℝ (Set.range A) := by rw [spans hg ha]; trivial
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨g,rfl⟩ := h
    exact ⟨B g, ht g⟩
  | zero => exact ⟨0, fun g => by simp⟩
  | add x y _ _ ih ik =>
    obtain ⟨U,hu⟩ := ih
    obtain ⟨V,hv⟩ := ik
    exact ⟨U+V, fun g => by rw [add_mul, add_mul, trace_add, trace_add, hu g, hv g]⟩
  | smul a x _ ih =>
    obtain ⟨U,hu⟩ := ih
    exact ⟨a • U, fun g => by
      rw [Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul, hu g]⟩

private lemma unique_pair (hg : Rich Γ) (hb : FaithfulPSL B)
    {X Y Z : Mat} (e : Related A B X Y) (f : Related A B X Z) : Y = Z := by
  apply sub_eq_zero.mp
  apply separates hg hb
  intro g
  rw [sub_mul, trace_sub, ← e g, ← f g, sub_self]

private lemma translate (hΓ : ∀ x : Γ, x * x = 1 → x = 1)
    (ha : FaithfulPSL A) (hb : FaithfulPSL B)
    (ht : ∀ x y, (A x * A y).trace = (B x * B y).trace)
    {X Y : Mat} (he : Related A B X Y) (x : Γ) :
    Related A B (A x * X) (B x * Y) := by
  intro g
  rw [mul_assoc, trace_mul_comm (A x), mul_assoc, mul_assoc (B x),
    trace_mul_comm (B x), mul_assoc Y]
  rcases matched hΓ ha hb ht g x with ⟨p,q⟩ | ⟨p,q⟩
  · rw [p,q,he]
  · rw [p,q,mul_neg,mul_neg,trace_neg,trace_neg,he]

private def colUnit (j : Fin 2) : Mat := Matrix.single j 0 1

private lemma col_expand (M : Mat) (j : Fin 2) :
    M * colUnit j = M 0 j • colUnit 0 + M 1 j • colUnit 1 := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [colUnit]

/- Transport the two matrix units in the first column. Evaluating their
images on a common vector gives the columns of the desired intertwiner. -/
private lemma intertwiner (hΓ : ∀ x : Γ, x * x = 1 → x = 1) (hg : Rich Γ)
    (ha : FaithfulPSL A) (hb : FaithfulPSL B)
    (ht : ∀ x y, (A x * A y).trace = (B x * B y).trace) :
    ∃ P : Mat, P ≠ 0 ∧ ∀ x, P * A x = B x * P := by
  choose W hw using fun j => transfer hg ha ht (colUnit j)
  have action (x : Γ) (j : Fin 2) :
      B x * W j = A x 0 j • W 0 + A x 1 j • W 1 := by
    apply unique_pair hg hb (translate hΓ ha hb ht (hw j) x)
    intro g
    rw [col_expand, add_mul, add_mul, trace_add, trace_add]
    simp only [Matrix.smul_mul, trace_smul, hw 0 g, hw 1 g]
  have hn : W 0 ≠ 0 := by
    intro hz
    have e := hw 0 1
    simp [ha.identity, hb.identity, hz, colUnit] at e
  obtain ⟨i,k,hik⟩ : ∃ i k, W 0 i k ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext fun i k => h i k)
  let P : Mat := Matrix.of fun i j => W j i k
  refine ⟨P, fun h => hik (congrArg (fun M : Mat => M i 0) h), ?_⟩
  intro x
  ext r j
  have e := congrArg (fun M : Mat => M r k) (action x j)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul] at e
  simp only [P, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
  rw [e, mul_comm (W 0 r k), mul_comm (W 1 r k)]

private lemma invertible_intertwiner (hg : Rich Γ) (hb : FaithfulPSL B)
    {P : Mat} (hn : P ≠ 0) (hp : ∀ x, P * A x = B x * P) : P.det ≠ 0 := by
  intro hd
  have zero (Z : Mat) : P * Z * P.adjugate = 0 := by
    apply separates hg hb
    intro g
    rw [mul_assoc (P * Z), trace_mul_comm (P * Z), ← mul_assoc, mul_assoc P.adjugate,
      ← hp, ← mul_assoc P.adjugate, adjugate_mul, hd, zero_smul, zero_mul, zero_mul,
      trace_zero]
  obtain ⟨i,k,hik⟩ : ∃ i k, P i k ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext fun i k => h i k)
  have e : P.adjugate = 0 := by
    ext j l
    have f := congrArg (fun M : Mat => M i l) (zero (Matrix.single k j 1))
    simp [Matrix.mul_apply, Matrix.single, ite_and] at f
    exact f.resolve_left hik
  apply hn
  have t := congrArg Matrix.adjugate e
  rw [Matrix.adjugate_adjugate _ (by simp), adj_formula (0 : Mat)] at t
  simpa using t

end TraceRigidity

open TraceRigidity in
theorem OMA.solution : type_of% @OMA.S_mo_441390_c2.main := by
  intro Γ inst hΓ hg A B ha hb sq
  obtain ⟨P, hn, hp⟩ := intertwiner hΓ hg ha hb (recover hΓ ha hb sq)
  exact ⟨P, invertible_intertwiner hg hb hn hp, hp⟩

