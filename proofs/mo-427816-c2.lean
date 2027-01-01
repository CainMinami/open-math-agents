import OMAStatements.S_mo_427816_c2

open OMA.S_mo_427816_c2 Set Filter Topology
open scoped ContDiff

namespace MO427816
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem locality {T : (E → F) → E → G} (h : Op E T)
    {s : Set E} (hs : IsOpen s) : ∀ {f g}, EqOn f g s → EqOn (T f) (T g) s := by
  induction h with
  | mat L => exact fun h _ hx => congrArg L (h hx)
  | partialD v =>
    intro f g h x hx
    apply Filter.EventuallyEq.deriv_eq
    have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    have hm := (hs.preimage hc).mem_nhds (x := (0 : ℝ)) (by simpa using hx)
    exact Filter.eventually_of_mem hm fun _ ht => h ht
  | add _ _ ha hb => exact fun h _ hx => congrArg₂ (· + ·) (ha h hx) (hb h hx)
  | comp _ _ hb ha => exact fun h => hb (ha h)

private theorem criterion : TransferCriterion := by
  intro X U V W _ _ _ _ _ _ _ _ _ _ _ _ A B a r _ S hA hB hc hp
  have hs : IsOpen S := Metric.isOpen_ball
  constructor
  · intro he
    constructor
    · intro u f hu hf lim
      apply (he f hf).mp
      intro x hx
      have t := (lim W B hB {x} (singleton_subset_iff.mpr hx)
        isCompact_singleton).tendsto_at (mem_singleton x)
      exact tendsto_nhds_unique t (tendsto_const_nhds.congr'
        (Eventually.of_forall fun i => ((hc _ (hu i)).2 hx).symm))
    · intro hd f hf hz
      obtain ⟨g, hg, e⟩ := (he f hf).mp hz
      obtain ⟨u, hu, lim⟩ := hd g hg
      refine ⟨fun i => A (u i), fun i => hp.1 _ (hu i), ?_⟩
      intro Z _ _ T hT K hK hcomp
      have t := lim Z (fun w => T (A w)) (.comp hT hA) K hK hcomp
      exact t.congr_right (fun x hx => locality hT hs e (hK hx))
  · intro closed dense f hf
    constructor
    · intro hz
      obtain ⟨p, h, lim⟩ := dense f hf hz
      choose u hu eu using fun i => (hp.2 _ (h i).1).mp (h i).2
      apply closed u f (fun i => (hu i).1.contDiffOn) hf
      rwa [show (fun i => A (u i)) = p from funext eu]
    · rintro ⟨u, hu, e⟩
      exact (locality hB hs e).symm.trans (hc _ hu).2

private def inc (u : ℝ → ℝ) (x : ℝ) := (u x, (0 : ℝ))

private noncomputable def test (f : ℝ → ℝ × ℝ) (x : ℝ) :=
  diff 1 (fun y => (f y).2) x + -(f x).2

private theorem killed (u : ℝ → ℝ) : test (inc u) = 0 := by
  funext x
  simp [test, inc, diff]

private theorem line (f : ℝ → ℝ) (x d : ℝ) (h : HasDerivAt f d x) :
    diff 1 f x = d := by
  have g : HasDerivAt (fun t : ℝ => x + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add x
  have h' : HasDerivAt f d (x + 0) := by simpa
  simpa [diff, Function.comp_def] using (h'.comp 0 g).deriv

private theorem polyKernel (f : ℝ → ℝ × ℝ) (hf : Poly f) (h : test f = 0) :
    ∀ x, (f x).2 = 0 := by
  obtain ⟨p, hp⟩ := hf.2 (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 1
  have e : (fun t => (f t).2) = fun t => p.eval t := by
    funext t
    simpa using (hp t).symm
  have he : Polynomial.derivative p = p := by
    apply Polynomial.funext
    intro x
    have hx := congrFun h x
    change diff 1 (fun t => (f t).2) x + -(f x).2 = 0 at hx
    rw [e, line _ _ _ (p.hasDerivAt x)] at hx
    exact (eq_of_add_neg_eq_zero hx).trans (congrFun e x)
  have hn : p.natDegree = 0 := by
    by_contra hn
    have lt := Polynomial.natDegree_derivative_lt hn
    rw [he] at lt
    exact (lt_irrefl _ lt)
  have hz : p = 0 := by
    calc
      p = Polynomial.derivative p := he.symm
      _ = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.derivative_C]
  intro x
  simpa [hz] using congrFun e x

private theorem exactPoly : PolyExact inc test := by
  constructor
  · intro u hu
    refine ⟨⟨hu.1.prodMk contDiff_const, ?_⟩, killed u⟩
    intro l x v
    exact hu.2 (l.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) x v
  · intro f hf
    constructor
    · intro h
      refine ⟨fun x => (f x).1, ⟨hf.1.fst, ?_⟩, ?_⟩
      · intro l x v
        exact hf.2 (l.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) x v
      · funext x
        exact Prod.ext rfl (polyKernel f hf h x).symm
    · rintro ⟨u, _, rfl⟩
      exact killed u

private theorem negative : ¬ UnconditionalTransfer := by
  intro h
  have ha : Op ℝ inc := Op.mat (ContinuousLinearMap.inl ℝ ℝ ℝ)
  have hb : Op ℝ test :=
    Op.add (Op.comp (Op.partialD 1) (Op.mat (ContinuousLinearMap.snd ℝ ℝ ℝ)))
      (Op.mat (-(ContinuousLinearMap.snd ℝ ℝ ℝ)))
  have hc : ComplexOn inc test (Metric.ball 0 1) := by
    intro u hu
    exact ⟨hu.prodMk contDiffOn_const, fun _ _ => congrFun (killed u) _⟩
  have he := h ℝ ℝ (ℝ × ℝ) ℝ inc test 0 1 zero_lt_one ha hb hc exactPoly
  let f : ℝ → ℝ × ℝ := fun x => (0, Real.exp x)
  have hf : ContDiff ℝ ∞ f := contDiff_const.prodMk Real.contDiff_exp
  have hz : test f = 0 := by
    funext x
    exact (congrArg (· + -Real.exp x) (line Real.exp x _ (Real.hasDerivAt_exp x))).trans
      (add_neg_cancel _)
  obtain ⟨u, _, e⟩ := (he f hf.contDiffOn).mp (fun _ _ => congrFun hz _)
  have bad := congrArg Prod.snd (e (Metric.mem_ball_self zero_lt_one))
  simp [inc, f] at bad

end MO427816

theorem OMA.solution : type_of% @OMA.S_mo_427816_c2.main :=
  ⟨MO427816.negative, MO427816.criterion⟩
