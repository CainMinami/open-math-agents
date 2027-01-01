import OMAStatements.S_mo_484029_c2

namespace OMA.S_mo_484029_c2

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

local instance testTopology (Z : Type) [MetricSpace Z] : TopologicalSpace (QI Z) :=
  coarseTopology Z

private theorem chosen (g : QI X) : (coarseCon X).mk' (rep g) = g.val :=
  Quotient.out_eq (s := (coarseCon X).toSetoid) g.val

private theorem composite (g h : QI X) :
    BoundedDist (rep (g * h)).toFun ((rep g).toFun ∘ (rep h).toFun) := by
  change coarseCon X (rep (g * h)) (rep g * rep h)
  apply (coarseCon X).eq.mp
  change (coarseCon X).mk' _ = (coarseCon X).mk' (_ * _)
  rw [map_mul, chosen, chosen, chosen]
  rfl

private theorem unitRep : BoundedDist (rep (1 : QI X)).toFun id := by
  change coarseCon X (rep 1) 1
  apply (coarseCon X).eq.mp
  exact (chosen 1).trans (map_one (coarseCon X).mk').symm

private def Near (s : Set X) (f g : X → Y) : Prop :=
  ∃ C : ℝ, ∀ x ∈ s, dist (f x) (g x) ≤ C

variable {s : Set X} {f g h : X → Y}

omit [MetricSpace X] in
private theorem Near.symm (a : Near s f g) : Near s g f := by
  obtain ⟨C, H⟩ := a
  exact ⟨C, fun x hx => (dist_comm _ _).trans_le (H x hx)⟩

omit [MetricSpace X] in
private theorem Near.trans (a : Near s f g) (b : Near s g h) : Near s f h := by
  obtain ⟨C, H⟩ := a
  obtain ⟨D, K⟩ := b
  exact ⟨C + D, fun x hx => (dist_triangle _ (g x) _).trans (add_le_add (H x hx) (K x hx))⟩

private theorem restrictBD {a b : X → X} (r : BoundedDist a b) (t : Set X) :
    Near t a b := by
  obtain ⟨C, H⟩ := r
  exact ⟨C, fun x _ => H x⟩

omit [MetricSpace X] in
private theorem post {Z : Type} [MetricSpace Z] {a b : X → Y} (r : Near s a b) (p : Y → Z)
    (hp : ∃ A B : ℝ, 0 ≤ A ∧ ∀ x y, dist (p x) (p y) ≤ A * dist x y + B) :
    Near s (p ∘ a) (p ∘ b) := by
  obtain ⟨C, H⟩ := r
  obtain ⟨A, B, ha, K⟩ := hp
  exact ⟨A * C + B, fun x hx => (K _ _).trans
    (add_le_add (mul_le_mul_of_nonneg_left (H x hx) ha) le_rfl)⟩

omit [MetricSpace X] in
private theorem pre {a b : Y → Y} (q : X → Y) (r : Near (q '' s) a b) :
    Near s (a ∘ q) (b ∘ q) := by
  obtain ⟨C, H⟩ := r
  exact ⟨C, fun x hx => H _ ⟨x, hx, rfl⟩⟩

variable {a b c d : QI X}

private theorem chain (r : CloseOn s a b) (t : CloseOn s b c) : CloseOn s a c :=
  Near.trans (f := (rep a).toFun) (g := (rep b).toFun) (h := (rep c).toFun) (s := s) r t

private theorem same (t : Set X) (u : QI X) : CloseOn t u u :=
  ⟨0, by simp⟩

private theorem basic (hs : s.Countable) (u : QI X) : IsOpen {v | CloseOn s u v} := by
  intro v hv
  exact ⟨s, hs, fun w hw => chain (a := u) (b := v) (c := w) hv hw⟩

private theorem mulClose (r : CloseOn ((rep b).toFun '' s) a c) (t : CloseOn s b d) :
    CloseOn s (a * b) (c * d) := by
  have R : Near ((rep b).toFun '' s) (rep a).toFun (rep c).toFun := r
  have T : Near s (rep b).toFun (rep d).toFun := t
  exact (restrictBD (composite a b) s).trans ((pre (rep b).toFun R).trans
    ((post T (rep c).toFun (rep c).bound).trans (restrictBD (composite c d) s).symm))

private theorem groupTopology (Z : Type) [MetricSpace Z] : IsTopologicalGroup (QI Z) where
  continuous_mul := by
    rw [continuous_def]
    intro U hU
    apply isOpen_prod_iff.mpr
    intro u v huv
    obtain ⟨t, ht, H⟩ := hU (u * v) huv
    exact ⟨_, _, basic (ht.image (rep v).toFun) u, basic ht v,
      same _ _, same _ _, fun ⟨w,z⟩ hwz => H (w * z) (mulClose hwz.1 hwz.2)⟩
  continuous_inv := by
    rw [continuous_def]
    intro U hU u hu
    obtain ⟨t, ht, H⟩ := hU u⁻¹ hu
    refine ⟨_, ht.image (rep u⁻¹).toFun, fun v hv => H v⁻¹ ?_⟩
    have h1 : CloseOn t (u * u⁻¹) (v * u⁻¹) := mulClose hv (same t _)
    rw [mul_inv_cancel] at h1
    have h2 : CloseOn t (v⁻¹ * 1) (v⁻¹ * (v * u⁻¹)) := mulClose (same _ _) h1
    rw [mul_one, inv_mul_cancel_left] at h2
    obtain ⟨C, K⟩ := h2
    exact ⟨C, fun x hx => (dist_comm _ _).trans_le (K x hx)⟩

private theorem separated (Z : Type) [MetricSpace Z] : T2Space (QI Z) := by
  constructor
  intro u v huv
  have bad : ¬ BoundedDist (rep u).toFun (rep v).toFun := by
    intro H
    apply huv
    apply Units.ext
    rw [← chosen u, ← chosen v]
    exact (coarseCon Z).eq.mpr H
  unfold BoundedDist at bad
  push Not at bad
  choose x hx using fun n : ℕ => bad (n : ℝ)
  refine ⟨_, _, basic (Set.countable_range x) u, basic (Set.countable_range x) v,
    same _ _, same _ _, Set.disjoint_left.mpr ?_⟩
  rintro w ⟨C, H⟩ ⟨D, K⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (C + D)
  apply (hx n).not_ge
  exact (dist_triangle_right _ _ ((rep w).toFun (x n))).trans
    ((add_le_add (H _ ⟨n, rfl⟩) (K _ ⟨n, rfl⟩)).trans hn.le)

private theorem natural (F : QI X → QI Y) (hF : Transport F) : Continuous F := by
  obtain ⟨p,q,A,B,hA,hp,H⟩ := hF
  rw [continuous_def]
  intro U hU u hu
  obtain ⟨t, ht, K⟩ := hU (F u) hu
  refine ⟨_, ht.image q, fun v hv => K (F v) ?_⟩
  have r : Near (q '' t) (rep u).toFun (rep v).toFun := hv
  exact (restrictBD (H u) t).trans ((post (pre q r) p ⟨A,B,hA,hp⟩).trans
    (restrictBD (H v) t).symm)


/-- Lines indexed by real numbers, with their origins at mutual distance one. -/
private structure Lines where
  label : ℝ
  coord : ℝ

private noncomputable def lineDist (x y : Lines) : ℝ :=
  if x.label = y.label then |x.coord - y.coord| else |x.coord| + |y.coord| + 1

private noncomputable instance : MetricSpace Lines where
  dist := lineDist
  dist_self x := by simp [lineDist]
  dist_comm x y := by
    unfold lineDist
    by_cases h : x.label = y.label
    · simp only [if_pos h, if_pos h.symm, abs_sub_comm]
    · simp only [if_neg h, if_neg (Ne.symm h), add_comm |x.coord|]
  dist_triangle x y z := by
    unfold lineDist
    have h := abs_sub_le x.coord y.coord z.coord
    have hx := abs_sub_le x.coord y.coord 0
    have hz := abs_sub_le 0 y.coord z.coord
    have hxz := abs_sub_le x.coord 0 z.coord
    simp only [sub_zero, zero_sub, abs_neg] at hx hz hxz
    have hy := abs_nonneg y.coord
    split_ifs <;> first | assumption | linarith | grind
  eq_of_dist_eq_zero := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    change (if i = j then |x - y| else |x| + |y| + 1) = 0 → _
    split_ifs with h
    · simp [h, sub_eq_zero]
    · intro H
      linarith [abs_nonneg x, abs_nonneg y]

private noncomputable def flipLine (i : ℝ) (x : Lines) : Lines :=
  ⟨x.label, if x.label = i then -x.coord else x.coord⟩

private noncomputable def reflection (i : ℝ) : CoarseMap Lines where
  toFun := flipLine i
  bound := by
    refine ⟨1, 0, zero_le_one, fun x y => ?_⟩
    rw [one_mul, add_zero]
    change lineDist (flipLine i x) (flipLine i y) ≤ lineDist x y
    have ha (z : Lines) : |(flipLine i z).coord| = |z.coord| := by
      change |if z.label = i then -z.coord else z.coord| = _
      split <;> simp
    unfold lineDist
    by_cases h : x.label = y.label
    · have he : (flipLine i x).label = (flipLine i y).label := h
      rw [if_pos he, if_pos h]
      change |(if x.label = i then -x.coord else x.coord) -
        (if y.label = i then -y.coord else y.coord)| ≤ _
      rw [h]
      split
      · rw [show -x.coord - -y.coord = -(x.coord - y.coord) by ring, abs_neg]
      · exact le_rfl
    · have hn : (flipLine i x).label ≠ (flipLine i y).label := h
      rw [if_neg hn, if_neg h, ha, ha]

private noncomputable def reflectUnit (i : ℝ) : QI Lines :=
  let r := (coarseCon Lines).mk' (reflection i)
  have hr : r * r = 1 := by
    dsimp only [r]
    rw [← map_mul, ← map_one (coarseCon Lines).mk']
    apply (coarseCon Lines).eq.mpr
    refine ⟨0, fun x => ?_⟩
    change dist (flipLine i (flipLine i x)) x ≤ 0
    have e : flipLine i (flipLine i x) = x := by
      by_cases h : x.label = i
      · subst i
        simp [flipLine]
      · simp [flipLine, h]
    rw [e, dist_self]
  ⟨r, r, hr, hr⟩

private theorem moves (i : ℝ) : reflectUnit i ≠ 1 := by
  intro e
  have E : (coarseCon Lines).mk' (reflection i) = (coarseCon Lines).mk' 1 :=
    (congrArg Units.val e).trans (map_one (coarseCon Lines).mk').symm
  have H : BoundedDist (flipLine i) id := (coarseCon Lines).eq.mp E
  obtain ⟨C, K⟩ := H
  specialize K ⟨i, C + 1⟩
  change lineDist (flipLine i ⟨i, C + 1⟩) ⟨i, C + 1⟩ ≤ C at K
  simp only [lineDist, flipLine, if_true, abs_le] at K
  linarith

private theorem nondiscrete : ¬ DiscreteTopology (QI Lines) := by
  intro hd
  have h := isOpen_discrete ({1} : Set (QI Lines))
  obtain ⟨t,ht,H⟩ := h 1 rfl
  obtain ⟨i, hi⟩ := (Set.ne_univ_iff_exists_notMem (Lines.label '' t)).mp (by
    intro e
    have K := ht.image Lines.label
    rw [e] at K
    exact Set.not_countable_univ K)
  have fix : Near t id (flipLine i) := by
    refine ⟨0, fun x hx => ?_⟩
    have ne : x.label ≠ i := fun e => hi ⟨x,hx,e⟩
    simp [flipLine, ne]
  have R : BoundedDist (rep (reflectUnit i)).toFun (flipLine i) :=
    (coarseCon Lines).eq.mp (show (coarseCon Lines).mk' (rep (reflectUnit i)) =
      (coarseCon Lines).mk' (reflection i) from chosen _)
  exact moves i (H (reflectUnit i) ((restrictBD unitRep t).trans
    (fix.trans (restrictBD R t).symm)))

end OMA.S_mo_484029_c2

open OMA.S_mo_484029_c2

theorem OMA.solution : type_of% @OMA.S_mo_484029_c2.main :=
  ⟨fun X _ => ⟨groupTopology X, separated X⟩, fun _ _ _ _ => natural,
    ⟨Lines, inferInstance, nondiscrete⟩⟩
