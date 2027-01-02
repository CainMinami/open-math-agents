import OMAStatements.S_mo_294627_c2

open Filter Topology Real
namespace OMA.S_mo_294627_c2

private abbrev Ray := {p : ℤ × ℤ // Int.gcd p.1 p.2 = 1}

private def point (z : Ray × ℕ) : ℤ × ℤ :=
  (((z.2 : ℤ) + 1) * z.1.val.1, ((z.2 : ℤ) + 1) * z.1.val.2)

private lemma conv {x : ℝ} (hx : 0 < x) :
    Summable (fun p : ℤ × ℤ => exp (-x * radius p)) := by
  let g (n : ℤ) := exp ((-x / 2) * |(n : ℝ)|)
  have hg : Summable g := by
    have h := summable_geometric_of_lt_one (exp_pos (-x / 2)).le
      (exp_lt_one_iff.mpr (by linarith : -x / 2 < 0))
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [g, abs_of_nonneg, mul_comm, exp_nat_mul] using h
  have hp : 0 ≤ g := fun n => (exp_pos _).le
  refine Summable.of_nonneg_of_le (fun p => (exp_pos _).le) ?_ (hg.mul_of_nonneg hg hp hp)
  intro p
  dsimp [g, radius]
  rw [← exp_add, exp_le_exp]
  have ha : |(p.1 : ℝ)| ≤ radius p := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have hb : |(p.2 : ℝ)| ≤ radius p := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  unfold radius at ha hb
  nlinarith [mul_le_mul_of_nonneg_left ha hx.le, mul_le_mul_of_nonneg_left hb hx.le]

private lemma gcd_point (z : Ray × ℕ) :
    Int.gcd (point z).1 (point z).2 = z.2 + 1 := by
  simp only [point, Int.gcd_mul_left, z.1.property, ← Nat.cast_succ, Int.natAbs_natCast, mul_one]

private lemma point_inj : Function.Injective point := by
  rintro ⟨p,n⟩ ⟨q,m⟩ h
  have e := gcd_point (p,n)
  rw [h, gcd_point] at e
  have : n = m := Nat.succ.inj e.symm
  subst m
  have hn : (n : ℤ) + 1 ≠ 0 := by omega
  exact Prod.ext (Subtype.ext (Prod.ext (mul_left_cancel₀ hn (congrArg Prod.fst h))
    (mul_left_cancel₀ hn (congrArg Prod.snd h)))) rfl

private lemma covered (p : ℤ × ℤ) (hp : p ≠ (0,0)) : p ∈ Set.range point := by
  let d := Int.gcd p.1 p.2
  have hd : d ≠ 0 := fun h => hp (Prod.ext (Int.gcd_eq_zero_iff.mp h).1
    (Int.gcd_eq_zero_iff.mp h).2)
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left p.1 p.2
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right p.1 p.2
  change p.1 = (d : ℤ) * a at ha
  change p.2 = (d : ℤ) * b at hb
  have hab : Int.gcd a b = 1 := by
    have h : Int.gcd p.1 p.2 = d := rfl
    rw [ha,hb,Int.gcd_mul_left,Int.natAbs_natCast] at h
    exact mul_left_cancel₀ hd (h.trans (mul_one d).symm)
  refine ⟨(⟨(a,b),hab⟩,d-1), ?_⟩
  have he : ((d-1 : ℕ) : ℤ) + 1 = d := by omega
  exact Prod.ext (by simpa only [point,he] using ha.symm)
    (by simpa only [point,he] using hb.symm)

private lemma rad_pos (p : Ray) : 0 < radius p.val := by
  have h := p.property
  by_cases ha : p.val.1 = 0
  · have hb : p.val.2 ≠ 0 := by intro hb; simp [ha,hb] at h
    unfold radius
    positivity
  · unfold radius
    positivity

private lemma scale (p : Ray) (n : ℕ) :
    radius (point (p,n)) = ((n : ℝ) + 1) * radius p.val := by
  simp only [point, radius, Int.cast_mul, Int.cast_add, Int.cast_natCast,
    Int.cast_one, mul_pow, ← mul_add]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

private noncomputable def G (x : ℝ) (p : Ray) :=
  exp (-x * radius p.val) * (1 - exp (-x * radius p.val))⁻¹

private lemma rays {x : ℝ} (hx : 0 < x) : HasSum (G x) (S x - 1) := by
  let f (p : ℤ × ℤ) := exp (-x * radius p) - if p = (0,0) then 1 else 0
  have hf : HasSum f (S x - 1) :=
    (conv hx).hasSum.sub (hasSum_ite_eq (0,0) (1 : ℝ))
  have h : HasSum (f ∘ point) (S x - 1) := by
    apply (point_inj.hasSum_iff _).mpr hf
    intro p hp
    have he : p = (0,0) := Classical.byContradiction fun hn => hp (covered p hn)
    simp [f, he, radius]
  apply h.prod_fiberwise
  intro p
  have hr := rad_pos p
  have ht : exp (-x * radius p.val) < 1 :=
    exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hx) hr)
  apply ((hasSum_geometric_of_lt_one (exp_pos _).le ht).mul_left
    (exp (-x * radius p.val))).congr_fun
  intro n
  have hn : point (p,n) ≠ (0,0) := by
    intro he
    have hg := gcd_point (p,n)
    simp [he] at hg
  simp only [Function.comp_apply, f, if_neg hn, sub_zero, scale, ← exp_nat_mul, ← exp_add]
  congr 1
  ring

private noncomputable def w (x : ℝ) (p : Ray) :=
  exp (-x * radius p.val) / (1 + exp (-x * radius p.val))

private noncomputable def F (x : ℝ) := ∑' p, w x p

private lemma identity {x : ℝ} (hx : 0 < x) :
    HasSum (w x) (S x - 1 - 2 * (S (2*x) - 1)) := by
  apply ((rays hx).sub ((rays (show 0 < 2*x by positivity)).mul_left 2)).congr_fun
  intro p
  simp only [w, G, show -(2*x) * radius p.val = -x * radius p.val + -x * radius p.val by ring,
    exp_add]
  have ht : exp (-x * radius p.val) < 1 :=
    exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hx) (rad_pos p))
  have hpos := exp_pos (-x * radius p.val)
  generalize exp (-x * radius p.val) = q at *
  have hq : 0 < q := hpos
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 < 1 - q * q := by nlinarith
  have h3 : 1 - q ^ 2 ≠ 0 := by nlinarith
  field_simp [h3]
  ring

private lemma dec (p : Ray) : StrictAnti (fun x => w x p) := by
  intro x y h
  have he := exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg h) (rad_pos p))
  dsimp [w]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  linarith

private def east : Ray := ⟨(1,0), by decide⟩
private def west : Ray := ⟨(-1,0), by decide⟩
private def north : Ray := ⟨(0,1), by decide⟩
private def south : Ray := ⟨(0,-1), by decide⟩

private lemma lower : 1 ≤ F (log 3) := by
  have hx : 0 < log 3 := Real.log_pos (by norm_num)
  let s : Finset Ray := {east,west,north,south}
  refine le_trans ?_ ((identity hx).summable.sum_le_tsum s
    (fun i _ => by unfold w; positivity))
  have he : east ∉ ({west,north,south} : Finset Ray) := by decide
  have hw : west ∉ ({north,south} : Finset Ray) := by decide
  have hn : north ∉ ({south} : Finset Ray) := by decide
  unfold s
  rw [Finset.sum_insert he, Finset.sum_insert hw, Finset.sum_insert hn, Finset.sum_singleton]
  norm_num [w, east, west, north, south, radius, exp_neg, Real.exp_log]

private lemma bound {a x : ℝ} (h : a ≤ x) (p : Ray) : ‖w x p‖ ≤ w a p := by
  rw [Real.norm_of_nonneg (show 0 ≤ w x p by unfold w; positivity)]
  exact (dec p).antitone h

private lemma tend_zero : Tendsto F atTop (𝓝 0) := by
  have ht : Tendsto F atTop (𝓝 (∑' _p : Ray, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (f := w) (g := fun _ => 0)
      (identity (show (0 : ℝ) < 1 by norm_num)).summable ?_ ?_
    · intro p
      have he : Tendsto (fun x : ℝ => exp (-x * radius p.val)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, id_eq, neg_mul] using
          (Real.tendsto_exp_neg_atTop_nhds_zero.comp
            (tendsto_id.atTop_mul_const (rad_pos p)))
      simpa [w, Pi.div_def] using! he.div (tendsto_const_nhds.add he) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact bound hx
  simpa using ht

private lemma exists_root : ∃ x : ℝ, 0 < x ∧ F x = 1 := by
  have ha : 0 < log 3 := log_pos (by norm_num)
  obtain ⟨b,hb,hf⟩ := ((eventually_ge_atTop (log 3)).and
    (tend_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))).exists
  have hc : ContinuousOn F (Set.Icc (log 3) b) := by
    refine continuousOn_tsum (f := fun p x => w x p) ?_ (identity ha).summable
      (fun p x hx => bound hx.1 p)
    intro p
    unfold w
    exact Continuous.continuousOn (by fun_prop (disch := intro x; positivity))
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hb hc (show (1 : ℝ) ∈ Set.Icc (F b)
    (F (log 3)) from ⟨le_of_lt hf,lower⟩)
  exact ⟨x, ha.trans_le hx.1, he⟩

private lemma root_iff {x : ℝ} (hx : 0 < x) : 2 * S (2*x) = S x ↔ F x = 1 := by
  have h : F x = S x - 1 - 2 * (S (2*x) - 1) := (identity hx).tsum_eq
  constructor <;> intro he <;> linarith

private lemma strict : StrictAntiOn F (Set.Ioi 0) := by
  intro x hx y hy h
  exact Summable.tsum_lt_tsum (fun p => ((dec p) h).le) ((dec east) h)
    (identity hy).summable (identity hx).summable

end OMA.S_mo_294627_c2

open OMA.S_mo_294627_c2

theorem OMA.solution : type_of% @OMA.S_mo_294627_c2.main := by
  refine ⟨fun _ hx => conv hx, ?_, ?_⟩
  · intro x hx
    rw [show 1 + S x - 2 * S (2*x) = S x - 1 - 2 * (S (2*x) - 1) by ring]
    apply (identity hx).congr_fun
    intro p
    unfold w
    rw [neg_mul, exp_neg]
    field_simp
    ring
  · obtain ⟨x,hx,he⟩ := exists_root
    refine ⟨x, ⟨hx, (root_iff hx).mpr he⟩, ?_⟩
    rintro y ⟨hy,ey⟩
    exact strict.injOn hy hx (((root_iff hy).mp ey).trans he.symm)
