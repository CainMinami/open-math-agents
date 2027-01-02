import OMAStatements.S_mo_232048_c2

open OMA.S_mo_232048_c2
open MvPowerSeries

namespace ArtinComparison

noncomputable section

private lemma graph_ok {ι : Type} [Finite ι] {y : ι → Series}
    (hy : ∀ i, PowerSeries.constantCoeff (y i) = 0) :
    MvPowerSeries.HasSubst (graph y) := by
  apply hasSubst_of_constantCoeff_zero
  rintro (_ | i)
  · exact PowerSeries.constantCoeff_X
  · exact hy i

/- 尖点的二阶项迫使两个非单位因子的线性项均与 y₁ 成比例，
   这与 y₂ 方向上非零的三阶导数矛盾。 -/
private lemma cusp_irreducible : Irreducible (cusp ()) := by
  constructor
  · simp [isUnit_iff_constantCoeff, cusp]
  intro a b h
  by_contra! hnu
  have ha : constantCoeff a = 0 := by
    simpa [isUnit_iff_constantCoeff] using hnu.1
  have hb : constantCoeff b = 0 := by
    simpa [isUnit_iff_constantCoeff] using hnu.2
  let D := pderiv (σ := Option Bool) ℂ (some false)
  let E := pderiv (σ := Option Bool) ℂ (some true)
  have xx := congrArg (fun f => constantCoeff (D (D f))) h
  have xy := congrArg (fun f => constantCoeff (D (E f))) h
  have yy := congrArg (fun f => constantCoeff (E (E f))) h
  have yyy := congrArg (fun f => constantCoeff (E (E (E f)))) h
  norm_num [cusp, D, E, pow_succ, Derivation.leibniz, smul_eq_mul, ha, hb] at xx xy yy yyy
  have two : constantCoeff (2 : Equation Bool) = 2 := by
    rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  rw [two] at xx yyy
  grind only

private lemma cusp_singular (i : Option Bool) :
    constantCoeff (pderiv ℂ i (cusp ())) = 0 := by
  simp [cusp]

private lemma cusp_analytic : AnalyticSystem cusp := by
  intro j
  refine ⟨1, zero_lt_one, summable_of_ne_finset_zero
    (s := {Finsupp.single (some false) 2, Finsupp.single (some true) 3}) ?_⟩
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  simp [cusp, coeff_X_pow, hd.1, hd.2]

private lemma cusp_pair (y : Bool → Series) :
    Solves cusp y ↔ ∃ z : Series, PowerSeries.constantCoeff z = 0 ∧
      y false = z ^ 3 ∧ y true = z ^ 2 := by
  constructor
  · rintro ⟨hy, he⟩
    have h := he ()
    have hg := graph_ok hy
    rw [cusp, subst_sub hg, subst_pow hg, subst_pow hg, subst_X hg, subst_X hg,
      sub_eq_zero] at h
    change y false ^ 2 = y true ^ 3 at h
    by_cases ht : y true = 0
    · have hf : y false = 0 := by simpa [ht] using h
      exact ⟨0, by simp [hf, ht]⟩
    have hd : y true ∣ y false := by
      apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (n := 2) (by decide)).mp
      rw [h]
      exact pow_dvd_pow _ (by decide)
    obtain ⟨z, hz⟩ := hd
    have ht' : y true = z ^ 2 := by
      rw [hz, mul_pow, pow_succ (y true) 2] at h
      exact (mul_left_cancel₀ (pow_ne_zero 2 ht) h).symm
    refine ⟨z, ?_, ?_, ht'⟩
    · simpa [ht'] using hy true
    · rw [hz, ht', pow_succ z 2]
  · rintro ⟨z, hz, hf, ht⟩
    have hy : ∀ i, PowerSeries.constantCoeff (y i) = 0 := by
      intro i
      cases i <;> simp [hf, ht, hz]
    refine ⟨hy, fun j => ?_⟩
    have hg := graph_ok hy
    rw [cusp, subst_sub hg, subst_pow hg, subst_pow hg, subst_X hg, subst_X hg,
      sub_eq_zero]
    change y false ^ 2 = y true ^ 3
    rw [hf, ht, ← pow_mul, ← pow_mul]

private lemma polynomial_converges (p : Polynomial ℂ) : Converges (p : Series) := by
  refine ⟨1, zero_lt_one, summable_of_ne_finset_zero
    (s := Finset.range (p.natDegree + 1)) ?_⟩
  intro n hn
  simp only [Finset.mem_range, not_lt] at hn
  simp [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
    (show p.natDegree < n by omega)]

private lemma cusp_polynomial :
    ApproximableBy cusp (fun s => ∃ p : Polynomial ℂ, (p : Series) = s) := by
  intro y hy c
  obtain ⟨z, hz, hf, ht⟩ := (cusp_pair y).mp hy
  let p := PowerSeries.trunc c z
  have hp : PowerSeries.constantCoeff (p : Series) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      PowerSeries.coeff_trunc, PowerSeries.coeff_zero_eq_constantCoeff_apply, hz]
    simp
  refine ⟨(fun b => if b then (p : Series) ^ 2 else (p : Series) ^ 3),
    (cusp_pair _).mpr ⟨p, hp, rfl, rfl⟩, ?_, ?_⟩
  · intro i
    cases i
    · exact ⟨p ^ 3, by simp⟩
    · exact ⟨p ^ 2, by simp⟩
  · intro i
    cases i <;> simp [hf, ht, p]

private lemma cusp_artin : ArtinApproximation cusp := by
  intro y hy c
  obtain ⟨u, hu, hp, he⟩ := cusp_polynomial y hy c
  refine ⟨u, hu, fun i => ?_, he⟩
  obtain ⟨p, h⟩ := hp i
  rw [← h]
  exact polynomial_converges p

/- 取 z 的正次系数为 n^n。由于卷积中没有抵消，z² 的第 n+1 项系数
   至少为 n^n，在任何正半径处相应的级数项都不趋于零。 -/
private def fast : PowerSeries ℕ :=
  PowerSeries.mk (fun n => if n = 0 then 0 else n ^ n)

private lemma fast_bound (n : ℕ) (hn : n ≠ 0) :
    n ^ n ≤ PowerSeries.coeff (n + 1) (fast ^ 2) := by
  rw [sq, PowerSeries.coeff_mul]
  have h : (n, 1) ∈ Finset.HasAntidiagonal.antidiagonal (n + 1) := by simp
  calc
    _ = PowerSeries.coeff n fast * PowerSeries.coeff 1 fast := by
      simp [fast, hn]
    _ ≤ _ := Finset.single_le_sum
      (f := fun p : ℕ × ℕ => PowerSeries.coeff p.1 fast * PowerSeries.coeff p.2 fast)
      (fun _ _ => Nat.zero_le _) h

private lemma cusp_divergent : ∃ y, Solves cusp y ∧ ¬ Converges (y true) := by
  let z := PowerSeries.map (Nat.castRingHom ℂ) fast
  have hz : PowerSeries.constantCoeff z = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [z, fast]
  refine ⟨(fun b => if b then z ^ 2 else z ^ 3), (cusp_pair _).mpr ⟨z, hz, rfl, rfl⟩, ?_⟩
  change ¬ Converges (z ^ 2)
  rintro ⟨r, hr, hs⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hs.tendsto_atTop_zero.eventually_lt_const hr)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / r)
  let n := M + N + 1
  have hn : n ≠ 0 := Nat.succ_ne_zero _
  have hnr : 1 ≤ (n : ℝ) * r := by
    apply (div_le_iff₀ hr).mp
    exact hM.le.trans (Nat.cast_le.mpr (by dsimp [n]; omega))
  have hc : (n : ℝ) ^ n ≤ ‖PowerSeries.coeff (n + 1) (z ^ 2)‖ := by
    unfold z
    rw [← map_pow, PowerSeries.coeff_map]
    have hcast (k : ℕ) : ‖Nat.castRingHom ℂ k‖ = (k : ℝ) := Complex.norm_natCast k
    rw [hcast]
    exact_mod_cast fast_bound n hn
  apply (not_le_of_gt (hN (n + 1) (by dsimp [n]; omega)))
  calc
    r = 1 * r := (one_mul r).symm
    _ ≤ ((n : ℝ) * r) ^ n * r :=
      mul_le_mul_of_nonneg_right (one_le_pow₀ hnr) hr.le
    _ = (n : ℝ) ^ n * r ^ (n + 1) := by rw [mul_pow, mul_assoc, pow_succ r n]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (pow_nonneg hr.le _)

/- 单未知量的情形。将 ℂ[[x]] 嵌入 ℂ[[x,Y]]，再作保持 x 不变的代换。 -/
private def base (_ : Unit) : Equation Unit := X none

private def embedX (s : Series) : Equation Unit := subst base s

private def putY (p : Equation Unit) : Option Unit → Equation Unit
  | none => X none
  | some _ => p

private lemma base_ok : HasSubst base :=
  hasSubst_of_constantCoeff_zero (by simp [base])

private lemma embed_zero {s : Series} (hs : PowerSeries.constantCoeff s = 0) :
    constantCoeff (embedX s) = 0 :=
  constantCoeff_subst_eq_zero base_ok (by simp [base]) hs

private lemma put_ok {p : Equation Unit} (hp : constantCoeff p = 0) :
    HasSubst (putY p) := by
  apply hasSubst_of_constantCoeff_zero
  rintro (_ | i) <;> simp [putY, hp]

private lemma put_embed {p : Equation Unit} (hp : HasSubst (putY p)) (s : Series) :
    subst (putY p) (embedX s) = embedX s := by
  unfold embedX
  rw [subst_comp_subst_apply base_ok hp]
  simp only [base, subst_X hp, putY]
  rfl

private lemma graph_embed {y : Unit → Series} (hy : HasSubst (graph y)) (s : Series) :
    subst (graph y) (embedX s) = s := by
  rw [embedX, subst_comp_subst_apply base_ok hy]
  have eq : (fun i => subst (graph y) (base i)) = (X : Unit → MvPowerSeries Unit ℂ) := by
    funext i
    rw [base, subst_X hy]
    rfl
  rw [eq, subst_self, id_eq]

/- 置 Y = 0 恰好保留 Y 次数为零的系数。 -/
private lemma cut_dvd (f : Equation Unit) (h : subst (putY 0) f = 0) :
    X (some ()) ∣ f := by
  apply X_dvd_iff.mpr
  intro d hd
  have keep (e : Option Unit →₀ ℕ) (he : e (some ()) = 0) :
      e.prod (fun i k => putY 0 i ^ k) = monomial e (1 : ℂ) := by
    rw [monomial_one_eq]
    apply Finsupp.prod_congr
    rintro (_ | i) hi
    · rfl
    · exact ((Finsupp.mem_support_iff.mp hi) he).elim
  have e : coeff d (subst (putY 0) f) = coeff d f := by
    rw [coeff_subst (put_ok (map_zero _))]
    rw [finsum_eq_single _ d]
    · rw [keep d hd, coeff_monomial_same, smul_eq_mul, mul_one]
    · intro e he
      by_cases he0 : e (some ()) = 0
      · rw [keep e he0, coeff_monomial_ne (Ne.symm he), smul_zero]
      · have hp : e.prod (fun i k => putY 0 i ^ k) = 0 := by
          apply Finset.prod_eq_zero (i := some ()) (Finsupp.mem_support_iff.mpr he0)
          exact zero_pow he0
        rw [hp, map_zero, smul_zero]
  rw [← e, h, map_zero]

/- 对根 s(x)，先把 Y 换成 Y+s(x)，提取 Y 后再作逆变换。 -/
private lemma graph_dvd (f : Equation Unit) (y : Unit → Series)
    (hy : ∀ i, PowerSeries.constantCoeff (y i) = 0) (hf : subst (graph y) f = 0) :
    (X (some ()) - embedX (y ())) ∣ f := by
  let s := embedX (y ())
  have hs : constantCoeff s = 0 := embed_zero (hy ())
  let plus := putY (X (some ()) + s)
  let minus := putY (X (some ()) - s)
  have hp : HasSubst plus := put_ok (by simp [hs])
  have hm : HasSubst minus := put_ok (by simp [hs])
  have hz : HasSubst (putY 0) := put_ok (map_zero _)
  have hcut : subst (putY 0) (subst plus f) = 0 := by
    rw [subst_comp_subst_apply hp hz]
    have eq : (fun i => subst (putY 0) (plus i)) =
        (fun i => subst base (graph y i)) := by
      funext i
      cases i with
      | none =>
        change subst (putY 0) (X none : Equation Unit) =
          subst base (X () : MvPowerSeries Unit ℂ)
        rw [subst_X hz, subst_X base_ok]
        rfl
      | some u =>
        change subst (putY 0) (X (some ()) + embedX (y ())) = embedX (y ())
        rw [subst_add hz, subst_X hz, put_embed hz]
        exact zero_add _
    rw [eq, ← subst_comp_subst_apply (graph_ok hy) base_ok, hf,
      ← substAlgHom_apply base_ok, map_zero]
  have inv : subst minus (subst plus f) = f := by
    rw [subst_comp_subst_apply hp hm]
    have eq : (fun i => subst minus (plus i)) = (X : Option Unit → Equation Unit) := by
      funext i
      cases i with
      | none =>
        change subst minus (X none : Equation Unit) = X none
        rw [subst_X hm]
        rfl
      | some u =>
        change subst minus (X (some ()) + embedX (y ())) = X (some ())
        rw [subst_add hm, subst_X hm, put_embed hm]
        exact sub_add_cancel _ _
    rw [eq, subst_self, id_eq]
  obtain ⟨q, hq⟩ := cut_dvd _ hcut
  rw [hq, subst_mul hm, subst_X hm] at inv
  exact ⟨subst minus q, inv.symm⟩

private lemma embed_deriv (s : Series) :
    constantCoeff (pderiv ℂ (some ()) (embedX s)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, zero_add]
  have hc : coeff (Finsupp.single (some ()) 1) (embedX s) = 0 := by
    change coeff (Finsupp.single (some ()) 1)
      (PowerSeries.subst (X none : Equation Unit) s) = 0
    rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.X none)]
    apply finsum_eq_zero_of_forall_eq_zero
    intro n
    have h : Finsupp.single (some ()) (1 : ℕ) ≠ Finsupp.single none n := by
      intro he
      have := DFunLike.congr_fun he (some ())
      simp at this
    rw [coeff_X_pow, if_neg h, smul_zero]
  rw [hc, zero_mul]

/- 不可约时商必为单位，所以方程在 Y 方向的一阶导数不为零。 -/
private lemma scalar_regular (f : Equation Unit) (hf : Irreducible f)
    (h : ∃ y, Solves (fun _ : Unit => f) y) :
    constantCoeff (pderiv ℂ (some ()) f) ≠ 0 := by
  obtain ⟨y, hy, he⟩ := h
  obtain ⟨q, hq⟩ := graph_dvd f y hy (he ())
  have hu : IsUnit q := (hf.isUnit_or_isUnit hq).resolve_left (by
    simp [isUnit_iff_constantCoeff, embed_zero (hy ())])
  rw [hq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  simpa [embed_zero (hy ()), embed_deriv] using (isUnit_iff_constantCoeff.mp hu).ne_zero

private def roots (f : Equation Unit) : Set (Unit → Series) :=
  {y | (∀ i, PowerSeries.constantCoeff (y i) = 0) ∧ subst (graph y) f = 0}

/- 每次去掉一个因子 Y − s(x)，其余各根都是商的根。非零幂级数无法如此无限分解。 -/
private lemma finite_roots (f : Equation Unit) (hf : f ≠ 0) : (roots f).Finite := by
  classical
  let _ : IsDomain (Equation Unit) := NoZeroDivisors.to_isDomain _
  have wf : WellFounded (DvdNotUnit (α := Equation Unit)) := wellFounded_dvdNotUnit
  induction f using wf.induction with
  | h f ih =>
    rcases (roots f).eq_empty_or_nonempty with he | ⟨y, hy, he⟩
    · rw [he]
      exact Set.finite_empty
    obtain ⟨q, hq⟩ := graph_dvd f y hy he
    have hne : q ≠ 0 := by
      intro e
      exact hf (by rw [hq, e, mul_zero])
    have hd : DvdNotUnit q f := by
      refine ⟨hne, X (some ()) - embedX (y ()), ?_, hq.trans (mul_comm _ _)⟩
      simp [isUnit_iff_constantCoeff, embed_zero (hy ())]
    apply ((ih q hd hne).insert y).subset
    rintro z ⟨hz, ez⟩
    have hzg := graph_ok hz
    rw [hq, subst_mul hzg, subst_sub hzg, subst_X hzg, graph_embed hzg] at ez
    rcases mul_eq_zero.mp ez with e | e
    · have e' : z = y := funext fun _ => sub_eq_zero.mp e
      exact Set.mem_insert_iff.mpr (Or.inl e')
    · exact Set.mem_insert_iff.mpr (Or.inr ⟨hz, e⟩)

open Filter

/- 有限个解可以用同一次截断区分。这里允许任意多个未知量。 -/
private lemma finite_artin {ι κ : Type} (F : κ → Equation ι)
    (hfin : {y | Solves F y}.Finite) :
    ArtinApproximation F ↔ ∀ y, Solves F y → ∀ i, Converges (y i) := by
  constructor
  · intro h y hy
    have sep : ∀ᶠ c : ℕ in atTop, ∀ z ∈ {u | Solves F u},
        (∀ i, PowerSeries.trunc c (z i) = PowerSeries.trunc c (y i)) → z = y := by
      apply hfin.eventually_all.mpr
      intro z _
      by_cases hzy : z = y
      · exact Eventually.of_forall fun _ _ => hzy
      have hdiff : ∃ i n, PowerSeries.coeff n (z i) ≠ PowerSeries.coeff n (y i) := by
        by_contra! hz
        exact hzy (funext fun i => PowerSeries.ext (hz i))
      obtain ⟨i, n, hn⟩ := hdiff
      filter_upwards [eventually_gt_atTop n] with c hc he
      have hc' := congrArg (fun p : Polynomial ℂ => p.coeff n) (he i)
      simp only [PowerSeries.coeff_trunc, if_pos hc] at hc'
      exact (hn hc').elim
    obtain ⟨c, hc⟩ := sep.exists
    obtain ⟨z, hz, hzconv, he⟩ := h y hy c
    rw [← hc z hz he]
    exact hzconv
  · intro h y hy c
    exact ⟨y, hy, h y hy, fun _ => rfl⟩

end

end ArtinComparison

open ArtinComparison

theorem OMA.solution : type_of% @OMA.S_mo_232048_c2.main := by
  refine ⟨?_, scalar_regular, cusp_analytic, cusp_irreducible, cusp_singular, cusp_pair,
    cusp_divergent, cusp_artin, cusp_polynomial⟩
  intro m F _ h
  obtain ⟨j, hj⟩ := h
  have hfin : {y | Solves F y}.Finite :=
    (finite_roots (F j) hj).subset (fun _ hy => ⟨hy.1, hy.2 j⟩)
  exact ⟨hfin, finite_artin F hfin⟩

