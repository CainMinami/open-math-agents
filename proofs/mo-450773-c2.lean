import OMAStatements.S_mo_450773_c2

open OMA.S_mo_450773_c2 Module LinearMap

noncomputable section
namespace RealIsotopy

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/- 带单位元的 Hurwitz 同位代数经常数缩放后也有可乘二次型。
   三个平方关系迫使 i、j、k 与单位元等长，这与 i * j = 3k 矛盾。 -/
private theorem obstruction (m : Law V) (e i j k : V) (he : e ≠ 0)
    (unit : ∀ x, m e x = x ∧ m x e = x)
    (hi : m i i = -e) (hj : m j j = -e) (hk : m k k = -e)
    (hij : m i j = (3 : ℝ) • k) : ¬ FromHurwitz m := by
  rintro ⟨n, ⟨_, B, pos, mul⟩, a, b, c, h⟩
  let Q (x : V) := B (a.symm x) (a.symm x)
  have hQ (x y : V) : Q (m x y) = B (b x) (b x) * B (c y) (c y) := by
    simp only [Q, h, LinearEquiv.symm_apply_apply, mul]
  have prod (x y : V) : Q (m x y) * Q e = Q x * Q y := by
    calc
      _ = Q (m x y) * Q (m e e) := by rw [(unit e).1]
      _ = Q (m x e) * Q (m e y) := by simp only [hQ]; ring
      _ = _ := by rw [(unit x).2, (unit y).1]
  have pe : 0 < Q e := pos _ (by simpa using he)
  have same (x : V) (hx : m x x = -e) : Q x = Q e := by
    have px : 0 < Q x := by
      apply pos
      have nx : x ≠ 0 := by
        rintro rfl
        simp [he] at hx
      simpa using nx
    have t := prod x x
    rw [hx, show Q (-e) = Q e by simp [Q]] at t
    nlinarith
  have t := prod i j
  have scale : Q ((3 : ℝ) • k) = 9 * Q k := by
    simp only [Q, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [hij, scale, same i hi, same j hj, same k hk] at t
  nlinarith

/- 由于 xy 和 yx 等长，改用乘法 2xy - yx 仍无零因子。 -/
private def twist (m : Law V) : Law V := (2 : ℝ) • m - m.flip

private theorem twist_apply (m : Law V) (x y : V) :
    twist m x y = (2 : ℝ) • m x y - m y x := rfl

private theorem twist_div [Nontrivial V] (m : Law V) (Q : V → ℝ)
    (hz : ∀ x, Q x = 0 → x = 0) (hs : ∀ x, Q ((2 : ℝ) • x) = 4 * Q x)
    (hm : ∀ x y, Q (m x y) = Q x * Q y) : Division (twist m) := by
  refine ⟨inferInstance, ?_⟩
  intro x y h
  rw [twist_apply, sub_eq_zero] at h
  have t := congrArg Q h
  rw [hs, hm, hm, mul_comm (Q y)] at t
  exact (mul_eq_zero.mp (show Q x * Q y = 0 by linarith)).imp (hz x) (hz y)

private def quat (x y : Four) : Four :=
  ((x.1.1*y.1.1 - x.1.2*y.1.2 - x.2.1*y.2.1 - x.2.2*y.2.2,
    x.1.1*y.1.2 + x.1.2*y.1.1 + x.2.1*y.2.2 - x.2.2*y.2.1),
   (x.1.1*y.2.1 - x.1.2*y.2.2 + x.2.1*y.1.1 + x.2.2*y.1.2,
    x.1.1*y.2.2 + x.1.2*y.2.1 - x.2.1*y.1.2 + x.2.2*y.1.1))

private def bar (x : Four) : Four := ((x.1.1, -x.1.2), (-x.2.1, -x.2.2))

private def oct (x y : Eight) : Eight :=
  (quat x.1 y.1 - quat (bar y.2) x.2, quat y.2 x.1 + quat x.2 (bar y.1))

private def N4 (x : Four) : ℝ :=
  x.1.1^2 + x.1.2^2 + x.2.1^2 + x.2.2^2

private def N8 (x : Eight) : ℝ := N4 x.1 + N4 x.2

private theorem N4_zero (x : Four) (h : N4 x = 0) : x = 0 := by
  unfold N4 at h
  ext <;> simp <;> nlinarith [sq_nonneg x.1.1, sq_nonneg x.1.2,
    sq_nonneg x.2.1, sq_nonneg x.2.2]

private theorem N8_zero (x : Eight) (h : N8 x = 0) : x = 0 := by
  have hp (y : Four) : 0 ≤ N4 y := by unfold N4; positivity
  unfold N8 at h
  exact Prod.ext (N4_zero x.1 (by linarith [hp x.1, hp x.2]))
    (N4_zero x.2 (by linarith [hp x.1, hp x.2]))

set_option maxHeartbeats 2000000 in
private def H : Law Four := by
  refine LinearMap.mk₂ ℝ quat ?_ ?_ ?_ ?_
  all_goals intros; ext <;> simp [quat] <;> ring

set_option maxHeartbeats 4000000 in
private def O : Law Eight := by
  refine LinearMap.mk₂ ℝ oct ?_ ?_ ?_ ?_
  all_goals intros; ext <;> simp [oct, quat, bar] <;> ring

private theorem happ (x y : Four) : H x y = quat x y := rfl
private theorem oapp (x y : Eight) : O x y = oct x y := rfl

set_option maxHeartbeats 4000000 in
private theorem comp8 (x y : Eight) : N8 (O x y) = N8 x * N8 y := by
  simp [N8, N4, oapp, oct, quat, bar]
  ring

private def oneH : Four := ((1, 0), (0, 0))
private def iH : Four := ((0, 1), (0, 0))
private def jH : Four := ((0, 0), (1, 0))
private def kH : Four := ((0, 0), (0, 1))

set_option maxHeartbeats 2000000 in
theorem four : ∃ m : Law Four, Division m ∧ ¬ FromHurwitz m := by
  refine ⟨twist H, twist_div H N4 N4_zero ?_ ?_, ?_⟩
  · intro x; simp [N4]; ring
  · intro x y; simp [N4, happ, quat]; ring
  · apply obstruction _ oneH iH jH kH
    · simp [oneH]
    · intro x
      constructor <;> ext <;> simp [twist_apply, happ, quat, oneH] <;> ring
    all_goals ext <;> norm_num [twist_apply, happ, quat, oneH, iH, jH, kH]

set_option maxHeartbeats 3000000 in
theorem eight : ∃ m : Law Eight, Division m ∧ ¬ FromHurwitz m := by
  refine ⟨twist O, twist_div O N8 N8_zero ?_ comp8, ?_⟩
  · intro x; simp [N8, N4]; ring
  · apply obstruction _ (oneH, 0) (iH, 0) (jH, 0) (kH, 0)
    · simp [oneH]
    · intro x
      constructor <;> ext <;> simp [twist_apply, oapp, oct, quat, bar, oneH] <;> ring
    all_goals ext <;> norm_num [twist_apply, oapp, oct, quat, bar, oneH, iH, jH, kH]

private theorem bij [FiniteDimensional ℝ V] (f : Module.End ℝ V)
    (h : ∀ x, f x = 0 → x = 0) : Function.Bijective f := by
  have inj : Function.Injective f := by
    intro x y he
    exact sub_eq_zero.mp (h _ (by rw [map_sub, he, sub_self]))
  exact ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩

/- 由 e = m e b 构造以指定向量 e 为单位元的同位代数。 -/
private theorem reduce [FiniteDimensional ℝ V] (m : Law V) (hd : Division m)
    (e : V) (he : e ≠ 0)
    (step : ∀ n : Law V, Division n → (∀ x, n e x = x ∧ n x e = x) → Hurwitz n) :
    FromHurwitz m := by
  let L := LinearEquiv.ofBijective (m e)
    (bij _ fun y hy => (hd.2 e y hy).resolve_left he)
  let b := L.symm e
  have hb : b ≠ 0 := by simpa [b] using he
  let R := LinearEquiv.ofBijective (m.flip b)
    (bij _ fun x hx => (hd.2 x b hx).resolve_right hb)
  have eb : L b = e := L.apply_symm_apply _
  have re : R e = e := eb
  let n : Law V := (R.arrowCongr (L.arrowCongr (LinearEquiv.refl ℝ V))) m
  have hn (x y : V) : n x y = m (R.symm x) (L.symm y) := rfl
  refine ⟨n, step n ⟨hd.1, ?_⟩ ?_, LinearEquiv.refl ℝ V, R, L, ?_⟩
  · intro x y h
    rw [hn] at h
    simpa using hd.2 _ _ h
  · intro x
    constructor
    · rw [hn, show R.symm e = e from R.symm_apply_eq.mpr re.symm]
      exact L.apply_symm_apply _
    · rw [hn]
      exact R.apply_symm_apply _
  · intro x y
    simp [hn]

theorem one (m : Law ℝ) (hd : Division m) : FromHurwitz m := by
  apply reduce m hd 1 one_ne_zero
  intro n _ hu
  have eq (x y : ℝ) : n x y = x * y := by
    calc
      _ = n (x • (1 : ℝ)) y := by simp
      _ = _ := by rw [map_smul, LinearMap.smul_apply, (hu y).1, smul_eq_mul]
  refine ⟨⟨1, hu⟩, LinearMap.mul ℝ ℝ, ?_, ?_⟩
  · intro x hx
    exact mul_self_pos.mpr hx
  · intro x y
    simp [eq]
    ring

private def form (r s : ℝ) : Plane →ₗ[ℝ] Plane →ₗ[ℝ] ℝ := by
  refine LinearMap.mk₂ ℝ (fun x y : Plane =>
    x.1*y.1 + s*x.1*y.2 - r*x.2*y.2) ?_ ?_ ?_ ?_
  all_goals intros; simp; ring

private theorem diag (r s : ℝ) (x : Plane) :
    form r s x x = x.1*x.1 + s*x.1*x.2 - r*x.2*x.2 := rfl

private theorem positive (r s : ℝ) (h : s^2 + 4*r < 0)
    (x : Plane) (hx : x ≠ 0) : 0 < form r s x x := by
  rw [diag]
  by_cases hy : x.2 = 0
  · have hn : x.1 ≠ 0 := fun hh => hx (Prod.ext hh hy)
    simpa [hy] using (mul_self_pos.mpr hn)
  have t := mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero hy)
  nlinarith [sq_nonneg (2*x.1 + s*x.2)]

set_option maxHeartbeats 1000000 in
theorem two (m : Law Plane) (hd : Division m) : FromHurwitz m := by
  let e : Plane := (1, 0)
  let u : Plane := (0, 1)
  apply reduce m hd e (by simp [e])
  intro n hn hu
  let r := (n u u).1
  let s := (n u u).2
  have decomp (x : Plane) : x = x.1 • e + x.2 • u := by ext <;> simp [e, u]
  have table (x y : Plane) :
      n x y = (x.1*y.1 + r*x.2*y.2, x.1*y.2 + x.2*y.1 + s*x.2*y.2) := by
    calc
      _ = n (x.1 • e + x.2 • u) (y.1 • e + y.2 • u) := by
        rw [← decomp, ← decomp]
      _ = _ := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, (hu e).1, (hu u).1, (hu u).2]
        ext <;> simp [r, s, e, u] <;> ring
  have discr : s^2 + 4*r < 0 := by
    by_contra! hh
    let a := (Real.sqrt (s^2 + 4*r) - s)/2
    have root : a*(a+s) = r := by
      unfold a
      nlinarith [Real.sq_sqrt hh]
    have z : n (a, 1) (a+s, -1) = 0 := by
      rw [table]
      ext <;> simp [root]
    simpa using hn.2 _ _ z
  refine ⟨⟨e, hu⟩, form r s, positive r s discr, ?_⟩
  intro x y
  simp only [diag, table]
  ring

section Classification
variable [FiniteDimensional ℝ V]

/- 对像相同的两个线性映射，由秩与零度定理得到核之间的同构，
   再利用两个线性截面将此同构扩张到整个定义域。 -/
private theorem section_exists (f : Law V) (S : Submodule ℝ (Module.End ℝ V))
    (hs : range f = S) : ∃ t : S →ₗ[ℝ] V, ∀ z : S, f (t z) = z.val := by
  subst S
  obtain ⟨t, ht⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  exact ⟨t, fun z => congrArg Subtype.val (LinearMap.congr_fun ht z)⟩

private theorem match_maps (f g : Law V) (h : range f = range g) :
    ∃ b : V ≃ₗ[ℝ] V, ∀ x, f x = g (b x) := by
  have hk : finrank ℝ (ker f) = finrank ℝ (ker g) := by
    have hf := f.finrank_range_add_finrank_ker
    rw [h] at hf
    exact Nat.add_left_cancel (hf.trans g.finrank_range_add_finrank_ker.symm)
  let k := LinearEquiv.ofFinrankEq _ _ hk
  obtain ⟨s, hs⟩ := section_exists f (range f) rfl
  obtain ⟨t, ht⟩ := section_exists g (range f) h.symm
  let d : V →ₗ[ℝ] ker f :=
    (LinearMap.id - s.comp f.rangeRestrict).codRestrict (ker f) (by
      intro x
      change f (x - s (f.rangeRestrict x)) = 0
      rw [map_sub, hs]
      exact sub_self _)
  let u : Module.End ℝ V :=
    (ker g).subtype.comp (k.toLinearMap.comp d) + t.comp f.rangeRestrict
  have spec (x : V) : g (u x) = f x := by
    change g ((k (d x)).val + t (f.rangeRestrict x)) = f x
    rw [map_add, show g (k (d x)).val = 0 from (k (d x)).property, ht, zero_add]
    rfl
  have iu : Function.Bijective u := by
    apply bij
    intro x hx
    have fx : f.rangeRestrict x = 0 := by
      apply Subtype.ext
      change f x = 0
      rw [← spec, hx, map_zero]
    change (k (d x)).val + t (f.rangeRestrict x) = 0 at hx
    rw [fx, map_zero, add_zero] at hx
    have dx : d x = 0 := k.injective (by rw [map_zero]; exact Subtype.ext hx)
    have hh := congrArg Subtype.val dx
    change x - s (f.rangeRestrict x) = 0 at hh
    simpa [fx] using hh
  exact ⟨LinearEquiv.ofBijective u iu, fun x => (spec x).symm⟩

theorem criterion (m n : Law V) :
    Isotopic m n ↔ EquivalentSpaces (range m) (range n) := by
  constructor
  · rintro ⟨a, b, c, h⟩
    refine ⟨c, a.symm, ?_⟩
    have eq : (c.arrowCongr a.symm).toLinearMap.comp m = n.comp b.toLinearMap := by
      ext x y
      simp [h]
    rw [← LinearMap.range_comp, eq]
    exact LinearMap.range_comp_of_range_eq_top n (LinearMap.range_eq_top.mpr b.surjective)
  · rintro ⟨p, q, h⟩
    rw [← LinearMap.range_comp] at h
    obtain ⟨b, hb⟩ := match_maps _ _ h
    refine ⟨q.symm, b, p, fun x y => ?_⟩
    have hh := LinearMap.congr_fun (hb x) (p y)
    simpa using congrArg q.symm hh

theorem realize (S : Submodule ℝ (Module.End ℝ V)) :
    (∃ m : Law V, range m = S) ↔ finrank ℝ S ≤ finrank ℝ V := by
  constructor
  · rintro ⟨m, rfl⟩
    exact m.finrank_range_le
  · intro h
    let U := Fin (finrank ℝ V - finrank ℝ S) → ℝ
    have dim : finrank ℝ V = finrank ℝ (S × U) := by
      simp [U, Module.finrank_prod, Nat.add_sub_of_le h]
    let e := LinearEquiv.ofFinrankEq _ _ dim
    let f := (LinearMap.fst ℝ S U).comp e.toLinearMap
    have surj : Function.Surjective f := by
      intro x
      exact ⟨e.symm (x, 0), by simp [f]⟩
    refine ⟨S.subtype.comp f, ?_⟩
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr surj),
      Submodule.range_subtype]

theorem locus (m : Law V) :
    Division m ↔ Nontrivial V ∧ finrank ℝ (range m) = finrank ℝ V ∧
      ∀ A ∈ range m, A ≠ 0 → Function.Bijective A := by
  constructor
  · rintro ⟨nt, h⟩
    obtain ⟨z, hz⟩ := exists_ne (0 : V)
    have inj : Function.Injective m := by
      intro x y he
      apply sub_eq_zero.mp
      exact (h (x-y) z (by rw [map_sub, he, sub_self]; rfl)).resolve_right hz
    refine ⟨nt, LinearMap.finrank_range_of_inj inj, ?_⟩
    rintro _ ⟨x, rfl⟩ hx
    apply bij
    intro y hy
    exact (h x y hy).resolve_left (by intro eq; simp [eq] at hx)
  · rintro ⟨nt, hr, h⟩
    have hk : ker m = ⊥ := by
      apply Submodule.finrank_eq_zero.mp
      have ht := m.finrank_range_add_finrank_ker
      omega
    have inj := LinearMap.ker_eq_bot.mp hk
    refine ⟨nt, ?_⟩
    intro x y he
    by_cases hx : x = 0
    · exact Or.inl hx
    have hn : m x ≠ 0 := fun hz => hx (inj (by rw [hz, map_zero]))
    exact Or.inr ((h (m x) ⟨x, rfl⟩ hn).1 (he.trans (map_zero (m x)).symm))

end Classification
end RealIsotopy

open RealIsotopy

theorem OMA.solution : type_of% @OMA.S_mo_450773_c2.main := by
  refine ⟨one, two, four, eight, ?_⟩
  intro W _ _ _
  exact ⟨criterion, realize, locus⟩

