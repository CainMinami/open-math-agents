import OMAStatements.S_mo_282120_c2

open OMA.S_mo_282120_c2

namespace Classification

variable {D E : Datum} {G H : Type} [Group G] [Group H]

theorem model_ext {x y : Model D} (h : x.a = y.a) (k : x.c = y.c) : x = y := by
  cases x
  cases y
  congr

@[simp] theorem fst_mul (x y : Model D) : (x * y).a = x.a * y.a := rfl
@[simp] theorem snd_mul (x y : Model D) : (x * y).c = x.c * y.c * D.f x.a y.a := rfl
@[simp] theorem fst_one : (1 : Model D).a = 1 := rfl
@[simp] theorem snd_one : (1 : Model D).c = 1 := rfl
@[simp] theorem fst_inv (x : Model D) : x⁻¹.a = x.a⁻¹ := rfl

theorem central (x : Model D) : x ∈ Subgroup.center (Model D) ↔ x.a = 1 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    apply D.radical
    intro b
    simpa using congrArg Model.c (h ⟨b, 1⟩).symm
  · intro h y
    apply model_ext
    · simp [h]
    · simp [h, D.left, D.right, mul_comm]

theorem model_class (D : Datum) : ClassTwo (Model D) := by
  intro x y
  rw [central]
  simp

theorem power (x : Model D) (n : ℕ) :
    (x ^ n).a = x.a ^ n ∧ (x ^ n).c = x.c ^ n * correction D x.a n := by
  induction n with
  | zero => simp [correction]
  | succ n ih =>
    rw [pow_succ, fst_mul, snd_mul, ih.1, ih.2, correction, pow_succ, pow_succ]
    exact ⟨rfl, by ac_rfl⟩

theorem bounded_iff (D : Datum) (n : ℕ) :
    ExponentDivides (Model D) n ↔ BoundedData D n := by
  constructor
  · intro h
    have hh (a : D.A) (c : D.C) := power (Model.mk (D := D) a c) n
    have hc (a : D.A) : correction D a n = 1 := by
      simpa [h _] using (hh a 1).2.symm
    refine ⟨fun a => ?_, fun c => ?_, hc⟩
    · simpa [h _] using (hh a 1).1.symm
    · simpa [h _, hc] using (hh 1 c).2.symm
  · rintro ⟨ha, hc, hf⟩ x
    apply model_ext
    · rw [(power x n).1, ha, fst_one]
    · rw [(power x n).2, hc, hf, mul_one, snd_one]

/- 若交换子在中心，则在任一变量取幂时，交换子取同样的幂。 -/
theorem root_center (ht : ClassTwo G) (hd : Divisible G) (x : G)
    (n : ℕ) (hn : 0 < n) (hx : x ^ n ∈ Subgroup.center G) :
    x ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro z
  obtain ⟨y, rfl⟩ := hd n hn z
  let k := x * y * x⁻¹ * y⁻¹
  have ck (g : G) : g * k = k * g := Subgroup.mem_center_iff.mp (ht x y) g
  have sw : x * y = k * (y * x) := by unfold k; group
  have move (m : ℕ) :
      x ^ m * y = k ^ m * (y * x ^ m) ∧ x * y ^ m = k ^ m * (y ^ m * x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      constructor
      · rw [pow_succ x, mul_assoc, sw, ← mul_assoc, ck, mul_assoc, ← mul_assoc (x ^ m),
          ih.1, pow_succ' k]
        simp only [mul_assoc]
      · rw [pow_succ' y, ← mul_assoc, sw, mul_assoc, mul_assoc y, ih.2,
          ← mul_assoc y, (show y * k ^ m = k ^ m * y from
            (show Commute y k from ck y).pow_right m), pow_succ' k]
        simp only [mul_assoc]
  have hk : k ^ n = 1 := by
    apply mul_right_cancel (b := y * x ^ n)
    rw [← (move n).1, one_mul, Subgroup.mem_center_iff.mp hx y]
  rw [(move n).2, hk, one_mul]

theorem divisible_iff (D : Datum) : Divisible (Model D) ↔ DivisibleData D := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro n hn a
      obtain ⟨x, hx⟩ := h n hn ⟨a, 1⟩
      exact ⟨x.a, (power x n).1.symm.trans (congrArg Model.a hx)⟩
    · intro n hn a ha
      let x : Model D := ⟨a, 1⟩
      have hx : x ^ n ∈ Subgroup.center (Model D) :=
        (central _).mpr ((power x n).1.trans ha)
      exact (central x).mp (root_center (model_class D) h x n hn hx)
    · intro n hn c
      obtain ⟨x, hx⟩ := h n hn ⟨1, c⟩
      have hz : x.a = 1 := (central _).mp (root_center (model_class D) h x n hn
        ((central _).mpr (congrArg Model.a hx)))
      have hf (m : ℕ) : correction D 1 m = 1 := by
        induction m with
        | zero => rfl
        | succ m ih => rw [correction, ih, D.right, one_mul]
      refine ⟨x.c, ?_⟩
      have he := (power x n).2.symm.trans (congrArg Model.c hx)
      simpa [hz, hf] using he
  · rintro ⟨ha, _, hc⟩ n hn x
    obtain ⟨a, ea⟩ := ha n hn x.a
    obtain ⟨c, ec⟩ := hc n hn (x.c * (correction D a n)⁻¹)
    let y : Model D := ⟨a, c⟩
    refine ⟨y, model_ext ((power y n).1.trans ea) ?_⟩
    rw [(power y n).2]
    change c ^ n * correction D a n = x.c
    rw [ec, inv_mul_cancel_right]

theorem map_center (e : G ≃* H) {x : G} (h : x ∈ Subgroup.center G) :
    e x ∈ Subgroup.center H := by
  rw [Subgroup.mem_center_iff]
  intro y
  obtain ⟨z, rfl⟩ := e.surjective y
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp h z]

theorem split (x : Model D) :
    x = (⟨x.a, 1⟩ : Model D) * ⟨1, x.c⟩ := by
  apply model_ext <;> simp [D.right]

theorem center_image (e : Model D ≃* Model E) (c : D.C) :
    (e ⟨1, c⟩).a = 1 :=
  (central _).mp (map_center e ((central _).mpr rfl))

theorem base_image (e : Model D ≃* Model E) (x : Model D) :
    (e x).a = (e ⟨x.a, 1⟩).a := by
  calc
    _ = (e ((⟨x.a, 1⟩ : Model D) * ⟨1, x.c⟩)).a := congrArg (fun z => (e z).a) (split x)
    _ = _ := by rw [map_mul, fst_mul, center_image, mul_one]

theorem fiber_image (e : Model D ≃* Model E) (x : Model D) :
    (e x).c = (e ⟨x.a, 1⟩).c * (e ⟨1, x.c⟩).c := by
  calc
    _ = (e ((⟨x.a, 1⟩ : Model D) * ⟨1, x.c⟩)).c := congrArg (fun z => (e z).c) (split x)
    _ = _ := by rw [map_mul, snd_mul, center_image, E.right, mul_one]

theorem base_inverse (e : Model D ≃* Model E) (a : D.A) :
    (e.symm ⟨(e ⟨a, 1⟩).a, 1⟩).a = a := by
  rw [← base_image e.symm (e ⟨a, 1⟩), e.symm_apply_apply]

theorem fiber_inverse (e : Model D ≃* Model E) (c : D.C) :
    (e.symm ⟨1, (e ⟨1, c⟩).c⟩).c = c := by
  have h : (⟨1, (e ⟨1, c⟩).c⟩ : Model E) = e ⟨1, c⟩ :=
    model_ext (center_image e c).symm rfl
  rw [h, e.symm_apply_apply]

theorem orbit_of_iso (e : Model D ≃* Model E) : SameOrbit D E := by
  let u : D.A ≃* E.A :=
    { toFun := fun a => (e ⟨a, 1⟩).a
      invFun := fun b => (e.symm ⟨b, 1⟩).a
      left_inv := base_inverse e
      right_inv := base_inverse e.symm
      map_mul' := by
        intro a b
        have h := base_image e ((⟨a, 1⟩ : Model D) * ⟨b, 1⟩)
        rw [map_mul, fst_mul, fst_mul] at h
        exact h.symm }
  let v : D.C ≃* E.C :=
    { toFun := fun c => (e ⟨1, c⟩).c
      invFun := fun d => (e.symm ⟨1, d⟩).c
      left_inv := fiber_inverse e
      right_inv := fiber_inverse e.symm
      map_mul' := by
        intro c d
        have h : (⟨1, c * d⟩ : Model D) = ⟨1, c⟩ * (⟨1, d⟩ : Model D) := by
          apply model_ext <;> simp [D.left]
        change (e ⟨1, c * d⟩).c = (e ⟨1, c⟩).c * (e ⟨1, d⟩).c
        rw [h, map_mul, snd_mul, center_image, E.left, mul_one] }
  refine ⟨u, v, fun a => (e ⟨a, 1⟩).c, ?_, ?_⟩
  · change (e 1).c = 1
    rw [map_one, snd_one]
  · intro a b
    have h := fiber_image e ((⟨a, 1⟩ : Model D) * ⟨b, 1⟩)
    simp only [map_mul, snd_mul, fst_mul, one_mul] at h
    rw [mul_comm (v _)]
    exact h.symm

theorem iso_of_orbit (h : SameOrbit D E) : Nonempty (Model D ≃* Model E) := by
  obtain ⟨u, v, t, _, ht⟩ := h
  refine ⟨{ toFun := fun x => ⟨u x.a, v x.c * t x.a⟩
            invFun := fun y => ⟨u.symm y.a, v.symm (y.c * (t (u.symm y.a))⁻¹)⟩
            left_inv := ?_
            right_inv := ?_
            map_mul' := ?_ }⟩
  · intro x
    apply model_ext <;> simp
  · intro y
    apply model_ext <;> simp
  · intro x y
    apply model_ext
    · simp
    · simp only [snd_mul, fst_mul, map_mul]
      rw [mul_assoc (v x.c * v y.c), ht]
      ac_rfl

/- 由中心商的规范化截面提取因子集。 -/
theorem presentation {A : Type} [CommGroup A] (q : G →* A)
    (hsurj : Function.Surjective q) (ker : ∀ g, q g = 1 ↔ g ∈ Subgroup.center G) :
    ∃ D : Datum, Nonempty (G ≃* Model D) := by
  classical
  have pre (a : A) : ∃ x : G, q x = a ∧ (a = 1 → x = 1) := by
    by_cases h : a = 1
    · exact ⟨1, (map_one q).trans h.symm, fun _ => rfl⟩
    obtain ⟨x, hx⟩ := hsurj a
    exact ⟨x, hx, fun e => (h e).elim⟩
  choose s hs h1 using pre
  have s1 := h1 1 rfl
  let f (a b : A) : Subgroup.center G :=
    ⟨s a * s b * (s (a * b))⁻¹, (ker _).mp (by simp only [map_mul, map_inv, hs, mul_inv_cancel])⟩
  have fac (a b : A) : (f a b : G) * s (a * b) = s a * s b := by
    dsimp [f]
    rw [inv_mul_cancel_right]
  have repr (x : G) : ∃ c : Subgroup.center G, x = (c : G) * s (q x) := by
    refine ⟨⟨x * (s (q x))⁻¹, (ker _).mp (by simp [hs])⟩, ?_⟩
    exact (inv_mul_cancel_right x (s (q x))).symm
  have coc (a b c : A) : f a b * f (a * b) c = f b c * f a (b * c) := by
    apply Subtype.ext
    change (f a b : G) * (f (a * b) c : G) = (f b c : G) * (f a (b * c) : G)
    apply mul_right_cancel (b := s (a * b * c))
    rw [mul_assoc (f a b : G), fac, mul_assoc a, mul_assoc (f b c : G), fac,
      ← mul_assoc (f a b : G), fac, ← mul_assoc (f b c : G),
      ← Subgroup.mem_center_iff.mp (f b c).property (s a), mul_assoc, mul_assoc, fac]
  have rad (a : A) (h : ∀ b, f a b = f b a) : a = 1 := by
    have comm (b : A) : s a * s b = s b * s a := by
      rw [← fac a b, h b, mul_comm a b, fac]
    have hz : s a ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro x
      obtain ⟨c, hc⟩ := repr x
      calc
        x * s a = (c : G) * s (q x) * s a := congrArg (· * s a) hc
        _ = s a * ((c : G) * s (q x)) := by
          rw [mul_assoc, ← comm, ← mul_assoc, ← Subgroup.mem_center_iff.mp c.property, mul_assoc]
        _ = s a * x := congrArg (s a * ·) hc.symm
    exact (hs a).symm.trans ((ker _).mpr hz)
  let _ : CommGroup (Subgroup.center G) :=
    { (inferInstance : Group (Subgroup.center G)) with
      mul_comm := fun c d => Subtype.ext (Subgroup.mem_center_iff.mp d.property c) }
  let D : Datum :=
    { A := A
      C := Subgroup.center G
      f := f
      left := by
        intro a
        apply Subtype.ext
        change s 1 * s a * (s (1 * a))⁻¹ = (1 : G)
        simp [s1]
      right := by
        intro a
        apply Subtype.ext
        change s a * s 1 * (s (a * 1))⁻¹ = (1 : G)
        simp [s1]
      cocycle := coc
      radical := rad }
  let F (x : Model D) : G := ((x.c : Subgroup.center G) : G) * s x.a
  have qF (x : Model D) : q (F x) = x.a := by
    rw [show F x = ((x.c : Subgroup.center G) : G) * s x.a from rfl, map_mul,
      (ker _).mpr (show (x.c : Subgroup.center G).val ∈ Subgroup.center G from
        (x.c : Subgroup.center G).property), hs, one_mul]
  have inj : Function.Injective F := by
    intro x y h
    have ha : x.a = y.a := (qF x).symm.trans ((congrArg q h).trans (qF y))
    refine model_ext ha ?_
    unfold F at h
    rw [ha] at h
    exact Subtype.ext (mul_right_cancel h)
  have surj : Function.Surjective F := by
    intro x
    obtain ⟨c, hc⟩ := repr x
    exact ⟨⟨q x, c⟩, hc.symm⟩
  have mult (x y : Model D) : F (x * y) = F x * F y := by
    let c : Subgroup.center G := x.c
    let d : Subgroup.center G := y.c
    change (c : G) * (d : G) * (f x.a y.a : G) * s (x.a * y.a) =
      (c : G) * s x.a * ((d : G) * s y.a)
    rw [mul_assoc _ (f x.a y.a : G), fac]
    simp only [mul_assoc]
    rw [← mul_assoc (s x.a) (d : G), Subgroup.mem_center_iff.mp d.property (s x.a),
      mul_assoc (d : G)]
  exact ⟨D, ⟨(MulEquiv.ofBijective (MonoidHom.mk' F mult) ⟨inj, surj⟩).symm⟩⟩

theorem represent (h : ClassTwo G) : ∃ D : Datum, Nonempty (G ≃* Model D) := by
  let Z := Subgroup.center G
  let q := QuotientGroup.mk' Z
  have surj : Function.Surjective q := QuotientGroup.mk'_surjective Z
  have ker : ∀ g, q g = 1 ↔ g ∈ Subgroup.center G :=
    fun g => QuotientGroup.eq_one_iff (N := Z) g
  have comm : ∀ a b : G ⧸ Z, a * b = b * a := by
    intro a b
    obtain ⟨x, rfl⟩ := surj a
    obtain ⟨y, rfl⟩ := surj b
    have hx := (ker _).mpr (h x y)
    simp only [map_mul, map_inv, mul_inv_eq_one] at hx
    exact (mul_inv_eq_iff_eq_mul.mp hx)
  let _ : CommGroup (G ⧸ Z) := { (inferInstance : Group (G ⧸ Z)) with mul_comm := comm }
  exact presentation q surj ker

theorem class_map (e : G ≃* H) (h : ClassTwo G) : ClassTwo H := by
  intro x y
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, rfl⟩ := e.surjective y
  simpa only [map_mul, map_inv] using map_center e (h a b)

theorem div_map (e : G ≃* H) (h : Divisible G) : Divisible H := by
  intro n hn x
  obtain ⟨a, rfl⟩ := e.surjective x
  obtain ⟨b, hb⟩ := h n hn a
  exact ⟨e b, by rw [← map_pow, hb]⟩

theorem bound_map (e : G ≃* H) {n : ℕ} (h : ExponentDivides G n) :
    ExponentDivides H n := by
  intro x
  obtain ⟨a, rfl⟩ := e.surjective x
  rw [← map_pow, h, map_one]

end Classification

open Classification

theorem OMA.solution : type_of% @OMA.S_mo_282120_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G inst
    constructor
    · rintro ⟨ht, hd⟩
      obtain ⟨D, ⟨e⟩⟩ := represent ht
      exact ⟨D, (divisible_iff D).mp (div_map e hd), ⟨e⟩⟩
    · rintro ⟨D, hD, ⟨e⟩⟩
      exact ⟨class_map e.symm (model_class D), div_map e.symm ((divisible_iff D).mpr hD)⟩
  · intro G inst n _
    constructor
    · rintro ⟨ht, hb⟩
      obtain ⟨D, ⟨e⟩⟩ := represent ht
      exact ⟨D, (bounded_iff D n).mp (bound_map e hb), ⟨e⟩⟩
    · rintro ⟨D, hD, ⟨e⟩⟩
      exact ⟨class_map e.symm (model_class D), bound_map e.symm ((bounded_iff D n).mpr hD)⟩
  · intro D E
    exact ⟨fun ⟨e⟩ => orbit_of_iso e, iso_of_orbit⟩

