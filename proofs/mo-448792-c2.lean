import OMAStatements.S_mo_448792_c2

namespace OMA.S_mo_448792_c2
variable {K : Type} [Field K] [Finite K] {a b c : Option K}
  {σ ρ : K ≃+* K} {f g : Option K → Option K}

omit [Finite K] in
private lemma nz {x y : Option K} (h : x ≠ y) : det x y ≠ 0 := by
  cases x <;> cases y <;> simp_all [det, sub_ne_zero]

omit [Finite K] in
private lemma skew (x y : Option K) : det x y = -det y x := by
  cases x <;> cases y <;> simp [det]

omit [Finite K] in
private lemma pl (x y u v : Option K) :
    det x v * det y u - det y v * det x u = det v u * det x y := by
  cases x <;> cases y <;> cases u <;> cases v <;> simp [det]
  ring

private lemma build (τ : K ≃+* K) (h : Option K → Option K)
    (d : K) (w : Option K → K) (hd : d ≠ 0) (hw : ∀ x, w x ≠ 0)
    (he : ∀ x y, det (h x) (h y) = d * τ (det x y) / (w x * w y)) : Semi τ h := by
  refine ⟨Finite.injective_iff_bijective.mp ?_, d, w, hd, hw, he⟩
  intro x y e
  by_contra ne
  have hn := div_ne_zero (mul_ne_zero hd ((map_ne_zero τ).mpr (nz ne)))
    (mul_ne_zero (hw x) (hw y))
  rw [← he, e] at hn
  exact hn (by cases h y <;> simp [det])

private lemma chart (t : Frame a b c) (τ : K ≃+* K) :
    Semi τ (fun x => (coord a b c x).map τ) := by
  classical
  let d := det c a * det b a / det c b
  have ca := nz t.2.1.symm
  have ba := nz t.1.symm
  have cb := nz t.2.2.symm
  have hd : d ≠ 0 := div_ne_zero (mul_ne_zero ca ba) cb
  let w := fun x => if x = a then -d else det x a
  have hw (x) : w x ≠ 0 := by
    unfold w
    split
    · exact neg_ne_zero.mpr hd
    · exact nz (by assumption)
  refine build τ _ (τ d) (fun x => τ (w x)) (by simpa using hd)
    (fun x => by simpa using hw x) ?_
  intro x y
  have hm (u v : Option K) : det (u.map τ) (v.map τ) = τ (det u v) := by
    cases u <;> cases v <;> simp [det]
  rw [hm, ← map_mul, ← map_mul, ← map_div₀]
  apply congrArg τ
  by_cases hx : x = a
  · subst x
    by_cases hy : y = a
    · subst y
      have h : det a a = 0 := by cases a <;> simp [det]
      simp [coord, h]; rfl
    · have hy' := nz hy
      simp only [coord, if_pos rfl, if_neg hy, w]
      change 1 = d * det a y / (-d * det y a)
      rw [skew a y]
      field_simp
  by_cases hy : y = a
  · subst y
    have hx' := nz hx
    simp only [coord, if_pos rfl, if_neg hx, w]
    change -1 = d * det x a / (det x a * -d)
    field_simp
  have hx' := nz hx
  have hy' := nz hy
  simp only [coord, if_neg hx, if_neg hy, w, d]
  change det x b * det c a / (det x a * det c b) - det y b * det c a / (det y a * det c b) = _
  field_simp
  linear_combination pl x y a b

omit [Finite K] in
private lemma cov (hf : Semi σ f) (a b c x : Option K) :
    coord (f a) (f b) (f c) (f x) = (coord a b c x).map σ := by
  classical
  obtain ⟨hi,d,w,hd,hw,he⟩ := hf
  by_cases e : x = a
  · subst x; simp [coord]
  have n := hi.1.ne e
  simp only [coord, if_neg e, if_neg n, Option.map_some, he, map_div₀, map_mul]
  congr 1
  rw [div_mul_div_comm, div_mul_div_comm, div_div_div_comm]
  have eq : w x * w b * (w c * w a) = w x * w a * (w c * w b) := by ring
  rw [eq, div_self (mul_ne_zero (mul_ne_zero (hw x) (hw a))
    (mul_ne_zero (hw c) (hw b))), div_one]
  rw [mul_mul_mul_comm d _ d, mul_mul_mul_comm d _ d,
    mul_div_mul_left _ _ (mul_ne_zero hd hd)]

private lemma bij (t : Frame a b c) : Function.Bijective (coord a b c) := by
  simpa [Function.comp_def] using (chart t (RingEquiv.refl K)).1

omit [Field K] [Finite K] in
private lemma frameMap (hf : Function.Injective f) (t : Frame a b c) :
    Frame (f a) (f b) (f c) :=
  ⟨hf.ne t.1, hf.ne t.2.1, hf.ne t.2.2⟩

omit [Finite K] in
private lemma std (x : Option K) : coord none (some 0) (some 1) x = x := by
  cases x <;> simp [coord, det]

omit [Finite K] in
private lemma values (t : Frame a b c) :
    coord a b c a = none ∧ coord a b c b = some 0 ∧ coord a b c c = some 1 := by
  have bb : det b b = 0 := by cases b <;> simp [det]
  simp [coord, t.1.symm, t.2.1.symm, bb, mul_comm (det c b) (det c a),
    nz t.2.1.symm, nz t.2.2.symm]

omit [Finite K] in
private lemma powerCov (hf : Semi σ f) (n : ℕ) (a b c x : Option K) :
    coord (f^[n] a) (f^[n] b) (f^[n] c) (f^[n] x) =
      (coord a b c x).map ((⇑σ)^[n]) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', cov hf, ih]
    cases coord a b c x <;> simp only [Option.map_none, Option.map_some, Function.iterate_succ_apply']

open Polynomial in
private lemma separate (p : ℕ) [hp : Fact p.Prime] [CharP K p] (lt : p < Nat.card K) :
    ∃ σ : K ≃+* K, (∀ x, σ x = x ^ p) ∧ Semi σ (Option.map σ) ∧
      ∀ g : Option K → Option K, Semi (RingEquiv.refl K) g →
        ¬ ∃ h : Equiv.Perm (Option K), ∀ x, h (x.map σ) = g (h x) := by
  let _ := Fintype.ofFinite K
  let φ := frobeniusEquiv K p
  refine ⟨φ, fun _ => rfl, build φ _ 1 (fun _ => 1) one_ne_zero
    (fun _ => one_ne_zero) ?_, ?_⟩
  · intro x y
    cases x <;> cases y <;> simp [det]
  rintro g hg ⟨h, comm⟩
  have fixA : g (h none) = h none := (comm none).symm
  have fixB : g (h (some 0)) = h (some 0) := by rw [← comm]; simp
  have fixC : g (h (some 1)) = h (some 1) := by rw [← comm]; simp
  have t : Frame (none : Option K) (some 0) (some 1) := by simp [Frame]
  have allfixed (x : K) : x ^ p = x := by
    have e := cov hg (h none) (h (some 0)) (h (some 1)) (h (some x))
    rw [fixA, fixB, fixC, ← comm] at e
    apply Option.some.inj
    apply h.injective
    apply (bij (frameMap h.injective t)).1
    simpa [show φ x = x ^ p from rfl] using e
  have deg : (X ^ p - X : K[X]).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    simpa using hp.out.one_lt
  rw [Nat.card_eq_fintype_card] at lt
  have zero := eq_zero_of_natDegree_lt_card_of_eval_eq_zero (X ^ p - X : K[X])
    (Function.injective_id : Function.Injective (id : K → K))
    (by intro x; simp [allfixed]) (by rw [deg]; exact lt)
  rw [zero, natDegree_zero] at deg
  exact hp.out.ne_zero deg.symm

private lemma example9 [CharP K 3] (hk : Nat.card K = 9) :
    (∃ σ : K ≃+* K, (∀ x, σ x = x ^ 3) ∧ Semi σ shiftCube) ∧
    shiftCube (none : Option K) = none ∧
    ∀ z : K, shiftCube^[2] (some z) ≠ some z ∧
      (shiftCube^[3] (some z) = some z ↔ z = 0 ∨ z = 1 ∨ z = -1) ∧
      shiftCube^[6] (some z) = some z := by
  let _ := Fintype.ofFinite K
  let φ := frobeniusEquiv K 3
  have cube (x : K) : φ x = x ^ 3 := rfl
  have sq (x : K) : φ (φ x) = x := by
    rw [cube, cube, ← pow_mul]
    rw [Nat.card_eq_fintype_card] at hk
    simpa only [hk] using FiniteField.pow_card x
  refine ⟨⟨φ, cube, build φ _ 1 (fun _ => 1) one_ne_zero (fun _ => one_ne_zero) ?_⟩,
    rfl, ?_⟩
  · intro x y
    cases x <;> cases y <;> simp [shiftCube, det, ← cube]
  have h3 : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have two (x : K) : shiftCube^[2] (some x) = some (x + 1 + 1) := by
    change some (φ (φ x + 1) + 1) = _
    rw [map_add, map_one, sq]
  have three (x : K) : shiftCube^[3] (some x) = some (φ x) := by
    rw [show 3 = Nat.succ 2 from rfl, Function.iterate_succ_apply', two]
    change some (φ (x + 1 + 1) + 1) = _
    rw [map_add, map_add, map_one]
    congr 1
    linear_combination h3
  intro z
  rw [show 6 = 3 + 3 from rfl, Function.iterate_add_apply, three, three, sq, two]
  refine ⟨?_, ?_, rfl⟩
  · intro h
    have e := Option.some.inj h
    exact one_ne_zero (α := K) (by linear_combination h3 - e)
  · rw [Option.some.injEq, cube, ← sub_eq_zero,
      show z ^ 3 - z = z * (z - 1) * (z + 1) by ring]
    simp [mul_eq_zero, sub_eq_zero, or_assoc, eq_neg_iff_add_eq_zero]

end OMA.S_mo_448792_c2

open OMA.S_mo_448792_c2

theorem OMA.solution : type_of% @OMA.S_mo_448792_c2.main := by
  refine ⟨?_, ?_, fun _ _ _ p _ _ lt => separate p lt, fun _ _ _ _ hk => example9 hk⟩
  · intro K _ _ σ ρ f g hf hg
    constructor
    · rintro ⟨τ,h,hh,comm⟩
      obtain ⟨a,ha⟩ := hh.1.2 none
      obtain ⟨b,hb⟩ := hh.1.2 (some 0)
      obtain ⟨c,hc⟩ := hh.1.2 (some 1)
      have t : Frame a b c := by
        unfold Frame
        refine ⟨?_, ?_, ?_⟩ <;> intro e <;> have := congrArg h e <;>
          simp [ha, hb, hc] at this
      have H (x) : (coord a b c (f x)).map τ = g (h x) := by
        rw [← cov hh, ha, hb, hc, std, comm]
      refine ⟨τ,a,b,c,t,?_, by rw [H, ha], by rw [H, hb], by rw [H, hc]⟩
      intro z
      obtain ⟨x,hx⟩ := (bij t).2 (some z)
      have e := cov hh (f a) (f b) (f c) (f x)
      simp only [comm, cov hg, cov hh, cov hf, hx, Option.map_some,
        Option.some.injEq] at e
      exact e.symm
    · rintro ⟨τ,a,b,c,t,tw,fa,fb,fc⟩
      let h := fun x => (coord a b c x).map τ
      have hh : Semi τ h := chart t τ
      obtain ⟨ha,hb,hc⟩ := values t
      have ea : h (f a) = g (h a) := by simpa [h, ha] using fa
      have eb : h (f b) = g (h b) := by simpa [h, hb] using fb
      have ec : h (f c) = g (h c) := by simpa [h, hc] using fc
      refine ⟨τ,h,hh,?_⟩
      intro x
      apply (bij (frameMap hh.1.1 (frameMap hf.1.1 t))).1
      rw [cov hh, cov hf, ea, eb, ec, cov hg, cov hh]
      cases coord a b c x <;> simp [tw]
  · intro K _ _ σ f hf n a b c t ha hb hc
    have e (x) := powerCov hf n a b c x
    simp only [ha,hb,hc] at e
    refine ⟨bij t, e, ?_⟩
    rintro rfl x
    apply (bij t).1
    rw [e]
    simp
