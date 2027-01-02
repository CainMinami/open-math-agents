import OMAStatements.S_mo_218984

/-!
# Passing from closed contacts to open overlaps
Credit: @PythonProgrammer77

Use the lattice with quadratic form Q(s,t,x) = q(x) - st, pairing P,
and height h(s,t,x) = s. A positive-height vector of Q-value one represents
one ball. The key point is that P = -2, which represents external tangency,
also suffices for a path of genuine open overlaps.
-/

namespace OMA.R_mo_218984_R2

open OMA.S_mo_218984 Set Relation
open scoped RealInnerProductSpace

section Algebra

variable {D : Type} [AddCommGroup D]
    (Q : D → ℤ) (P : D →+ D →+ ℤ) (h : D →+ ℤ)
    (sym : ∀ a b, P a b = P b a) (diag : ∀ a, P a a = 2 * Q a)
    (inf : D) (height : ∀ a, P a inf = -h a) (hinf : h inf = 0)
    (dual : ∀ a : D, ∀ d : ℤ, 0 < d → (∀ y : D, d ∣ P a y) → ∃ u, d • u = a)

include sym diag in
lemma shift_formula (x y : D) (t : ℤ) :
    Q (x + t • y) = Q x + t * P x y + t ^ 2 * Q y := by
  have e := diag (x + t • y)
  simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.zsmul_apply,
    zsmul_eq_mul, Int.cast_id, diag, sym y x] at e
  linarith

lemma positive_divisor (f : D →+ ℤ) (a : D) (ha : f a < 0) :
    ∃ (g : ℤ) (e : D), 0 < g ∧ f e = -g ∧ ∀ x, g ∣ f x := by
  obtain ⟨z,hz⟩ := Int.subgroup_cyclic f.range
  rw [← AddSubgroup.zmultiples_eq_closure] at hz
  have dv (x : D) : z ∣ f x := by
    have hx : f x ∈ f.range := ⟨x,rfl⟩
    rw [hz, AddSubgroup.mem_zmultiples_iff] at hx
    obtain ⟨j,hj⟩ := hx
    exact ⟨j, by rw [← hj,zsmul_eq_mul,Int.cast_id,mul_comm]⟩
  have hn : z ≠ 0 := by
    rintro rfl
    have := zero_dvd_iff.mp (dv a)
    omega
  have hm : z ∈ f.range := by
    rw [hz]
    exact AddSubgroup.mem_zmultiples z
  obtain ⟨v,hv⟩ := hm
  rcases lt_or_gt_of_ne hn with hn|hn
  · exact ⟨-z, v, by omega, by omega, fun x => neg_dvd.mpr (dv x)⟩
  · exact ⟨z, -v, hn, by rw [map_neg,hv], dv⟩

include diag dual in
lemma odd_pairing (a : D) (qa : Q a = 1) : ∃ w, P a w % 2 = 1 := by
  by_contra! hf
  have d (w : D) : (2 : ℤ) ∣ P a w :=
    Int.dvd_of_emod_eq_zero (by have := hf w; omega)
  obtain ⟨v,hv⟩ := dual a 2 (by decide) d
  have t := diag a
  rw [qa, ← hv] at t
  simp only [map_zsmul, AddMonoidHom.zsmul_apply, zsmul_eq_mul, Int.cast_id] at t
  omega

include sym diag dual in
lemma get_small_pairings (a u e : D) (g : ℤ)
    (hg : g = 1 ∨ g = 2) (qa : Q a = 1) (hau : P a u = 0) (hue : P u e = -1) :
    ∃ v, P u v = -1 ∧ -1 ≤ P a v ∧ P a v ≤ 1-g := by
  have hu : P u a = 0 := (sym _ _).trans hau
  have t : ∃ w, P u w = -1 ∧ (g = 2 → P a w % 2 = 1) := by
    by_cases h : g = 2 ∧ P a e % 2 = 0
    · obtain ⟨x,hx⟩ := odd_pairing Q P diag dual a qa
      refine ⟨e + (x + (P u x) • e), ?_, ?_⟩
      · simp only [map_add, map_zsmul, zsmul_eq_mul, Int.cast_id, hue]
        ring
      · simp only [map_add, map_zsmul, zsmul_eq_mul, Int.cast_id]
        have he : 2 ∣ P a e := Int.dvd_of_emod_eq_zero h.2
        have hm := Int.dvd_iff_emod_eq_zero.mp (dvd_mul_of_dvd_right he (P u x))
        omega
    exact ⟨e,hue,by omega⟩
  obtain ⟨w,hw,hpar⟩ := t
  refine ⟨w + (-((P a w + 1) / 2)) • a, ?_, ?_⟩
  · simp [hu,hw]
  · simp only [map_add,map_zsmul,zsmul_eq_mul,Int.cast_id,diag,qa]
    omega

include sym diag in
lemma normalize_null (u v : D) (qu : Q u = 0) (pv : P u v = -1) :
    Q (v + (Q v - 1) • u) = 1 := by
  rw [shift_formula Q P sym diag, sym v, pv, qu]
  ring

include sym diag height hinf in
lemma avoid_vertical (a u c : D)
    (qa : Q a = 1) (qu : Q u = 0) (qc : Q c = 1)
    (hau : P a u = 0) (huc : P u c = -1)
    (ha : 0 < h a) (hu : h a ≤ h u) (hc : h c = 0)
    (lo : -1 ≤ P a c) (hi : P a c ≤ 0) :
    ∃ d, Q d = 1 ∧ 0 < h d ∧ P a d = P a c ∧ P u d = -1 := by
  let w := h u • c - inf
  have hw : P u w = 0 := by
    simp only [w,map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id,huc,height]
    ring
  have qw : Q w = (h u)^2 := by
    have he := diag w
    have hci := height c
    have hii := height inf
    rw [hc,neg_zero] at hci
    rw [hinf,neg_zero] at hii
    simp only [w,map_sub,map_zsmul,AddMonoidHom.sub_apply,AddMonoidHom.zsmul_apply,
      zsmul_eq_mul, Int.cast_id, sym inf c, hci,hii,diag c,qc] at he
    linarith
  let k := P a w
  have hk : k = h u * P a c + h a := by
    simp [k,w,height]
  have hk2 : k^2 ≤ (h u)^2 := by
    rcases show P a c = -1 ∨ P a c = 0 by omega with e|e <;>
      rw [e] at hk <;> nlinarith
  let y := (2:ℤ) • w - k • a
  have hya : P a y = 0 := by
    simp only [y,map_sub,map_zsmul,zsmul_eq_mul,Int.cast_id,diag,qa,k]
    ring
  have hyu : P u y = 0 := by simp [y,hw,sym u a,hau]
  have qy : 0 < Q y := by
    have he := diag y
    simp only [y,map_sub,map_zsmul,AddMonoidHom.sub_apply,AddMonoidHom.zsmul_apply,
      zsmul_eq_mul, Int.cast_id, sym w a, diag, qa, qw] at he
    change 2 * (2 * (2 * h u ^ 2) - k * k) - k * (2 * k - k * (2 * 1)) = _ at he
    nlinarith
  have aux (z : D) (hz : P u z = 0) (ht : P a z = 0)
      (hp : 0 < h (c + z) + (Q (c + z) - 1) * h u) :
      ∃ d, Q d = 1 ∧ 0 < h d ∧ P a d = P a c ∧ P u d = -1 := by
    have hr : P u (c + z) = -1 := by simp [huc,hz]
    refine ⟨c + z + (Q (c + z) - 1) • u, normalize_null Q P sym diag u _ qu hr,
      by simpa only [map_add,map_zsmul,zsmul_eq_mul,Int.cast_id] using hp, ?_, ?_⟩
    · simp [ht,hau]
    · simp [diag,qu,huc,hz]
  by_cases hpos : 0 < h (c + y) + (Q (c + y) - 1) * h u
  · exact aux y hyu hya hpos
  apply aux (-y) (by simp [hyu]) (by simp [hya])
  have hp := shift_formula Q P sym diag c y 1
  have hn := shift_formula Q P sym diag c y (-1)
  simp only [one_smul,neg_smul,qc] at hp hn
  rw [map_add,hc,hp] at hpos
  rw [map_add,map_neg,hc,hn]
  nlinarith

include sym diag dual height hinf in
lemma bridge (a b u e : D) (g : ℤ) (hg : g = 1 ∨ g = 2)
    (qa : Q a = 1) (qu : Q u = 0) (hu : P a u = 0) (he : P u e = -1)
    (ha : 0 < h a) (hmax : h a ≤ h u) (hab : g • u = a + b) :
    ∃ d, Q d = 1 ∧ 0 < h d ∧ -2 < P a d ∧ -2 < P d b := by
  obtain ⟨v,hv,h1,h2⟩ := get_small_pairings Q P sym diag dual a u e g hg qa hu he
  let c := v + (Q v - 1) • u
  have qc : Q c = 1 := normalize_null Q P sym diag u _ qu hv
  have huc : P u c = -1 := by simp [c,diag,qu,hv]
  have hac : P a c = P a v := by simp [c,hu]
  have good (d : D) (hd : P u d = -1) (had : P a d = P a c) :
      -1 ≤ P a d ∧ P a d ≤ 0 ∧ -1 ≤ P d b ∧ P d b ≤ 0 := by
    have t := congrArg (fun x => P x d) hab
    simp only [map_add,map_zsmul,AddMonoidHom.add_apply,AddMonoidHom.zsmul_apply,
      zsmul_eq_mul,Int.cast_id,hd,sym b d] at t
    omega
  rcases lt_trichotomy (h c) 0 with hh|hh|hh
  · have gg := good c huc rfl
    have qn : Q (-c) = 1 := by
      have t := diag (-c)
      simp only [map_neg,AddMonoidHom.neg_apply,neg_neg,diag c,qc] at t
      omega
    refine ⟨-c,qn,by simpa,?_⟩
    simp only [map_neg,AddMonoidHom.neg_apply]
    omega
  · obtain ⟨d,qd,hd,hda,hdu⟩ :=
      avoid_vertical Q P h sym diag inf height hinf a u c qa qu qc hu huc ha hmax hh
        (by omega) (by omega)
    have := good d hdu hda
    exact ⟨d,qd,hd,by omega⟩
  · have := good c huc rfl
    exact ⟨c,qc,hh,by omega⟩

include sym diag dual height hinf in
lemma tangent_contact (C : D → Prop)
    (touch : ∀ a b, Q a = 1 → 0 < h a → Q b = 1 → 0 < h b → -2 < P a b → C a → C b)
    (a b : D) (qa : Q a = 1) (ha : 0 < h a) (qb : Q b = 1) (hb : 0 < h b)
    (hab : P a b = -2) (ca : C a) : C b := by
  obtain ⟨g,e,hg,he,hdiv⟩ := positive_divisor (P (a+b)) inf (by rw [height,map_add]; omega)
  obtain ⟨u,hu⟩ := dual _ _ hg hdiv
  have he' : P u e = -1 := by
    rw [← hu,map_zsmul,AddMonoidHom.zsmul_apply,zsmul_eq_mul,Int.cast_id] at he
    exact mul_left_cancel₀ hg.ne' (by rw [he,mul_neg_one])
  have hau : P a u = 0 := by
    apply (mul_eq_zero.mp (show g * P a u = 0 from ?_)).resolve_left hg.ne'
    have := congrArg (P a) hu
    simpa [diag,qa,hab] using this
  have hbu : P b u = 0 := by
    apply (mul_eq_zero.mp (show g * P b u = 0 from ?_)).resolve_left hg.ne'
    have := congrArg (P b) hu
    simpa [diag,qb,sym b a,hab] using this
  have qu : Q u = 0 := by
    have t := congrArg (fun x => P x u) hu
    simp only [map_zsmul,map_add,AddMonoidHom.zsmul_apply,AddMonoidHom.add_apply,
      zsmul_eq_mul,Int.cast_id,hau,hbu,diag,add_zero] at t
    have := (mul_eq_zero.mp t).resolve_left hg.ne'
    omega
  have eqh := congrArg h hu
  simp only [map_zsmul,zsmul_eq_mul,Int.cast_id,map_add] at eqh
  have pos : 0 < h u := pos_of_mul_pos_right (by omega : 0 < g * h u) hg.le
  have cut (x : D) (hx : 0 < h x) :
      ∃ n : ℤ, 0 < h (x + n • u) ∧ h (x + n • u) ≤ h u := by
    refine ⟨-((h x - 1) / h u), ?_⟩
    have hr := Int.emod_nonneg (h x - 1) pos.ne'
    have hl := Int.emod_lt_of_pos (h x - 1) pos
    have ht := Int.emod_add_mul_ediv (h x - 1) (h u)
    simp only [map_add,map_zsmul,zsmul_eq_mul,Int.cast_id,neg_mul]
    rw [mul_comm (h u)] at ht
    omega
  obtain ⟨n,hn,hn'⟩ := cut a ha
  obtain ⟨m,hm,hm'⟩ := cut b hb
  let a' := a + n • u
  let b' := b + m • u
  have q1 : Q a' = 1 := by simp [a',shift_formula Q P sym diag,qa,hau,qu]
  have q2 : Q b' = 1 := by simp [b',shift_formula Q P sym diag,qb,hbu,qu]
  have sum : (g+n+m) • u = a' + b' := by
    rw [add_smul,add_smul,hu]
    dsimp [a',b']
    abel
  have small : g+n+m = 1 ∨ g+n+m = 2 := by
    have t := congrArg h sum
    rw [map_zsmul,zsmul_eq_mul,Int.cast_id,map_add] at t
    change (g+n+m) * h u = h (a+n • u) + h (b+m • u) at t
    by_contra! hh
    rcases show g+n+m ≤ 0 ∨ 3 ≤ g+n+m by omega with ho|ho
    · have := mul_nonpos_of_nonpos_of_nonneg ho pos.le
      omega
    · have := mul_le_mul_of_nonneg_right ho pos.le
      omega
  have h1 : P a' u = 0 := by simp [a',hau,diag,qu]
  obtain ⟨d,qd,hd,hda,hdb⟩ :=
    bridge Q P h sym diag inf height hinf dual a' b' u e (g+n+m) small q1 qu h1 he' hn hn' sum
  have ca' := touch a a' qa ha q1 hn (by simp [a',diag,qa,hau]) ca
  have cd := touch a' d q1 hn qd hd hda ca'
  have cb' := touch d b' qd hd q2 hm hdb cd
  exact touch b' b q2 hm qb hb (by rw [sym]; simp [b',diag,qb,hbu]) cb'

end Algebra

section Lattice

variable {n : ℕ} {L : AddSubgroup (EuclideanSpace ℝ (Fin n))}

lemma b_eq (x y : EuclideanSpace ℝ (Fin n)) : b x y = 2 * ⟪x,y⟫ := by
  unfold b q
  rw [norm_add_sq_real]
  ring

lemma q_integral (hL : IsMaximalIntegral L) (x : L) : (⌊q x.val⌋ : ℝ) = q x.val := by
  obtain ⟨k,hk⟩ := hL.1 x x.property
  rw [hk,Int.floor_intCast]

lemma b_integral (hL : IsMaximalIntegral L) (x y : L) :
    (⌊b x.val y.val⌋ : ℝ) = b x.val y.val := by
  obtain ⟨i,hi⟩ := hL.1 x x.property
  obtain ⟨j,hj⟩ := hL.1 y y.property
  obtain ⟨k,hk⟩ := hL.1 _ (L.add_mem x.property y.property)
  have t : b x.val y.val = ((k - i - j : ℤ) : ℝ) := by
    unfold b
    push_cast
    rw [hi,hj,hk]
  rw [t,Int.floor_intCast]

lemma divides_vector (hL : IsMaximalIntegral L) (x : L) (d : ℤ) (hd : 0 < d)
    (hx : ∀ y : L, d ∣ ⌊b x.val y.val⌋) : ∃ u : L, d • u = x := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hm : (d : ℝ)⁻¹ • x.val ∈ L := by
    apply hL.2
    intro y hy
    obtain ⟨k,hk⟩ := hx ⟨y,hy⟩
    have he := b_integral hL x ⟨y,hy⟩
    rw [hk,Int.cast_mul] at he
    simp only [b_eq] at he
    refine ⟨k, ?_⟩
    rw [b_eq,real_inner_smul_right,real_inner_comm]
    field_simp
    linarith
  refine ⟨⟨_,hm⟩,Subtype.ext ?_⟩
  rw [AddSubgroup.coe_zsmul,← Int.cast_smul_eq_zsmul ℝ]
  exact smul_inv_smul₀ hd' _

lemma pairing_data (hL : IsMaximalIntegral L) :
    ∃ P : (ℤ × ℤ × L) →+ (ℤ × ℤ × L) →+ ℤ, ∀ x y,
      P x y = ⌊b x.2.2.val y.2.2.val⌋ - x.1 * y.2.1 - x.2.1 * y.1 := by
  let f := fun x y : ℤ × ℤ × L =>
    ⌊b x.2.2.val y.2.2.val⌋ - x.1 * y.2.1 - x.2.1 * y.1
  have cf (x y) : (f x y : ℝ) =
      2 * ⟪x.2.2.val,y.2.2.val⟫ - x.1 * (y.2.1 : ℝ) - x.2.1 * (y.1 : ℝ) := by
    unfold f
    push_cast
    rw [b_integral hL,b_eq]
  have ha (x y z) : f x (y+z) = f x y + f x z := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_add,cf,cf,cf]
    simp only [Prod.fst_add,Prod.snd_add,AddSubgroup.coe_add,inner_add_right,Int.cast_add]
    ring
  have hb (x y z) : f (x+y) z = f x z + f y z := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_add,cf,cf,cf]
    simp only [Prod.fst_add,Prod.snd_add,AddSubgroup.coe_add,inner_add_left,Int.cast_add]
    ring
  let g (x) := AddMonoidHom.mk' (f x) (ha x)
  refine ⟨AddMonoidHom.mk' g ?_, fun x y => rfl⟩
  intro x y
  exact AddMonoidHom.ext (fun z => hb x y z)

variable (P : (ℤ × ℤ × L) →+ (ℤ × ℤ × L) →+ ℤ)
    (hp : ∀ x y, P x y = ⌊b x.2.2.val y.2.2.val⌋ - x.1 * y.2.1 - x.2.1 * y.1)

include hp in
lemma duality (hL : IsMaximalIntegral L) (a : ℤ × ℤ × L) (d : ℤ)
    (hd : 0 < d) (hf : ∀ y, d ∣ P a y) : ∃ u, d • u = a := by
  obtain ⟨s,t,x⟩ := a
  obtain ⟨i,hi⟩ : d ∣ s := by simpa [hp,b_eq] using hf (0,1,0)
  obtain ⟨j,hj⟩ : d ∣ t := by simpa [hp,b_eq] using hf (1,0,0)
  obtain ⟨y,hy⟩ := divides_vector hL x d hd (fun w => by simpa [hp] using hf (0,0,w))
  exact ⟨(i,j,y), by simp [Prod.smul_mk,hi,hj,hy]⟩

lemma weighted_point {x y : EuclideanSpace ℝ (Fin n)} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hxy : ‖t • x - s • y‖ < s+t) :
    (s+t)⁻¹ • (x+y) ∈ Metric.ball (s⁻¹ • x) s⁻¹ := by
  have hu : 0 < s + t := by positivity
  rw [Metric.mem_ball,dist_comm,dist_eq_norm,← mul_lt_mul_iff_right₀ (mul_pos hs hu),
    ← Real.norm_of_nonneg (mul_pos hs hu).le, ← norm_smul]
  rw [Real.norm_of_nonneg (mul_pos hs hu).le]
  have e : (s * (s + t)) • (s⁻¹ • x - (s+t)⁻¹ • (x+y)) = t • x - s • y := by
    rw [smul_sub,smul_smul,smul_smul,mul_inv_cancel_right₀ hu.ne',
      mul_comm s (s+t),mul_inv_cancel_right₀ hs.ne',add_smul,smul_add]
    abel
  rw [e,mul_comm s (s+t),mul_inv_cancel_right₀ hs.ne']
  exact hxy

variable (Q : ℤ × ℤ × L → ℤ) (hq : ∀ x, Q x = ⌊q x.2.2.val⌋ - x.1 * x.2.1)
    (B : ℤ × ℤ × L → Set (EuclideanSpace ℝ (Fin n)))
    (hB : ∀ x, B x = Metric.ball ((x.1 : ℝ)⁻¹ • x.2.2.val) (x.1 : ℝ)⁻¹)

include hB hp hq in
lemma genuine_overlap (hL : IsMaximalIntegral L) (a c : ℤ × ℤ × L)
    (qa : Q a = 1) (ha : 0 < a.1) (qc : Q c = 1) (hc : 0 < c.1) (h : -2 < P a c) :
    (B a ∩ B c).Nonempty := by
  have hs : 0 < (a.1 : ℝ) := by exact_mod_cast ha
  have ht : 0 < (c.1 : ℝ) := by exact_mod_cast hc
  have e (u : ℤ × ℤ × L) (hu : Q u = 1) :
      ‖u.2.2.val‖ ^ 2 = 1 + (u.1 : ℝ) * (u.2.1 : ℝ) := by
    have := congrArg (Int.cast (R := ℝ)) hu
    rw [hq,Int.cast_sub,Int.cast_mul,q_integral hL,Int.cast_one] at this
    unfold q at this
    linarith
  have ph : (-2 : ℝ) < (P a c : ℝ) := by exact_mod_cast h
  rw [hp,Int.cast_sub,Int.cast_sub,Int.cast_mul,Int.cast_mul,b_integral hL,b_eq] at ph
  have hd : ‖(c.1 : ℝ) • a.2.2.val - (a.1 : ℝ) • c.2.2.val‖ < (a.1:ℝ) + c.1 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity : 0 ≤ (a.1:ℝ) + c.1),
      norm_sub_sq_real,norm_smul,norm_smul,Real.norm_of_nonneg hs.le,Real.norm_of_nonneg ht.le,
      mul_pow,mul_pow,e _ qa,e _ qc,real_inner_smul_left,real_inner_smul_right]
    linarith only [mul_lt_mul_of_pos_left ph (mul_pos hs ht)]
  rw [hB,hB]
  refine ⟨_,weighted_point hs ht hd,?_⟩
  rw [add_comm (a.1 : ℝ) (c.1:ℝ),add_comm a.2.2.val c.2.2.val]
  apply weighted_point ht hs
  rw [norm_sub_rev,add_comm]
  exact hd

include hq hB in
lemma ball_inside (hL : IsMaximalIntegral L) (a : ℤ × ℤ × L)
    (qa : Q a = 1) (ha : 0 < a.1) : B a ⊆ X L := by
  intro z hz
  simp only [X,mem_iUnion]
  have t := Int.toNat_of_nonneg ha.le
  refine ⟨a.1.toNat,by omega,a.2.2.val,a.2.2.property,
    ⟨⌊q a.2.2.val⌋,(q_integral hL a.2.2).symm,?_⟩,?_⟩
  · rw [t]
    apply Int.ModEq.symm
    apply Int.modEq_iff_add_fac.mpr
    rw [hq] at qa
    exact ⟨a.2.1,by linarith⟩
  · have eq : (a.1.toNat : ℝ) = (a.1 : ℝ) := by exact_mod_cast t
    rwa [eq,← hB]

include hp hq hB in
lemma closed_contact (hL : IsMaximalIntegral L)
    (a c : ℤ × ℤ × L) (qa : Q a = 1) (ha : 0 < a.1) (qc : Q c = 1) (hc : 0 < c.1)
    (h : -2 ≤ P a c) (hit : B a ⊆ connectedComponentIn (X L) 0) :
    B c ⊆ connectedComponentIn (X L) 0 := by
  let ht : (ℤ × ℤ × L) →+ ℤ := AddMonoidHom.fst _ _
  let v : ℤ × ℤ × L := (0,1,0)
  have sy (x y) : P x y = P y x := by
    rw [hp,hp,b_eq,b_eq,real_inner_comm x.2.2.val y.2.2.val]
    ring
  have dg (x) : P x x = 2 * Q x := by
    apply Int.cast_injective (α := ℝ)
    rw [hp,hq]
    push_cast
    rw [b_integral hL,q_integral hL,b_eq,real_inner_self_eq_norm_sq,q]
    ring
  have hi (x) : P x v = -ht x := by simp [hp,v,b_eq,ht]
  let C := fun x => B x ⊆ connectedComponentIn (X L) 0
  have step (x y) (qx : Q x = 1) (hx : 0 < ht x) (qy : Q y = 1) (hy : 0 < ht y)
      (px : -2 < P x y) (cx : C x) : C y := by
    obtain ⟨z,hzx,hzy⟩ := genuine_overlap P hp Q hq B hB hL x y qx hx qy hy px
    have pc : IsPreconnected (B y) := by rw [hB]; exact (convex_ball _ _).isPreconnected
    have t := pc.subset_connectedComponentIn hzy (ball_inside Q hq B hB hL y qy hy)
    rw [← connectedComponentIn_eq (cx hzx)] at t
    exact t
  rcases h.eq_or_lt with e|lt
  · exact tangent_contact Q P ht sy dg v hi rfl (duality P hp hL) C step
      a c qa ha qc hc e.symm hit
  exact step a c qa ha qc hc lt hit

include hq hB in
lemma all_connected (hall : ∀ a, Q a = 1 → 0 < a.1 → B a ⊆ connectedComponentIn (X L) 0)
    (hz : 0 ∈ X L) : IsConnected (X L) := by
  have e : X L = connectedComponentIn (X L) 0 := by
    refine Subset.antisymm ?_ (connectedComponentIn_subset _ _)
    intro z hz'
    simp only [X,mem_iUnion] at hz'
    obtain ⟨s,hs,x,hx,⟨i,hi,hmod⟩,hball⟩ := hz'
    obtain ⟨t,ht⟩ := Int.modEq_iff_add_fac.mp hmod.symm
    let a : ℤ × ℤ × L := (s,t,⟨x,hx⟩)
    have qa : Q a = 1 := by
      rw [hq]
      dsimp [a]
      rw [hi,Int.floor_intCast,ht]
      ring
    apply hall a qa (by exact_mod_cast hs : 0 < (s:ℤ))
    rw [hB]
    simpa [a] using hball
  exact e.symm ▸ isConnected_connectedComponentIn_iff.mpr hz

end Lattice

/-- In the full lattice, including height zero and both signs, the graph on
roots with absolute pairing at most two is connected. We express graph
connectivity by propagation of an arbitrary property from one vertex. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ L : AddSubgroup (EuclideanSpace ℝ (Fin (8 * m))),
    IsMaximalIntegral L →
    let Q := fun x : ℤ × ℤ × L => ⌊q x.2.2.val⌋ - x.1 * x.2.1
    let P := fun x y : ℤ × ℤ × L => ⌊b x.2.2.val y.2.2.val⌋ - x.1 * y.2.1 - x.2.1 * y.1
    ∀ C : (ℤ × ℤ × L) → Prop, C (1,-1,0) →
      (∀ x y, Q x = 1 → Q y = 1 → |P x y| ≤ 2 → C x → C y) →
      ∀ y, Q y = 1 → C y

/-- A local bypass for a single vertical root. Its positive-height neighbors
must be linked using only positive-height vertices, allowing tangencies.
This condition is vacuous for lattices without vectors of q-value one. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ L : AddSubgroup (EuclideanSpace ℝ (Fin (8 * m))),
    IsMaximalIntegral L →
    let Q := fun x : ℤ × ℤ × L => ⌊q x.2.2.val⌋ - x.1 * x.2.1
    let P := fun x y : ℤ × ℤ × L => ⌊b x.2.2.val y.2.2.val⌋ - x.1 * y.2.1 - x.2.1 * y.1
    ∀ C : (ℤ × ℤ × L) → Prop,
      (∀ x y, Q x = 1 → 0 < x.1 → Q y = 1 → 0 < y.1 → -2 ≤ P x y → C x → C y) →
      ∀ v, Q v = 1 → v.1 = 0 →
      ∀ x y, Q x = 1 → 0 < x.1 → |P v x| ≤ 2 →
        Q y = 1 → 0 < y.1 → |P v y| ≤ 2 → C x → C y

lemma vertical_link (m : ℕ) (hm : 0 < m)
    (L : AddSubgroup (EuclideanSpace ℝ (Fin (8 * m)))) (hL : IsMaximalIntegral L)
    (Q : ℤ × ℤ × L → ℤ) (hq : ∀ x, Q x = ⌊q x.2.2.val⌋ - x.1 * x.2.1)
    (P : (ℤ × ℤ × L) →+ (ℤ × ℤ × L) →+ ℤ)
    (hp : ∀ x y, P x y = ⌊b x.2.2.val y.2.2.val⌋ - x.1 * y.2.1 - x.2.1 * y.1)
    (C : (ℤ × ℤ × L) → Prop) (base : C (1,-1,0))
    (step : ∀ x y, Q x = 1 → 0 < x.1 → Q y = 1 → 0 < y.1 → -2 ≤ P x y → C x → C y)
    (bypass : H2)
    (v y : ℤ × ℤ × L) (qv : Q v = 1) (hv : v.1 = 0)
    (qy : Q y = 1) (hy : 0 < y.1) (link : |P v y| ≤ 2) : C y := by
  obtain ⟨s,t,x⟩ := v
  change s = 0 at hv
  subst s
  have qx : ⌊q x.val⌋ = 1 := by simpa [hq] using qv
  have qxr : ‖x.val‖ ^ 2 = 1 := by
    have u := q_integral hL x
    rw [qx,Int.cast_one] at u
    exact u.symm
  let r : ℤ → ℤ × ℤ × L := fun k => (1,k^2 - 1,k • x)
  have qr (k) : Q (r k) = 1 := by
    rw [hq]
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [q_integral hL]
    simp only [r,q,AddSubgroup.coe_zsmul,← Int.cast_smul_eq_zsmul ℝ,norm_smul,
      mul_pow,Real.norm_eq_abs,sq_abs,qxr]
    push_cast
    ring
  have pv (j k : ℤ) : P (0,j,x) (r k) = 2*k-j := by
    rw [hp]
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [b_integral hL,b_eq]
    simp only [r,AddSubgroup.coe_zsmul,← Int.cast_smul_eq_zsmul ℝ,
      real_inner_smul_right,real_inner_self_eq_norm_sq,qxr]
    push_cast
    ring
  have bv (j k l : ℤ) (hk : |2*k-j| ≤ 2) (hl : |2*l-j| ≤ 2) (ck : C (r k)) :
      C (r l) := by
    have f := bypass m hm L hL C
    simp only [← hq,← hp] at f
    exact f step (0,j,x) (by simpa [hq] using qx) rfl (r k) (r l)
      (qr k) (by exact Int.one_pos) (by rwa [pv]) (qr l) (by exact Int.one_pos)
      (by rwa [pv]) ck
  have all (k : ℤ) : C (r k) := by
    induction k with
    | zero => simpa [r] using base
    | succ i ih => exact bv (2*(i:ℤ)+1) _ _ (by rw [abs_le]; omega) (by rw [abs_le]; omega) ih
    | pred i ih => exact bv (-2*(i:ℤ)-1) _ _ (by rw [abs_le]; omega) (by rw [abs_le]; omega) ih
  have f := bypass m hm L hL C
  simp only [← hq,← hp] at f
  exact f step (0,t,x) qv rfl (r (t/2)) y (qr _) (by exact Int.one_pos)
    (by rw [pv,abs_le]; omega) qy hy link (all _)

theorem main : H1 → H2 → type_of% @OMA.S_mo_218984.main := by
  intro full bypass m hm L hL
  obtain ⟨P,hp⟩ := pairing_data hL
  let Q := fun x : ℤ × ℤ × L => ⌊q x.2.2.val⌋ - x.1 * x.2.1
  let B := fun x : ℤ × ℤ × L => Metric.ball ((x.1 : ℝ)⁻¹ • x.2.2.val) (x.1 : ℝ)⁻¹
  let C := fun x => B x ⊆ connectedComponentIn (X L) 0
  let o : ℤ × ℤ × L := (1,-1,0)
  have qo : Q o = 1 := by simp [Q,o,q]
  have zo : (0 : EuclideanSpace ℝ (Fin (8*m))) ∈ B o := by simp [B,o]
  have ho : B o ⊆ X L := ball_inside Q (fun _ => rfl) B (fun _ => rfl) hL o qo Int.one_pos
  have base : C o := (convex_ball _ _).isPreconnected.subset_connectedComponentIn zo ho
  have step := closed_contact P hp Q (fun _ => rfl) B (fun _ => rfl) hL
  have vert := vertical_link m hm L hL Q (fun _ => rfl) P hp C base step bypass
  have negq (x) (e : Q x = 1) : Q (-x) = 1 := by simpa [Q,q] using e
  let T := fun x : ℤ × ℤ × L => (0 < x.1 → C x) ∧ (x.1 < 0 → C (-x))
  have one (x y : ℤ × ℤ × L) (qx : Q x = 1) (qy : Q y = 1)
      (p : |P x y| ≤ 2) (tx : T x) (hy : 0 < y.1) : C y := by
    rcases lt_trichotomy x.1 0 with hh|hh|hh
    · apply step (-x) y (negq x qx) (by simp [hh]) qy hy _ (tx.2 hh)
      rw [map_neg,AddMonoidHom.neg_apply,neg_le_neg_iff]
      exact (abs_le.mp p).2
    · exact vert x y qx hh qy hy p
    · exact step x y qx hh qy hy (abs_le.mp p).1 (tx.1 hh)
  have tt (x y) (qx : Q x = 1) (qy : Q y = 1) (p : |P x y| ≤ 2) (tx : T x) : T y :=
    ⟨one x y qx qy p tx,fun hy =>
      one x (-y) qx (negq y qy) (by simpa using p) tx (by simpa)⟩
  have all := full m hm L hL T ⟨fun _ => base,by simp⟩
  simp only [← hp] at all
  apply all_connected Q (fun _ => rfl) B (fun _ => rfl) _ (ho zo)
  exact fun a qa ha => (all tt a qa).1 ha

end OMA.R_mo_218984_R2
