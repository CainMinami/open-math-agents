import OMAStatements.S_mo_129185

-- Credit: @djinyus
-- Source: B. Hartley, Theorem 2.1 as proved by Mahmut Kuzucuoğlu and
-- Pavel Shumyatsky, https://doi.org/10.1017/S0013091501000311, pp. 718–719.
-- Source: https://mathoverflow.net/questions/129185

namespace OMA.R_mo_129185_R1

open Subgroup
open scoped commutatorElement

/-- The characteristic-kernel case of Lemma 2.3. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup (MulAut G)),
    Group.IsNilpotent H → (∀ g : G, (∀ φ ∈ H, φ g = g) → g = 1) →
    ∀ (N : Subgroup G) [N.Characteristic], N ≠ ⊥ → N ≠ ⊤ → Group.IsSolvable N →
      ∀ g : G, (∀ φ ∈ H, (QuotientGroup.mk (φ g) : G ⧸ N) = QuotientGroup.mk g) → g ∈ N

/-- The inner part of the acting group is trivial for centreless groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup (MulAut G)),
    Group.IsNilpotent H → (∀ g : G, (∀ φ ∈ H, φ g = g) → g = 1) →
    center G = ⊥ → Disjoint H (MulAut.conj : G →* MulAut G).range

/-- Only the characteristically simple, nonabelian case with a purely
outer acting subgroup remains after the induction. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [Nontrivial G],
    (∀ N : Subgroup G, N.Characteristic → N = ⊥ ∨ N = ⊤) →
    center G = ⊥ → ∀ H : Subgroup (MulAut G), Group.IsNilpotent H →
      Disjoint H (MulAut.conj : G →* MulAut G).range →
        ∃ g : G, g ≠ 1 ∧ ∀ φ ∈ H, φ g = g

theorem inner : H2 := by
  intro G _ H nil fixed cen
  have tower (n : ℕ) (g : G) (a : H) (ha : (a : MulAut G) = MulAut.conj g)
      (level : a ∈ Subgroup.upperCentralSeries H n) : g = 1 := by
    induction n generalizing g a with
    | zero =>
      rw [Subgroup.upperCentralSeries_zero, mem_bot] at level
      have e : MulAut.conj g = 1 := ha.symm.trans (congrArg H.subtype level)
      have c : g ∈ center G := by
        apply mem_center_iff.mpr
        intro x
        have h := DFunLike.congr_fun e x
        rw [MulAut.conj_apply, MulAut.one_apply] at h
        exact (mul_inv_eq_iff_eq_mul.mp h).symm
      rwa [cen, mem_bot] at c
    | succ n ih =>
      apply fixed
      intro φ hφ
      let b : H := ⟨φ, hφ⟩
      have h := Subgroup.mem_upperCentralSeries_succ_iff.mp level b
      have e : (↑⁅a, b⁆ : MulAut G) = MulAut.conj (g * (φ g)⁻¹) := by
        rw [commutatorElement_def]
        change (a : MulAut G) * φ * (a : MulAut G)⁻¹ * φ⁻¹ = _
        rw [ha, ← map_inv]
        apply MulEquiv.ext
        intro y
        simp only [MulAut.mul_apply, MulAut.conj_apply]
        simp only [map_mul, map_inv, MulAut.apply_inv_self]
        group
      exact (mul_inv_eq_one.mp (ih _ _ e h)).symm
  obtain ⟨n, hn⟩ := nil.nilpotent'
  apply Subgroup.disjoint_def.mpr
  rintro φ hφ ⟨g, rfl⟩
  have e := tower n g ⟨MulAut.conj g, hφ⟩ rfl (by rw [hn]; exact mem_top _)
  rw [e, map_one]

/-- For an irreducible action on an abelian kernel, use the upper central
series on the affine maps. A central affine map is either the identity or
has a unique fixed point, which is then fixed by the whole action. -/
theorem affine_base {A V : Type} [Group A] [Group V] [Finite V]
    [IsMulCommutative V] (nil : Group.IsNilpotent A) (ρ : A →* MulAut V)
    (fixed : ∀ x : V, (∀ a, ρ a x = x) → x = 1)
    (irr : ∀ K : Subgroup V, K.Normal → (∀ a, ∀ x ∈ K, ρ a x ∈ K) → K = ⊥ ∨ K = ⊤)
    (b : A → V) (law : ∀ a c, b (a*c) = b a * ρ a (b c)) :
    ∃ x : V, ∀ a, b a * ρ a x = x := by
  let T := fun a x => b a * ρ a x
  have act (a c : A) (x : V) : T (a*c) x = T a (T c x) := by
    simp only [T, law, map_mul, MulAut.mul_apply, mul_assoc]
  have unit : b 1 = 1 := by
    have h := law 1 1
    rw [one_mul, map_one, MulAut.one_apply] at h
    exact (mul_left_cancel (show b 1 * b 1 = b 1 * 1 by rw [← h, mul_one]))
  by_contra bad
  have tower (n : ℕ) (a : A) (ha : a ∈ Subgroup.upperCentralSeries A n) :
      ρ a = 1 ∧ b a = 1 := by
    induction n generalizing a with
    | zero =>
      rw [Subgroup.upperCentralSeries_zero, mem_bot] at ha
      subst a
      exact ⟨map_one ρ, unit⟩
    | succ n ih =>
      have central (c : A) : ρ a * ρ c = ρ c * ρ a ∧ ∀ x, T a (T c x) = T c (T a x) := by
        have h := ih _ (Subgroup.mem_upperCentralSeries_succ_iff.mp ha c)
        have ac : a*c = ⁅a,c⁆ * (c*a) := by rw [commutatorElement_def]; group
        constructor
        · rw [← map_mul, ac, map_mul, h.1, one_mul, map_mul]
        · intro x
          rw [← act, ac, act]
          change b ⁅a,c⁆ * ρ ⁅a,c⁆ (T (c*a) x) = _
          rw [h.1, h.2, one_mul, MulAut.one_apply, act]
      let K : Subgroup V := {
        carrier := {x | ρ a x = x}
        one_mem' := map_one _
        mul_mem' := fun {x y} hx hy => (map_mul (ρ a) x y).trans (congrArg₂ (· * ·) hx hy)
        inv_mem' := fun {x} hx => (map_inv (ρ a) x).trans (congrArg Inv.inv hx) }
      have stable (c : A) (x : V) (hx : x ∈ K) : ρ c x ∈ K := by
        change ρ a x = x at hx
        change (ρ a * ρ c) x = ρ c x
        rw [(central c).1, MulAut.mul_apply, hx]
      rcases irr K inferInstance stable with bot | top
      · have free : MonoidHom.FixedPointFree (ρ a) := by
          intro x hx
          have mem : x ∈ K := hx
          rwa [bot, mem_bot] at mem
        obtain ⟨x, ex⟩ := free.commutatorMap_surjective (b a)
        have tx : T a x = x := (div_eq_iff_eq_mul.mp ex).symm
        apply False.elim
        apply bad
        refine ⟨x, fun c => ?_⟩
        have tc : T a (T c x) = T c x := by rw [(central c).2, tx]
        apply free.commutatorMap_injective
        rw [ex]
        exact div_eq_iff_eq_mul.mpr tc.symm
      · have e : ρ a = 1 := by
          apply MulEquiv.ext
          intro x
          exact (show x ∈ K by rw [top]; exact mem_top _)
        refine ⟨e, fixed _ ?_⟩
        intro c
        have h := (central c).2 1
        simp only [T, e, MulAut.one_apply, map_one, mul_one] at h
        have hc : b c ∈ center V := by rw [center_eq_top_iff.mpr inferInstance]; exact mem_top _
        rw [mem_center_iff.mp hc (b a)] at h
        exact (mul_left_cancel h).symm
  obtain ⟨n, hn⟩ := nil.nilpotent'
  exact bad ⟨1, fun a => by
    rw [(tower n a (by rw [hn]; exact mem_top _)).2, map_one, one_mul]⟩

theorem induced_actions {A V : Type} [Group A] [Group V] (ρ : A →* MulAut V)
    (K : Subgroup V) [K.Normal] (stable : ∀ a, ∀ x ∈ K, ρ a x ∈ K) :
    (∃ r : A →* MulAut K, ∀ a (x : K), (r a x : V) = ρ a x) ∧
    (∃ s : A →* MulAut (V ⧸ K), ∀ a (x : V),
      s a (QuotientGroup.mk x) = QuotientGroup.mk (ρ a x)) := by
  have inv (a : A) : K.map (ρ a).toMonoidHom = K := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact stable a y hy
    · intro hx
      refine ⟨ρ (a⁻¹) x, stable _ _ hx, ?_⟩
      change ρ a (ρ (a⁻¹) x) = x
      rw [map_inv, MulAut.apply_inv_self]
  constructor
  · let r := fun a => ((ρ a).subgroupMap K).trans (MulEquiv.subgroupCongr (inv a))
    refine ⟨{ toFun := r, map_one' := ?_, map_mul' := ?_ }, fun _ _ => rfl⟩
    · apply MulEquiv.ext
      intro x
      apply Subtype.ext
      change ρ 1 x = (x : V)
      rw [map_one, MulAut.one_apply]
    · intro a c
      apply MulEquiv.ext
      intro x
      apply Subtype.ext
      change ρ (a*c) x = ρ a (ρ c x)
      rw [map_mul, MulAut.mul_apply]
  · let s := fun a => QuotientGroup.congr K K (ρ a) (inv a)
    have he (a : A) (x : V) :
        s a (QuotientGroup.mk x) = QuotientGroup.mk (ρ a x) :=
      QuotientGroup.congr_mk _ _ _ _ _
    refine ⟨{ toFun := s, map_one' := ?_, map_mul' := ?_ }, he⟩
    · apply MulEquiv.ext
      intro x
      induction x using QuotientGroup.induction_on with
      | _ g => rw [he, map_one]; rfl
    · intro a c
      apply MulEquiv.ext
      intro x
      induction x using QuotientGroup.induction_on with
      | _ g => rw [MulAut.mul_apply, he, he, he, map_mul]; rfl

theorem affine {A : Type} [Group A] (nil : Group.IsNilpotent A) (m : ℕ) :
    ∀ (V : Type) [Group V] [Finite V] [Group.IsSolvable V], Nat.card V = m →
      ∀ ρ : A →* MulAut V, (∀ x : V, (∀ a, ρ a x = x) → x = 1) →
      ∀ b : A → V, (∀ a c, b (a*c) = b a * ρ a (b c)) →
        ∃ x : V, ∀ a, b a * ρ a x = x := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V _ _ _ card ρ fixed b law
    cases subsingleton_or_nontrivial V with
    | inl hs => exact ⟨1, fun _ => Subsingleton.elim _ _⟩
    | inr nontriv =>
      by_cases irr : ∀ K : Subgroup V, K.Normal → (∀ a, ∀ x ∈ K, ρ a x ∈ K) →
          K = ⊥ ∨ K = ⊤
      · have der := irr (_root_.commutator V) inferInstance (fun a =>
          fun _ hx => characteristic_iff_le_comap.mp inferInstance (ρ a) hx)
        have ab : IsMulCommutative V := (commutator_eq_bot_iff V).mp
          (der.resolve_right (Group.IsSolvable.commutator_lt_top_of_nontrivial V).ne)
        exact affine_base nil ρ fixed irr b law
      push Not at irr
      obtain ⟨K, normal, stable, nb, nt⟩ := irr
      have sn : Nat.card K < m := by
        rw [← card]
        exact lt_of_le_of_ne (Nat.card_le_card_of_injective K.subtype Subtype.val_injective)
          (mt K.card_eq_iff_eq_top.mp nt)
      have sq : Nat.card (V ⧸ K) < m := by
        rw [← card, K.card_eq_card_quotient_mul_card_subgroup]
        exact lt_mul_of_one_lt_right Nat.card_pos ((K.one_lt_card_iff_ne_bot).mpr nb)
      obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := induced_actions ρ K stable
      let q := QuotientGroup.mk' K
      have qs (a : A) (x : V) : s a (q x) = q (ρ a x) := hs _ _
      have fk (x : K) (h : ∀ a, r a x = x) : x = 1 := by
        apply Subtype.ext
        exact fixed _ (fun a => (hr a x).symm.trans (congrArg K.subtype (h a)))
      have lift (c : A → V) (lc : ∀ a d, c (a*d) = c a * ρ a (c d))
          (x : V) (hx : ∀ a, q (c a * ρ a x) = q x) :
          ∃ y : V, q y = q x ∧ ∀ a, c a * ρ a y = y := by
        have mem (a : A) : x⁻¹ * (c a * ρ a x) ∈ K := by
          apply (QuotientGroup.eq_one_iff _).mp
          change q _ = 1
          rw [map_mul, map_inv, hx, inv_mul_cancel]
        let u : A → K := fun a => ⟨_, mem a⟩
        have lu (a d : A) : u (a*d) = u a * r a (u d) := by
          apply Subtype.ext
          rw [Subgroup.coe_mul, hr]
          change x⁻¹ * (c (a*d) * ρ (a*d) x) =
            x⁻¹ * (c a * ρ a x) * ρ a (x⁻¹ * (c d * ρ d x))
          rw [lc, map_mul, MulAut.mul_apply, map_mul, map_inv, map_mul]
          group
        obtain ⟨z, hz⟩ := ih _ sn K rfl r fk u lu
        refine ⟨x * z, ?_, ?_⟩
        · have e : q z = 1 := (QuotientGroup.eq_one_iff _).mpr z.property
          rw [map_mul, e, mul_one]
        · intro a
          have e := congrArg (fun w : K => (w : V)) (hz a)
          change ((u a * r a z : K) : V) = (z : V) at e
          rw [Subgroup.coe_mul, hr] at e
          change x⁻¹ * (c a * ρ a x) * ρ a z = (z : V) at e
          rw [map_mul]
          calc
            _ = x * (x⁻¹ * (c a * ρ a x) * ρ a z) := by group
            _ = x * z := by rw [e]
      have fq (w : V ⧸ K) (hw : ∀ a, s a w = w) : w = 1 := by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K w
        obtain ⟨y, eq, hy⟩ := lift (fun _ => 1) (by simp) x (by
          intro a
          rw [one_mul, ← qs]
          exact hw a)
        have ey : y = 1 := fixed _ (fun a => by simpa using hy a)
        change q x = 1
        rw [← eq, ey, map_one]
      have lb (a d : A) : q (b (a*d)) = q (b a) * s a (q (b d)) := by
        rw [law, map_mul, qs]
      obtain ⟨w, hw⟩ := ih _ sq (V ⧸ K) rfl s fq (fun a => q (b a)) lb
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K w
      obtain ⟨y, _, hy⟩ := lift b law x (by
        intro a
        rw [map_mul, ← qs]
        exact hw a)
      exact ⟨y, hy⟩

theorem lifting : H1 := by
  intro G _ _ H nil fixed N _ _ _ sol g hg
  let ρ : H →* MulAut N := (MulAut.characteristic N).comp H.subtype
  have fx (x : N) (hx : ∀ a, ρ a x = x) : x = 1 := by
    apply Subtype.ext
    apply fixed
    intro φ hφ
    exact congrArg N.subtype (hx ⟨φ,hφ⟩)
  let b : H → N := fun a => ⟨g⁻¹ * (a : MulAut G) g,
    QuotientGroup.eq.mp (hg _ a.property).symm⟩
  have law (a c : H) : b (a*c) = b a * ρ a (b c) := by
    apply Subtype.ext
    change g⁻¹ * (a : MulAut G) ((c : MulAut G) g) =
      g⁻¹ * (a : MulAut G) g * (a : MulAut G) (g⁻¹ * (c : MulAut G) g)
    rw [map_mul, map_inv]
    group
  obtain ⟨z, hz⟩ := affine nil _ N rfl ρ fx b law
  have one : g * z = (1 : G) := by
    apply fixed
    intro φ hφ
    have e := congrArg N.subtype (hz ⟨φ, hφ⟩)
    change g⁻¹ * φ g * φ z = (z : G) at e
    rw [map_mul]
    rw [mul_assoc] at e
    exact inv_mul_eq_iff_eq_mul.mp e
  rw [eq_inv_of_mul_eq_one_left one]
  exact N.inv_mem z.property

theorem quotient_action {G : Type} [Group G] (N : Subgroup G) [N.Characteristic]
    (H : Subgroup (MulAut G)) :
    ∃ ρ : H →* MulAut (G ⧸ N), ∀ (a : H) (g : G),
      ρ a (QuotientGroup.mk g) = QuotientGroup.mk ((a : MulAut G) g) :=
  (induced_actions H.subtype N (fun a _ hx =>
    characteristic_iff_le_comap.mp inferInstance (a : MulAut G) hx)).2

theorem small (lift : H1) (outer : H2) (simple : H3) (m : ℕ) :
    ∀ (G : Type) [Group G] [Finite G], Nat.card G = m →
      ∀ H : Subgroup (MulAut G), Group.IsNilpotent H →
        (∀ g : G, (∀ φ ∈ H, φ g = g) → g = 1) → Group.IsSolvable G := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ _ card H nil fixed
    by_cases hc : ∀ N : Subgroup G, N.Characteristic → N = ⊥ ∨ N = ⊤
    · rcases hc (center G) inferInstance with cen | cen
      · cases subsingleton_or_nontrivial G with
        | inl hs => exact Group.isSolvable_of_comm fun _ _ => Subsingleton.elim _ _
        | inr ht =>
          obtain ⟨g, ng, hg⟩ := simple G hc cen H nil (outer G H nil fixed cen)
          exact (ng (fixed g hg)).elim
      · exact Group.isSolvable_of_comm fun a b => mem_center_iff.mp
          (show b ∈ center G by rw [cen]; exact mem_top _) a
    push Not at hc
    obtain ⟨N, char, nb, nt⟩ := hc
    have sn : Nat.card N < m := by
      rw [← card]
      exact lt_of_le_of_ne (Nat.card_le_card_of_injective N.subtype Subtype.val_injective)
        (mt N.card_eq_iff_eq_top.mp nt)
    have sq : Nat.card (G ⧸ N) < m := by
      rw [← card, N.card_eq_card_quotient_mul_card_subgroup]
      exact lt_mul_of_one_lt_right Nat.card_pos ((N.one_lt_card_iff_ne_bot).mpr nb)
    let r : H →* MulAut N := (MulAut.characteristic N).comp H.subtype
    have sN : Group.IsSolvable N := by
      apply ih _ sn N rfl r.range
        (Group.nilpotent_of_surjective r.rangeRestrict r.rangeRestrict_surjective)
      intro x fx
      apply Subtype.ext
      apply fixed
      intro φ hφ
      have fr := fx (r ⟨φ,hφ⟩) (MonoidHom.mem_range.mpr ⟨_,rfl⟩)
      exact congrArg N.subtype fr
    obtain ⟨ρ, hρ⟩ := quotient_action N H
    refine (Group.isSolvable_iff_subgroup_quotient N).mpr ⟨sN, ?_⟩
    apply ih _ sq (G ⧸ N) rfl ρ.range
      (Group.nilpotent_of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective)
    intro x fx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    apply (QuotientGroup.eq_one_iff g).mpr
    apply lift G H nil fixed N nb nt sN g
    intro φ hφ
    rw [← hρ ⟨φ, hφ⟩ g]
    exact fx _ (MonoidHom.mem_range.mpr ⟨_, rfl⟩)

/-- Transport the finite group to a small type so that the three inputs
do not need any implicit universe arguments. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_129185.main := by
  intro lift outer simple G _ _ H nil fixed
  have aux (U : Type) [Finite U] (d : U ≃ G) : Group.IsSolvable G := by
    let _ : Group U := d.group
    let e : U ≃* G := d.mulEquiv
    let r : H →* MulAut U := {
      toFun := fun a => (e.trans (a : MulAut G)).trans e.symm
      map_one' := by
        apply MulEquiv.ext
        intro x
        exact e.symm_apply_apply x
      map_mul' := by
        intro a b
        apply MulEquiv.ext
        intro x
        change e.symm ((a : MulAut G) ((b : MulAut G) (e x))) =
          e.symm ((a : MulAut G) (e (e.symm ((b : MulAut G) (e x)))))
        rw [e.apply_symm_apply] }
    have sol : Group.IsSolvable U := by
      apply small lift outer simple (Nat.card U) U rfl r.range
        (Group.nilpotent_of_surjective r.rangeRestrict r.rangeRestrict_surjective)
      intro x fx
      apply e.injective
      rw [map_one]
      apply fixed
      intro φ hφ
      have y := fx (r ⟨φ,hφ⟩) (MonoidHom.mem_range.mpr ⟨_,rfl⟩)
      change e.symm (φ (e x)) = x at y
      exact e.symm_apply_eq.mp y
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  let _ := Fintype.ofFinite G
  exact aux _ (Fintype.equivFin G).symm

end OMA.R_mo_129185_R1
