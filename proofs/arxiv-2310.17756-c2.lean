import OMAStatements.S_arxiv_2310_17756_c2
import Mathlib

/-!
Proof of arxiv-2310.17756-c2. The two formulas are due to P. Hanlon (case a = 1) and V. Feray and P. Sniady (cases
a = 1 and a = 2); they are recalled as Theorems 1.4 and 1.5 in H. Ben Dali, https://arxiv.org/abs/2310.17756.
The argument below is a direct one. Marking the sides of the edges turns the sum over maps into the sum
  G = sum over column permutations s and row matchings B of sign(s) p_(face-type of (W_s, B)),
where for a = 1 the matching B also has to exchange the two kinds of sides. Then G is shown to have the three
properties which characterize the Jack polynomials:
orthogonality and triangularity follow from the sign-reversing involution s -> s * (x x') and a counting argument for
the dominance order (the scalar product of two face-type power sums counts the isomorphisms between the two pairs of
matchings); the normalization is a count of bijections. Uniqueness of the Jack family is proved by linear algebra.
-/

open Equiv OMA.S_arxiv_2310_17756_c2

abbrev Orb {X : Type} (S : Set (Equiv.Perm X)) : Type :=
  MulAction.orbitRel.Quotient (Subgroup.closure S) X
abbrev omk {X : Type} (S : Set (Equiv.Perm X)) (x : X) : Orb S := Quotient.mk _ x

lemma orb_inv {X : Type} {S : Set (Equiv.Perm X)} {β : Type*} (f : X → β)
    (h : ∀ g ∈ S, ∀ x, f (g x) = f x) {x y : X} (hxy : omk S x = omk S y) : f x = f y := by
  have h1 := Quotient.exact hxy
  obtain ⟨⟨g, hg⟩, h2⟩ := h1
  have h3 : g y = x := h2
  clear h2 hxy
  have key : ∀ x, f (g x) = f x := by
    clear h3
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact h g hg
    | one => intro x; rfl
    | mul a b _ _ ha hb => intro x; rw [Equiv.Perm.mul_apply, ha, hb]
    | inv a _ ha => intro x; rw [← ha (a⁻¹ x)]; simp
  rw [← h3, key]

lemma orb_mk {X : Type} {S : Set (Equiv.Perm X)} {g : Equiv.Perm X} (hg : g ∈ S) (x : X) :
    omk S (g x) = omk S x := by
  apply Quotient.sound
  exact ⟨⟨g, Subgroup.subset_closure hg⟩, rfl⟩

lemma orb_mk_surj {X : Type} {S : Set (Equiv.Perm X)} (q : Orb S) : ∃ x, omk S x = q :=
  Quotient.exists_rep q

noncomputable def invEquiv {X : Type} (S : Set (Equiv.Perm X)) (β : Type*) :
    {f : X → β // ∀ g ∈ S, ∀ x, f (g x) = f x} ≃ (Orb S → β) where
  toFun f := fun q => Quotient.lift f.1 (fun _ _ h => orb_inv f.1 f.2 (Quotient.sound h)) q
  invFun F := ⟨fun x => F (omk S x), fun g hg x => by
    show F (omk S (g x)) = F (omk S x)
    rw [orb_mk hg]⟩
  left_inv f := by ext x; rfl
  right_inv F := by
    funext q
    obtain ⟨x, rfl⟩ := orb_mk_surj q
    rfl

lemma invEquiv_mk {X : Type} (S : Set (Equiv.Perm X)) (β : Type*) (f) (x : X) :
    invEquiv S β f (omk S x) = f.1 x := rfl

lemma count_flip {X : Type} [Finite X] (S : Set (Equiv.Perm X)) (s0 : X → Bool)
    (h0 : ∀ g ∈ S, ∀ x, s0 (g x) = !(s0 x)) :
    Nat.card {s : X → Bool // ∀ g ∈ S, ∀ x, s (g x) = !(s x)} = 2 ^ Nat.card (Orb S) := by
  have e : {s : X → Bool // ∀ g ∈ S, ∀ x, s (g x) = !(s x)} ≃
      {f : X → Bool // ∀ g ∈ S, ∀ x, f (g x) = f x} :=
    { toFun := fun s => ⟨fun x => xor (s.1 x) (s0 x), fun g hg x => by
        show xor (s.1 (g x)) (s0 (g x)) = xor (s.1 x) (s0 x)
        rw [s.2 g hg, h0 g hg]; cases s.1 x <;> cases s0 x <;> rfl⟩
      invFun := fun s => ⟨fun x => xor (s.1 x) (s0 x), fun g hg x => by
        show xor (s.1 (g x)) (s0 (g x)) = !(xor (s.1 x) (s0 x))
        rw [s.2 g hg, h0 g hg]; cases s.1 x <;> cases s0 x <;> rfl⟩
      left_inv := fun s => by ext x; simp
      right_inv := fun s => by ext x; simp }
  rw [Nat.card_congr (e.trans (invEquiv S Bool))]
  have : Finite (Orb S) := Quotient.finite _
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

/-- transport of orbits along an equivariant bijection -/
lemma orb_transport {X Y : Type} (S : Set (Equiv.Perm X)) (T : Set (Equiv.Perm Y)) (k : X ≃ Y)
    (h1 : ∀ g ∈ S, ∃ g' ∈ T, ∀ x, k (g x) = g' (k x))
    (h2 : ∀ g' ∈ T, ∃ g ∈ S, ∀ x, k (g x) = g' (k x)) :
    ∃ e : Orb S ≃ Orb T, ∀ x, e (omk S x) = omk T (k x) := by
  have a1 : ∀ x y, omk S x = omk S y → omk T (k x) = omk T (k y) := fun x y h =>
    orb_inv (fun x => omk T (k x)) (fun g hg x => by
      obtain ⟨g', hg', h⟩ := h1 g hg
      show omk T (k (g x)) = _
      rw [h, orb_mk hg']) h
  have a2 : ∀ x y, omk T x = omk T y → omk S (k.symm x) = omk S (k.symm y) := fun x y h =>
    orb_inv (fun x => omk S (k.symm x)) (fun g' hg' x => by
      obtain ⟨g, hg, h⟩ := h2 g' hg'
      show omk S (k.symm (g' x)) = _
      have : g' x = k (g (k.symm x)) := by rw [h]; simp
      rw [this, Equiv.symm_apply_apply, orb_mk hg]) h
  refine ⟨⟨fun q => Quotient.lift (fun x => omk T (k x)) (fun _ _ h => a1 _ _ (Quotient.sound h)) q,
    fun q => Quotient.lift (fun x => omk S (k.symm x)) (fun _ _ h => a2 _ _ (Quotient.sound h)) q,
    ?_, ?_⟩, fun x => rfl⟩
  · intro q
    obtain ⟨x, rfl⟩ := orb_mk_surj q
    show omk S (k.symm (k x)) = _
    simp
  · intro q
    obtain ⟨x, rfl⟩ := orb_mk_surj q
    show omk T (k (k.symm x)) = _
    simp

section dihedral
variable {X : Type} (W B : Equiv.Perm X)

def wlk (x : X) (i : ℤ) (b : Bool) : X := if b then W (((W * B) ^ i) x) else ((W * B) ^ i) x

structure TwoMatch : Prop where
  hW : ∀ x, W (W x) = x
  hB : ∀ x, B (B x) = x
  nW : ∀ x, W x ≠ x
  nB : ∀ x, B x ≠ x

variable {W B} (h : TwoMatch W B)
include h

lemma wlk_W (x i b) : W (wlk W B x i b) = wlk W B x i (!b) := by
  cases b <;> simp [wlk, h.hW]

lemma wlk_B0 (x i) : B (wlk W B x i false) = wlk W B x (i + 1) true := by
  simp only [wlk, if_true, Bool.false_eq_true, if_false]
  rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h.hW]

lemma wlk_B1 (x i) : B (wlk W B x i true) = wlk W B x (i - 1) false := by
  have := wlk_B0 h x (i - 1)
  rw [sub_add_cancel] at this
  rw [← this, h.hB]

lemma wlk_conj (m : ℤ) (x : X) : W (((W * B) ^ m) x) = ((W * B) ^ (-m)) (W x) := by
  have h1 : W * (W * B) * W⁻¹ = (W * B)⁻¹ := by
    have hw : W * W = 1 := by ext x; simp [h.hW]
    have hb : B * B = 1 := by ext x; simp [h.hB]
    have hw' : W⁻¹ = W := inv_eq_of_mul_eq_one_left hw
    have hb' : B⁻¹ = B := inv_eq_of_mul_eq_one_left hb
    rw [mul_inv_rev, hw', hb', ← mul_assoc, hw, one_mul]
  have h2 : (W * (W * B) * W⁻¹) ^ m = W * (W * B) ^ m * W⁻¹ := conj_zpow
  rw [h1, inv_zpow, ← zpow_neg] at h2
  rw [h2]; simp

lemma wlk_ne (k : ℤ) (x : X) : W (((W * B) ^ k) x) ≠ x := by
  intro hx
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have h1 : ((W * B) ^ (2 * m)) x = ((W * B) ^ m) (((W * B) ^ m) x) := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add]; congr 2; ring
    rw [h1, wlk_conj h] at hx
    have h2 : ((W * B) ^ m) (((W * B) ^ (-m)) (W (((W * B) ^ m) x))) = ((W * B) ^ m) x := by rw [hx]
    rw [← Equiv.Perm.mul_apply, ← zpow_add] at h2
    simp only [add_neg_cancel, zpow_zero, Equiv.Perm.one_apply] at h2
    exact h.nW _ h2
  · have h1 : ((W * B) ^ (2 * m + 1)) x = ((W * B) ^ m) ((W * B) (((W * B) ^ m) x)) := by
      rw [← Equiv.Perm.mul_apply (W * B), ← zpow_one_add, ← Equiv.Perm.mul_apply, ← zpow_add]; congr 2; ring
    rw [h1, wlk_conj h] at hx
    have h2 : ((W * B) ^ m) (((W * B) ^ (-m)) (W ((W * B) (((W * B) ^ m) x)))) = ((W * B) ^ m) x := by
      rw [hx]
    rw [← Equiv.Perm.mul_apply, ← zpow_add] at h2
    simp only [add_neg_cancel, zpow_zero, Equiv.Perm.one_apply, Equiv.Perm.mul_apply, h.hW] at h2
    exact h.nB _ h2

lemma wlk_ne' (i j : ℤ) (x : X) : W (((W * B) ^ i) x) ≠ ((W * B) ^ j) x := by
  intro hx
  apply wlk_ne h (i - j) (((W * B) ^ j) x)
  rw [← Equiv.Perm.mul_apply ((W * B) ^ (i - j)), ← zpow_add, sub_add_cancel, hx]

omit h in
lemma zpow_iff (x : X) (i j : ℤ) : ((W * B) ^ i) x = ((W * B) ^ j) x ↔
    (Function.minimalPeriod (W * B) x : ℤ) ∣ i - j := by
  rw [show (Function.minimalPeriod (W * B) x : ℤ) = (Function.minimalPeriod ((W * B) • ·) x : ℤ) from rfl,
    ← MulAction.zpow_smul_eq_iff_minimalPeriod_dvd]
  show _ ↔ ((W * B) ^ (i - j)) x = x
  rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, zpow_neg, Equiv.Perm.inv_eq_iff_eq]

lemma wlk_inj (x : X) (i j : ℤ) (b c : Bool) : wlk W B x i b = wlk W B x j c ↔
    b = c ∧ (Function.minimalPeriod (W * B) x : ℤ) ∣ i - j := by
  rw [← zpow_iff]
  cases b <;> cases c <;> simp only [wlk, if_true, Bool.false_eq_true, if_false, reduceCtorEq,
    false_and, iff_false, true_and, EmbeddingLike.apply_eq_iff_eq]
  · exact fun hh => wlk_ne' h j i x hh.symm
  · exact wlk_ne' h i j x

lemma wlk_surj {x y : X} (hxy : omk {W, B} y = omk {W, B} x) : ∃ i b, y = wlk W B x i b := by
  have h1 := orb_inv (S := {W, B}) (fun y => ∃ i b, y = wlk W B x i b) (by
    intro g hg y
    have hgg : ∀ y, g (g y) = y := by
      rcases hg with rfl | rfl
      · exact h.hW
      · exact h.hB
    have hgw : ∀ i b, ∃ i' b', g (wlk W B x i b) = wlk W B x i' b' := by
      intro i b
      rcases hg with rfl | rfl
      · exact ⟨_, _, wlk_W h x i b⟩
      · cases b
        · exact ⟨_, _, wlk_B0 h x i⟩
        · exact ⟨_, _, wlk_B1 h x i⟩
    apply propext
    constructor
    · rintro ⟨i, b, hh⟩
      obtain ⟨i', b', h2⟩ := hgw i b
      exact ⟨i', b', by rw [← h2, ← hh, hgg]⟩
    · rintro ⟨i, b, hh⟩
      obtain ⟨i', b', h2⟩ := hgw i b
      exact ⟨i', b', by rw [← h2, ← hh]⟩) hxy
  exact h1.mpr ⟨0, false, by simp [wlk]⟩

omit h in
lemma wlk_mk (x : X) (i b) : omk {W, B} (wlk W B x i b) = omk {W, B} x := by
  have h1 : ∀ g : Equiv.Perm X, g ∈ Subgroup.closure {W, B} → ∀ x, omk {W, B} (g x) = omk {W, B} x :=
    fun g hg x => Quotient.sound ⟨⟨g, hg⟩, rfl⟩
  have hW : W ∈ Subgroup.closure {W, B} := Subgroup.subset_closure (by simp)
  have hB : B ∈ Subgroup.closure {W, B} := Subgroup.subset_closure (by simp)
  have h2 := Subgroup.zpow_mem _ (Subgroup.mul_mem _ hW hB) i
  cases b
  · exact h1 _ h2 x
  · simp only [wlk, if_true]
    rw [h1 _ hW, h1 _ h2]

lemma face_card [Finite X] (x : X) : Nat.card {y // omk {W, B} y = omk {W, B} x} =
    2 * Function.minimalPeriod (W * B) x := by
  set d := Function.minimalPeriod (W * B) x with hd
  have hdpos : 0 < d := by
    apply Function.minimalPeriod_pos_of_mem_periodicPts
    exact (Function.Injective.mem_periodicPts (W * B).injective x)
  have : Function.Bijective (fun p : Fin d × Bool =>
      (⟨wlk W B x (p.1 : ℕ) p.2, wlk_mk x _ _⟩ : {y // omk {W, B} y = omk {W, B} x})) := by
    constructor
    · rintro ⟨i, b⟩ ⟨j, c⟩ hh
      have h1 := congrArg Subtype.val hh
      simp only at h1
      rw [wlk_inj h] at h1
      obtain ⟨h1, h2⟩ := h1
      rw [← hd] at h2
      have h3 := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; constructor <;> omega)
      have : i = j := Fin.ext (by omega)
      rw [this, h1]
    · rintro ⟨y, hy⟩
      obtain ⟨i, b, rfl⟩ := wlk_surj h hy
      have h1 := Int.emod_nonneg i (by omega : (d : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos i (by omega : (0 : ℤ) < d)
      refine ⟨(⟨(i % d).toNat, by omega⟩, b), Subtype.ext ?_⟩
      simp only
      rw [wlk_inj h, ← hd]
      refine ⟨rfl, ?_⟩
      rw [Int.toNat_of_nonneg h1]
      exact Int.ModEq.dvd (Int.mod_modEq i d).symm
  rw [← Nat.card_congr (Equiv.ofBijective _ this)]
  rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]

end dihedral

section iso
variable {X Y : Type}

noncomputable def hd (W B : Equiv.Perm X) (q : Orb {W, B}) : ℕ :=
  Nat.card {x : X // (Quotient.mk _ x : Orb {W, B}) = q} / 2

lemma hd_mk [Finite X] {W B : Equiv.Perm X} (h : TwoMatch W B) (x : X) :
    hd W B (omk _ x) = Function.minimalPeriod (W * B) x := by
  have := face_card h x
  unfold hd
  rw [this]; omega

lemma hd_pos [Finite X] {W B : Equiv.Perm X} (h : TwoMatch W B) (q : Orb {W, B}) : 0 < hd W B q := by
  obtain ⟨x, rfl⟩ := orb_mk_surj q
  rw [hd_mk h]
  exact Function.minimalPeriod_pos_of_mem_periodicPts
    (Function.Injective.mem_periodicPts (W * B).injective x)

lemma wlk_map {W B : Equiv.Perm X} {W' B' : Equiv.Perm Y} (k : X ≃ Y)
    (h1 : ∀ x, k (W x) = W' (k x)) (h2 : ∀ x, k (B x) = B' (k x)) (x : X) (i : ℤ) (b : Bool) :
    k (wlk W B x i b) = wlk W' B' (k x) i b := by
  have h3 : W' * B' = k.permCongr (W * B) := by
    ext y
    simp [Equiv.permCongr_apply, h1, h2]
  have h4 : ∀ i : ℤ, k (((W * B) ^ i) x) = ((W' * B') ^ i) (k x) := by
    intro i
    rw [h3]
    have : (k.permCongr (W * B)) ^ i = k.permCongr ((W * B) ^ i) := by
      have := map_zpow (Equiv.permCongrHom k) (W * B) i
      exact this.symm
    rw [this]; simp [Equiv.permCongr_apply]
  cases b
  · simp only [wlk, Bool.false_eq_true, if_false, h4]
  · simp only [wlk, if_true, h1, h4]

lemma side_wlk {W B : Equiv.Perm X} (s : X → Bool) (h1 : ∀ x, s (W x) = !(s x))
    (h2 : ∀ x, s (B x) = !(s x)) (x : X) (i : ℤ) (b : Bool) : s (wlk W B x i b) = xor (s x) b := by
  have h3 : s (((W * B) ^ i) x) = s x := by
    apply orb_inv (S := {W * B}) s
    · rintro g rfl x
      simp [h1, h2]
    · have hm : W * B ∈ Subgroup.closure {W * B} := Subgroup.subset_closure (Set.mem_singleton _)
      have hm2 := Subgroup.zpow_mem _ hm i
      exact Quotient.sound ⟨⟨(W * B) ^ i, hm2⟩, rfl⟩
  cases b
  · simp [wlk, h3]
  · simp [wlk, h3, h1]

open Classical in
lemma allowed_card [Finite X] {W B : Equiv.Perm X} (h : TwoMatch W B) (o : Prop) (s : X → Bool)
    (hs : o → (∀ x, s (W x) = !(s x)) ∧ (∀ x, s (B x) = !(s x))) (q : Orb {W, B}) :
    Nat.card {x // omk {W, B} x = q ∧ (o → s x = true)} = (if o then 1 else 2) * hd W B q := by
  by_cases ho : o
  · obtain ⟨h1, h2⟩ := hs ho
    have e1 : Nat.card {x // omk {W, B} x = q ∧ s x = true} =
        Nat.card {x // omk {W, B} x = q ∧ s x = false} := by
      apply Nat.card_congr
      refine Equiv.subtypeEquiv W (fun x => ?_)
      have : omk {W, B} (W x) = omk {W, B} x := orb_mk (by simp) x
      rw [this, h1]; simp
    have e2 : Nat.card {x // omk {W, B} x = q} = Nat.card {x // omk {W, B} x = q ∧ s x = true} +
        Nat.card {x // omk {W, B} x = q ∧ s x = false} := by
      rw [← Nat.card_sum]
      apply Nat.card_congr
      refine ⟨fun x => if hx : s x.1 = true then Sum.inl ⟨x.1, x.2, hx⟩ else
        Sum.inr ⟨x.1, x.2, by simpa using hx⟩, fun x => Sum.elim (fun y => ⟨y.1, y.2.1⟩)
        (fun y => ⟨y.1, y.2.1⟩) x, ?_, ?_⟩
      · intro x
        by_cases hx : s x.1 = true <;> simp [hx]
      · rintro (x | x)
        · simp [x.2.2]
        · simp [x.2.2]
    have e3 : hd W B q = Nat.card {x // omk {W, B} x = q} / 2 := rfl
    simp only [ho, true_implies, if_true, one_mul]
    omega
  · simp only [ho, false_implies, and_true, if_false]
    obtain ⟨x, rfl⟩ := orb_mk_surj q
    rw [hd_mk h, face_card h]

lemma exists_rep' {W B : Equiv.Perm X} (o : Prop) (s : X → Bool)
    (hs : o → (∀ x, s (W x) = !(s x)) ∧ (∀ x, s (B x) = !(s x))) (q : Orb {W, B}) :
    ∃ x, omk {W, B} x = q ∧ (o → s x = true) := by
  obtain ⟨x, rfl⟩ := orb_mk_surj q
  by_cases hx : s x = true
  · exact ⟨x, rfl, fun _ => hx⟩
  · by_cases ho : o
    · exact ⟨W x, orb_mk (by simp) x, fun _ => by rw [(hs ho).1]; simpa using hx⟩
    · exact ⟨x, rfl, fun h => absurd h ho⟩

/-- isomorphisms over a given bijection of the faces -/
lemma iso_over [Finite X] [Finite Y] {W B : Equiv.Perm X} {W' B' : Equiv.Perm Y}
    (h : TwoMatch W B) (h' : TwoMatch W' B') (o : Prop) (s : X → Bool) (s' : Y → Bool)
    (hs : o → (∀ x, s (W x) = !(s x)) ∧ (∀ x, s (B x) = !(s x)))
    (hs' : o → (∀ x, s' (W' x) = !(s' x)) ∧ (∀ x, s' (B' x) = !(s' x)))
    (p : Orb {W, B} ≃ Orb {W', B'}) (hp : ∀ q, hd W' B' (p q) = hd W B q) :
    Nat.card {k : X ≃ Y // ((∀ x, k (W x) = W' (k x)) ∧ (∀ x, k (B x) = B' (k x)) ∧
      (o → ∀ x, s' (k x) = s x)) ∧ ∀ x, omk {W', B'} (k x) = p (omk {W, B} x)} =
    Nat.card ((q : Orb {W, B}) → {y // omk {W', B'} y = p q ∧ (o → s' y = true)}) := by
  choose r hr1 hr2 using exists_rep' (W := W) (B := B) o s hs
  apply Nat.card_eq_of_bijective (fun k q => ⟨k.1 (r q), by rw [k.2.2, hr1], fun ho => by
    rw [k.2.1.2.2 ho, hr2 q ho]⟩)
  constructor
  · rintro ⟨k, ⟨hk1, hk2, hk3⟩, hk4⟩ ⟨k', ⟨hk1', hk2', hk3'⟩, hk4'⟩ hkk
    apply Subtype.ext
    ext x
    have h0 : k (r (omk _ x)) = k' (r (omk _ x)) := congrArg Subtype.val (congrFun hkk (omk _ x))
    obtain ⟨i, b, hx⟩ := wlk_surj h (hr1 (omk _ x)).symm
    show k x = k' x
    rw [hx, wlk_map k hk1 hk2, wlk_map k' hk1' hk2', h0]
  · intro b
    have hx0 : ∀ x, ∃ i c, x = wlk W B (r (omk _ x)) i c := fun x => wlk_surj h (hr1 (omk _ x)).symm
    choose I c hIc using hx0
    have hper : ∀ q, Function.minimalPeriod (W' * B') (b q).1 = Function.minimalPeriod (W * B) (r q) := by
      intro q
      rw [← hd_mk h', ← hd_mk h, hr1, (b q).2.1, hp]
    set k0 : X → Y := fun x => wlk W' B' (b (omk _ x)).1 (I x) (c x) with hk0
    have key : ∀ q i d, k0 (wlk W B (r q) i d) = wlk W' B' (b q).1 i d := by
      intro q i d
      have e1 : omk {W, B} (wlk W B (r q) i d) = q := by rw [wlk_mk, hr1]
      have e2 := hIc (wlk W B (r q) i d)
      simp only [hk0]
      rw [e1] at e2 ⊢
      rw [wlk_inj h] at e2
      rw [wlk_inj h', hper]
      refine ⟨e2.1.symm, ?_⟩
      have := e2.2
      rw [← dvd_neg] at this
      simpa using this
    have form : ∀ x, ∃ q i d, x = wlk W B (r q) i d := fun x => ⟨_, _, _, hIc x⟩
    have kW : ∀ x, k0 (W x) = W' (k0 x) := by
      intro x
      obtain ⟨q, i, d, rfl⟩ := form x
      rw [wlk_W h, key, key, wlk_W h']
    have kB : ∀ x, k0 (B x) = B' (k0 x) := by
      intro x
      obtain ⟨q, i, d, rfl⟩ := form x
      cases d
      · rw [wlk_B0 h, key, key, wlk_B0 h']
      · rw [wlk_B1 h, key, key, wlk_B1 h']
    have kq : ∀ x, omk {W', B'} (k0 x) = p (omk _ x) := by
      intro x
      simp only [hk0]
      rw [wlk_mk, (b _).2.1]
    have ks : o → ∀ x, s' (k0 x) = s x := by
      intro ho x
      obtain ⟨q, i, d, rfl⟩ := form x
      rw [key, side_wlk s' (hs' ho).1 (hs' ho).2, side_wlk s (hs ho).1 (hs ho).2, hr2 q ho, (b q).2.2 ho]
    have kbij : Function.Bijective k0 := by
      constructor
      · intro x x' hxx
        have hq : omk {W, B} x = omk {W, B} x' := by
          apply p.injective; rw [← kq, ← kq, hxx]
        have e1 := hIc x
        have e2 := hIc x'
        rw [hq] at e1
        have h3 : wlk W' B' (b (omk {W, B} x')).1 (I x) (c x) =
            wlk W' B' (b (omk {W, B} x')).1 (I x') (c x') := by
          rw [← key, ← key, ← e1, ← e2]; exact hxx
        rw [wlk_inj h', hper] at h3
        rw [e1, e2]
        rw [wlk_mk, hr1, wlk_inj h]
        exact h3
      · intro y
        have : omk {W', B'} y = omk {W', B'} (b (p.symm (omk _ y))).1 := by
          rw [(b _).2.1]; simp
        obtain ⟨i, d, hy⟩ := wlk_surj h' this
        exact ⟨wlk W B (r (p.symm (omk _ y))) i d, by rw [key, ← hy]⟩
    refine ⟨⟨Equiv.ofBijective k0 kbij, ⟨kW, kB, ks⟩, kq⟩, ?_⟩
    funext q
    apply Subtype.ext
    show k0 (r q) = (b q).1
    have := key q 0 false
    simpa [wlk] using this

open Classical in
lemma iso_card [Finite X] [Finite Y] {W B : Equiv.Perm X} {W' B' : Equiv.Perm Y}
    (h : TwoMatch W B) (h' : TwoMatch W' B') (o : Prop) (s : X → Bool) (s' : Y → Bool)
    (hs : o → (∀ x, s (W x) = !(s x)) ∧ (∀ x, s (B x) = !(s x)))
    (hs' : o → (∀ x, s' (W' x) = !(s' x)) ∧ (∀ x, s' (B' x) = !(s' x))) [Fintype (Orb {W, B})] :
    Nat.card {k : X ≃ Y // (∀ x, k (W x) = W' (k x)) ∧ (∀ x, k (B x) = B' (k x)) ∧
      (o → ∀ x, s' (k x) = s x)} =
    Nat.card {p : Orb {W, B} ≃ Orb {W', B'} // ∀ q, hd W' B' (p q) = hd W B q} *
      ∏ q : Orb {W, B}, ((if o then 1 else 2) * hd W B q) := by
  have : Finite (Orb {W', B'}) := Quotient.finite _
  have : Finite (Orb {W, B} ≃ Orb {W', B'}) := Finite.of_injective (fun e => (e : _ → _)) DFunLike.coe_injective
  have : Fintype {p : Orb {W, B} ≃ Orb {W', B'} // ∀ q, hd W' B' (p q) = hd W B q} := Fintype.ofFinite _
  have e : Nat.card ((p : {p : Orb {W, B} ≃ Orb {W', B'} // ∀ q, hd W' B' (p q) = hd W B q}) ×
      {k : X ≃ Y // ((∀ x, k (W x) = W' (k x)) ∧ (∀ x, k (B x) = B' (k x)) ∧
      (o → ∀ x, s' (k x) = s x)) ∧ ∀ x, omk {W', B'} (k x) = p.1 (omk {W, B} x)}) =
      Nat.card {k : X ≃ Y // (∀ x, k (W x) = W' (k x)) ∧ (∀ x, k (B x) = B' (k x)) ∧
      (o → ∀ x, s' (k x) = s x)} := by
    apply Nat.card_eq_of_bijective (fun t => ⟨t.2.1, t.2.2.1⟩)
    constructor
    · rintro ⟨p, k⟩ ⟨p', k'⟩ hkk
      have h1 : k.1 = k'.1 := congrArg Subtype.val hkk
      have h2 : p = p' := by
        apply Subtype.ext
        ext q
        obtain ⟨x, rfl⟩ := orb_mk_surj q
        rw [← k.2.2, ← k'.2.2, h1]
      subst h2
      congr 1
      exact Subtype.ext h1
    · rintro ⟨k, hk1, hk2, hk3⟩
      obtain ⟨e, he⟩ := orb_transport {W, B} {W', B'} k (by
        rintro g (rfl | rfl)
        · exact ⟨W', by simp, hk1⟩
        · exact ⟨B', by simp, hk2⟩) (by
        rintro g (rfl | rfl)
        · exact ⟨W, by simp, hk1⟩
        · exact ⟨B, by simp, hk2⟩)
      refine ⟨⟨⟨e, ?_⟩, ⟨k, ⟨hk1, hk2, hk3⟩, fun x => (he x).symm⟩⟩, rfl⟩
      intro q
      unfold hd
      congr 1
      symm
      apply Nat.card_congr
      refine Equiv.subtypeEquiv k (fun x => ?_)
      have := he x
      show omk _ x = q ↔ omk _ (k x) = e q
      rw [← this, e.apply_eq_iff_eq]
  rw [← e, Nat.card_sigma]
  have h3 : ∀ p : {p : Orb {W, B} ≃ Orb {W', B'} // ∀ q, hd W' B' (p q) = hd W B q},
      Nat.card {k : X ≃ Y // ((∀ x, k (W x) = W' (k x)) ∧ (∀ x, k (B x) = B' (k x)) ∧
      (o → ∀ x, s' (k x) = s x)) ∧ ∀ x, omk {W', B'} (k x) = p.1 (omk {W, B} x)} =
      ∏ q : Orb {W, B}, ((if o then 1 else 2) * hd W B q) := by
    intro p
    rw [iso_over h h' o s s' hs hs' p.1 p.2, Nat.card_pi]
    apply Finset.prod_congr rfl
    intro q _
    rw [allowed_card h' o s' hs', p.2]
  rw [Finset.sum_congr rfl (fun p _ => h3 p), Finset.sum_const, smul_eq_mul, Nat.card_eq_fintype_card,
    Finset.card_univ]

end iso

section scal
open MvPolynomial

lemma scalar_subset (a : ℝ) (f g : MvPolynomial ℕ+ ℝ) (s : Finset (ℕ+ →₀ ℕ)) (hs : f.support ⊆ s) :
    scalar a f g = ∑ m ∈ s, f.coeff m * g.coeff m *
      ∏ i ∈ m.support, (((i : ℕ) : ℝ) * a) ^ m i * ((m i).factorial : ℝ) := by
  unfold scalar
  apply Finset.sum_subset hs
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff] at hm
  rw [hm]; ring

lemma scalar_comm' (a : ℝ) (f g : MvPolynomial ℕ+ ℝ) : scalar a f g = scalar a g f := by
  classical
  rw [scalar_subset a f g (f.support ∪ g.support) Finset.subset_union_left,
    scalar_subset a g f (f.support ∪ g.support) Finset.subset_union_right]
  apply Finset.sum_congr rfl
  intro m _
  ring

lemma scalar_add_right (a : ℝ) (f g g' : MvPolynomial ℕ+ ℝ) :
    scalar a f (g + g') = scalar a f g + scalar a f g' := by
  unfold scalar
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [coeff_add]; ring

lemma scalar_smul_right (a c : ℝ) (f g : MvPolynomial ℕ+ ℝ) :
    scalar a f (c • g) = c * scalar a f g := by
  unfold scalar
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [coeff_smul, smul_eq_mul]; ring

noncomputable def scalarL (a : ℝ) : MvPolynomial ℕ+ ℝ →ₗ[ℝ] MvPolynomial ℕ+ ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (scalar a)
    (fun f f' g => by rw [scalar_comm', scalar_add_right, scalar_comm' a g, scalar_comm' a g])
    (fun c f g => by rw [scalar_comm', scalar_smul_right, scalar_comm' a g]; rfl)
    (fun f g g' => scalar_add_right a f g g')
    (fun c f g => by rw [scalar_smul_right]; rfl)

lemma scalarL_apply (a : ℝ) (f g) : scalarL a f g = scalar a f g := rfl

lemma scalar_self_pos {a : ℝ} (ha : 0 < a) {f : MvPolynomial ℕ+ ℝ} (hf : f ≠ 0) : 0 < scalar a f f := by
  unfold scalar
  apply Finset.sum_pos
  · intro m hm
    rw [MvPolynomial.mem_support_iff] at hm
    apply mul_pos (mul_self_pos.mpr hm)
    apply Finset.prod_pos
    intro i _
    have : (0 : ℝ) < ((i : ℕ) : ℝ) := by exact_mod_cast i.pos
    positivity
  · rwa [MvPolynomial.support_nonempty]

lemma scalar_monomial (a : ℝ) (m m' : ℕ+ →₀ ℕ) : scalar a (monomial m 1) (monomial m' 1) =
    if m = m' then ∏ i ∈ m.support, (((i : ℕ) : ℝ) * a) ^ m i * ((m i).factorial : ℝ) else 0 := by
  classical
  rw [scalar_subset a _ _ {m} (support_monomial_subset)]
  rw [Finset.sum_singleton, coeff_monomial, coeff_monomial]
  by_cases h : m = m'
  · simp [h]
  · simp [h, Ne.symm h]

/-- the multiplicities of a family of parts -/
noncomputable def mult {Q : Type} [Fintype Q] (f : Q → ℕ+) : ℕ+ →₀ ℕ := ∑ q, Finsupp.single (f q) 1

lemma mult_apply {Q : Type} [Fintype Q] (f : Q → ℕ+) (i : ℕ+) :
    mult f i = Nat.card {q // f q = i} := by
  classical
  unfold mult
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]; simp

lemma prod_X_mult {Q : Type} [Fintype Q] (f : Q → ℕ+) :
    ∏ q, (X (f q) : MvPolynomial ℕ+ ℝ) = monomial (mult f) 1 := by
  unfold mult
  rw [monomial_sum_one]
  rfl

lemma card_pres {Q Q' : Type} [Fintype Q] [Fintype Q'] (f : Q → ℕ+) (f' : Q' → ℕ+) :
    Nat.card {p : Q ≃ Q' // ∀ q, f' (p q) = f q} =
      if mult f = mult f' then ∏ i ∈ (mult f).support, (mult f i).factorial else 0 := by
  classical
  by_cases hne : Nonempty {p : Q ≃ Q' // ∀ q, f' (p q) = f q}
  · obtain ⟨p0, hp0⟩ := hne
    have hm : mult f = mult f' := by
      unfold mult
      rw [← Equiv.sum_comp p0]
      simp [hp0]
    rw [if_pos hm]
    have e : {p : Q ≃ Q' // ∀ q, f' (p q) = f q} ≃ {g : Equiv.Perm Q // f ∘ g = f} :=
      Equiv.subtypeEquiv (Equiv.equivCongr (Equiv.refl Q) p0.symm) (fun p => by
        constructor
        · intro h
          funext q
          show f (p0.symm (p q)) = f q
          rw [← hp0, Equiv.apply_symm_apply, h]
        · intro h q
          have := congrFun h q
          have h2 : f (p0.symm (p q)) = f q := this
          rw [← hp0, Equiv.apply_symm_apply] at h2
          exact h2)
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, DomMulAct.stabilizer_card']
    have hs : (mult f).support = Finset.univ.image f := by
      ext i
      rw [Finsupp.mem_support_iff, mult_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [Finset.card_ne_zero]
      constructor
      · rintro ⟨q, hq⟩
        simp at hq ⊢
        exact ⟨q, hq⟩
      · intro hq
        simp at hq
        obtain ⟨q, hq⟩ := hq
        exact ⟨q, by simp [hq]⟩
    rw [hs]
    apply Finset.prod_congr rfl
    intro i _
    rw [mult_apply, Nat.card_eq_fintype_card]
  · have h0 : Nat.card {p : Q ≃ Q' // ∀ q, f' (p q) = f q} = 0 := by
      rw [not_nonempty_iff] at hne
      exact Nat.card_of_isEmpty
    rw [h0, if_neg]
    intro hm
    apply hne
    have h1 : ∀ i, Nonempty ({q // f q = i} ≃ {q // f' q = i}) := by
      intro i
      rw [← Finite.card_eq, ← mult_apply, ← mult_apply, hm]
    exact ⟨⟨(Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight fun i => (h1 i).some).trans
      (Equiv.sigmaFiberEquiv f')), fun q => by
        simp only [Equiv.sigmaFiberEquiv, Equiv.trans_apply, Equiv.symm_mk, Equiv.coe_fn_mk,
          Equiv.sigmaCongrRight_apply, Sigma.map]
        exact ((h1 (f q)).some ⟨q, rfl⟩).2⟩⟩

/-- the power sum product attached to a pair of matchings -/
noncomputable def PW {X : Type} (W B : Equiv.Perm X) : MvPolynomial ℕ+ ℝ :=
  ∏ᶠ q : Orb {W, B}, MvPolynomial.X (hd W B q).toPNat'

open Classical in
lemma scalar_PW {X Y : Type} [Finite X] [Finite Y] {W B : Equiv.Perm X} {W' B' : Equiv.Perm Y}
    (h : TwoMatch W B) (h' : TwoMatch W' B') (o : Prop) (s : X → Bool) (s' : Y → Bool)
    (hs : o → (∀ x, s (W x) = !(s x)) ∧ (∀ x, s (B x) = !(s x)))
    (hs' : o → (∀ x, s' (W' x) = !(s' x)) ∧ (∀ x, s' (B' x) = !(s' x))) (a : ℝ)
    (ha : a = if o then 1 else 2) :
    scalar a (PW W B) (PW W' B') =
    (Nat.card {k : X ≃ Y // (∀ x, k (W x) = W' (k x)) ∧ (∀ x, k (B x) = B' (k x)) ∧
      (o → ∀ x, s' (k x) = s x)} : ℝ) := by
  have : Finite (Orb {W, B}) := Quotient.finite _
  have : Finite (Orb {W', B'}) := Quotient.finite _
  have : Fintype (Orb {W, B}) := Fintype.ofFinite _
  have : Fintype (Orb {W', B'}) := Fintype.ofFinite _
  rw [iso_card h h' o s s' hs hs']
  unfold PW
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, prod_X_mult, prod_X_mult, scalar_monomial]
  have e1 : Nat.card {p : Orb {W, B} ≃ Orb {W', B'} // ∀ q, hd W' B' (p q) = hd W B q} =
      Nat.card {p : Orb {W, B} ≃ Orb {W', B'} //
        ∀ q, (hd W' B' (p q)).toPNat' = (hd W B q).toPNat'} := by
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight (fun p => forall_congr' (fun q => ?_))
    constructor
    · intro hh; rw [hh]
    · intro hh
      have := congrArg PNat.val hh
      rwa [Nat.toPNat'_coe, Nat.toPNat'_coe, if_pos (hd_pos h _), if_pos (hd_pos h' _)] at this
  rw [e1, card_pres (fun q => (hd W B q).toPNat') (fun q => (hd W' B' q).toPNat')]
  by_cases hm : (mult fun q => (hd W B q).toPNat') = mult fun q => (hd W' B' q).toPNat'
  · rw [if_pos hm, if_pos hm]
    push_cast
    rw [Finset.prod_mul_distrib, mul_comm]
    congr 1
    have e2 : ∀ q : Orb {W, B}, (if o then (1:ℝ) else 2) * (hd W B q : ℝ) =
        (fun i : ℕ+ => ((i : ℕ) : ℝ) * a) ((hd W B q).toPNat') := by
      intro q
      simp only
      rw [Nat.toPNat'_coe, if_pos (hd_pos h _), ha, mul_comm]
    have e3 : ∀ q : Orb {W, B}, (((if o then 1 else 2 : ℕ) : ℝ)) = (if o then (1:ℝ) else 2) := by
      intro q; split_ifs <;> simp
    have e4 : ∏ q : Orb {W, B}, (fun i : ℕ+ => ((i : ℕ) : ℝ) * a) ((hd W B q).toPNat') =
        (mult fun q : Orb {W, B} => (hd W B q).toPNat').prod (fun i n => (((i : ℕ) : ℝ) * a) ^ n) := by
      unfold mult
      rw [← Finsupp.prod_finsetSum_index]
      · apply Finset.prod_congr rfl
        intro q _
        rw [Finsupp.prod_single_index] <;> simp
      · intro i; simp
      · intro i n n'; rw [pow_add]
    have e5 := e4.symm
    rw [Finsupp.prod] at e5
    rw [e5]
    apply Finset.prod_congr rfl
    intro q _
    rw [← e2]
  · rw [if_neg hm, if_neg hm]; simp
end scal

open scoped Classical

section D

/-- the matching attached to a permutation of the boxes -/
def Wof {X : Type} (σ : Equiv.Perm X) : Equiv.Perm (X × Bool) where
  toFun p := if p.2 then (σ p.1, false) else (σ.symm p.1, true)
  invFun p := if p.2 then (σ p.1, false) else (σ.symm p.1, true)
  left_inv := by rintro ⟨x, b⟩; cases b <;> simp
  right_inv := by rintro ⟨x, b⟩; cases b <;> simp

lemma Wof_t {X : Type} (σ : Equiv.Perm X) (x : X) : Wof σ (x, true) = (σ x, false) := rfl
lemma Wof_f {X : Type} (σ : Equiv.Perm X) (x : X) : Wof σ (x, false) = (σ.symm x, true) := rfl
lemma Wof_invol {X : Type} (σ : Equiv.Perm X) (p) : Wof σ (Wof σ p) = p := (Wof σ).left_inv p
lemma Wof_snd {X : Type} (σ : Equiv.Perm X) (p) : (Wof σ p).2 = !p.2 := by
  rcases p with ⟨x, b⟩; cases b <;> rfl
lemma Wof_ne {X : Type} (σ : Equiv.Perm X) (p) : Wof σ p ≠ p := by
  intro h
  have := congrArg Prod.snd h
  rw [Wof_snd] at this
  cases hp : p.2 <;> simp [hp] at this

lemma Wof_cond {X γ : Type} (σ : Equiv.Perm X) (c : X × Bool → γ) :
    (∀ p, c (Wof σ p) = c p) ↔ ∀ x, c (σ x, false) = c (x, true) := by
  constructor
  · intro h x
    exact h (x, true)
  · rintro h ⟨x, b⟩
    cases b
    · rw [Wof_f]
      have := h (σ.symm x)
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
    · exact h x

noncomputable def sg {X : Type} [Fintype X] (σ : Equiv.Perm X) : ℝ := ((Equiv.Perm.sign σ : ℤ) : ℝ)

noncomputable def ind (P : Prop) : ℝ := @ite ℝ P (Classical.propDecidable P) 1 0
lemma ind_pos {P : Prop} (h : P) : ind P = 1 := if_pos h
lemma ind_neg {P : Prop} (h : ¬ P) : ind P = 0 := if_neg h
lemma ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by rw [propext h]
lemma ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases h : P <;> by_cases h' : Q <;> simp [ind, h, h']

lemma vanish {X γ : Type} [Fintype X] (col : X → ℕ)
    [Fintype {σ : Equiv.Perm X // ∀ x, col (σ x) = col x}] (c : X × Bool → γ) (x x' : X) (hne : x ≠ x')
    (hcol : col x = col x') (hc : c (x, true) = c (x', true)) :
    ∑ σ : {σ : Equiv.Perm X // ∀ x, col (σ x) = col x},
      ind (∀ p, c (Wof σ.1 p) = c p) * sg σ.1 = 0 := by
  have hsw : ∀ y, col (Equiv.swap x x' y) = col y := by
    intro y
    rcases Equiv.swap_apply_eq_iff.mp (rfl : Equiv.swap x x' y = Equiv.swap x x' y) with h
    by_cases h1 : y = x
    · subst h1; rw [Equiv.swap_apply_left, hcol]
    · by_cases h2 : y = x'
      · subst h2; rw [Equiv.swap_apply_right, hcol]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hsc : ∀ y, c (Equiv.swap x x' y, true) = c (y, true) := by
    intro y
    by_cases h1 : y = x
    · subst h1; rw [Equiv.swap_apply_left, hc]
    · by_cases h2 : y = x'
      · subst h2; rw [Equiv.swap_apply_right, hc]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  let g : {σ : Equiv.Perm X // ∀ x, col (σ x) = col x} → {σ : Equiv.Perm X // ∀ x, col (σ x) = col x} :=
    fun σ => ⟨σ.1 * Equiv.swap x x', fun y => by rw [Equiv.Perm.mul_apply, σ.2, hsw]⟩
  have hcond : ∀ σ, (∀ p, c (Wof σ.1 p) = c p) → (∀ p, c (Wof (g σ).1 p) = c p) := by
    intro σ h
    rw [Wof_cond] at h ⊢
    intro y
    show c (σ.1 (Equiv.swap x x' y), false) = _
    rw [h, hsc]
  have hgg : ∀ σ, g (g σ) = σ := by
    intro σ
    apply Subtype.ext
    show σ.1 * Equiv.swap x x' * Equiv.swap x x' = σ.1
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  have hsg : ∀ σ, sg (g σ).1 = - sg σ.1 := by
    intro σ
    show sg (σ.1 * Equiv.swap x x') = _
    unfold sg
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]; simp
  apply Finset.sum_involution (fun σ _ => g σ)
  · intro σ _
    by_cases h : ∀ p, c (Wof σ.1 p) = c p
    · rw [ind_pos h, ind_pos (hcond σ h), hsg]; ring
    · rw [ind_neg h, ind_neg, zero_mul, zero_mul, add_zero]
      intro h'
      have := hcond _ h'
      rw [hgg] at this
      exact h this
  · intro σ _ _ heq
    have h1 : σ.1 * Equiv.swap x x' = σ.1 := congrArg Subtype.val heq
    have h2 : Equiv.swap x x' = 1 := mul_left_cancel (a := σ.1) (by rw [h1, mul_one])
    exact hne (Equiv.swap_eq_one_iff.mp h2)
  · intro σ _; exact Finset.mem_univ _
  · intro σ _; exact hgg σ

abbrev Box (lam : YoungDiagram) : Type := {c : ℕ × ℕ // c ∈ lam.cells}

abbrev CP (lam : YoungDiagram) : Type := {σ : Equiv.Perm (Box lam) // ∀ x, (σ x).1.2 = x.1.2}

abbrev BO (o : Prop) (lam : YoungDiagram) : Type := {B : Equiv.Perm (Side lam) //
  (∀ x, B (B x) = x) ∧ (∀ x, B x ≠ x) ∧ (∀ x, (B x).1.1.1 = x.1.1.1) ∧ (o → ∀ x, (B x).2 = !x.2)}

lemma card_box (lam : YoungDiagram) : Nat.card (Box lam) = lam.card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

lemma rowcount (lam : YoungDiagram) (m : ℕ) :
    Nat.card {x : Box lam // x.1.1 < m} = ∑ i ∈ Finset.range m, lam.rowLen i := by
  have h1 : Nat.card {x : Box lam // x.1.1 < m} = (lam.cells.filter (fun c => c.1 < m)).card := by
    rw [← Nat.card_eq_finsetCard]
    apply Nat.card_congr
    exact ⟨fun x => ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, x.2⟩⟩,
      fun x => ⟨⟨x.1, (Finset.mem_filter.mp x.2).1⟩, (Finset.mem_filter.mp x.2).2⟩,
      fun x => rfl, fun x => rfl⟩
  rw [h1, Finset.card_eq_sum_card_fiberwise (f := fun c : ℕ × ℕ => c.1) (t := Finset.range m)]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [YoungDiagram.rowLen_eq_card]
    congr 1
    ext c
    simp only [Finset.mem_filter, YoungDiagram.mem_row_iff, YoungDiagram.mem_cells, Finset.mem_range] at hi ⊢
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, c⟩
    · rintro ⟨a, b⟩; exact ⟨⟨a, by omega⟩, b⟩
  · intro c hc
    have := (Finset.mem_filter.mp hc).2
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr this)

/-- a labelling injective on columns has at most as many small labels as the row labelling -/
lemma colinj (lam : YoungDiagram) (u : Box lam → ℕ)
    (hu : ∀ x x' : Box lam, x.1.2 = x'.1.2 → u x = u x' → x = x') (m : ℕ) :
    Nat.card {x : Box lam // u x < m} ≤ Nat.card {x : Box lam // x.1.1 < m} := by
  have e : ∀ v : Box lam → ℕ, Nat.card {x : Box lam // v x < m} =
      (Finset.univ.filter (fun x => v x < m)).card := by
    intro v; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [e, e]
  have hm : ∀ v : Box lam → ℕ, ∀ x ∈ (Finset.univ.filter (fun x => v x < m)),
      (fun x : Box lam => x.1.2) x ∈ lam.cells.image Prod.snd := by
    intro v x _
    exact Finset.mem_image_of_mem _ x.2
  rw [Finset.card_eq_sum_card_fiberwise (hm u), Finset.card_eq_sum_card_fiberwise (hm (fun x => x.1.1))]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : lam.colLen j ≤ m
  · apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨?_, hx.2⟩
    have : (x.1.1, x.1.2) ∈ lam := (YoungDiagram.mem_cells _).mp x.2
    rw [YoungDiagram.mem_iff_lt_colLen, hx.2] at this
    omega
  · rw [not_le] at hj
    have h1 : ((Finset.univ.filter (fun x : Box lam => u x < m)).filter (fun x => x.1.2 = j)).card ≤ m := by
      have := Finset.card_le_card_of_injOn (s := ((Finset.univ.filter (fun x : Box lam => u x < m)).filter
        (fun x => x.1.2 = j))) (t := Finset.range m) u (by
          intro x hx
          simp at hx ⊢
          exact hx.1) (by
          intro x hx x' hx' hxx
          simp at hx hx'
          exact hu x x' (hx.2.trans hx'.2.symm) hxx)
      simpa using this
    refine h1.trans ?_
    have hmem : ∀ i : Fin m, ((i : ℕ), j) ∈ lam.cells := by
      intro i
      rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen]
      omega
    have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin m)))
      (t := ((Finset.univ.filter (fun x : Box lam => x.1.1 < m)).filter (fun x => x.1.2 = j)))
      (fun i => ⟨((i : ℕ), j), hmem i⟩) (by
        intro i _
        simp) (by
        intro i _ i' _ hii
        have := congrArg (fun x : Box lam => x.1.1) hii
        exact Fin.ext this)
    simpa using this

lemma dom_of_ne (lam : YoungDiagram) (c : Side lam → ℕ)
    (h : (∑ σ : CP lam, ind (∀ p, c (Wof σ.1 p) = c p) * sg σ.1) ≠ 0) (m : ℕ) :
    Nat.card {p : Side lam // c p < m} ≤ 2 * ∑ i ∈ Finset.range m, lam.rowLen i := by
  have hinj : ∀ x x' : Box lam, x.1.2 = x'.1.2 → c (x, true) = c (x', true) → x = x' := by
    intro x x' h1 h2
    by_contra hne
    exact h (vanish (fun x : Box lam => x.1.2) c x x' hne h1 h2)
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hσ' : ∀ p, c (Wof σ.1 p) = c p := by
    by_contra hcon
    rw [ind_neg hcon, zero_mul] at hσ; exact hσ rfl
  rw [Wof_cond] at hσ'
  have h1 : Nat.card {p : Side lam // c p < m} = Nat.card {x : Box lam // c (x, true) < m} +
      Nat.card {x : Box lam // c (x, false) < m} := by
    rw [← Nat.card_sum]
    apply Nat.card_congr
    exact ⟨fun p => if hp : p.1.2 = true then Sum.inl ⟨p.1.1, by rw [← hp]; exact p.2⟩ else
      Sum.inr ⟨p.1.1, by rw [← Bool.eq_false_iff.mpr hp]; exact p.2⟩,
      fun x => Sum.elim (fun x => ⟨(x.1, true), x.2⟩) (fun x => ⟨(x.1, false), x.2⟩) x,
      by rintro ⟨⟨x, b⟩, hp⟩; cases b <;> simp,
      by rintro (x | x) <;> simp⟩
  have h2 : Nat.card {x : Box lam // c (x, false) < m} = Nat.card {x : Box lam // c (x, true) < m} := by
    symm
    apply Nat.card_congr
    exact Equiv.subtypeEquiv σ.1 (fun x => by rw [hσ'])
  rw [h1, h2, ← rowcount]
  have := colinj lam (fun x => c (x, true)) hinj m
  omega

end D

section E

lemma natcard_ind {α : Type} [Fintype α] (P : α → Prop) :
    (Nat.card {x // P x} : ℝ) = ∑ x, ind (P x) := by
  unfold ind
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

noncomputable def GG (o : Prop) (lam : YoungDiagram) : MvPolynomial ℕ+ ℝ :=
  ∑ σ : CP lam, ∑ B : BO o lam, sg σ.1 • PW (Wof σ.1) B.1

lemma PW_comm {X : Type} (W B : Equiv.Perm X) : PW W B = PW B W := by
  have h : ∀ S T : Set (Equiv.Perm X), S = T →
      (∏ᶠ q : Orb S, (MvPolynomial.X (Nat.card {x // (Quotient.mk _ x : Orb S) = q} / 2).toPNat' :
        MvPolynomial ℕ+ ℝ)) =
      ∏ᶠ q : Orb T, (MvPolynomial.X (Nat.card {x // (Quotient.mk _ x : Orb T) = q} / 2).toPNat' :
        MvPolynomial ℕ+ ℝ) := by
    rintro S _ rfl; rfl
  exact h _ _ (Set.pair_comm _ _)

lemma swap5 {S S' B B' K : Type} [Fintype S] [Fintype S'] [Fintype B] [Fintype B'] [Fintype K]
    (f : S → B' → K → ℝ) (g : S' → B → K → ℝ) :
    ∑ σ, ∑ b, ∑ σ', ∑ b', ∑ k, f σ b' k * g σ' b k =
      ∑ k, (∑ σ, ∑ b', f σ b' k) * (∑ σ', ∑ b, g σ' b k) := by
  have h1 : ∀ σ b σ', ∑ b', ∑ k, f σ b' k * g σ' b k = ∑ k, (∑ b', f σ b' k) * g σ' b k := by
    intro σ b σ'
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => by rw [Finset.sum_mul])
  have h2 : ∀ σ b, ∑ σ', ∑ b', ∑ k, f σ b' k * g σ' b k =
      ∑ k, (∑ b', f σ b' k) * ∑ σ', g σ' b k := by
    intro σ b
    rw [Finset.sum_congr rfl (fun σ' _ => h1 σ b σ'), Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => by rw [Finset.mul_sum])
  have h3 : ∀ σ, ∑ b, ∑ σ', ∑ b', ∑ k, f σ b' k * g σ' b k =
      ∑ k, (∑ b', f σ b' k) * ∑ σ', ∑ b, g σ' b k := by
    intro σ
    rw [Finset.sum_congr rfl (fun b _ => h2 σ b), Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => by rw [← Finset.mul_sum, Finset.sum_comm])
  rw [Finset.sum_congr rfl (fun σ _ => h3 σ), Finset.sum_comm]
  exact Finset.sum_congr rfl (fun k _ => by rw [← Finset.sum_mul])

lemma swap4 {S S' B B' : Type} [Fintype S] [Fintype S'] [Fintype B] [Fintype B']
    (F : S' → B' → S → B → ℝ) :
    ∑ σ', ∑ b', ∑ σ, ∑ b, F σ' b' σ b = ∑ σ, ∑ b, ∑ σ', ∑ b', F σ' b' σ b := by
  calc ∑ σ', ∑ b', ∑ σ, ∑ b, F σ' b' σ b = ∑ p : S' × B', ∑ q : S × B, F p.1 p.2 q.1 q.2 := by
        simp only [Fintype.sum_prod_type]
    _ = ∑ q : S × B, ∑ p : S' × B', F p.1 p.2 q.1 q.2 := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

lemma CP_tm {o : Prop} {lam : YoungDiagram} (σ : CP lam) (B : BO o lam) : TwoMatch (Wof σ.1) B.1 :=
  ⟨Wof_invol _, B.2.1, Wof_ne _, B.2.2.1⟩
lemma CP_tm' {o : Prop} {lam : YoungDiagram} (σ : CP lam) (B : BO o lam) : TwoMatch B.1 (Wof σ.1) :=
  ⟨B.2.1, Wof_invol _, B.2.2.1, Wof_ne _⟩

lemma Bsum {o : Prop} {lam mu : YoungDiagram} (k : Side lam ≃ Side mu)
    (hk : o → ∀ x, (k x).2 = x.2) (σ : CP lam) :
    ∑ B : BO o mu, ind (∀ x, k (Wof σ.1 x) = B.1 (k x)) =
      ind (∀ x, (k (Wof σ.1 x)).1.1.1 = (k x).1.1.1) := by
  by_cases h : ∀ x, (k (Wof σ.1 x)).1.1.1 = (k x).1.1.1
  · rw [ind_pos h]
    have hap : ∀ y, (k.permCongr (Wof σ.1)) y = k (Wof σ.1 (k.symm y)) := fun y => rfl
    let B0 : BO o mu := ⟨k.permCongr (Wof σ.1), by
      intro y; rw [hap, hap, Equiv.symm_apply_apply, Wof_invol, Equiv.apply_symm_apply], by
      intro y hy
      rw [hap] at hy
      have := congrArg k.symm hy
      rw [Equiv.symm_apply_apply] at this
      exact Wof_ne _ _ this, by
      intro y; rw [hap, h, Equiv.apply_symm_apply], by
      intro ho y
      rw [hap, hk ho, Wof_snd, ← hk ho, Equiv.apply_symm_apply]⟩
    rw [Finset.sum_eq_single B0]
    · apply ind_pos
      intro x
      show _ = k (Wof σ.1 (k.symm (k x)))
      rw [Equiv.symm_apply_apply]
    · intro B _ hB
      apply ind_neg
      intro hh
      apply hB
      apply Subtype.ext
      ext1 y
      show _ = k (Wof σ.1 (k.symm y))
      rw [hh, Equiv.apply_symm_apply]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ind_neg h]
    apply Finset.sum_eq_zero
    intro B _
    apply ind_neg
    intro hh
    apply h
    intro x
    rw [hh, B.2.2.2.1]

lemma Bsum' {o : Prop} {lam mu : YoungDiagram} (k : Side lam ≃ Side mu)
    (hk : o → ∀ x, (k x).2 = x.2) (σ : CP mu) :
    ∑ B : BO o lam, ind (∀ x, k (B.1 x) = Wof σ.1 (k x)) =
      ind (∀ x, (k.symm (Wof σ.1 x)).1.1.1 = (k.symm x).1.1.1) := by
  rw [← Bsum (o := o) k.symm (fun ho x => by rw [← hk ho, Equiv.apply_symm_apply]) σ]
  apply Finset.sum_congr rfl
  intro B _
  apply ind_congr
  constructor
  · intro h y
    rw [Equiv.symm_apply_eq, h, Equiv.apply_symm_apply]
  · intro h x
    have := h (k x)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq] at this
    exact this.symm

lemma sidecount (lam : YoungDiagram) (m : ℕ) :
    Nat.card {p : Side lam // p.1.1.1 < m} = 2 * ∑ i ∈ Finset.range m, lam.rowLen i := by
  rw [← rowcount]
  have : {p : Side lam // p.1.1.1 < m} ≃ {x : Box lam // x.1.1 < m} × Bool :=
    ⟨fun p => (⟨p.1.1, p.2⟩, p.1.2), fun q => ⟨(q.1.1, q.2), q.1.2⟩, fun p => rfl, fun q => rfl⟩
  rw [Nat.card_congr this, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]

lemma eq_of_rowLen {lam mu : YoungDiagram}
    (h : ∀ m, ∑ i ∈ Finset.range m, lam.rowLen i = ∑ i ∈ Finset.range m, mu.rowLen i) : lam = mu := by
  have h1 : ∀ i, lam.rowLen i = mu.rowLen i := by
    intro i
    have h2 := h (i + 1)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, h i] at h2
    omega
  apply YoungDiagram.ext
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_iff_lt_rowLen, h1]

lemma GG_orth (o : Prop) (a : ℝ) (ha : a = if o then 1 else 2) (lam mu : YoungDiagram) (hne : lam ≠ mu) :
    scalar a (GG o lam) (GG o mu) = 0 := by
  have hsn : ∀ (nu : YoungDiagram) (σ : CP nu) (B : BO o nu),
      o → (∀ x : Side nu, (Wof σ.1 x).2 = !x.2) ∧ (∀ x : Side nu, (B.1 x).2 = !x.2) :=
    fun nu σ B ho => ⟨Wof_snd _, B.2.2.2.2 ho⟩
  have e1 : scalar a (GG o lam) (GG o mu) = ∑ σ : CP lam, ∑ B : BO o lam, ∑ σ' : CP mu, ∑ B' : BO o mu,
      ∑ k : Side lam ≃ Side mu,
        (ind (o → ∀ x, (k x).2 = x.2) * (ind (∀ x, k (Wof σ.1 x) = B'.1 (k x)) * sg σ.1)) *
          (ind (∀ x, k (B.1 x) = Wof σ'.1 (k x)) * sg σ'.1) := by
    rw [← scalarL_apply]
    unfold GG
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, scalarL_apply]
    simp only [Finset.mul_sum]
    rw [swap4]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun B _ =>
      Finset.sum_congr rfl fun σ' _ => Finset.sum_congr rfl fun B' _ => ?_
    rw [PW_comm (Wof σ'.1) B'.1, scalar_PW (CP_tm σ B) (CP_tm' σ' B') o Prod.snd Prod.snd
      (hsn lam σ B) (fun ho => (hsn mu σ' B' ho).symm) a ha, natcard_ind, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ind_and, ind_and]
    ring
  rw [e1, swap5]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : o → ∀ x, (k x).2 = x.2
  swap
  · rw [ind_neg hk]; simp
  by_contra hcon
  have h1 := left_ne_zero_of_mul hcon
  have h2 := right_ne_zero_of_mul hcon
  have h1' : (∑ σ : CP lam, ind (∀ p, (k (Wof σ.1 p)).1.1.1 = (k p).1.1.1) * sg σ.1) ≠ 0 := by
    intro h0
    apply h1
    rw [← h0]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Bsum k hk σ, Finset.sum_mul, ind_pos hk]
    simp
  have h2' : (∑ σ : CP mu, ind (∀ p, (k.symm (Wof σ.1 p)).1.1.1 = (k.symm p).1.1.1) * sg σ.1) ≠ 0 := by
    intro h0
    apply h2
    rw [← h0]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Bsum' k hk σ, Finset.sum_mul]
  have d1 := dom_of_ne lam (fun p => (k p).1.1.1) h1'
  have d2 := dom_of_ne mu (fun p => (k.symm p).1.1.1) h2'
  apply hne
  apply eq_of_rowLen
  intro m
  have c1 : Nat.card {p : Side lam // (k p).1.1.1 < m} = Nat.card {p : Side mu // p.1.1.1 < m} :=
    Nat.card_congr (Equiv.subtypeEquiv k (fun x => Iff.rfl))
  have c2 : Nat.card {p : Side mu // (k.symm p).1.1.1 < m} = Nat.card {p : Side lam // p.1.1.1 < m} :=
    Nat.card_congr (Equiv.subtypeEquiv k.symm (fun x => Iff.rfl))
  have d1 := d1 m
  have d2 := d2 m
  rw [c1, sidecount] at d1
  rw [c2, sidecount] at d2
  omega

end E

section F

lemma psum_prod_coeff {Q : Type} [Fintype Q] [DecidableEq Q] (N : ℕ) (s : Q → ℕ) (γ : Fin N →₀ ℕ) :
    MvPolynomial.coeff γ (∏ q, MvPolynomial.psum (Fin N) ℝ (s q)) =
      ∑ C : Q → Fin N, ind (∀ i, ∑ q, (if C q = i then s q else 0) = γ i) := by
  have h1 : ∀ q, MvPolynomial.psum (Fin N) ℝ (s q) =
      ∑ i : Fin N, MvPolynomial.monomial (Finsupp.single i (s q)) (1 : ℝ) := by
    intro q
    unfold MvPolynomial.psum
    apply Finset.sum_congr rfl
    intro i _
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [Finset.prod_congr rfl (fun q _ => h1 q), Finset.prod_univ_sum, Fintype.piFinset_univ,
    MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro C _
  rw [← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial]
  unfold ind
  congr 1
  apply propext
  rw [Finsupp.ext_iff]
  apply forall_congr'
  intro i
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]

lemma natcard_ind' {α : Type} [Fintype α] (P : α → Prop) :
    (Nat.card {x // P x} : ℝ) = ∑ x, ind (P x) := by
  unfold ind
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma face_two {X : Type} [Finite X] {W B : Equiv.Perm X} (h : TwoMatch W B) (q : Orb {W, B}) :
    Nat.card {x // omk {W, B} x = q} = 2 * hd W B q := by
  obtain ⟨x, rfl⟩ := orb_mk_surj q
  rw [face_card h, hd_mk h]

lemma mcoef_PW {X : Type} [Fintype X] {W B : Equiv.Perm X} (h : TwoMatch W B) (mu : YoungDiagram) :
    monomialCoeff mu (PW W B) = ∑ c : X → Fin mu.card,
      ind (∀ i, Nat.card {p // c p = i} = 2 * mu.rowLen i) *
        (ind (∀ p, c (W p) = c p) * ind (∀ p, c (B p) = c p)) := by
  have : Finite (Orb {W, B}) := Quotient.finite _
  have : Fintype (Orb {W, B}) := Fintype.ofFinite _
  unfold monomialCoeff PW
  rw [finprod_eq_prod_of_fintype, map_prod]
  simp only [MvPolynomial.aeval_X]
  have h1 : ∀ q : Orb {W, B}, (((hd W B q).toPNat' : ℕ+) : ℕ) = hd W B q := by
    intro q; rw [Nat.toPNat'_coe, if_pos (hd_pos h _)]
  simp only [h1]
  rw [psum_prod_coeff]
  simp only [← ind_and]
  rw [← natcard_ind', ← natcard_ind']
  congr 1
  symm
  have e2 : {c : X → Fin mu.card // (∀ i, Nat.card {p // c p = i} = 2 * mu.rowLen i) ∧
      (∀ p, c (W p) = c p) ∧ (∀ p, c (B p) = c p)} ≃
      {f : {c : X → Fin mu.card // ∀ g ∈ ({W, B} : Set (Equiv.Perm X)), ∀ x, c (g x) = c x} //
        ∀ i, Nat.card {p // f.1 p = i} = 2 * mu.rowLen i} :=
    ⟨fun c => ⟨⟨c.1, by
        rintro g (rfl | rfl)
        · exact c.2.2.1
        · exact c.2.2.2⟩, c.2.1⟩,
      fun f => ⟨f.1.1, f.2, f.1.2 W (by simp), f.1.2 B (by simp)⟩, fun c => rfl, fun f => rfl⟩
  rw [Nat.card_congr e2]
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (invEquiv {W, B} (Fin mu.card)) (fun f => ?_)
  apply forall_congr'
  intro i
  have h3 : Nat.card {p // f.1 p = i} =
      ∑ q : Orb {W, B}, (if invEquiv {W, B} (Fin mu.card) f q = i then 2 * hd W B q else 0) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_sum_card_fiberwise (f := fun p => omk {W, B} p) (t := Finset.univ)
        (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    apply Finset.sum_congr rfl
    intro q _
    have h4 : ∀ p, omk {W, B} p = q → invEquiv {W, B} (Fin mu.card) f q = f.1 p := by
      rintro p rfl; rfl
    split_ifs with h5
    · rw [← face_two h, Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun hh => hh.2
      · intro hh
        exact ⟨by rw [← h4 p hh, h5], hh⟩
    · rw [Finset.card_eq_zero]
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
      intro hh hq
      exact h5 (by rw [h4 p hq, hh])
  rw [h3]
  have h6 : ∑ q : Orb {W, B}, (if invEquiv {W, B} (Fin mu.card) f q = i then 2 * hd W B q else 0) =
      2 * ∑ q : Orb {W, B}, (if invEquiv {W, B} (Fin mu.card) f q = i then hd W B q else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    split_ifs <;> simp
  rw [h6]
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  omega

end F

section G

noncomputable def mcL (mu : YoungDiagram) : MvPolynomial ℕ+ ℝ →ₗ[ℝ] ℝ :=
  (MvPolynomial.lcoeff ℝ (Finsupp.equivFunOnFinite.symm fun i : Fin mu.card => mu.rowLen i)).comp
    (MvPolynomial.aeval (fun d : ℕ+ => MvPolynomial.psum (Fin mu.card) ℝ (d : ℕ))).toLinearMap

lemma mcL_apply (mu : YoungDiagram) (f) : mcL mu f = monomialCoeff mu f := rfl

lemma mc_GG (o : Prop) (lam mu : YoungDiagram) : monomialCoeff mu (GG o lam) =
    ∑ c : Side lam → Fin mu.card, ind (∀ i, Nat.card {p // c p = i} = 2 * mu.rowLen i) *
      ((∑ σ : CP lam, ind (∀ p, c (Wof σ.1 p) = c p) * sg σ.1) *
        (∑ B : BO o lam, ind (∀ p, c (B.1 p) = c p))) := by
  rw [← mcL_apply]
  unfold GG
  simp only [map_sum, map_smul, smul_eq_mul, mcL_apply]
  have h1 : ∀ (σ : CP lam) (B : BO o lam), sg σ.1 * monomialCoeff mu (PW (Wof σ.1) B.1) =
      ∑ c : Side lam → Fin mu.card, sg σ.1 * (ind (∀ i, Nat.card {p // c p = i} = 2 * mu.rowLen i) *
        (ind (∀ p, c (Wof σ.1 p) = c p) * ind (∀ p, c (B.1 p) = c p))) := by
    intro σ B
    rw [mcoef_PW (CP_tm σ B), Finset.mul_sum]
    exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
  simp only [h1]
  have h2 : ∀ σ : CP lam, ∑ B : BO o lam, ∑ c : Side lam → Fin mu.card,
      sg σ.1 * (ind (∀ i, Nat.card {p // c p = i} = 2 * mu.rowLen i) *
        (ind (∀ p, c (Wof σ.1 p) = c p) * ind (∀ p, c (B.1 p) = c p))) =
      ∑ c : Side lam → Fin mu.card, ∑ B : BO o lam,
      sg σ.1 * (ind (∀ i, Nat.card {p // c p = i} = 2 * mu.rowLen i) *
        (ind (∀ p, c (Wof σ.1 p) = c p) * ind (∀ p, c (B.1 p) = c p))) := fun σ => Finset.sum_comm
  rw [Finset.sum_congr rfl (fun σ _ => h2 σ), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B _
  ring

lemma rowLen_ge (mu : YoungDiagram) {i : ℕ} (h : mu.card ≤ i) : mu.rowLen i = 0 := by
  by_contra hne
  have h1 : (i, 0) ∈ mu := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
  have h2 : (Finset.range (i + 1)).card ≤ mu.cells.card := by
    apply Finset.card_le_card_of_injOn (fun i' => (i', 0))
    · intro i' hi'
      have : i' ≤ i := by simpa [Nat.lt_succ_iff] using hi'
      exact Finset.mem_coe.mpr ((YoungDiagram.mem_cells _).mpr (mu.up_left_mem this le_rfl h1))
    · intro a _ b _ hab
      exact congrArg Prod.fst hab
  rw [Finset.card_range] at h2
  have h3 : mu.cells.card = mu.card := rfl
  omega

lemma sum_rowLen (mu : YoungDiagram) : ∑ i ∈ Finset.range mu.card, mu.rowLen i = mu.card := by
  rw [← rowcount]
  conv_rhs => rw [← card_box]
  apply Nat.card_congr
  apply Equiv.subtypeUnivEquiv
  intro x
  by_contra hx
  have h1 := rowLen_ge mu (not_lt.mp hx)
  have h2 : (x.1.1, x.1.2) ∈ mu := (YoungDiagram.mem_cells _).mp x.2
  rw [YoungDiagram.mem_iff_lt_rowLen] at h2
  omega

lemma content_lt {lam mu : YoungDiagram} (c : Side lam → Fin mu.card)
    (hc : ∀ i, Nat.card {p // c p = i} = 2 * mu.rowLen i) (m : ℕ) :
    Nat.card {p : Side lam // (c p : ℕ) < m} = 2 * ∑ i ∈ Finset.range m, mu.rowLen i := by
  have h1 : ∑ i ∈ Finset.range m, mu.rowLen i =
      ∑ i ∈ Finset.range mu.card, if i < m then mu.rowLen i else 0 := by
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_subset
    · intro i hi
      simp at hi ⊢; exact hi.2
    · intro i hi hi'
      apply rowLen_ge
      simp at hi hi'
      by_contra hcon
      have := hi' (not_le.mp hcon)
      omega
  rw [h1, Finset.sum_range (fun i => if i < m then mu.rowLen i else 0), Finset.mul_sum,
    Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with hi
  · rw [← hc i, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h]; exact hi, h⟩
  · rw [mul_zero, Finset.card_eq_zero]
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    intro h h'
    exact hi (by rw [← h']; exact h)

lemma card_side (lam : YoungDiagram) : Nat.card (Side lam) = 2 * lam.card := by
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]
  congr 1
  exact card_box lam

lemma GG_tri (o : Prop) (lam mu : YoungDiagram) (h : ¬ Dominated mu lam) :
    monomialCoeff mu (GG o lam) = 0 := by
  rw [mc_GG]
  apply Finset.sum_eq_zero
  intro c _
  by_contra hne
  have h1 := left_ne_zero_of_mul hne
  have h2 := left_ne_zero_of_mul (right_ne_zero_of_mul hne)
  have hc : ∀ i, Nat.card {p // c p = i} = 2 * mu.rowLen i := by
    by_contra hcon
    exact h1 (ind_neg hcon)
  have h3 : (∑ σ : CP lam, ind (∀ p, ((c (Wof σ.1 p) : Fin mu.card) : ℕ) = (c p : ℕ)) * sg σ.1) ≠ 0 := by
    intro h0
    apply h2
    rw [← h0]
    apply Finset.sum_congr rfl
    intro σ _
    congr 1
    apply ind_congr
    exact forall_congr' (fun p => Fin.ext_iff)
  have h4 := dom_of_ne lam (fun p => (c p : ℕ)) h3
  apply h
  constructor
  · have h5 := content_lt c hc mu.card
    rw [sum_rowLen] at h5
    have h6 : Nat.card {p : Side lam // (c p : ℕ) < mu.card} = Nat.card (Side lam) :=
      Nat.card_congr (Equiv.subtypeUnivEquiv (fun p => (c p).2))
    rw [h6, card_side] at h5
    omega
  · intro m
    have h5 := h4 m
    rw [content_lt c hc m] at h5
    omega

lemma fiber_two {X γ : Type} [Fintype X] (c : X → γ) (i : γ) (h : Nat.card {p // c p = i} = 2)
    {a b d : X} (ha : c a = i) (hb : c b = i) (hd : c d = i) (hab : a ≠ b) (had : a ≠ d) : b = d := by
  by_contra hbd
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have h1 : ({a, b, d} : Finset X) ⊆ Finset.univ.filter (fun p => c p = i) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl <;> assumption
  have h2 := Finset.card_le_card h1
  rw [Finset.card_eq_three.mpr ⟨a, b, d, hab, had, hbd, rfl⟩] at h2
  omega

lemma GG_norm (o : Prop) (lam mu : YoungDiagram) (hcard : mu.card = lam.card)
    (hrow : ∀ i, mu.rowLen i ≤ 1) : monomialCoeff mu (GG o lam) = (lam.card.factorial : ℝ) := by
  have hone : ∀ i : Fin mu.card, mu.rowLen i = 1 := by
    intro i
    by_contra hne
    have h1 : mu.rowLen i < 1 := lt_of_le_of_ne (hrow i) hne
    have h2 := Finset.sum_lt_sum (s := Finset.range mu.card) (f := fun i => mu.rowLen i) (g := fun _ => 1)
      (fun i _ => hrow i) ⟨i, Finset.mem_range.mpr i.2, h1⟩
    rw [sum_rowLen] at h2
    simp at h2
  rw [mc_GG]
  let W1 : BO o lam := ⟨Wof 1, Wof_invol _, Wof_ne _, by rintro ⟨x, b⟩; cases b <;> rfl,
    fun _ => Wof_snd _⟩
  let S1 : CP lam := ⟨1, fun x => rfl⟩
  have key : ∀ c : Side lam → Fin mu.card, ind (∀ i, Nat.card {p // c p = i} = 2 * mu.rowLen i) *
      ((∑ σ : CP lam, ind (∀ p, c (Wof σ.1 p) = c p) * sg σ.1) *
        (∑ B : BO o lam, ind (∀ p, c (B.1 p) = c p))) =
      ind ((∀ i, Nat.card {p // c p = i} = 2) ∧ ∀ x, c (x, false) = c (x, true)) := by
    intro c
    have hcc : (∀ i, Nat.card {p // c p = i} = 2 * mu.rowLen i) ↔ ∀ i, Nat.card {p // c p = i} = 2 := by
      apply forall_congr'
      intro i; rw [hone]
    rw [ind_congr hcc, ind_and]
    by_cases hc : ∀ i, Nat.card {p // c p = i} = 2
    swap
    · rw [ind_neg hc]; simp
    rw [ind_pos hc, one_mul, one_mul]
    have pair : ∀ (σ : CP lam) (B : BO o lam), (∀ p, c (Wof σ.1 p) = c p) → (∀ p, c (B.1 p) = c p) →
        σ = S1 ∧ B.1 = Wof σ.1 := by
      intro σ B h1 h2
      have h3 : ∀ p, B.1 p = Wof σ.1 p := fun p =>
        fiber_two c (c p) (hc _) rfl (h2 p) (h1 p) (B.2.2.1 p).symm (Wof_ne _ p).symm
      refine ⟨?_, Equiv.ext h3⟩
      apply Subtype.ext
      ext1 x
      apply Subtype.ext
      apply Prod.ext
      · have h4 := B.2.2.2.1 (x, true)
        rw [h3] at h4
        exact h4
      · exact σ.2 x
    have hW1 : (∀ p, c (Wof S1.1 p) = c p) ↔ ∀ x, c (x, false) = c (x, true) := Wof_cond _ c
    by_cases hE : ∀ x, c (x, false) = c (x, true)
    · rw [ind_pos hE]
      have hW1' := hW1.mpr hE
      rw [Finset.sum_eq_single S1, Finset.sum_eq_single W1, ind_pos hW1']
      · simp [S1, sg]
      · intro B _ hB
        apply ind_neg
        intro hh
        exact hB (Subtype.ext (pair S1 B hW1' hh).2)
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro σ _ hσ
        rw [ind_neg, zero_mul]
        intro hh
        exact hσ (pair σ W1 hh hW1').1
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ind_neg hE]
      by_contra hne
      obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hne)
      obtain ⟨B, -, hB⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
      have hσ' : ∀ p, c (Wof σ.1 p) = c p := by
        by_contra hcon; exact left_ne_zero_of_mul hσ (ind_neg hcon)
      have hB' : ∀ p, c (B.1 p) = c p := by
        by_contra hcon; exact hB (ind_neg hcon)
      have h1 := (pair σ B hσ' hB').1
      rw [h1] at hσ'
      exact hE (hW1.mp hσ')
  rw [Finset.sum_congr rfl (fun c _ => key c), ← natcard_ind]
  congr 1
  have hcb : Fintype.card (Box lam) = Fintype.card (Fin mu.card) := by
    rw [← Nat.card_eq_fintype_card, card_box, Fintype.card_fin, hcard]
  have hbij : Nat.card (Box lam ≃ Fin mu.card) = Nat.card {c : Side lam → Fin mu.card //
      (∀ i, Nat.card {p // c p = i} = 2) ∧ ∀ x, c (x, false) = c (x, true)} := by
    apply Nat.card_eq_of_bijective (fun u => ⟨fun p => u p.1, by
      refine ⟨fun i => ?_, fun x => rfl⟩
      have : {p : Side lam // u p.1 = i} ≃ Bool :=
        ⟨fun p => p.1.2, fun b => ⟨(u.symm i, b), by simp⟩, by
          rintro ⟨⟨x, b⟩, hp⟩
          apply Subtype.ext
          simp at hp ⊢
          rw [← hp]; simp, fun b => rfl⟩
      rw [Nat.card_congr this, Nat.card_eq_fintype_card, Fintype.card_bool]⟩)
    constructor
    · intro u u' huu
      ext1 x
      exact congrFun (congrArg Subtype.val huu) (x, true)
    · rintro ⟨c, hc1, hc2⟩
      have hinj : Function.Injective (fun x => c (x, true)) := by
        intro x x' hxx
        by_contra hne
        have := fiber_two c (c (x, true)) (hc1 _) (a := (x, true)) (b := (x, false)) (d := (x', true))
          rfl (hc2 x) hxx.symm (by simp) (by simp [hne])
        simp at this
      refine ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcb⟩), ?_⟩
      apply Subtype.ext
      funext p
      rcases p with ⟨x, b⟩
      cases b
      · exact (hc2 x).symm
      · rfl
  rw [← hbij, Nat.card_eq_fintype_card, Fintype.card_equiv (Fintype.equivOfCardEq hcb),
    ← Nat.card_eq_fintype_card, card_box]

end G

section R

lemma two_col {X : Type} {W B : Equiv.Perm X} (h : TwoMatch W B) :
    ∃ s : X → Bool, (∀ x, s (W x) = !(s x)) ∧ ∀ x, s (B x) = !(s x) := by
  have hr : ∀ q : Orb {W, B}, ∃ x, omk {W, B} x = q := fun q => orb_mk_surj q
  choose r hr using hr
  have hx0 : ∀ x, ∃ i c, x = wlk W B (r (omk _ x)) i c := fun x => wlk_surj h (hr (omk _ x)).symm
  choose I c hIc using hx0
  have key : ∀ q i d, c (wlk W B (r q) i d) = d := by
    intro q i d
    have e1 : omk {W, B} (wlk W B (r q) i d) = q := by rw [wlk_mk, hr]
    have e2 := hIc (wlk W B (r q) i d)
    rw [e1, wlk_inj h] at e2
    exact e2.1.symm
  have form : ∀ x, ∃ q i d, x = wlk W B (r q) i d := fun x => ⟨_, _, _, hIc x⟩
  refine ⟨c, fun x => ?_, fun x => ?_⟩
  · obtain ⟨q, i, d, rfl⟩ := form x
    rw [wlk_W h, key, key]
  · obtain ⟨q, i, d, rfl⟩ := form x
    cases d
    · rw [wlk_B0 h, key, key]; rfl
    · rw [wlk_B1 h, key, key]; rfl

lemma orb_single_iff {X : Type} [Finite X] (σ : Equiv.Perm X) (x y : X) :
    omk {σ} x = omk {σ} y ↔ σ.SameCycle x y := by
  constructor
  · intro h
    have := orb_inv (S := {σ}) (fun y => σ.SameCycle x y) (by
      rintro g rfl y
      exact propext Equiv.Perm.sameCycle_apply_right) h
    exact this.mp (Equiv.Perm.SameCycle.refl _ _)
  · rintro ⟨i, hi⟩
    have hm : σ ^ i ∈ Subgroup.closure {σ} :=
      Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton _)) i
    rw [← hi]
    symm
    exact Quotient.sound ⟨⟨σ ^ i, hm⟩, rfl⟩

lemma card_orb_single {X : Type} [Fintype X] (σ : Equiv.Perm X) :
    Nat.card (Orb {σ}) = Nat.card {x // σ x = x} + σ.cycleFactorsFinset.card := by
  rw [← Nat.card_eq_finsetCard, ← Nat.card_sum]
  let F : X → {x // σ x = x} ⊕ {c // c ∈ σ.cycleFactorsFinset} := fun x =>
    if hx : σ x = x then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨σ.cycleOf x,
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hx)⟩
  have F1 : ∀ x (hx : σ x = x), F x = Sum.inl ⟨x, hx⟩ := fun x hx => dif_pos hx
  have F2 : ∀ x (hx : ¬ σ x = x), F x = Sum.inr ⟨σ.cycleOf x,
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hx)⟩ :=
    fun x hx => dif_neg hx
  have hF : ∀ g ∈ ({σ} : Set (Equiv.Perm X)), ∀ x, F (g x) = F x := by
    rintro g rfl x
    by_cases hx : g x = x
    · rw [hx]
    · have hx' : ¬ g (g x) = g x := fun h => hx (g.injective h)
      rw [F2 _ hx, F2 _ hx']
      congr 2
      exact Equiv.Perm.SameCycle.cycleOf_eq (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))
  apply Nat.card_eq_of_bijective (invEquiv {σ} _ ⟨F, hF⟩)
  constructor
  · intro q q' hqq
    obtain ⟨x, rfl⟩ := orb_mk_surj q
    obtain ⟨y, rfl⟩ := orb_mk_surj q'
    have h : F x = F y := hqq
    by_cases hx : σ x = x
    · by_cases hy : σ y = y
      · rw [F1 _ hx, F1 _ hy] at h
        have := congrArg Subtype.val (Sum.inl.inj h)
        simp only at this
        rw [this]
      · rw [F1 _ hx, F2 _ hy] at h; cases h
    · by_cases hy : σ y = y
      · rw [F2 _ hx, F1 _ hy] at h; cases h
      · rw [F2 _ hx, F2 _ hy] at h
        have := congrArg Subtype.val (Sum.inr.inj h)
        simp only at this
        rw [orb_single_iff]
        exact (Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support (Equiv.Perm.mem_support.mpr hx)
          (Equiv.Perm.mem_support.mpr hy)).mpr this
  · rintro (⟨x, hx⟩ | ⟨c, hc⟩)
    · exact ⟨omk _ x, F1 x hx⟩
    · obtain ⟨hc1, hc2⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
      obtain ⟨x, hx⟩ := hc1.nonempty_support
      have h1 := Equiv.Perm.cycle_is_cycleOf hx hc
      have hx' : ¬ σ x = x := by
        rw [← hc2 x hx]; exact Equiv.Perm.mem_support.mp hx
      refine ⟨omk _ x, (F2 x hx').trans ?_⟩
      congr 2
      exact h1.symm

lemma sign_orb {X : Type} [Fintype X] (σ : Equiv.Perm X) :
    (-1 : ℝ) ^ (Nat.card X - Nat.card (Orb {σ})) = sg σ := by
  have h1 := card_orb_single σ
  have h2 : Nat.card {x // σ x = x} + σ.support.card = Nat.card X := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ,
      ← Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x => σ x = x)]
    congr 1
  have h3 : Nat.card (Orb {σ}) ≤ Nat.card X :=
    Nat.card_le_card_of_surjective (omk {σ}) (fun q => orb_mk_surj q)
  unfold sg
  rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType]
  have h4 : σ.cycleType.card = σ.cycleFactorsFinset.card := by
    rw [Equiv.Perm.cycleType_def, Multiset.card_map]; rfl
  rw [h4]
  push_cast
  have h5 : σ.support.card + σ.cycleFactorsFinset.card =
      (Nat.card X - Nat.card (Orb {σ})) + 2 * σ.cycleFactorsFinset.card := by omega
  rw [h5, pow_add, pow_mul]; simp

lemma card_orb_Wof (lam : YoungDiagram) (σ : Equiv.Perm (Box lam)) :
    Nat.card (Orb {flipSide lam, Wof σ}) = Nat.card (Orb {σ}) := by
  have f1 : ∀ x b, omk {flipSide lam, Wof σ} (x, b) = omk {flipSide lam, Wof σ} (x, true) := by
    intro x b
    cases b
    · exact orb_mk (g := flipSide lam) (by simp) (x, true)
    · rfl
  symm
  apply Nat.card_eq_of_bijective (invEquiv {σ} (Orb {flipSide lam, Wof σ})
    ⟨fun x => omk _ (x, true), by
      rintro g rfl x
      show omk _ (g x, true) = omk _ (x, true)
      rw [← f1 (g x) false]
      exact orb_mk (g := Wof g) (by simp) (x, true)⟩)
  constructor
  · intro q q' h
    obtain ⟨x, rfl⟩ := orb_mk_surj q
    obtain ⟨y, rfl⟩ := orb_mk_surj q'
    have h1 : omk {flipSide lam, Wof σ} (x, true) = omk {flipSide lam, Wof σ} (y, true) := h
    exact orb_inv (fun p : Side lam => omk {σ} p.1) (by
      rintro g (rfl | rfl) ⟨x, b⟩
      · rfl
      · cases b
        · show omk {σ} (σ.symm x) = omk {σ} x
          rw [← orb_mk (S := {σ}) (g := σ) rfl (σ.symm x), Equiv.apply_symm_apply]
        · exact orb_mk (S := {σ}) (g := σ) rfl x) h1
  · intro q
    obtain ⟨⟨x, b⟩, rfl⟩ := orb_mk_surj q
    exact ⟨omk _ x, (f1 x b).symm⟩

end R

section Q

lemma PW_conj {X Y : Type} {W B : Equiv.Perm X} {W' B' : Equiv.Perm Y} (k : X ≃ Y)
    (hk1 : ∀ x, k (W x) = W' (k x)) (hk2 : ∀ x, k (B x) = B' (k x)) : PW W B = PW W' B' := by
  obtain ⟨e, he⟩ := orb_transport {W, B} {W', B'} k (by
    rintro g (rfl | rfl)
    · exact ⟨W', by simp, hk1⟩
    · exact ⟨B', by simp, hk2⟩) (by
    rintro g (rfl | rfl)
    · exact ⟨W, by simp, hk1⟩
    · exact ⟨B, by simp, hk2⟩)
  have hhd : ∀ q, hd W B q = hd W' B' (e q) := by
    intro q
    unfold hd
    congr 1
    apply Nat.card_congr
    refine Equiv.subtypeEquiv k (fun x => ?_)
    have := he x
    show omk _ x = q ↔ omk _ (k x) = e q
    rw [← this, e.apply_eq_iff_eq]
  unfold PW
  apply finprod_eq_of_bijective e e.bijective
  intro q
  rw [hhd]

def sh {X : Type} (t : X → Bool) (p : X × Bool) : Bool := xor p.2 (t p.1)

def phi {X : Type} (t : X → Bool) : Equiv.Perm (X × Bool) where
  toFun p := (p.1, sh t p)
  invFun p := (p.1, sh t p)
  left_inv := by rintro ⟨x, b⟩; simp [sh]
  right_inv := by rintro ⟨x, b⟩; simp [sh]

lemma phi_phi {X : Type} (t : X → Bool) (p) : phi t (phi t p) = p := (phi t).left_inv p
lemma phi_snd {X : Type} (t : X → Bool) (p) : (phi t p).2 = sh t p := rfl
lemma phi_fst {X : Type} (t : X → Bool) (p) : (phi t p).1 = p.1 := rfl
lemma sh_phi {X : Type} (t : X → Bool) (p) : sh t (phi t p) = p.2 := by
  rcases p with ⟨x, b⟩; simp [sh, phi]
lemma phi_flip {lam : YoungDiagram} (t : Box lam → Bool) (p) :
    phi t (flipSide lam p) = flipSide lam (phi t p) := by
  rcases p with ⟨x, b⟩
  show (x, xor (!b) (t x)) = (x, !(xor b (t x)))
  cases b <;> cases t x <;> rfl
lemma flip_eq {lam : YoungDiagram} (p : Side lam) : flipSide lam p = (p.1, !p.2) := rfl

def flips (o : Prop) {lam : YoungDiagram} (M : DecMap lam) (t : Box lam → Bool) : Prop :=
  (∀ p, sh t (M.white p) = !(sh t p)) ∧ (o → ∀ p, sh t (M.black p) = !(sh t p))

/-- the map attached to a column permutation, a row matching and a marking -/
def mk3 {o : Prop} {lam : YoungDiagram} (t : Box lam → Bool) (q : CP lam × BO o lam) : DecMap lam where
  white := phi t * Wof q.1.1 * phi t
  black := phi t * q.2.1 * phi t
  white_invol x := by simp only [Equiv.Perm.mul_apply, phi_phi, Wof_invol]
  white_ne x h := by
    have := congrArg (phi t) h
    simp only [Equiv.Perm.mul_apply, phi_phi] at this
    exact Wof_ne _ _ this
  black_invol x := by simp only [Equiv.Perm.mul_apply, phi_phi, q.2.2.1]
  black_ne x h := by
    have := congrArg (phi t) h
    simp only [Equiv.Perm.mul_apply, phi_phi] at this
    exact q.2.2.2.1 _ this
  white_col x := by
    have hw : ∀ p : Side lam, (Wof q.1.1 p).1.1.2 = p.1.1.2 := by
      rintro ⟨x, b⟩
      cases b
      · rw [Wof_f]
        have := q.1.2 (q.1.1.symm x)
        rw [Equiv.apply_symm_apply] at this
        exact this.symm
      · exact q.1.2 x
    simp only [Equiv.Perm.mul_apply, phi_fst, hw]
  black_row x := by simp only [Equiv.Perm.mul_apply, phi_fst, q.2.2.2.2.1]

lemma mk3_flips {o : Prop} {lam : YoungDiagram} (t : Box lam → Bool) (q : CP lam × BO o lam) :
    flips o (mk3 t q) t := by
  constructor
  · intro p
    show sh t (phi t (Wof q.1.1 (phi t p))) = _
    rw [sh_phi, Wof_snd, phi_snd]
  · intro ho p
    show sh t (phi t (q.2.1 (phi t p))) = _
    rw [sh_phi, q.2.2.2.2.2 ho, phi_snd]

lemma mk3_bij {o : Prop} {lam : YoungDiagram} (t : Box lam → Bool) :
    Function.Bijective (fun q : CP lam × BO o lam => (⟨mk3 t q, mk3_flips t q⟩ : {M // flips o M t})) := by
  constructor
  · rintro ⟨σ, B⟩ ⟨σ', B'⟩ h
    have h0 := congrArg Subtype.val h
    have h1 : phi t * Wof σ.1 * phi t = phi t * Wof σ'.1 * phi t := congrArg DecMap.white h0
    have h2 : phi t * B.1 * phi t = phi t * B'.1 * phi t := congrArg DecMap.black h0
    have h1 := mul_left_cancel (mul_right_cancel h1)
    have h2 := mul_left_cancel (mul_right_cancel h2)
    apply Prod.ext
    · apply Subtype.ext
      ext1 x
      have := congrArg (fun e : Equiv.Perm (Side lam) => (e (x, true)).1) h1
      exact this
    · exact Subtype.ext h2
  · rintro ⟨M, hM1, hM2⟩
    set W' := phi t * M.white * phi t with hW'
    have hWs : ∀ p, (W' p).2 = !p.2 := by
      intro p
      show sh t (M.white (phi t p)) = _
      rw [hM1, sh_phi]
    have hWi : ∀ p, W' (W' p) = p := by
      intro p
      simp only [hW', Equiv.Perm.mul_apply, phi_phi, M.white_invol]
    have hWc : ∀ p, (W' p).1.1.2 = p.1.1.2 := by
      intro p
      simp only [hW', Equiv.Perm.mul_apply, phi_fst, M.white_col]
    have hpt : ∀ x, W' (x, true) = ((W' (x, true)).1, false) := fun x => Prod.ext rfl (hWs _)
    have hpf : ∀ x, W' (x, false) = ((W' (x, false)).1, true) := fun x => Prod.ext rfl (hWs _)
    let σ : Equiv.Perm (Box lam) := ⟨fun x => (W' (x, true)).1, fun x => (W' (x, false)).1, by
      intro x
      show (W' ((W' (x, true)).1, false)).1 = x
      rw [← hpt, hWi], by
      intro x
      show (W' ((W' (x, false)).1, true)).1 = x
      rw [← hpf, hWi]⟩
    have hσ : Wof σ = W' := by
      ext1 p
      rcases p with ⟨x, b⟩
      cases b
      · exact (hpf x).symm
      · exact (hpt x).symm
    refine ⟨(⟨σ, fun x => hWc _⟩, ⟨phi t * M.black * phi t, ?_, ?_, ?_, ?_⟩), ?_⟩
    · intro p
      simp only [Equiv.Perm.mul_apply, phi_phi, M.black_invol]
    · intro p h
      have := congrArg (phi t) h
      simp only [Equiv.Perm.mul_apply, phi_phi] at this
      exact M.black_ne _ this
    · intro p
      simp only [Equiv.Perm.mul_apply, phi_fst, M.black_row]
    · intro ho p
      show sh t (M.black (phi t p)) = _
      rw [hM2 ho, sh_phi]
    · apply Subtype.ext
      have e1 : phi t * Wof σ * phi t = M.white := by
        rw [hσ, hW']; ext1 p; simp only [Equiv.Perm.mul_apply, phi_phi]
      have e2 : phi t * (phi t * M.black * phi t) * phi t = M.black := by
        ext1 p; simp only [Equiv.Perm.mul_apply, phi_phi]
      rcases M with ⟨w, b, _, _, _, _, _, _⟩
      simp only [mk3, DecMap.mk.injEq]
      exact ⟨e1, e2⟩

lemma numWhite_mk3 {o : Prop} {lam : YoungDiagram} (t : Box lam → Bool) (q : CP lam × BO o lam) :
    (-1 : ℝ) ^ (lam.card - numWhite (mk3 t q)) = sg q.1.1 := by
  have h1 : numWhite (mk3 t q) = Nat.card (Orb {q.1.1}) := by
    rw [← card_orb_Wof]
    obtain ⟨e, -⟩ := orb_transport {flipSide lam, (mk3 t q).white} {flipSide lam, Wof q.1.1} (phi t) (by
      rintro g (rfl | rfl)
      · exact ⟨flipSide lam, by simp, phi_flip t⟩
      · refine ⟨Wof q.1.1, by simp, fun x => ?_⟩
        show phi t (phi t (Wof q.1.1 (phi t x))) = _
        rw [phi_phi]) (by
      rintro g (rfl | rfl)
      · exact ⟨flipSide lam, by simp, phi_flip t⟩
      · refine ⟨(mk3 t q).white, by simp, fun x => ?_⟩
        show phi t (phi t (Wof q.1.1 (phi t x))) = _
        rw [phi_phi])
    exact Nat.card_congr e
  rw [h1, ← sign_orb, card_box]

instance decMap_finite (lam : YoungDiagram) : Finite (DecMap lam) :=
  Finite.of_injective (fun M : DecMap lam => (M.white, M.black)) (by
    rintro ⟨w, b, _, _, _, _, _, _⟩ ⟨w', b', _, _, _, _, _, _⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl)

lemma fixed_marking {o : Prop} {lam : YoungDiagram} [Fintype (DecMap lam)] (t : Box lam → Bool) :
    ∑ M : DecMap lam, ind (flips o M t) • ((-1 : ℝ) ^ (lam.card - numWhite M) • PW M.white M.black) =
      GG o lam := by
  have h1 : ∑ M : DecMap lam, ind (flips o M t) • ((-1 : ℝ) ^ (lam.card - numWhite M) • PW M.white M.black) =
      ∑ M : {M // flips o M t}, ((-1 : ℝ) ^ (lam.card - numWhite M.1) • PW M.1.white M.1.black) := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun M => flips o M t)) (by simp)
      (fun M => ((-1 : ℝ) ^ (lam.card - numWhite M) • PW M.white M.black)), Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro M _
    split_ifs with h
    · rw [ind_pos h, one_smul]
    · rw [ind_neg h, zero_smul]
  rw [h1, ← (mk3_bij (o := o) t).sum_comp, Fintype.sum_prod_type]
  unfold GG
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro B _
  simp only
  rw [numWhite_mk3]
  congr 1
  symm
  apply PW_conj (phi t)
  · intro x
    show _ = phi t (Wof σ.1 (phi t (phi t x)))
    rw [phi_phi]
  · intro x
    show _ = phi t (B.1 (phi t (phi t x)))
    rw [phi_phi]

lemma count_marks (o : Prop) {lam : YoungDiagram} (M : DecMap lam) :
    Nat.card {t : Box lam → Bool // flips o M t} =
      if o then (if Orientable M then 2 ^ numComp M else 0) else 2 ^ numWhite M := by
  have gen : ∀ S : Set (Equiv.Perm (Side lam)), flipSide lam ∈ S →
      (∀ t : Box lam → Bool, flips o M t ↔ ∀ g ∈ S, ∀ x, sh t (g x) = !(sh t x)) →
      Nat.card {t : Box lam → Bool // flips o M t} =
        Nat.card {s : Side lam → Bool // ∀ g ∈ S, ∀ x, s (g x) = !(s x)} := by
    intro S hS hfl
    apply Nat.card_congr
    have hsh : ∀ s : Side lam → Bool, (∀ g ∈ S, ∀ x, s (g x) = !(s x)) →
        sh (fun x => s (x, false)) = s := by
      intro s hs
      funext ⟨x, b⟩
      cases b
      · simp [sh]
      · have := hs _ hS (x, false)
        have h2 : flipSide lam (x, false) = (x, true) := rfl
        rw [h2] at this
        simp [sh, this]
    exact ⟨fun t => ⟨sh t.1, (hfl _).mp t.2⟩, fun s => ⟨fun x => s.1 (x, false), by
      rw [hfl, hsh _ s.2]; exact s.2⟩, fun t => by
        apply Subtype.ext; funext x; simp [sh], fun s => Subtype.ext (hsh _ s.2)⟩
  have hfs : ∀ t : Box lam → Bool, ∀ x, sh t (flipSide lam x) = !(sh t x) := by
    rintro t ⟨x, b⟩
    show xor (!b) (t x) = !(xor b (t x))
    cases b <;> cases t x <;> rfl
  by_cases ho : o
  · rw [if_pos ho, gen {flipSide lam, M.white, M.black} (by simp) (by
      intro t
      constructor
      · rintro ⟨h1, h2⟩ g (rfl | rfl | rfl)
        · exact hfs t
        · exact h1
        · exact h2 ho
      · intro h
        exact ⟨h _ (by simp), fun _ => h _ (by simp)⟩)]
    split_ifs with hor
    · obtain ⟨s0, hs0⟩ := hor
      exact count_flip _ s0 (by
        rintro g (rfl | rfl | rfl) x
        · exact (hs0 x).1
        · exact (hs0 x).2.1
        · exact (hs0 x).2.2)
    · rw [Nat.card_eq_zero]
      left
      constructor
      rintro ⟨s, hs⟩
      exact hor ⟨s, fun x => ⟨hs _ (by simp) x, hs _ (by simp) x, hs _ (by simp) x⟩⟩
  · rw [if_neg ho, gen {flipSide lam, M.white} (by simp) (by
      intro t
      constructor
      · rintro ⟨h1, h2⟩ g (rfl | rfl)
        · exact hfs t
        · exact h1
      · intro h
        exact ⟨h _ (by simp), fun h' => absurd h' ho⟩)]
    have htm : TwoMatch (flipSide lam) M.white :=
      { hW := by rintro ⟨x, b⟩; cases b <;> rfl
        hB := M.white_invol
        nW := by
          rintro ⟨x, b⟩ h
          have := congrArg Prod.snd h
          rw [flip_eq] at this
          cases b <;> simp at this
        nB := M.white_ne }
    obtain ⟨s0, h1, h2⟩ := two_col htm
    exact count_flip _ s0 (by
      rintro g (rfl | rfl)
      · exact h1
      · exact h2)

lemma coef_eq (o : Prop) (a : ℝ) (ha : a = if o then 1 else 2) {lam : YoungDiagram}
    (theta : DecMap lam → ℕ) (hth : IsNonorientabilityStatistic theta) (M : DecMap lam) :
    (-1 : ℝ) ^ (lam.card - numWhite M) * a ^ (numWhite M - numComp M) * (a - 1) ^ theta M
      / 2 ^ (lam.card - numComp M) =
    (∑ t : Box lam → Bool, ind (flips o M t)) * (-1 : ℝ) ^ (lam.card - numWhite M) / 2 ^ lam.card := by
  have f1 : ∀ x b, omk {flipSide lam, M.white} (x, b) = omk {flipSide lam, M.white} (x, true) := by
    intro x b
    cases b
    · exact orb_mk (g := flipSide lam) (by simp) (x, true)
    · rfl
  have hVn : numWhite M ≤ lam.card := by
    rw [← card_box]
    apply Nat.card_le_card_of_surjective (fun x : Box lam => omk {flipSide lam, M.white} (x, true))
    intro q
    obtain ⟨⟨x, b⟩, rfl⟩ := orb_mk_surj q
    exact ⟨x, (f1 x b).symm⟩
  have hcV : numComp M ≤ numWhite M := by
    have : Finite (Orb {flipSide lam, M.white}) := Quotient.finite _
    apply Nat.card_le_card_of_surjective (invEquiv {flipSide lam, M.white} _
      ⟨fun x => omk {flipSide lam, M.white, M.black} x, by
        rintro g (rfl | rfl) x
        · exact orb_mk (by simp) x
        · exact orb_mk (by simp) x⟩)
    intro q
    obtain ⟨x, rfl⟩ := orb_mk_surj q
    exact ⟨omk _ x, rfl⟩
  rw [← natcard_ind, count_marks]
  have h2 : (2 : ℝ) ^ lam.card = 2 ^ (lam.card - numComp M) * 2 ^ numComp M := by
    rw [← pow_add]; congr 1; omega
  have h3 : (2 : ℝ) ^ numWhite M = 2 ^ (numWhite M - numComp M) * 2 ^ numComp M := by
    rw [← pow_add]; congr 1; omega
  by_cases ho : o
  · rw [if_pos ho] at ha ⊢
    subst ha
    by_cases hor : Orientable M
    · rw [if_pos hor, (hth M).mpr hor, h2]
      push_cast
      field_simp
      simp
    · have : theta M ≠ 0 := fun h => hor ((hth M).mp h)
      rw [if_neg hor, sub_self, zero_pow this]; simp
  · rw [if_neg ho] at ha ⊢
    subst ha
    rw [h2]
    push_cast
    rw [h3]
    have : (2 : ℝ) - 1 = 1 := by norm_num
    rw [this, one_pow]
    field_simp

lemma reduction (o : Prop) (a : ℝ) (ha : a = if o then 1 else 2) (lam : YoungDiagram)
    (theta : DecMap lam → ℕ) (hth : IsNonorientabilityStatistic theta) :
    mapExpansion a lam theta = GG o lam := by
  have : Fintype (DecMap lam) := Fintype.ofFinite _
  unfold mapExpansion
  rw [finsum_eq_sum_of_fintype]
  have h1 : ∀ M : DecMap lam, MvPolynomial.C ((-1 : ℝ) ^ (lam.card - numWhite M) *
      a ^ (numWhite M - numComp M) * (a - 1) ^ theta M / 2 ^ (lam.card - numComp M)) * faceTypePowerSum M =
      (1 / 2 ^ lam.card : ℝ) • ∑ t : Box lam → Bool,
        ind (flips o M t) • ((-1 : ℝ) ^ (lam.card - numWhite M) • PW M.white M.black) := by
    intro M
    rw [coef_eq o a ha theta hth M, ← MvPolynomial.smul_eq_C_mul, ← Finset.sum_smul, smul_smul, smul_smul]
    have : faceTypePowerSum M = PW M.white M.black := rfl
    rw [this]
    congr 1
    ring
  rw [Finset.sum_congr rfl (fun M _ => h1 M), ← Finset.smul_sum, Finset.sum_comm,
    Finset.sum_congr rfl (fun t _ => fixed_marking t), Finset.sum_const, Finset.card_univ]
  have h2 : Fintype.card (Box lam → Bool) = 2 ^ lam.card := by
    rw [Fintype.card_fun, Fintype.card_bool, ← Nat.card_eq_fintype_card, card_box]
  rw [h2, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  push_cast
  rw [one_div, inv_mul_cancel₀ (by positivity), one_smul]

end Q

section U

/-- a partition with prescribed parts -/
lemma exists_diagram (m : ℕ+ →₀ ℕ) : ∃ (mu : YoungDiagram) (n : ℕ) (s : Fin n → ℕ+), mult s = m ∧
    n = Multiset.card (Finsupp.toMultiset m) ∧ (∀ k : Fin n, mu.rowLen k = (s k : ℕ)) ∧
    (∀ i, n ≤ i → mu.rowLen i = 0) := by
  set L : List ℕ+ := (Finsupp.toMultiset m).sort (· ≥ ·) with hL
  have hLs : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hLm : (L : Multiset ℕ+) = Finsupp.toMultiset m := Multiset.sort_eq _ _
  have hw : (L.map (fun x : ℕ+ => (x : ℕ))).SortedGE := by
    apply List.Pairwise.sortedGE
    rw [List.pairwise_map]
    exact hLs.imp (fun h => h)
  refine ⟨YoungDiagram.ofRowLens _ hw, L.length, L.get, ?_, ?_, ?_, ?_⟩
  · unfold mult
    have h1 : ∑ q, Finsupp.single (L.get q) 1 = (L.map (fun x => Finsupp.single x 1)).sum := by
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_get <;> simp
    rw [h1]
    have h2 : (L.map (fun x => Finsupp.single x 1)).sum = Multiset.toFinsupp (L : Multiset ℕ+) := by
      clear h1 hw hLm hLs hL
      induction L with
      | nil => simp
      | cons a t ih =>
        rw [List.map_cons, List.sum_cons, ih, ← Multiset.cons_coe, ← Multiset.singleton_add, map_add,
          Multiset.toFinsupp_singleton]
    rw [h2, hLm]
    exact Finsupp.toMultiset_toFinsupp m
  · rw [← hLm]; rfl
  · intro k
    have h := YoungDiagram.rowLen_ofRowLens (hw := hw) ⟨k, by rw [List.length_map]; exact k.2⟩
    rw [h]
    simp
  · intro i hi
    by_contra hne
    have h1 : (i, 0) ∈ YoungDiagram.ofRowLens _ hw :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
    rw [YoungDiagram.mem_ofRowLens] at h1
    obtain ⟨h1, -⟩ := h1
    rw [List.length_map] at h1
    simp only at h1
    omega

lemma mc_mono {Q : Type} [Fintype Q] [DecidableEq Q] (mu : YoungDiagram) (s : Q → ℕ+) :
    monomialCoeff mu (MvPolynomial.monomial (mult s) 1) =
      ∑ C : Q → Fin mu.card, ind (∀ i, ∑ q, (if C q = i then (s q : ℕ) else 0) = mu.rowLen i) := by
  rw [← prod_X_mult]
  unfold monomialCoeff
  rw [map_prod]
  simp only [MvPolynomial.aeval_X]
  rw [psum_prod_coeff]
  rfl

lemma parts_eq {n n' N : ℕ} (s : Fin n → ℕ+) (s' : Fin n' → ℕ+) (hn : n' ≤ n) (r : ℕ → ℕ)
    (hr : ∀ k : Fin n, r k = (s k : ℕ)) (hN : n ≤ N) (C : Fin n' → Fin N)
    (hC : ∀ i : Fin N, ∑ q, (if C q = i then (s' q : ℕ) else 0) = r i) : mult s' = mult s := by
  let io : Fin n → Fin N := fun k => ⟨k, by omega⟩
  have hio : ∀ k k', io k = io k' → k = k' := by
    intro k k' h
    have := congrArg Fin.val h
    exact Fin.ext this
  have h1 : ∀ k : Fin n, ∃ q, C q = io k := by
    intro k
    by_contra hcon
    push Not at hcon
    have h2 := hC (io k)
    rw [Finset.sum_eq_zero (fun q _ => if_neg (hcon q))] at h2
    have h3 : r (io k) = s k := hr k
    have := (s k).pos
    omega
  choose g hg using h1
  have ginj : Function.Injective g := by
    intro k k' h
    apply hio
    rw [← hg, ← hg, h]
  have hnn : n = n' := le_antisymm (by simpa using Fintype.card_le_of_injective g ginj) hn
  have gbij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨ginj, by simpa using hnn⟩
  have h4 : ∀ k, s' (g k) = s k := by
    intro k
    have h2 := hC (io k)
    rw [Finset.sum_eq_single (g k), if_pos (hg k)] at h2
    · have h3 : r (io k) = s k := hr k
      exact PNat.eq (h2.trans h3)
    · intro q _ hq
      obtain ⟨k', rfl⟩ := gbij.2 q
      rw [hg, if_neg]
      intro h
      exact hq (by rw [hio _ _ h])
    · intro h; exact absurd (Finset.mem_univ _) h
  unfold mult
  rw [← gbij.sum_comp]
  simp only [h4]

lemma mc_inj (f : MvPolynomial ℕ+ ℝ) (hf : ∀ mu, monomialCoeff mu f = 0) : f = 0 := by
  by_contra hne
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image f.support
    (fun m => Multiset.card (Finsupp.toMultiset m)) (MvPolynomial.support_nonempty.mpr hne)
  obtain ⟨mu, n, s, hs1, hs2, hs3, hs4⟩ := exists_diagram m
  have hN : n ≤ mu.card := by
    by_contra hcon
    have h1 := hs3 ⟨mu.card, by omega⟩
    have h2 := rowLen_ge mu (le_refl mu.card)
    have := (s ⟨mu.card, by omega⟩).pos
    simp only at h1
    omega
  have h1 : mcL mu f = ∑ m' ∈ f.support, f.coeff m' * monomialCoeff mu (MvPolynomial.monomial m' 1) := by
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff f]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m' _
    have : MvPolynomial.monomial m' (f.coeff m') = f.coeff m' • MvPolynomial.monomial m' (1 : ℝ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [this, map_smul]; rfl
  rw [mcL_apply, hf, Finset.sum_eq_single m] at h1
  · have h2 : 0 < monomialCoeff mu (MvPolynomial.monomial m 1) := by
      rw [← hs1, mc_mono]
      let C0 : Fin n → Fin mu.card := fun k => ⟨k, by omega⟩
      have hnn : ∀ P : Prop, 0 ≤ ind P := by
        intro P; by_cases h : P
        · rw [ind_pos h]; exact zero_le_one
        · rw [ind_neg h]
      refine Finset.sum_pos' (fun C _ => hnn _) ⟨C0, Finset.mem_univ _, ?_⟩
      rw [ind_pos]
      · exact one_pos
      · intro i
        by_cases hi : (i : ℕ) < n
        · rw [Finset.sum_eq_single ⟨i, hi⟩, if_pos rfl]
          · exact (hs3 ⟨i, hi⟩).symm
          · intro q _ hq
            rw [if_neg]
            intro h
            have h' : (C0 q : ℕ) = (i : ℕ) := congrArg Fin.val h
            exact hq (Fin.ext h')
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [hs4 i (by omega)]
          apply Finset.sum_eq_zero
          intro q _
          rw [if_neg]
          intro h
          have := congrArg Fin.val h
          simp only [C0] at this
          omega
    have h3 := MvPolynomial.mem_support_iff.mp hm
    exact (mul_ne_zero h3 h2.ne') h1.symm
  · intro m' hm' hne'
    obtain ⟨mu', n', s', hs1', hs2', -, -⟩ := exists_diagram m'
    have h4 := hmax m' hm'
    rw [← hs1', mc_mono, Finset.sum_eq_zero, mul_zero]
    intro C _
    apply ind_neg
    intro hC
    apply hne'
    rw [← hs1', ← hs1]
    exact parts_eq s s' (by omega) mu.rowLen hs3 hN C hC
  · intro h; exact absurd hm h

lemma dom_trans {a b c : YoungDiagram} (h1 : Dominated a b) (h2 : Dominated b c) : Dominated a c :=
  ⟨h1.1.trans h2.1, fun k => (h1.2 k).trans (h2.2 k)⟩
lemma dom_antisymm {a b : YoungDiagram} (h1 : Dominated a b) (h2 : Dominated b a) : a = b :=
  eq_of_rowLen (fun m => le_antisymm (h1.2 m) (h2.2 m))
lemma dom_refl (a : YoungDiagram) : Dominated a a := ⟨rfl, fun _ => le_rfl⟩

lemma finite_dom (mu : YoungDiagram) : Finite {nu // Dominated nu mu} := by
  have h : ∀ nu : {nu // Dominated nu mu}, nu.1.cells ∈
      (Finset.range mu.card ×ˢ Finset.range (mu.card + 1)).powerset := by
    rintro ⟨nu, hnu⟩
    rw [Finset.mem_powerset]
    rintro ⟨i, j⟩ hij
    have h1 : (i, j) ∈ nu := (YoungDiagram.mem_cells _).mp hij
    rw [YoungDiagram.mem_iff_lt_rowLen] at h1
    have h2 : i < nu.card := by
      by_contra hcon
      rw [rowLen_ge nu (not_lt.mp hcon)] at h1
      omega
    have h3 : nu.rowLen i ≤ nu.card := by
      conv_rhs => rw [← sum_rowLen]
      exact Finset.single_le_sum (f := fun i => nu.rowLen i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr h2)
    have h4 := hnu.1
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    constructor <;> simp only <;> omega
  exact Finite.of_injective (fun nu => (⟨nu.1.cells, h nu⟩ :
    {x // x ∈ (Finset.range mu.card ×ˢ Finset.range (mu.card + 1)).powerset})) (by
      intro nu nu' hh
      apply Subtype.ext
      apply YoungDiagram.ext
      exact congrArg Subtype.val hh)

def colDiag (n : ℕ) : YoungDiagram where
  cells := Finset.range n ×ˢ Finset.range 1
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h hm
    have h1 : i' ≤ i := h.1
    have h2 : j' ≤ j := h.2
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hm ⊢
    omega

lemma colDiag_card (n : ℕ) : (colDiag n).card = n := by
  show (Finset.range n ×ˢ Finset.range 1).card = n
  simp

lemma colDiag_row (n i : ℕ) : (colDiag n).rowLen i ≤ 1 := by
  by_contra hcon
  have h1 : (i, 1) ∈ colDiag n := YoungDiagram.mem_iff_lt_rowLen.mpr (not_le.mp hcon)
  rw [← YoungDiagram.mem_cells] at h1
  have h2 : (i, 1) ∈ Finset.range n ×ˢ Finset.range 1 := h1
  simp at h2

lemma jack_ne {a : ℝ} {J : YoungDiagram → MvPolynomial ℕ+ ℝ} (hJ : IsJackFamily a J) (lam) : J lam ≠ 0 := by
  intro h
  have h1 := hJ.normalization lam (colDiag lam.card) (colDiag_card _) (colDiag_row _)
  rw [h, ← mcL_apply, map_zero] at h1
  have : (0 : ℝ) < (lam.card.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  linarith

/-- polynomials with monomial support below `mu` -/
noncomputable def below (mu : YoungDiagram) : Submodule ℝ (MvPolynomial ℕ+ ℝ) :=
  ⨅ nu : {nu // ¬ Dominated nu mu}, LinearMap.ker (mcL nu.1)

lemma mem_below {mu : YoungDiagram} {f : MvPolynomial ℕ+ ℝ} :
    f ∈ below mu ↔ ∀ nu, ¬ Dominated nu mu → monomialCoeff nu f = 0 := by
  unfold below
  rw [Submodule.mem_iInf]
  constructor
  · intro h nu hnu; exact h ⟨nu, hnu⟩
  · intro h nu; exact h nu.1 nu.2

lemma span_below {a : ℝ} (ha : 0 < a) {J : YoungDiagram → MvPolynomial ℕ+ ℝ} (hJ : IsJackFamily a J)
    (mu : YoungDiagram) :
    Submodule.span ℝ (Set.range (fun nu : {nu // Dominated nu mu} => J nu.1)) = below mu := by
  have hfin := finite_dom mu
  have : Fintype {nu // Dominated nu mu} := Fintype.ofFinite _
  let Φ : below mu →ₗ[ℝ] ({nu // Dominated nu mu} → ℝ) :=
    LinearMap.pi (fun nu => (mcL nu.1).comp (below mu).subtype)
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    apply mc_inj
    intro nu
    by_cases h : Dominated nu mu
    · exact congrFun hf ⟨nu, h⟩
    · exact mem_below.mp f.2 nu h
  have hfd : FiniteDimensional ℝ (below mu) := FiniteDimensional.of_injective Φ hΦ
  have hli : LinearIndependent ℝ (fun nu : {nu // Dominated nu mu} => J nu.1) := by
    apply LinearMap.linearIndependent_of_isOrthoᵢ (B := scalarL a)
    · intro nu nu' hne
      exact hJ.orthogonality _ _ (fun h => hne (Subtype.ext h))
    · intro nu
      exact (scalar_self_pos ha (jack_ne hJ nu.1)).ne'
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.span_le]
    rintro _ ⟨nu, rfl⟩
    rw [SetLike.mem_coe, mem_below]
    intro rho hrho
    exact hJ.triangularity _ _ (fun h => hrho (dom_trans h nu.2))
  · rw [finrank_span_eq_card hli]
    have := LinearMap.finrank_le_finrank_of_injective hΦ
    simpa using this

lemma jack_unique {a : ℝ} (ha : 0 < a) {J G : YoungDiagram → MvPolynomial ℕ+ ℝ} (hJ : IsJackFamily a J)
    (hG : IsJackFamily a G) (lam : YoungDiagram) : J lam = G lam := by
  have hfin := finite_dom lam
  have : Fintype {nu // Dominated nu lam} := Fintype.ofFinite _
  have h1 : J lam ∈ Submodule.span ℝ (Set.range (fun nu : {nu // Dominated nu lam} => G nu.1)) := by
    rw [span_below ha hG, mem_below]
    exact fun nu h => hJ.triangularity _ _ h
  rw [Submodule.mem_span_range_iff_exists_fun] at h1
  obtain ⟨c, hc⟩ := h1
  have h2 : ∀ nu : {nu // Dominated nu lam}, nu.1 ≠ lam → scalar a (J lam) (G nu.1) = 0 := by
    intro nu hne
    have h3 : G nu.1 ∈ Submodule.span ℝ (Set.range (fun rho : {rho // Dominated rho nu.1} => J rho.1)) := by
      rw [span_below ha hJ, mem_below]
      exact fun rho h => hG.triangularity _ _ h
    have h4 : Submodule.span ℝ (Set.range (fun rho : {rho // Dominated rho nu.1} => J rho.1)) ≤
        LinearMap.ker (scalarL a (J lam)) := by
      rw [Submodule.span_le]
      rintro _ ⟨rho, rfl⟩
      show scalar a (J lam) (J rho.1) = 0
      apply hJ.orthogonality
      intro h
      apply hne
      apply dom_antisymm nu.2
      have h9 := rho.2
      rwa [← h] at h9
    exact h4 h3
  have h5 : ∀ nu : {nu // Dominated nu lam}, nu.1 ≠ lam → c nu = 0 := by
    intro nu hne
    have h6 := h2 nu hne
    rw [← hc, ← scalarL_apply, map_sum, LinearMap.sum_apply, Finset.sum_eq_single nu] at h6
    · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, scalarL_apply] at h6
      exact (mul_eq_zero.mp h6).resolve_right (scalar_self_pos ha (jack_ne hG nu.1)).ne'
    · intro rho _ hr
      rw [map_smul, LinearMap.smul_apply, scalarL_apply,
        hG.orthogonality _ _ (fun h => hr (Subtype.ext h)), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h7 : J lam = c ⟨lam, dom_refl lam⟩ • G lam := by
    rw [← hc, Finset.sum_eq_single ⟨lam, dom_refl lam⟩]
    · intro rho _ hr
      rw [h5 rho (fun h => hr (Subtype.ext h)), zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have n1 := hJ.normalization lam (colDiag lam.card) (colDiag_card _) (colDiag_row _)
  have n2 := hG.normalization lam (colDiag lam.card) (colDiag_card _) (colDiag_row _)
  rw [h7, ← mcL_apply, map_smul, mcL_apply, n2, smul_eq_mul] at n1
  have hpos : (0 : ℝ) < (lam.card.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h8 : c ⟨lam, dom_refl lam⟩ = 1 := mul_right_cancel₀ hpos.ne' (by rw [n1, one_mul])
  rw [h7, h8, one_smul]

end U

section Z

lemma GG_jack (o : Prop) (a : ℝ) (ha : a = if o then 1 else 2) : IsJackFamily a (GG o) :=
  ⟨fun lam mu h => GG_orth o a ha lam mu h, fun lam mu h => GG_tri o lam mu h,
    fun lam mu h1 h2 => GG_norm o lam mu h1 h2⟩

end Z

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_17756_c2.main := by
  intro a ha
  obtain ⟨o, ho⟩ : ∃ o : Prop, a = if o then 1 else 2 := by
    rcases ha with rfl | rfl
    · exact ⟨True, by simp⟩
    · exact ⟨False, by simp⟩
  have hpos : 0 < a := by rcases ha with rfl | rfl <;> norm_num
  refine ⟨⟨GG o, GG_jack o a ho⟩, fun J hJ lam theta hth => ?_⟩
  rw [reduction o a ho lam theta hth]
  exact jack_unique hpos hJ (GG_jack o a ho) lam
