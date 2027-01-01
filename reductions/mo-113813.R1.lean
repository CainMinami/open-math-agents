import OMAStatements.S_mo_113813

-- Reduction mo-113813.R1 of A conjecture on Zassenhaus groups
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_113813_R1

open OMA.S_mo_113813
open scoped MatrixGroups
universe u

/-- Local symmetry of a triple. -/
def H1 : Prop :=
  ∀ (G X : Type) [Group G] [MulAction G X] [Infinite G] [Infinite X],
    IsZassenhaus G X → HasFiniteMorleyRank G X →
    ∀ a b c : X, b ≠ a → c ≠ a → c ≠ b →
      ∃ w : G, w • a = b ∧ w • b = a ∧ w • c = c

/-- No element has a two-cycle and order greater than two. -/
def H2 : Prop :=
  ∀ (G X : Type) [Group G] [MulAction G X] [Infinite G] [Infinite X],
    IsZassenhaus G X → HasFiniteMorleyRank G X →
    ∀ x y : X, x ≠ y → ∀ g : G, g • x = y → g • y = x → g * g = 1

/-- Elements with two fixed points have square roots in the ambient group. -/
def H3 : Prop :=
  ∀ (G X : Type) [Group G] [MulAction G X] [Infinite G] [Infinite X],
    IsZassenhaus G X → HasFiniteMorleyRank G X →
    ∀ a b : X, b ≠ a → ∀ g : G, g • a = a → g • b = b → ∃ r : G, r * r = g

/-- Algebraic closure of an infinite definable field inside a set of finite Morley rank. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [Infinite K] (L : FirstOrder.Language.{0, 0})
    (M : Type) [L.Structure M] (ι : K ↪ M) (φ : UnaryFormula L M) (n : ℕ),
    Set.range ι ⊆ φ.realize → ¬ HasMorleyRankAtLeast L n φ →
    (Set.univ : Set M).Definable L {v : Fin 3 → M | ∃ x y, v = ![ι x, ι y, ι (x + y)]} →
    (Set.univ : Set M).Definable L {v : Fin 3 → M | ∃ x y, v = ![ι x, ι y, ι (x * y)]} →
    IsAlgClosed K

section
variable {G X : Type u} [Group G] [MulAction G X]

lemma moves_away {a b : X} {g : G} (ha : g • a = a) (hb : b ≠ a) :
    g • b ≠ a :=
  fun h => hb (smul_left_cancel g (h.trans ha.symm))

lemma triple_ext (a b c : X)
    (rig : ∀ g : G, g • a = a → g • b = b → g • c = c → g = 1)
    {g h : G} (ha : g • a = h • a) (hb : g • b = h • b) (hc : g • c = h • c) :
    g = h := by
  have hh := rig (h⁻¹ * g) (by rw [mul_smul, ha, inv_smul_smul])
    (by rw [mul_smul, hb, inv_smul_smul]) (by rw [mul_smul, hc, inv_smul_smul])
  exact (inv_mul_eq_one.mp hh).symm

end

section
variable {G X : Type u} [Group G] [MulAction G X]

lemma inversion_law (a b : X) (ba : b ≠ a)
    (noLongSwap : ∀ x y : X, x ≠ y → ∀ g : G, g • x = y → g • y = x → g * g = 1)
    (w : G) (wa : w • a = b) (wb : w • b = a)
    (t : G) (ta : t • a = a) (tb : t • b = b) : w * t * w = t⁻¹ := by
  have eq := noLongSwap a b ba.symm (w * t) (by rw [mul_smul, ta, wa])
    (by rw [mul_smul, tb, wb])
  exact eq_inv_of_mul_eq_one_left (by rw [mul_assoc (w * t) w t]; exact eq)

lemma scalar_comm (a b : X) (ba : b ≠ a)
    (noLongSwap : ∀ x y : X, x ≠ y → ∀ g : G, g • x = y → g • y = x → g * g = 1)
    (w : G) (wa : w • a = b) (wb : w • b = a)
    (g h : G) (ga : g • a = a) (gb : g • b = b) (ha : h • a = a) (hb : h • b = b) :
    g * h = h * g := by
  have inv := inversion_law a b ba noLongSwap w wa wb
  have ww := noLongSwap a b ba.symm w wa wb
  apply inv_injective
  rw [← inv (g * h) (by rw [mul_smul, ha, ga]) (by rw [mul_smul, hb, gb]), mul_inv_rev,
    ← inv g ga gb, ← inv h ha hb]
  simp only [mul_assoc, ← mul_assoc w w, ww, one_mul]

lemma root_stabilizes (a b : X) (ba : b ≠ a)
    (rig : ∀ (x y z : X) (g : G), x ≠ y → x ≠ z → y ≠ z →
      g • x = x → g • y = y → g • z = z → g = 1)
    (noLongSwap : ∀ x y : X, x ≠ y → ∀ g : G, g • x = y → g • y = x → g * g = 1)
    (roots : ∀ g : G, g • a = a → g • b = b → ∃ r : G, r * r = g)
    (t : G) (ta : t • a = a) (tb : t • b = b) :
    ∃ r : G, r • a = a ∧ r • b = b ∧ r * r = t := by
  by_cases h : t = 1
  · exact ⟨1, one_smul _ _, one_smul _ _, (one_mul _).trans h.symm⟩
  obtain ⟨r, hr⟩ := roots t ta tb
  have comm : t * r = r * t := by rw [← hr, mul_assoc]
  have ra : r • a = a := by
    by_contra hn
    have rb : r • a = b := by
      by_contra he
      exact h (rig a b (r • a) t ba.symm (Ne.symm hn) (Ne.symm he) ta tb
        (by rw [← mul_smul, comm, mul_smul, ta]))
    exact h (hr.symm.trans (noLongSwap a b ba.symm r rb
      (by rw [← rb, ← mul_smul, hr, ta])))
  refine ⟨r, ra, ?_, hr⟩
  by_contra hn
  exact h (rig a b (r • b) t ba.symm (moves_away ra ba).symm (Ne.symm hn) ta tb
    (by rw [← mul_smul, comm, mul_smul, tb]))

/-- A square root conjugates the swap fixing c into the one fixing d.
If these give two different fixed points of the latter swap, conjugate the swap
into the two-point stabilizer to exchange its two fixed points. -/
lemma scalar_orbit (a b c d : X) (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b)
    (pair : ∀ x y z t : X, x ≠ y → z ≠ t → ∃ g : G, g • x = z ∧ g • y = t)
    (rig : ∀ (x y z : X) (g : G), x ≠ y → x ≠ z → y ≠ z →
      g • x = x → g • y = y → g • z = z → g = 1)
    (noLongSwap : ∀ x y : X, x ≠ y → ∀ g : G, g • x = y → g • y = x → g * g = 1)
    (roots : ∀ g : G, g • a = a → g • b = b → ∃ r : G, r * r = g)
    (w v : G) (wa : w • a = b) (wb : w • b = a) (wc : w • c = c)
    (va : v • a = b) (vb : v • b = a) (vd : v • d = d) :
    ∃ t : G, t • a = a ∧ t • b = b ∧ t • c = d := by
  have ww := noLongSwap a b ba.symm w wa wb
  have vv := noLongSwap a b ba.symm v va vb
  have vn : v ≠ 1 := fun he => ba (va.symm.trans (by rw [he, one_smul]))
  obtain ⟨r, ra, rb, rr⟩ := root_stabilizes a b ba rig noLongSwap roots (v * w)
    (by rw [mul_smul, wa, vb]) (by rw [mul_smul, wb, va])
  have vr : v * r = r * w := by
    have eq := inversion_law a b ba noLongSwap w wa wb r ra rb
    have rw' : r * (w * r) = w := by
      apply mul_right_cancel (b := w)
      rw [mul_assoc r, eq, mul_inv_cancel, ww]
    have ve : v = r * r * w := by rw [rr, mul_assoc, ww, mul_one]
    rw [ve, mul_assoc, mul_assoc, rw']
  let x := r • c
  have xa : x ≠ a := moves_away ra ca
  have xb : x ≠ b := moves_away rb cb
  have vx : v • x = x := by
    dsimp [x]
    rw [← mul_smul, vr, mul_smul, wc]
  by_cases e : x = d
  · exact ⟨r, ra, rb, e⟩
  obtain ⟨l, lx, ld⟩ := pair x d a b e ba.symm
  let t := l * v * l⁻¹
  have tt : t * t = 1 := by simp only [t, mul_assoc, inv_mul_cancel_left, ← mul_assoc v v,
    vv, one_mul, mul_inv_cancel]
  have tn : t ≠ 1 := by
    intro he
    have lt : t * l = l * v := by simp [t, mul_assoc]
    rw [he, one_mul] at lt
    exact vn (mul_left_cancel (lt.symm.trans (mul_one l).symm))
  have ta : t • a = a := by
    change (l * v * l⁻¹) • a = a
    rw [mul_smul, inv_smul_eq_iff.mpr lx.symm, mul_smul, vx, lx]
  have tb : t • b = b := by
    change (l * v * l⁻¹) • b = b
    rw [mul_smul, inv_smul_eq_iff.mpr ld.symm, mul_smul, vd, ld]
  have vt : v * t = t * v := by
    have eq := inversion_law a b ba noLongSwap v va vb t ta tb
    rw [← eq_inv_of_mul_eq_one_left tt] at eq
    apply mul_right_cancel (b := v)
    rw [eq, mul_assoc, vv, mul_one]
  have tx : t • x ≠ x := fun h => tn (rig a b x t ba.symm xa.symm xb.symm ta tb h)
  have vtx : v • t • x = t • x := by rw [← mul_smul, vt, mul_smul, vx]
  have td : t • x = d := by
    by_contra hn
    exact vn (rig (t • x) x d v tx hn e vtx vx vd)
  exact ⟨t * r, by rw [mul_smul, ra, ta], by rw [mul_smul, rb, tb], by rw [mul_smul]; exact td⟩

end

section
variable {G X : Type u} [Group G] [MulAction G X]

/-- Work in the stabilizer of a. Exactly one element taking b to c has no other
fixed point. Write it as the swap i times an element t fixing b. If t moves c,
compare i with the swap of c and t acting on c. Commutativity forces t to be
an involution. This also treats the case where i has no finite fixed point. -/
lemma regular_at (a b c : X) (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b)
    (pair : ∀ x y z t : X, x ≠ a → y ≠ a → x ≠ y → z ≠ a → t ≠ a → z ≠ t →
      ∃ g : G, g • a = a ∧ g • x = z ∧ g • y = t)
    (rig : ∀ (x y z : X) (g : G), x ≠ y → x ≠ z → y ≠ z →
      g • x = x → g • y = y → g • z = z → g = 1)
    (hc : ∀ g h : G, g • a = a → g • b = b → h • a = a → h • b = b → g * h = h * g) :
    ∃! g : G, g • a = a ∧ g • b = c ∧ ∀ x : X, x ≠ a → g • x ≠ x := by
  obtain ⟨i, ia, ib, ic⟩ := pair b c c b ba ca cb.symm ca ba cb
  have ii : i * i = 1 := rig a b c _ ba.symm ca.symm cb.symm
    (by rw [mul_smul, ia, ia]) (by rw [mul_smul, ib, ic]) (by rw [mul_smul, ic, ib])
  have ine : i ≠ 1 := by
    rintro rfl
    exact cb (ib.symm.trans (one_smul _ _))
  have iconj (t : G) (ta : t • a = a) (tb : t • b = b) (tn : t ≠ 1)
      (tt : t * t = 1) : ∃ k : G, k • a = a ∧ k * t = i * k := by
    have tc : c ≠ t • c := fun he => tn (rig a b c t ba.symm ca.symm cb.symm ta tb he.symm)
    have ttc : t • t • c = c := by rw [← mul_smul, tt, one_smul]
    obtain ⟨k, ka, kc, kt⟩ := pair c (t • c) b c ca (moves_away ta ca) tc ba ca cb.symm
    refine ⟨k, ka, triple_ext _ _ _ (fun g =>
      rig a c (t • c) g ca.symm (moves_away ta ca).symm tc) ?_ ?_ ?_⟩
    · rw [mul_smul, mul_smul, ta, ka, ia]
    · rw [mul_smul, mul_smul, kt, kc, ib]
    · rw [mul_smul, mul_smul, ttc, kt, ic, kc]
  have only (x y : X) (xa : x ≠ a) (ya : y ≠ a) (ix : i • x = x)
      (iy : i • y = y) : x = y := by
    by_contra h
    exact ine (rig a x y i xa.symm ya.symm h ia ix iy)
  have unique (t u : G) (ta : t • a = a) (tb : t • b = b) (ua : u • a = a)
      (ub : u • b = b) (tn : t ≠ 1) (un : u ≠ 1) (tt : t * t = 1) (uu : u * u = 1) :
      t = u := by
    obtain ⟨k, ka, kt⟩ := iconj t ta tb tn tt
    obtain ⟨l, la, lu⟩ := iconj u ua ub un uu
    have kb : k • b = l • b := only _ _ (moves_away ka ba) (moves_away la ba)
      (by rw [← mul_smul, ← kt, mul_smul, tb]) (by rw [← mul_smul, ← lu, mul_smul, ub])
    have co := hc t (l⁻¹ * k) ta tb (by rw [mul_smul, ka, inv_smul_eq_iff, la])
      (by rw [mul_smul, kb, inv_smul_smul])
    apply mul_right_cancel (b := l⁻¹ * k)
    rw [co, mul_assoc, kt, ← mul_assoc, ← mul_assoc u, mul_assoc l⁻¹]
    have el : l⁻¹ * i = u * l⁻¹ := by
      apply mul_left_cancel (a := l)
      rw [mul_inv_cancel_left, ← mul_assoc, lu, mul_assoc, mul_inv_cancel, mul_one]
    rw [← mul_assoc, el, mul_assoc]
  have force (t : G) (ta : t • a = a) (tb : t • b = b) (tn : t ≠ 1)
      (free : ∀ x : X, x ≠ a → (i * t) • x ≠ x) : t * t = 1 := by
    have tc : c ≠ t • c := fun he => tn (rig a b c t ba.symm ca.symm cb.symm ta tb he.symm)
    have tca := moves_away ta ca
    obtain ⟨v, va, vc, vt⟩ := pair c (t • c) (t • c) c ca tca tc tca ca tc.symm
    by_cases vb : v • b = b
    · have ve : v = t := triple_ext _ _ _ (fun g => rig a b c g ba.symm ca.symm cb.symm)
        (va.trans ta.symm) (vb.trans tb.symm) vc
      rw [ve] at vt
      exact rig a b c _ ba.symm ca.symm cb.symm
        (by rw [mul_smul, ta, ta]) (by rw [mul_smul, tb, tb]) (by rw [mul_smul, vt])
    obtain ⟨l, la, lb, lc⟩ := pair b c b (v • b) ba ca cb.symm ba (moves_away va ba) (Ne.symm vb)
    have vv : v * v = 1 := rig a c (t • c) _ ca.symm tca.symm tc
      (by rw [mul_smul, va, va]) (by rw [mul_smul, vc, vt]) (by rw [mul_smul, vt, vc])
    have le : l * i = v * l := by
      apply triple_ext _ _ _ (fun g => rig a b c g ba.symm ca.symm cb.symm)
      · rw [mul_smul, mul_smul, ia, la, va]
      · rw [mul_smul, mul_smul, ib, lc, lb]
      · rw [mul_smul, mul_smul, ic, lb, lc, ← mul_smul, vv, one_smul]
    exfalso
    apply free (l⁻¹ • c) (moves_away (inv_smul_eq_iff.mpr la.symm) ca)
    apply smul_left_cancel l
    rw [← mul_smul, ← mul_assoc, le, mul_assoc, hc l t la lb ta tb, mul_smul, mul_smul,
      smul_inv_smul, vt]
  have test (g : G) (ga : g • a = a) (gb : g • b = c) (gf : ∀ x, x ≠ a → g • x ≠ x) :
      (i * g) • a = a ∧ (i * g) • b = b ∧ (i * g) * (i * g) = 1 := by
    have ha : (i * g) • a = a := by rw [mul_smul, ga, ia]
    have hb : (i * g) • b = b := by rw [mul_smul, gb, ic]
    refine ⟨ha, hb, ?_⟩
    by_cases h : i * g = 1
    · rw [h, one_mul]
    exact force _ ha hb h (by rwa [← mul_assoc, ii, one_mul])
  by_cases ex : ∃ x, x ≠ a ∧ i • x = x
  · obtain ⟨x, xa, ix⟩ := ex
    have xb : x ≠ b := by
      rintro rfl
      exact cb (ib.symm.trans ix)
    obtain ⟨k, ka, kb, _⟩ := pair b c x b ba ca cb.symm xa ba xb
    let t := k⁻¹ * i * k
    have tt : t * t = 1 := by simp only [t, mul_assoc, mul_inv_cancel_left, ← mul_assoc i i,
      ii, one_mul, inv_mul_cancel]
    have tn : t ≠ 1 := by
      intro h
      have ht : k * t = i * k := by simp [t, mul_assoc]
      rw [h, mul_one] at ht
      exact ine (mul_right_cancel (ht.symm.trans (one_mul k).symm))
    have ta : t • a = a := by simp only [t, mul_smul, ka, ia, inv_smul_eq_iff]
    have tb : t • b = b := by simp only [t, mul_smul, kb, ix, inv_smul_eq_iff]
    refine ⟨i * t, ⟨by rw [mul_smul, ta, ia], by rw [mul_smul, tb, ib], ?_⟩, ?_⟩
    · intro y ya he
      rw [mul_smul] at he
      have hiy : t • y = i • y := by
        calc
          t • y = (i * i) • (t • y) := by rw [ii, one_smul]
          _ = _ := by rw [mul_smul, he]
      by_cases e : y = t • y
      · have yb : y = b := by
          by_contra h
          exact tn (rig a y b _ ya.symm ba.symm h ta e.symm tb)
        rw [yb, tb, ib] at hiy
        exact cb hiy.symm
      have it : i = t := triple_ext _ _ _
        (fun g => rig a y (t • y) g ya.symm (moves_away ta ya).symm e)
        (ia.trans ta.symm) hiy.symm (by rw [he, ← mul_smul, tt, one_smul])
      exact cb (ib.symm.trans ((congrArg (fun g : G => g • b) it).trans tb))
    · rintro g ⟨ga, gb, gf⟩
      obtain ⟨ha, hb, hh⟩ := test g ga gb gf
      have hn : i * g ≠ 1 := by
        intro h
        have eg : g = i := mul_left_cancel (h.trans ii.symm)
        exact gf x xa (by rw [eg, ix])
      have eq := unique _ _ ha hb ta tb hn tn hh tt
      rw [← eq, ← mul_assoc, ii, one_mul]
  · refine ⟨i, ⟨ia, ib, fun x xa ix => ex ⟨x, xa, ix⟩⟩, ?_⟩
    rintro g ⟨ga, gb, gf⟩
    obtain ⟨ha, hb, hh⟩ := test g ga gb gf
    by_cases h : i * g = 1
    · exact mul_left_cancel (h.trans ii.symm)
    obtain ⟨k, ka, kt⟩ := iconj _ ha hb h hh
    exact (ex ⟨k • b, moves_away ka ba, by rw [← mul_smul, ← kt, mul_smul, hb]⟩).elim

end

section
variable {G X : Type u} [Group G] [MulAction G X]

/-- Uniqueness for each ordered pair makes the identity and the elements with
only a as a fixed point into a normal subgroup of its stabilizer. -/
lemma root_group (a b : X) (ba : b ≠ a)
    (regular : ∀ x y : X, x ≠ a → y ≠ a → y ≠ x →
      ∃! g : G, g • a = a ∧ g • x = y ∧ ∀ z : X, z ≠ a → g • z ≠ z) :
    ∃ U : Subgroup G, (∀ u : U, (u : G) • a = a) ∧
      (∀ g : G, g • a = a → ∀ u : U, g * (u : G) * g⁻¹ ∈ U) ∧
      (∀ x : X, x ≠ a → ∃! u : U, (u : G) • b = x) := by
  let S : Set G := {g | g • a = a ∧ (g = 1 ∨ ∀ z : X, z ≠ a → g • z ≠ z)}
  have one : (1 : G) ∈ S := ⟨one_smul _ _, Or.inl rfl⟩
  have inv {g : G} (hg : g ∈ S) : g⁻¹ ∈ S := by
    refine ⟨inv_smul_eq_iff.mpr hg.1.symm, ?_⟩
    rcases hg.2 with e | h
    · exact Or.inl (by rw [e, inv_one])
    · exact Or.inr (fun z hz k => h z hz (inv_smul_eq_iff.mp k).symm)
  have trivial {g : G} (hg : g ∈ S) {x : X} (hx : x ≠ a) (he : g • x = x) : g = 1 :=
    hg.2.resolve_right (fun h => h x hx he)
  have uniq {g h : G} (hg : g ∈ S) (hh : h ∈ S) {x : X} (hx : x ≠ a)
      (he : g • x = h • x) : g = h := by
    by_cases f : h • x = x
    · exact (trivial hg hx (he.trans f)).trans (trivial hh hx f).symm
    refine (regular x _ hx (moves_away hh.1 hx) f).unique ⟨hg.1, he, ?_⟩ ⟨hh.1, rfl, ?_⟩
    · exact hg.2.resolve_left (fun e => f (by rw [← he, e, one_smul]))
    · exact hh.2.resolve_left (fun e => f (by rw [e, one_smul]))
  have mul {g h : G} (hg : g ∈ S) (hh : h ∈ S) : g * h ∈ S := by
    refine ⟨by rw [mul_smul, hh.1, hg.1], ?_⟩
    by_cases e : g * h = 1
    · exact Or.inl e
    right
    intro x hx eq
    rw [mul_smul] at eq
    have eh := uniq hh (inv hg) hx ((smul_eq_iff_eq_inv_smul g).mp eq)
    exact e (by rw [eh, mul_inv_cancel])
  let U : Subgroup G := { carrier := S, one_mem' := one, mul_mem' := mul, inv_mem' := inv }
  refine ⟨U, fun u => (show (u : G) ∈ S from u.property).1, ?_, ?_⟩
  · intro g ga u
    have hu : (u : G) ∈ S := u.property
    change _ ∈ S
    refine ⟨by rw [mul_smul, inv_smul_eq_iff.mpr ga.symm, mul_smul, hu.1, ga], ?_⟩
    rcases hu.2 with e | h
    · exact Or.inl (by rw [e, mul_one, mul_inv_cancel])
    right
    intro z hz e
    rw [mul_smul, mul_smul] at e
    exact h _ (moves_away (inv_smul_eq_iff.mpr ga.symm) hz) ((smul_eq_iff_eq_inv_smul g).mp e)
  · intro x hx
    have ex : ∃ g : G, g ∈ S ∧ g • b = x := by
      by_cases e : x = b
      · exact ⟨1, one, (one_smul G b).trans e.symm⟩
      obtain ⟨g, ga, gb, gf⟩ := (regular b x ba hx e).exists
      exact ⟨g, ⟨ga, Or.inr gf⟩, gb⟩
    obtain ⟨g, hg, gb⟩ := ex
    exact ⟨⟨g, hg⟩, gb, fun u hu => Subtype.ext (uniq u.property hg ba (hu.trans gb.symm))⟩

end

section
variable {G X : Type u} [Group G] [MulAction G X]

/-- Use the regular group for addition and the commuting stabilizer of a and b
for multiplication. Normalization yields distributivity. -/
lemma coordinates (a b c : X) (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b)
    (U : Subgroup G)
    (hu : ∀ u : U, (u : G) • a = a)
    (hn : ∀ g : G, g • a = a → ∀ u : U, g * (u : G) * g⁻¹ ∈ U)
    (hr : ∀ x : X, x ≠ a → ∃! u : U, (u : G) • b = x)
    (hs : ∀ x : X, x ≠ a → x ≠ b → ∃ g : G, g • a = a ∧ g • b = b ∧ g • c = x)
    (hc : ∀ g h : G, g • a = a → g • b = b → h • a = a → h • b = b → g * h = h * g) :
    ∃ (K : Type u) (_ : Field K) (f : K → X), Function.Injective f ∧
      (∀ x, f x ≠ a) ∧ (∀ x, x ≠ a → ∃ t, f t = x) ∧ f 0 = b ∧ f 1 = c ∧
      ∀ r s : K, r ≠ 0 → ∃ g : G, g • a = a ∧ ∀ t, g • f t = f (s + r * t) := by
  classical
  let A := Additive U
  let f : A → X := fun x => (x.toMul : G) • b
  have fa (x : A) : f x ≠ a := moves_away (hu x.toMul) ba
  have f0 : f 0 = b := one_smul G b
  have inj : Function.Injective f := by
    intro x y h
    exact Additive.toMul.injective ((hr (f y) (fa y)).unique h rfl)
  have onto (x : X) (h : x ≠ a) : ∃ t, f t = x := by
    obtain ⟨u, h⟩ := (hr x h).exists
    exact ⟨Additive.ofMul u, h⟩
  obtain ⟨e, fe⟩ := onto c ca
  have e0 : e ≠ 0 := fun h => cb (fe.symm.trans ((congrArg f h).trans f0))
  have fadd (x y : A) : f (x + y) = (x.toMul : G) • f y :=
    mul_smul (x.toMul : G) (y.toMul : G) b
  have selector (x : A) : ∃ g : G, g • a = a ∧ g • b = b ∧ (x ≠ 0 → g • c = f x) := by
    by_cases hx : x = 0
    · exact ⟨1, one_smul _ _, one_smul _ _, fun h => (h hx).elim⟩
    obtain ⟨g, h, i, j⟩ := hs (f x) (fa x) (fun he => hx (inj (he.trans f0.symm)))
    exact ⟨g, h, i, fun _ => j⟩
  choose d da db dc using selector
  have choice (x y : A) : ∃ t : A, f t = d x • f y :=
    onto _ (moves_away (da x) (fa y))
  choose m hm using choice
  let : One A := ⟨e⟩
  let : Mul A := ⟨fun x y => if x = 0 then 0 else m x y⟩
  have mz (x : A) : 0 * x = 0 := if_pos rfl
  have fm {x : A} (hx : x ≠ 0) (y : A) : f (x * y) = d x • f y := by
    change f (if x = 0 then 0 else m x y) = _
    rw [if_neg hx, hm]
  have zm (x : A) : x * 0 = 0 := by
    by_cases h : x = 0
    · rw [h, mz]
    apply inj
    rw [fm h, f0, db]
  have comm (x y : A) : x * y = y * x := by
    by_cases hx : x = 0
    · rw [hx, mz, zm]
    by_cases hy : y = 0
    · rw [hy, mz, zm]
    apply inj
    rw [fm hx, fm hy, ← dc y hy, ← dc x hx, ← mul_smul, ← mul_smul,
      hc _ _ (da x) (db x) (da y) (db y)]
  have assoc (x y z : A) : x * y * z = x * (y * z) := by
    by_cases hx : x = 0
    · rw [hx, mz, mz, mz]
    by_cases hz : z = 0
    · rw [hz, zm, zm, zm]
    rw [comm (x * y), comm y z]
    apply inj
    rw [fm hz, fm hx, fm hx, fm hz, ← mul_smul (d z) (d x), ← mul_smul (d x) (d z),
      hc _ _ (da z) (db z) (da x) (db x)]
  have unit (x : A) : 1 * x = x := by
    rw [comm]
    by_cases hx : x = 0
    · rw [hx, mz]
    apply inj
    rw [fm hx, show f 1 = c from fe, dc x hx]
  have distrib (x y z : A) : x * (y + z) = x * y + x * z := by
    by_cases hx : x = 0
    · rw [hx, mz, mz, mz, zero_add]
    let v : U := ⟨d x * (y.toMul : G) * (d x)⁻¹, hn _ (da x) y.toMul⟩
    have hv : Additive.ofMul v = x * y := by
      apply inj
      rw [fm hx]
      change (d x * (y.toMul : G) * (d x)⁻¹) • b = d x • ((y.toMul : G) • b)
      rw [mul_smul, inv_smul_eq_iff.mpr (db x).symm, mul_smul]
    apply inj
    rw [fm hx, fadd, ← hv, fadd, fm hx]
    change _ = (d x * (y.toMul : G) * (d x)⁻¹) • (d x • f z)
    rw [mul_smul, inv_smul_smul, mul_smul]
  have recip (x : A) : ∃ y : A, (x = 0 → y = 0) ∧ (x ≠ 0 → x * y = 1) := by
    by_cases hx : x = 0
    · exact ⟨0, fun _ => rfl, fun h => (h hx).elim⟩
    obtain ⟨y, hy⟩ := onto _ (moves_away (inv_smul_eq_iff.mpr (da x).symm) ca)
    refine ⟨y, fun h => (hx h).elim, fun _ => inj ?_⟩
    rw [fm hx, hy, smul_inv_smul]
    exact fe.symm
  choose i iz hi using recip
  let : Inv A := ⟨i⟩
  let : Field A := Field.ofMinimalAxioms A add_assoc zero_add neg_add_cancel
    assoc comm unit hi (iz 0 rfl) distrib ⟨e, 0, e0⟩
  refine ⟨A, inferInstance, f, inj, fa, onto, f0, fe, ?_⟩
  intro r s hr
  refine ⟨(s.toMul : G) * d r, ?_, ?_⟩
  · rw [mul_smul, da, hu]
  · intro t
    rw [mul_smul, fadd, fm hr]

end

section
variable {G X K : Type u} [Group G] [MulAction G X] [Field K]

/-- In the new field coordinates the normalized swap acts by inversion. -/
lemma swap_chart (a : X) (f : K → X) (fa : ∀ x, f x ≠ a)
    (noLongSwap : ∀ x y : X, x ≠ y → ∀ g : G, g • x = y → g • y = x → g * g = 1)
    (w : G) (wa : w • a = f 0) (wb : w • f 0 = a) (wc : w • f 1 = f 1)
    (aff : ∀ r s : K, r ≠ 0 → ∃ g : G, g • a = a ∧ ∀ t, g • f t = f (s + r * t)) :
    ∀ x : K, x ≠ 0 → w • f x = f x⁻¹ := by
  intro x hx
  obtain ⟨t, ta, tf⟩ := aff x 0 hx
  have inv := inversion_law a (f 0) (fa 0) noLongSwap w wa wb t ta
    (by rw [tf, mul_zero, zero_add])
  calc
    w • f x = (w * t * w) • f 1 := by rw [mul_smul, wc, mul_smul, tf, mul_one, zero_add]
    _ = f x⁻¹ := by rw [inv, inv_smul_eq_iff, tf, mul_inv_cancel₀ hx, zero_add]

end

section
variable {K X Y G H : Type u} [Group G] [MulAction G X] [Group H] [MulAction H Y]

lemma chart_equiv (a : X) (f : K → X) (fi : Function.Injective f) (fa : ∀ x, f x ≠ a)
    (onto : ∀ x, x ≠ a → ∃ t, f t = x) :
    ∃ e : Option K ≃ X, e none = a ∧ ∀ t, e (some t) = f t := by
  let j : Option K → X := fun x => x.elim a f
  have ij : Function.Injective j := by
    intro x y h
    cases x <;> cases y
    · rfl
    · exact ((fa _) h.symm).elim
    · exact ((fa _) h).elim
    · exact congrArg some (fi h)
  have sj : Function.Surjective j := by
    intro x
    by_cases h : x = a
    · exact ⟨none, h.symm⟩
    obtain ⟨t, ht⟩ := onto x h
    exact ⟨some t, ht⟩
  exact ⟨Equiv.ofBijective j ⟨ij, sj⟩, rfl, fun _ => rfl⟩

variable [Field K]

/-- Transfer all affine motions and one swap. Composing an element moving
infinity with the inverse of a translation times the swap reduces to the affine case. -/
lemma affine_transfer (a : X) (f : K → X) (fi : Function.Injective f) (fa : ∀ x, f x ≠ a)
    (onto : ∀ x, x ≠ a → ∃ t, f t = x)
    (rig : ∀ g : G, g • a = a → g • f 0 = f 0 → g • f 1 = f 1 → g = 1)
    (aff : ∀ r s : K, r ≠ 0 → ∃ g : G, g • a = a ∧ ∀ t, g • f t = f (s + r * t))
    (sw : ∃ w : G, w • a = f 0 ∧ w • f 0 = a ∧ ∀ x : K, x ≠ 0 → w • f x = f x⁻¹)
    (b : Y) (j : K → Y)
    (aff' : ∀ r s : K, r ≠ 0 → ∃ g : H, g • b = b ∧ ∀ t, g • j t = j (s + r * t))
    (sw' : ∃ w : H, w • b = j 0 ∧ w • j 0 = b ∧ ∀ x : K, x ≠ 0 → w • j x = j x⁻¹)
    (p : X ≃ Y) (pa : p a = b) (pf : ∀ t, p (f t) = j t) :
    ∀ g : G, ∃ h : H, ∀ x, p (g • x) = h • p x := by
  have stab (g : G) (hg : g • a = a) : ∃ h : H, ∀ x, p (g • x) = h • p x := by
    obtain ⟨s, hs⟩ := onto _ (moves_away hg (fa 0))
    obtain ⟨z, hz⟩ := onto _ (moves_away hg (fa 1))
    have nz : z - s ≠ 0 := sub_ne_zero.mpr (fun e =>
      one_ne_zero (fi (smul_left_cancel g (hz.symm.trans ((congrArg f e).trans hs)))))
    obtain ⟨k, ka, kf⟩ := aff _ s nz
    obtain ⟨l, lb, lj⟩ := aff' _ s nz
    have eg : g = k := triple_ext _ _ _ rig (hg.trans ka.symm)
      (by rw [kf, mul_zero, add_zero, hs]) (by rw [kf, mul_one, add_sub_cancel, hz])
    refine ⟨l, fun x => ?_⟩
    rw [eg]
    by_cases h : x = a
    · rw [h, ka, pa, lb]
    obtain ⟨t, rfl⟩ := onto x h
    rw [kf, pf, pf, lj]
  intro g
  by_cases h : g • a = a
  · exact stab g h
  obtain ⟨s, hs⟩ := onto _ h
  obtain ⟨k, ka, kf⟩ := aff 1 s one_ne_zero
  obtain ⟨l, hl⟩ := stab k ka
  obtain ⟨w, wa, wb, wf⟩ := sw
  obtain ⟨v, va, vb, vj⟩ := sw'
  have hw (x : X) : p (w • x) = v • p x := by
    by_cases e : x = a
    · rw [e, wa, pa, pf, va]
    obtain ⟨t, rfl⟩ := onto x e
    by_cases t0 : t = 0
    · rw [t0, wb, pa, pf, vb]
    rw [wf t t0, pf, pf, vj t t0]
  have eq : (k * w) • a = g • a := by rw [mul_smul, wa, kf, mul_zero, add_zero, hs]
  obtain ⟨m, hm⟩ := stab ((k * w)⁻¹ * g) (by rw [mul_smul, ← eq, inv_smul_smul])
  refine ⟨l * v * m, fun x => ?_⟩
  calc
    p (g • x) = p ((k * w) • (((k * w)⁻¹ * g) • x)) := by rw [← mul_smul, mul_inv_cancel_left]
    _ = _ := by rw [mul_smul k w, hl, hw, hm, mul_smul, mul_smul]

/-- Apply the transfer in both directions. Three-point rigidity gives the group law. -/
lemma identify (a : X) (f : K → X) (fi : Function.Injective f) (fa : ∀ x, f x ≠ a)
    (onto : ∀ x, x ≠ a → ∃ t, f t = x)
    (rig : ∀ g : G, g • a = a → g • f 0 = f 0 → g • f 1 = f 1 → g = 1)
    (aff : ∀ r s : K, r ≠ 0 → ∃ g : G, g • a = a ∧ ∀ t, g • f t = f (s + r * t))
    (sw : ∃ w : G, w • a = f 0 ∧ w • f 0 = a ∧ ∀ x : K, x ≠ 0 → w • f x = f x⁻¹)
    (b : Y) (j : K → Y) (ji : Function.Injective j) (jb : ∀ x, j x ≠ b)
    (cover : ∀ y, y ≠ b → ∃ t, j t = y)
    (rig' : ∀ h : H, h • b = b → h • j 0 = j 0 → h • j 1 = j 1 → h = 1)
    (aff' : ∀ r s : K, r ≠ 0 → ∃ g : H, g • b = b ∧ ∀ t, g • j t = j (s + r * t))
    (sw' : ∃ w : H, w • b = j 0 ∧ w • j 0 = b ∧ ∀ x : K, x ≠ 0 → w • j x = j x⁻¹) :
    ∃ (e : G ≃* H) (p : X ≃ Y), ∀ g x, p (g • x) = e g • p x := by
  obtain ⟨i, ia, it⟩ := chart_equiv a f fi fa onto
  obtain ⟨l, lb, lt⟩ := chart_equiv b j ji jb cover
  let p := i.symm.trans l
  have pa : p a = b := by simp only [p, Equiv.trans_apply, ← ia, Equiv.symm_apply_apply, lb]
  have pf (t : K) : p (f t) = j t := by
    rw [← it]
    simp only [p, Equiv.trans_apply, Equiv.symm_apply_apply, lt]
  choose e he using affine_transfer a f fi fa onto rig aff sw b j aff' sw' p pa pf
  have back := affine_transfer b j ji jb cover rig' aff' sw' a f aff sw p.symm
    (p.symm_apply_eq.mpr pa.symm) (fun t => p.symm_apply_eq.mpr (pf t).symm)
  have extH {g h : H} (eq : ∀ x, g • p x = h • p x) : g = h := by
    apply triple_ext _ _ _ rig'
    · rw [← pa, eq]
    · rw [← pf, eq]
    · rw [← pf, eq]
  have ei : Function.Injective e := by
    intro g h eh
    have eq (x : X) : g • x = h • x := p.injective (by rw [he, he, eh])
    exact triple_ext _ _ _ rig (eq _) (eq _) (eq _)
  have es : Function.Surjective e := by
    intro h
    obtain ⟨g, hg⟩ := back h
    refine ⟨g, extH fun x => ?_⟩
    rw [← he]
    symm
    rw [← p.symm_apply_eq, hg, Equiv.symm_apply_apply]
  have em (g h : G) : e (g * h) = e g * e h := by
    apply extH
    intro x
    rw [← he, mul_smul, he, he, mul_smul]
  exact ⟨⟨Equiv.ofBijective e ⟨ei, es⟩, em⟩, p, he⟩

end

section
open Matrix Projectivization
variable {K : Type u} [Field K]

lemma act_vector (A : SL(2, K)) (v w : Fin 2 → K) (hv : v ≠ 0) (hw : w ≠ 0) :
    (QuotientGroup.mk A : PSL(2, K)) • Projectivization.mk K v hv =
      Projectivization.mk K w hw ↔ ∃ r : K, r • w = (A : Matrix (Fin 2) (Fin 2) K) *ᵥ v := by
  change A • Projectivization.mk K v hv = _ ↔ _
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff',
    Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]

lemma unit_vector (x : K) : ![x, (1 : K)] ≠ 0 := by
  intro h
  simpa using congrFun h 1

lemma first_vector : ![(1 : K), 0] ≠ 0 := by
  intro h
  simpa using congrFun h 0

/-- A matrix fixing the two coordinate lines and the diagonal line is central. -/
lemma fixed_basis (h : PSL(2, K))
    (hinf : h • Projectivization.mk K _ (first_vector (K := K)) = Projectivization.mk K _ (first_vector (K := K)))
    (hzero : h • Projectivization.mk K _ (unit_vector (0 : K)) = Projectivization.mk K _ (unit_vector (0 : K)))
    (hone : h • Projectivization.mk K _ (unit_vector (1 : K)) = Projectivization.mk K _ (unit_vector (1 : K))) :
    h = 1 := by
  induction h using QuotientGroup.induction_on with
  | _ A =>
    obtain ⟨r, hr⟩ := (act_vector A _ _ _ _).mp hinf
    obtain ⟨s, hs⟩ := (act_vector A _ _ _ _).mp hzero
    obtain ⟨t, ht⟩ := (act_vector A _ _ _ _).mp hone
    have h10 := congrFun hr 1
    have h01 := congrFun hs 0
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h10 h01 h0 h1
    rw [← h01, add_zero] at h0
    rw [← h10, zero_add] at h1
    apply (QuotientGroup.eq_one_iff A).mpr
    apply Subgroup.mem_center_iff.mpr
    intro B
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        ← h01, ← h10, ← h0, ← h1, mul_comm]

variable [IsAlgClosed K]

/-- Use homogeneous coordinates. Square roots give determinant-one representatives. -/
lemma projective_chart :
    ∃ (b : Projectivization K (Fin 2 → K)) (j : K → Projectivization K (Fin 2 → K)),
      Function.Injective j ∧ (∀ x, j x ≠ b) ∧ (∀ y, y ≠ b → ∃ t, j t = y) ∧
      (∀ h : PSL(2, K), h • b = b → h • j 0 = j 0 → h • j 1 = j 1 → h = 1) ∧
      (∀ r s : K, r ≠ 0 → ∃ g : PSL(2, K), g • b = b ∧ ∀ t, g • j t = j (s + r * t)) ∧
      (∃ w : PSL(2, K), w • b = j 0 ∧ w • j 0 = b ∧ ∀ x : K, x ≠ 0 → w • j x = j x⁻¹) := by
  let b := Projectivization.mk K _ (first_vector (K := K))
  let j := fun x : K => Projectivization.mk K _ (unit_vector x)
  refine ⟨b, j, ?_, ?_, ?_, fixed_basis, ?_, ?_⟩
  · intro x y h
    obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h
    have h1 := congrFun hr 1
    have h0 := congrFun hr 0
    simp at h1 h0
    simpa [h1] using h0.symm
  · intro x h
    obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h
    simpa using congrFun hr 1
  · intro y
    induction y using Projectivization.ind with
    | _ v hv =>
      intro h
      have hn : v 1 ≠ 0 := by
        intro he
        apply h
        apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
        refine ⟨v 0, ?_⟩
        funext i
        fin_cases i <;> simp [he]
      refine ⟨v 0 / v 1, ?_⟩
      symm
      apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      refine ⟨v 1, ?_⟩
      funext i
      fin_cases i <;> simp
      field_simp
  · intro r s hr
    obtain ⟨u, rfl⟩ := IsAlgClosed.exists_pow_nat_eq r (show 0 < 2 by decide)
    have hu : u ≠ 0 := by
      rintro rfl
      simp at hr
    let A : SL(2, K) := ⟨!![u, s * u⁻¹; 0, u⁻¹], by simp [Matrix.det_fin_two, hu]⟩
    refine ⟨QuotientGroup.mk A, (act_vector A _ _ _ _).mpr ⟨u, ?_⟩, fun t =>
      (act_vector A _ _ _ _).mpr ⟨u⁻¹, ?_⟩⟩
    · funext i
      fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · funext i
      fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp
      ring
  · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (show 0 < 2 by decide)
    let A : SL(2, K) := ⟨!![0, u; u, 0], by simp [Matrix.det_fin_two, ← pow_two, hu]⟩
    refine ⟨QuotientGroup.mk A, (act_vector A _ _ _ _).mpr ⟨u, ?_⟩,
      (act_vector A _ _ _ _).mpr ⟨u, ?_⟩, fun x hx =>
        (act_vector A _ _ _ _).mpr ⟨u * x, ?_⟩⟩
    · funext i
      fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · funext i
      fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · funext i
      fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx]

end

section
variable {G X K : Type u} [Group G] [MulAction G X] [Field K]

/-- The centralizer of translation by one is the additive group. Conjugating
translations by the stabilizer of zero and infinity encodes multiplication. -/
lemma translation_model (a : X) (f : K → X) (fi : Function.Injective f) (fa : ∀ x, f x ≠ a)
    (onto : ∀ x, x ≠ a → ∃ t, f t = x)
    (rig : ∀ g : G, g • a = a → g • f 0 = f 0 → g • f 1 = f 1 → g = 1)
    (aff : ∀ r s : K, r ≠ 0 → ∃ g : G, g • a = a ∧ ∀ t, g • f t = f (s + r * t)) :
    ∃ τ : K ↪ G, τ 0 = 1 ∧ (∀ x y, τ (x + y) = τ x * τ y) ∧
      (∀ g : G, g * τ 1 = τ 1 * g ↔ ∃ t, τ t = g) ∧
      ∀ x y z : K, x * y = z ↔ (τ x = 1 ∧ τ z = 1) ∨
        ∃ d : G, (d • a = a ∧ d • f 0 = f 0) ∧
          d * τ 1 = τ x * d ∧ d * τ y = τ z * d := by
  have trans (s : K) : ∃ g : G, g • a = a ∧ ∀ t, g • f t = f (s + t) := by
    simpa only [one_mul] using aff 1 s one_ne_zero
  choose u ua uf using trans
  have at0 (x : K) : u x • f 0 = f x := by rw [uf, add_zero]
  have ui : Function.Injective u := by
    intro x y h
    apply fi
    rw [← at0 x, ← at0 y, h]
  have uz : u 0 = 1 := rig _ (ua _) (at0 _) (by rw [uf, zero_add])
  have add (x y : K) : u (x + y) = u x * u y := by
    apply triple_ext _ _ _ rig
    · rw [mul_smul, ua, ua, ua]
    · rw [mul_smul, uf, uf, uf, add_assoc]
    · rw [mul_smul, uf, uf, uf, add_assoc]
  have cent (g : G) : g * u 1 = u 1 * g ↔ ∃ t, u t = g := by
    constructor
    · intro eq
      have ga : g • a = a := by
        by_contra hn
        obtain ⟨x, hx⟩ := onto _ hn
        have e : f (1 + x) = f x := by
          rw [← uf, hx, ← mul_smul, ← eq, mul_smul, ua]
        exact one_ne_zero (add_right_cancel ((fi e).trans (zero_add x).symm))
      obtain ⟨t, ht⟩ := onto _ (moves_away ga (fa 0))
      refine ⟨t, triple_ext _ _ _ rig ((ua _).trans ga.symm) ((at0 _).trans ht) ?_⟩
      calc
        u t • f 1 = f (1 + t) := by rw [uf, add_comm]
        _ = u 1 • f t := (uf _ _).symm
        _ = g • f 1 := by rw [ht, ← mul_smul, ← eq, mul_smul, at0]
    · rintro ⟨t, rfl⟩
      rw [← add, ← add, add_comm]
  refine ⟨⟨u, ui⟩, uz, add, cent, ?_⟩
  intro x y z
  change x * y = z ↔ (u x = 1 ∧ u z = 1) ∨
    ∃ d : G, (d • a = a ∧ d • f 0 = f 0) ∧ d * u 1 = u x * d ∧ d * u y = u z * d
  have scalar (h : x ≠ 0) : ∃ d : G, d • a = a ∧ ∀ t, d • f t = f (x * t) := by
    simpa only [zero_add] using aff _ 0 h
  constructor
  · rintro rfl
    by_cases hx : x = 0
    · exact Or.inl (by rw [hx, zero_mul, uz]; exact ⟨rfl, rfl⟩)
    obtain ⟨d, da, df⟩ := scalar hx
    have conj (t : K) : d * u t = u (x * t) * d := by
      apply triple_ext _ _ _ rig
      · rw [mul_smul, ua, da, mul_smul, da, ua]
      · rw [mul_smul, uf, df, mul_add, mul_smul, df, uf]
      · rw [mul_smul, uf, df, mul_add, mul_smul, df, uf]
    exact Or.inr ⟨d, ⟨da, by rw [df, mul_zero]⟩, by simpa only [mul_one] using conj 1, conj y⟩
  · rintro (⟨hx, hz⟩ | ⟨d, ⟨da, db⟩, h1, hy⟩)
    · rw [ui (hx.trans uz.symm), ui (hz.trans uz.symm), zero_mul]
    have eq (s t : K) (he : d * u s = u t * d) : d • f s = f t := by
      rw [← at0 s, ← mul_smul, he, mul_smul, db, at0]
    have dx := eq 1 x h1
    have xn : x ≠ 0 := fun h => one_ne_zero (fi (smul_left_cancel d
      (dx.trans ((congrArg f h).trans db.symm))))
    obtain ⟨l, la, lf⟩ := scalar xn
    have e : d = l := triple_ext _ _ _ rig (da.trans la.symm)
      (by rw [db, lf, mul_zero]) (by rw [dx, lf, mul_one])
    have dy := eq y z hy
    rw [e, lf] at dy
    exact fi dy

end

section
open FirstOrder
variable {L : FirstOrder.Language.{u, u}} {M : Type u} [L.Structure M]
  {α β : Type}

/-- Definability is preserved by projecting away a finite tuple of coordinates. -/
lemma project_vars [Finite β] (P : (α → M) → (β → M) → Prop)
    (h : (Set.univ : Set M).Definable L
      {v : α ⊕ β → M | P (v ∘ Sum.inl) (v ∘ Sum.inr)}) :
    (Set.univ : Set M).Definable L {v : α → M | ∃ w, P v w} := by
  obtain ⟨φ, e⟩ := h
  refine ⟨Language.Formula.iExs β φ, ?_⟩
  ext v
  change (∃ w, P v w) ↔ (Language.Formula.iExs β φ).Realize v
  rw [Language.Formula.realize_iExs]
  apply exists_congr
  intro w
  exact Set.ext_iff.mp e (Sum.elim v w)

lemma atom_three {R : M → M → M → Prop}
    (h : (Set.univ : Set M).Definable L {v : Fin 3 → M | R (v 0) (v 1) (v 2)})
    (i j k : α) :
    (Set.univ : Set M).Definable L {v : α → M | R (v i) (v j) (v k)} :=
  h.preimage_comp ![i, j, k]

lemma atom_one {R : M → Prop}
    (h : (Set.univ : Set M).Definable₁ L {x | R x}) (i : α) :
    (Set.univ : Set M).Definable L {v : α → M | R (v i)} :=
  Set.Definable.preimage_comp (fun _ : Fin 1 => i) h

lemma atom_param (L : FirstOrder.Language.{u, u}) [L.Structure M] (i : α) (c : M) :
    (Set.univ : Set M).Definable L {v : α → M | v i = c} := by
  have h : (Set.univ : Set M).Definable₁ L {x | x = c} :=
    Set.Definable.mono (Set.Definable.singleton L c) (Set.subset_univ _)
  exact atom_one h i

lemma centralizer_def {R : M → M → M → Prop}
    (h : (Set.univ : Set M).Definable L {v : Fin 3 → M | R (v 0) (v 1) (v 2)}) (e : M) :
    (Set.univ : Set M).Definable₁ L {x | ∃ z, R x e z ∧ R e x z} := by
  let P := fun (v : Fin 1 → M) (w : Fin 2 → M) =>
    w 0 = e ∧ R (v 0) (w 0) (w 1) ∧ R (w 0) (v 0) (w 1)
  have hc : (Set.univ : Set M).Definable L {v | ∃ w, P v w} := by
    apply project_vars P
    exact (atom_param L (Sum.inr 0) e).inter
      ((atom_three h (Sum.inl 0) (Sum.inr 0) (Sum.inr 1)).inter
        (atom_three h (Sum.inr 0) (Sum.inl 0) (Sum.inr 1)))
  unfold Set.Definable₁
  convert hc using 1
  ext v
  change (∃ z, R (v 0) e z ∧ R e (v 0) z) ↔ ∃ w, P v w
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨![e,z], rfl, hz⟩
  · rintro ⟨w, hw, h'⟩
    exact ⟨w 1, hw ▸ h'⟩

lemma fixed_def {R : M → M → M → Prop}
    (h : (Set.univ : Set M).Definable L {v : Fin 3 → M | R (v 0) (v 1) (v 2)}) (e : M) :
    (Set.univ : Set M).Definable₁ L {x | R x e e} := by
  let P := fun (v : Fin 1 → M) (w : Fin 1 → M) => w 0 = e ∧ R (v 0) (w 0) (w 0)
  have hc : (Set.univ : Set M).Definable L {v | ∃ w, P v w} :=
    project_vars P ((atom_param L (Sum.inr 0) e).inter
      (atom_three h (Sum.inl 0) (Sum.inr 0) (Sum.inr 0)))
  unfold Set.Definable₁
  convert hc using 1
  ext v
  change R (v 0) e e ↔ ∃ w, P v w
  exact ⟨fun h => ⟨![e], rfl, h⟩, fun ⟨_, he, hr⟩ => he ▸ hr⟩

lemma product_def {R : M → M → M → Prop} {T : M → Prop}
    (h : (Set.univ : Set M).Definable L {v : Fin 3 → M | R (v 0) (v 1) (v 2)})
    (ht : (Set.univ : Set M).Definable₁ L {x | T x}) (e : M) :
    (Set.univ : Set M).Definable L {v : Fin 3 → M | ∃ d r s, T d ∧ R d e r ∧ R (v 0) d r ∧
      R d (v 1) s ∧ R (v 2) d s} := by
  let P := fun (v : Fin 3 → M) (w : Fin 4 → M) =>
    w 3 = e ∧ T (w 0) ∧ R (w 0) (w 3) (w 1) ∧ R (v 0) (w 0) (w 1) ∧
      R (w 0) (v 1) (w 2) ∧ R (v 2) (w 0) (w 2)
  let i : Fin 3 → Fin 3 ⊕ Fin 4 := Sum.inl
  let j : Fin 4 → Fin 3 ⊕ Fin 4 := Sum.inr
  have hc : (Set.univ : Set M).Definable L {v | ∃ w, P v w} := by
    apply project_vars P
    exact (atom_param L (j 3) e).inter ((atom_one ht (j 0)).inter
      ((atom_three h (j 0) (j 3) (j 1)).inter ((atom_three h (i 0) (j 0) (j 1)).inter
        ((atom_three h (j 0) (i 1) (j 2)).inter (atom_three h (i 2) (j 0) (j 2))))))
  convert hc using 1
  ext v
  constructor
  · rintro ⟨d, r, s, h⟩
    exact ⟨![d, r, s, e], rfl, h⟩
  · rintro ⟨w, he, h⟩
    exact ⟨w 0, w 1, w 2, he ▸ h⟩

lemma graph_def {A B C : Type u} (i : A → M) (j : B → M) (k : C → M) (op : A → B → C)
    (h : (Set.univ : Set M).Definable L
      {v : Fin 3 → M | ∃ x y, v = ![i x, j y, k (op x y)]}) :
    (Set.univ : Set M).Definable L {v : Fin 3 → M | ∃ x y,
      i x = v 0 ∧ j y = v 1 ∧ k (op x y) = v 2} := by
  convert h using 1
  ext v
  constructor
  · rintro ⟨x,y,h0,h1,h2⟩
    refine ⟨x, y, ?_⟩
    funext r
    fin_cases r <;> simp [h0, h1, h2]
  · rintro ⟨x,y,rfl⟩
    exact ⟨x, y, rfl, rfl, rfl⟩

lemma restrict_graph {K : Type u} (f : K ↪ M) (op : K → K → K)
    (hu : (Set.univ : Set M).Definable₁ L {x | ∃ t, f t = x})
    (P : M → M → M → Prop)
    (hp : (Set.univ : Set M).Definable L {v : Fin 3 → M | P (v 0) (v 1) (v 2)})
    (he : ∀ x y z : K, P (f x) (f y) (f z) ↔ op x y = z) :
    (Set.univ : Set M).Definable L {v : Fin 3 → M | ∃ x y, v = ![f x, f y, f (op x y)]} := by
  have h := hp.inter ((atom_one hu (0 : Fin 3)).inter
    ((atom_one hu (1 : Fin 3)).inter (atom_one hu (2 : Fin 3))))
  convert h using 1
  ext v
  constructor
  · rintro ⟨x, y, rfl⟩
    exact ⟨(he _ _ _).mpr rfl, ⟨x, rfl⟩, ⟨y, rfl⟩, ⟨op x y, rfl⟩⟩
  · rintro ⟨hv, ⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
    have ez := (he x y z).mp (by rw [hx, hy, hz]; exact hv)
    refine ⟨x, y, ?_⟩
    funext r
    fin_cases r <;> simp [ez, hx, hy, hz]

variable {G X K : Type u} [Group G] [MulAction G X] [Field K]

/-- Interpret the field in the original group sort so the rank bound applies directly. -/
lemma field_graphs (a b : X) (ι : G ↪ M) (η : X ↪ M)
    (hG : (Set.univ : Set M).Definable L
      {v : Fin 3 → M | ∃ x y : G, v = ![ι x, ι y, ι (x * y)]})
    (hX : (Set.univ : Set M).Definable L
      {v : Fin 3 → M | ∃ (g : G) (x : X), v = ![ι g, η x, η (g • x)]})
    (τ : K ↪ G) (add : ∀ x y, τ (x + y) = τ x * τ y)
    (cent : ∀ g : G, g * τ 1 = τ 1 * g ↔ ∃ t, τ t = g)
    (mult : ∀ x y z : K, x * y = z ↔ (τ x = 1 ∧ τ z = 1) ∨
        ∃ d : G, (d • a = a ∧ d • b = b) ∧
          d * τ 1 = τ x * d ∧ d * τ y = τ z * d) :
    (Set.univ : Set M).Definable L
      {v : Fin 3 → M | ∃ x y, v = ![ι (τ x), ι (τ y), ι (τ (x + y))]} ∧
    (Set.univ : Set M).Definable L
      {v : Fin 3 → M | ∃ x y, v = ![ι (τ x), ι (τ y), ι (τ (x * y))]} := by
  let R := fun x y z => ∃ g h : G, ι g = x ∧ ι h = y ∧ ι (g * h) = z
  let A := fun x y z => ∃ (g : G) (p : X), ι g = x ∧ η p = y ∧ η (g • p) = z
  have dr : (Set.univ : Set M).Definable L {v : Fin 3 → M | R (v 0) (v 1) (v 2)} :=
    graph_def ι ι ι (· * ·) hG
  have da : (Set.univ : Set M).Definable L {v : Fin 3 → M | A (v 0) (v 1) (v 2)} :=
    graph_def ι η η (· • ·) hX
  have re (g h : G) (z : M) : R (ι g) (ι h) z ↔ ι (g * h) = z := by
    simp [R, ι.injective.eq_iff]
  have ae (g : G) (x : X) : A (ι g) (η x) (η x) ↔ g • x = x := by
    simp [A, ι.injective.eq_iff, η.injective.eq_iff]
  let f := τ.trans ι
  have du : (Set.univ : Set M).Definable₁ L {x | ∃ t, f t = x} := by
    have hc := centralizer_def dr (ι (τ 1))
    unfold Set.Definable₁ at hc ⊢
    convert hc using 1
    ext v
    change (∃ t, ι (τ t) = v 0) ↔ ∃ z, R (v 0) (ι (τ 1)) z ∧ R (ι (τ 1)) (v 0) z
    constructor
    · rintro ⟨t, ht⟩
      rw [← ht]
      exact ⟨_, (re _ _ _).mpr rfl, (re _ _ _).mpr
        (congrArg ι ((cent _).mpr ⟨t, rfl⟩).symm)⟩
    · rintro ⟨z, h, k⟩
      have hh := h
      obtain ⟨g, _, hg, _⟩ := hh
      rw [← hg, re] at k
      rw [← hg, re] at h
      obtain ⟨t, ht⟩ := (cent _).mp (ι.injective (h.trans k.symm))
      exact ⟨t, by rw [ht, hg]⟩
  constructor
  · apply restrict_graph f (· + ·) du R dr
    intro x y z
    change R (ι (τ x)) (ι (τ y)) (ι (τ z)) ↔ _
    rw [re, ι.injective.eq_iff, ← add, τ.injective.eq_iff]
  · let T := fun d => A d (η a) (η a) ∧ A d (η b) (η b)
    have dt : (Set.univ : Set M).Definable₁ L {d | T d} :=
      Set.Definable.inter (fixed_def da (η a)) (fixed_def da (η b))
    let P := fun x y z => (x = ι 1 ∧ z = ι 1) ∨
      ∃ d r s, T d ∧ R d (ι (τ 1)) r ∧ R x d r ∧ R d y s ∧ R z d s
    have dp : (Set.univ : Set M).Definable L {v : Fin 3 → M | P (v 0) (v 1) (v 2)} :=
      ((atom_param L (0 : Fin 3) (ι 1)).inter (atom_param L (2 : Fin 3) (ι 1))).union
        (product_def dr dt (ι (τ 1)))
    apply restrict_graph f (· * ·) du P dp
    intro x y z
    change P (ι (τ x)) (ι (τ y)) (ι (τ z)) ↔ _
    unfold P
    rw [mult, ι.injective.eq_iff, ι.injective.eq_iff]
    apply or_congr_right
    constructor
    · rintro ⟨d, r, s, hd, h1, h2, h3, h4⟩
      obtain ⟨u, _, rfl, _⟩ := hd.1
      rw [re] at h1 h2 h3 h4
      exact ⟨u, ⟨(ae _ _).mp hd.1, (ae _ _).mp hd.2⟩, ι.injective (h1.trans h2.symm),
        ι.injective (h3.trans h4.symm)⟩
    · rintro ⟨d, hd, h1, h2⟩
      refine ⟨ι d, ι (d * τ 1), ι (d * τ y), ⟨(ae _ _).mpr hd.1, (ae _ _).mpr hd.2⟩,
        (re _ _ _).mpr rfl, (re _ _ _).mpr ?_, (re _ _ _).mpr rfl, (re _ _ _).mpr ?_⟩
      · rw [h1]
      · rw [h2]

end

open FirstOrder FirstOrder.Language Filter

section
variable {S : FirstOrder.Language.{0,0}} {A B : Type}
  [S.Structure A] [S.Structure B] {M : Type u} [S.Structure M] [Nonempty M]

/-- Combine finite parts of the elementary diagram, keeping the old parameters fixed. -/
lemma lifting_filter (i : A ↪ₑ[S] B) (e : A ↪ₑ[S] M) :
    ∃ U : Ultrafilter (B → M),
      (∀ a, ∀ᶠ g in (U : Filter (B → M)), g (i a) = e a) ∧
      ∀ (n : ℕ) (p : S.Formula (Fin n)) (x : Fin n → B),
        (∀ᶠ g in (U : Filter (B → M)), p.Realize (g ∘ x)) ↔ p.Realize x := by
  classical
  let D : Set (Set (B → M)) := {V | ∃ (s : Finset B) (φ : S.Formula (A ⊕ ↥s)),
    φ.Realize (Sum.elim i Subtype.val) ∧
      V = {g | φ.Realize (Sum.elim e (g ∘ Subtype.val))}}
  have inter {V W} (hV : V ∈ D) (hW : W ∈ D) : V ∩ W ∈ D := by
    obtain ⟨s, p, hp, rfl⟩ := hV
    obtain ⟨t, q, hq, rfl⟩ := hW
    let j : ↥s → ↥(s ∪ t) := fun x => ⟨x, Finset.mem_union_left _ x.property⟩
    let k : ↥t → ↥(s ∪ t) := fun x => ⟨x, Finset.mem_union_right _ x.property⟩
    refine ⟨s ∪ t, p.relabel (Sum.map id j) ⊓ q.relabel (Sum.map id k), ?_, ?_⟩
    · rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel]
      rw [Sum.elim_comp_map, Sum.elim_comp_map]
      exact ⟨hp, hq⟩
    · ext g
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Formula.realize_inf, Formula.realize_relabel]
      rw [Sum.elim_comp_map, Sum.elim_comp_map]
      rfl
  have core (T : Finset (Set (B → M))) (h : ↑T ⊆ D) : ⋂₀ (↑T : Set (Set (B → M))) ∈ D := by
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨∅, ⊤, Formula.realize_top.mpr trivial, ?_⟩
      simp [Formula.realize_top]
    | @insert a s _ ih =>
      rw [Finset.coe_insert, Set.sInter_insert]
      rw [Finset.coe_insert, Set.insert_subset_iff] at h
      exact inter h.1 (ih h.2)
  have fin (T : Finset (Set (B → M))) (h : ↑T ⊆ D) : (⋂₀ (↑T : Set (Set (B → M)))).Nonempty := by
    obtain ⟨s, p, hp, he⟩ := core T h
    have h0 : (Formula.iExs (↥s) p).Realize (i ∘ id) :=
      Formula.realize_iExs.mpr ⟨Subtype.val, hp⟩
    rw [i.map_formula, ← e.map_formula] at h0
    obtain ⟨w, hw⟩ := Formula.realize_iExs.mp h0
    let g : B → M := fun x => if h : x ∈ s then w ⟨x, h⟩ else Classical.arbitrary M
    have gw : g ∘ (Subtype.val : ↥s → B) = w := by
      funext x
      simp [g]
    rw [he]
    exact ⟨g, by simpa only [Set.mem_ofPred_eq, gw, Function.comp_id] using hw⟩
  obtain ⟨U, hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty D fin
  have sat {n : ℕ} (p : S.Formula (Fin n)) (x : Fin n → B) (hp : p.Realize x) :
      ∀ᶠ g in (U : Filter (B → M)), p.Realize (g ∘ x) := by
    let s := Finset.univ.image x
    let j : Fin n → A ⊕ ↥s := fun l => Sum.inr ⟨x l, Finset.mem_image_of_mem x (Finset.mem_univ l)⟩
    apply hU
    refine ⟨s, p.relabel j, Formula.realize_relabel.mpr hp, ?_⟩
    ext g
    simp only [Set.mem_ofPred_eq, Formula.realize_relabel]
    rfl
  refine ⟨U, ?_, ?_⟩
  · intro a
    apply hU
    let s : Finset B := {i a}
    let b : ↥s := ⟨i a, Finset.mem_singleton_self _⟩
    exact ⟨s, (Term.var (Sum.inr b)).equal (Term.var (Sum.inl a)),
      Formula.realize_equal.mpr rfl, Set.ext (fun g => by simp only [Set.mem_ofPred_eq, Formula.realize_equal]; rfl)⟩
  · intro n p x
    refine ⟨fun hp => ?_, sat p x⟩
    by_contra hn
    obtain ⟨g, hg, hg'⟩ := (hp.and (sat p.not x (Formula.realize_not.mpr hn))).exists
    exact Formula.realize_not.mp hg' hg

end

section
variable {S : FirstOrder.Language.{0,0}} {L : FirstOrder.Language.{u,u}} {A B : Type}
    [S.Structure A] [S.Structure B] {M : Type u} [L.Structure M] [Nonempty M]

/-- Realize an elementary extension of the smaller structure in a reduct of an
ultrapower of the larger structure. The two embeddings agree on the old elements. -/
lemma amalgam (f : S →ᴸ L) [S.Structure M] [f.IsExpansionOn M] (i : A ↪ₑ[S] B) (e : A ↪ₑ[S] M) :
    ∃ (N : Type u) (_ : L.Structure N) (_ : S.Structure N) (_ : f.IsExpansionOn N)
      (j : M ↪ₑ[L] N) (k : B ↪ₑ[S] N), ∀ x, k (i x) = j (e x) := by
  classical
  obtain ⟨U, hu, h⟩ := lifting_filter i e
  let P := fun _ : B → M => M
  let N := Quotient (Filter.productSetoid U.toFilter P)
  let : L.Structure N := @quotientStructure L _ _ (Ultraproduct.setoidPrestructure P U)
  let : S.Structure N := f.reduct N
  let : f.IsExpansionOn N := f.isExpansionOn_reduct N
  let j : M ↪ₑ[L] N :=
    { toFun := fun x => Quotient.mk _ (fun _ => x)
      map_formula' := by
        intro n φ v
        exact (Ultraproduct.realize_formula_cast (u := U) (M := P) φ
          (fun x _ => v x)).trans (eventually_const (f := U.toFilter) (p := φ.Realize v)) }
  let k : B ↪ₑ[S] N :=
    { toFun := fun x => Quotient.mk _ (fun g => g x)
      map_formula' := by
        intro n φ v
        rw [← f.realize_onFormula]
        refine (Ultraproduct.realize_formula_cast (u := U) (M := P) (f.onFormula φ)
          (fun x g => g (v x))).trans ?_
        rw [← h n φ v]
        exact eventually_congr (Eventually.of_forall (fun g =>
          f.realize_onFormula (M := M) φ (v := g ∘ v))) }
  exact ⟨N, inferInstance, inferInstance, inferInstance, j, k, fun x => Quotient.sound (hu x)⟩

end

section
variable {S : FirstOrder.Language.{0,0}} {L : FirstOrder.Language.{u,u}} {A : Type}
    [S.Structure A] {M : Type u} [L.Structure M]

lemma lift_disjoint (f : S →ᴸ L) [S.Structure M] [f.IsExpansionOn M] (e : A ↪ₑ[S] M)
    (p q : UnaryFormula S A) (h : Disjoint p.realize q.realize) :
    Disjoint (UnaryFormula.realize (L := L) (M := M)
      ⟨p.arity, f.onFormula p.formula, e ∘ p.parameters⟩)
      (UnaryFormula.realize (L := L) (M := M)
      ⟨q.arity, f.onFormula q.formula, e ∘ q.parameters⟩) := by
  let varmap := fun (p : UnaryFormula S A) (i : Option (Fin p.arity)) =>
    i.elim (Sum.inr (0 : Fin 1)) (fun k => Sum.inl (p.parameters k))
  let φ := (p.formula.relabel (varmap p)) ⊓ (q.formula.relabel (varmap q))
  rw [Set.disjoint_left]
  intro x hx hy
  have eq (r : UnaryFormula S A) :
      Sum.elim (⇑e) (fun _ : Fin 1 => x) ∘ varmap r =
      (fun i : Option (Fin r.arity) => i.elim x (e ∘ r.parameters)) := by
    funext i
    cases i <;> rfl
  have ex : (Formula.iExs (Fin 1) φ).Realize (⇑e ∘ id) := by
    refine Formula.realize_iExs.mpr ⟨fun _ => x, ?_⟩
    simp only [φ, Formula.realize_inf, Formula.realize_relabel, Function.comp_id, eq]
    exact ⟨(f.realize_onFormula _).mp hx, (f.realize_onFormula _).mp hy⟩
  rw [e.map_formula, Formula.realize_iExs] at ex
  obtain ⟨v, hp⟩ := ex
  have eq' (r : UnaryFormula S A) : Sum.elim id v ∘ varmap r =
      (fun i : Option (Fin r.arity) => i.elim (v 0) r.parameters) := by
    funext i
    cases i <;> rfl
  simp only [φ, Formula.realize_inf, Formula.realize_relabel, eq'] at hp
  exact Set.disjoint_left.mp h (show v 0 ∈ p.realize from hp.1) hp.2

lemma lift_subset (f : S →ᴸ L) [S.Structure M] [f.IsExpansionOn M] (e : A ↪ₑ[S] M)
    (p q : UnaryFormula S A) (h : p.realize ⊆ q.realize) :
    UnaryFormula.realize (L := L) (M := M)
      ⟨p.arity, f.onFormula p.formula, e ∘ p.parameters⟩ ⊆
      UnaryFormula.realize (L := L) (M := M)
      ⟨q.arity, f.onFormula q.formula, e ∘ q.parameters⟩ := by
  let r : UnaryFormula S A := ⟨q.arity, q.formula.not, q.parameters⟩
  have hd : Disjoint p.realize r.realize := Set.disjoint_left.mpr
    (fun _ hx hy => (Formula.realize_not.mp hy) (h hx))
  intro x hx
  change (f.onFormula q.formula).Realize _
  rw [f.realize_onFormula]
  by_contra hy
  apply Set.disjoint_left.mp (lift_disjoint f e p r hd) hx
  exact (f.realize_onFormula _).mpr (Formula.realize_not.mpr hy)

/-- Transfer every finite depth of the rank recursion, including the change of
model at each successor step. Thus a finite upper bound descends to the smaller sort. -/
lemma rank_lift (f : S →ᴸ L) [S.Structure M] [f.IsExpansionOn M] [Nonempty M]
    (n : ℕ) (e : A ↪ₑ[S] M) (p : UnaryFormula S A) (h : HasMorleyRankAtLeast S n p) :
    HasMorleyRankAtLeast L n (M := M) ⟨p.arity, f.onFormula p.formula, e ∘ p.parameters⟩ := by
  induction n generalizing A M with
  | zero =>
    rw [HasMorleyRankAtLeast] at h ⊢
    obtain ⟨a, ha⟩ := h
    refine ⟨e a, (f.realize_onFormula p.formula).mpr ?_⟩
    have eq : (fun i : Option (Fin p.arity) => i.elim (e a) (e ∘ p.parameters)) =
        (e ∘ fun i => Option.elim i a p.parameters) := by
      funext i
      cases i <;> rfl
    rw [eq, e.map_formula]
    exact ha
  | succ n ih =>
    rw [HasMorleyRankAtLeast] at h ⊢
    obtain ⟨B, sB, i, q, hq, hd⟩ := h
    obtain ⟨N, sN, tN, expN, j, k, he⟩ := amalgam f i e
    have : Nonempty N := Nonempty.map j inferInstance
    refine ⟨N, sN, j, fun l => ⟨(q l).arity, f.onFormula (q l).formula,
      k ∘ (q l).parameters⟩, ?_, ?_⟩
    · intro l
      refine ⟨?_, ih k (q l) (hq l).2⟩
      have sub := lift_subset f k (q l) (p.map i) (hq l).1
      have eq : k ∘ (p.map i).parameters = j ∘ (e ∘ p.parameters) :=
        funext (fun a => he (p.parameters a))
      rw [eq] at sub
      exact sub
    · exact fun l m hlm => lift_disjoint f k _ _ (hd hlm)

end

section
open Cardinal
variable {L : FirstOrder.Language.{u,u}} {α : Type*}

/-- Retain only the language symbols needed to express the given term. -/
lemma term_support (t : L.Term α) :
    ∃ D : Set L.Symbols, D.Countable ∧
      ∀ {S : FirstOrder.Language.{0,0}} (f : S →ᴸ L),
      (∀ n (s : L.Functions n), Sum.inl ⟨n,s⟩ ∈ D → ∃ r, f.onFunction r = s) →
      ∃ t' : S.Term α, f.onTerm t' = t := by
  induction t with
  | var x =>
    exact ⟨∅, Set.countable_empty, fun f _ => ⟨Term.var x, rfl⟩⟩
  | @func n s ts ih =>
    choose D hd he using ih
    refine ⟨insert (Sum.inl ⟨n,s⟩) (⋃ i, D i), (Set.countable_iUnion hd).insert _, ?_⟩
    intro S f hf
    obtain ⟨r, rfl⟩ := hf n s (Set.mem_insert _ _)
    choose t' ht using fun i => he i f (fun m a ha =>
      hf m a (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, ha⟩)))
    refine ⟨Term.func r t', ?_⟩
    change Term.func _ (fun i => f.onTerm (t' i)) = _
    simp only [ht]

lemma formula_support {m : ℕ} (p : L.BoundedFormula α m) :
    ∃ D : Set L.Symbols, D.Countable ∧
      ∀ {S : FirstOrder.Language.{0,0}} (f : S →ᴸ L),
      (∀ n (s : L.Functions n), Sum.inl ⟨n,s⟩ ∈ D → ∃ r, f.onFunction r = s) →
      (∀ n (s : L.Relations n), Sum.inr ⟨n,s⟩ ∈ D → ∃ r, f.onRelation r = s) →
      ∃ q : S.BoundedFormula α m, f.onBoundedFormula q = p := by
  induction p with
  | falsum => exact ⟨∅, Set.countable_empty, fun f _ _ => ⟨.falsum, rfl⟩⟩
  | equal t t' =>
    obtain ⟨D, hd, he⟩ := term_support t
    obtain ⟨E, hd', he'⟩ := term_support t'
    refine ⟨D ∪ E, hd.union hd', ?_⟩
    intro S f hf _
    obtain ⟨s, rfl⟩ := he f (fun n a h => hf n a (Or.inl h))
    obtain ⟨s', rfl⟩ := he' f (fun n a h => hf n a (Or.inr h))
    exact ⟨.equal s s', rfl⟩
  | @rel _ n s ts =>
    choose D hd he using fun i => term_support (ts i)
    refine ⟨insert (Sum.inr ⟨n,s⟩) (⋃ i, D i), (Set.countable_iUnion hd).insert _, ?_⟩
    intro S f hf hr
    obtain ⟨r, rfl⟩ := hr n s (Set.mem_insert _ _)
    choose t' ht using fun i => he i f (fun m a ha =>
      hf m a (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, ha⟩)))
    refine ⟨.rel r t', ?_⟩
    change BoundedFormula.rel _ (fun i => f.onTerm (t' i)) = _
    simp only [ht]
  | imp _ _ ih ih' =>
    obtain ⟨D, hd, he⟩ := ih
    obtain ⟨E, hd', he'⟩ := ih'
    refine ⟨D ∪ E, hd.union hd', ?_⟩
    intro S f hf hr
    obtain ⟨s, rfl⟩ := he f (fun n a h => hf n a (Or.inl h)) (fun n a h => hr n a (Or.inl h))
    obtain ⟨s', rfl⟩ := he' f (fun n a h => hf n a (Or.inr h)) (fun n a h => hr n a (Or.inr h))
    exact ⟨.imp s s', rfl⟩
  | all _ ih =>
    obtain ⟨D, hd, he⟩ := ih
    refine ⟨D, hd, ?_⟩
    intro S f hf hr
    obtain ⟨q, rfl⟩ := he f hf hr
    exact ⟨.all q, rfl⟩

/-- Realize the selected symbols as the image of a small countable language. -/
lemma cover_symbols (D : Set L.Symbols) (hd : D.Countable) :
    ∃ (S : FirstOrder.Language.{0,0}) (f : S →ᴸ L), S.card ≤ ℵ₀ ∧
      (∀ n (s : L.Functions n), Sum.inl ⟨n,s⟩ ∈ D → ∃ r, f.onFunction r = s) ∧
      (∀ n (s : L.Relations n), Sum.inr ⟨n,s⟩ ∈ D → ∃ r, f.onRelation r = s) := by
  classical
  let F (n : ℕ) := {s : L.Functions n // Sum.inl ⟨n,s⟩ ∈ D}
  let R (n : ℕ) := {s : L.Relations n // Sum.inr ⟨n,s⟩ ∈ D}
  have cf (n : ℕ) : Countable (F n) := by
    apply Set.countable_coe_iff.mpr
    exact hd.preimage (f := fun s : L.Functions n => Sum.inl ⟨n,s⟩)
      (fun _ _ h => by simpa using h)
  have cr (n : ℕ) : Countable (R n) := by
    apply Set.countable_coe_iff.mpr
    exact hd.preimage (f := fun s : L.Relations n => Sum.inr ⟨n,s⟩)
      (fun _ _ h => by simpa using h)
  let S : FirstOrder.Language.{0,0} :=
    ⟨fun n => Shrink.{0} (F n), fun n => Shrink.{0} (R n)⟩
  let f : S →ᴸ L :=
    ⟨fun {n} r => ((equivShrink.{0} (F n)).symm r).val,
     fun {n} r => ((equivShrink.{0} (R n)).symm r).val⟩
  refine ⟨S, f, mk_le_aleph0_iff.mpr ?_, ?_, ?_⟩
  · have cF (n : ℕ) : Countable (S.Functions n) := (equivShrink.{0} (F n)).symm.injective.countable
    have cR (n : ℕ) : Countable (S.Relations n) := (equivShrink.{0} (R n)).symm.injective.countable
    unfold FirstOrder.Language.Symbols
    infer_instance
  · intro n s hs
    exact ⟨equivShrink.{0} (F n) ⟨s, hs⟩, congrArg Subtype.val
      ((equivShrink.{0} (F n)).symm_apply_apply ⟨s, hs⟩)⟩
  · intro n s hs
    exact ⟨equivShrink.{0} (R n) ⟨s, hs⟩, congrArg Subtype.val
      ((equivShrink.{0} (R n)).symm_apply_apply ⟨s, hs⟩)⟩

end

section
open Cardinal
variable {S : FirstOrder.Language.{0,0}} {M : Type u} [Infinite M]

/-- Add the witness functions before taking a countable elementary substructure.
Then forget the extra functions and transport its carrier into the lowest universe. -/
lemma small_closed [S.Structure M] (hS : S.card ≤ ℵ₀) (C : Set M) (hC : C.Countable)
    (W : Set (M → M → M → M → M)) (hW : W.Finite) :
    ∃ (A : Type) (_ : S.Structure A) (e : A ↪ₑ[S] M), C ⊆ Set.range e ∧
      ∀ f ∈ W, ∀ x ∈ Set.range e, ∀ y ∈ Set.range e, ∀ z ∈ Set.range e, ∀ t ∈ Set.range e,
      f x y z t ∈ Set.range e := by
  classical
  let E : FirstOrder.Language.{u,0} := ⟨fun n => {f : ↥W // n = 4}, fun _ => Empty⟩
  let : E.Structure M :=
    { funMap := fun {n} f v => f.val.val (v ⟨0, by have := f.property; omega⟩)
        (v ⟨1, by have := f.property; omega⟩) (v ⟨2, by have := f.property; omega⟩)
        (v ⟨3, by have := f.property; omega⟩)
      RelMap := fun r => isEmptyElim r }
  let T := S.sum E
  let j : S →ᴸ T := LHom.sumInl
  let : T.Structure M := sumStructure S E M
  have ex : j.IsExpansionOn M := by
    dsimp [j, T]
    infer_instance
  have cS : Countable S.Symbols := mk_le_aleph0_iff.mp hS
  have cf (n : ℕ) : Countable (S.Functions n) :=
    Function.Injective.countable (f := fun s : S.Functions n => (Sum.inl ⟨n,s⟩ : S.Symbols))
      (fun _ _ h => by simpa using h)
  have cr (n : ℕ) : Countable (S.Relations n) :=
    Function.Injective.countable (f := fun s : S.Relations n => (Sum.inr ⟨n,s⟩ : S.Symbols))
      (fun _ _ h => by simpa using h)
  have cw : Finite ↥W := hW.to_subtype
  have ct : T.card ≤ ℵ₀ := by
    apply mk_le_aleph0_iff.mpr
    dsimp [T, E, FirstOrder.Language.Symbols, FirstOrder.Language.sum]
    infer_instance
  obtain ⟨P, hc, hp⟩ := T.exists_elementarySubstructure_card_eq C (ℵ₀ : Cardinal.{u}) le_rfl
    (by simpa using mk_le_aleph0_iff.mpr (Set.countable_coe_iff.mpr hC))
    (by simpa using ct) (by simp)
  have cp : Countable P := mk_le_aleph0_iff.mp (by simpa using hp.le)
  let A := Shrink.{0} P
  let b := equivShrink.{0} P
  let : T.Structure A := b.inducedStructure (L := T)
  let i := P.subtype.comp (b.inducedStructureEquiv (L := T)).symm.toElementaryEmbedding
  let : S.Structure A := j.reduct A
  let : j.IsExpansionOn A := j.isExpansionOn_reduct A
  let e : A ↪ₑ[S] M :=
    { toFun := i
      map_formula' := by
        intro n p v
        rw [← j.realize_onFormula, ← j.realize_onFormula (M := A), i.map_formula] }
  refine ⟨A, inferInstance, e, ?_, ?_⟩
  · intro x hx
    refine ⟨b ⟨x, hc hx⟩, ?_⟩
    exact congrArg Subtype.val (b.symm_apply_apply ⟨x, hc hx⟩)
  · rintro f hf _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _ ⟨z,rfl⟩ _ ⟨t,rfl⟩
    let r : T.Functions 4 := Sum.inr ⟨⟨f,hf⟩, rfl⟩
    exact ⟨_, i.map_fun r ![x,y,z,t]⟩

end

section
variable {L : FirstOrder.Language.{u,u}} {M : Type u} [L.Structure M]

lemma graph_pull {S : FirstOrder.Language.{0,0}} {A : Type} [S.Structure A]
    (f : S →ᴸ L) [S.Structure M] [f.IsExpansionOn M] (e : A ↪ₑ[S] M)
    (D : Set M) (hd : D ⊆ Set.range e)
    (R : Set (Fin 3 → M)) (p : S.Formula (↥D ⊕ Fin 3))
    (hr : R = {v | (f.onFormula p).Realize (Sum.elim Subtype.val v)}) :
    (Set.univ : Set A).Definable S {v : Fin 3 → A | e ∘ v ∈ R} := by
  choose w hw using fun x : ↥D => hd x.property
  let k : ↥D → ↥(Set.univ : Set A) := fun x => ⟨w x, Set.mem_univ _⟩
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨p.relabel (Sum.map k id), ?_⟩
  ext v
  simp only [hr, Set.mem_ofPred_eq, f.realize_onFormula, Formula.realize_relabel]
  have eq : Sum.elim (Subtype.val : ↥D → M) (e ∘ v) =
      e ∘ (Sum.elim (Subtype.val : ↥(Set.univ : Set A) → A) v ∘ Sum.map k id) := by
    funext i
    cases i with
    | inl x => exact (hw x).symm
    | inr _ => rfl
  rw [eq, e.map_formula]

/-- Keep a rank bound and two specified definable graphs using a countable
language and a small elementary substructure of the reduct. -/
lemma small_part [Infinite M] (p : UnaryFormula L M) (n : ℕ)
    (hp : ¬ HasMorleyRankAtLeast L n p)
    (R T : Set (Fin 3 → M)) (hr : (Set.univ : Set M).Definable L R)
    (ht : (Set.univ : Set M).Definable L T)
    (C : Set M) (hC : C.Countable) (W : Set (M → M → M → M → M)) (hW : W.Finite) :
    ∃ (S : FirstOrder.Language.{0,0}) (A : Type) (_ : S.Structure A)
      (e : A ↪ M) (q : UnaryFormula S A),
      q.realize = e ⁻¹' p.realize ∧ ¬ HasMorleyRankAtLeast S n q ∧
      (Set.univ : Set A).Definable S {v : Fin 3 → A | e ∘ v ∈ R} ∧
      (Set.univ : Set A).Definable S {v : Fin 3 → A | e ∘ v ∈ T} ∧
      C ⊆ Set.range e ∧
      ∀ f ∈ W, ∀ x ∈ Set.range e, ∀ y ∈ Set.range e, ∀ z ∈ Set.range e, ∀ t ∈ Set.range e,
      f x y z t ∈ Set.range e := by
  classical
  obtain ⟨U, _, hU⟩ := Set.definable_iff_finitely_definable.mp hr
  obtain ⟨V, _, hV⟩ := Set.definable_iff_finitely_definable.mp ht
  obtain ⟨r, er⟩ := Set.definable_iff_exists_formula_sum.mp hU
  obtain ⟨t, et⟩ := Set.definable_iff_exists_formula_sum.mp hV
  obtain ⟨D, hd, pd⟩ := formula_support p.formula
  obtain ⟨E, he, pe⟩ := formula_support r
  obtain ⟨F, hf, pf⟩ := formula_support t
  obtain ⟨S, f, hs, funs, rels⟩ := cover_symbols _ (hd.union (he.union hf))
  obtain ⟨q, hq⟩ := pd f (fun i x h => funs i x (Or.inl h)) (fun i x h => rels i x (Or.inl h))
  obtain ⟨r', hr'⟩ := pe f (fun i x h => funs i x (Or.inr (Or.inl h)))
    (fun i x h => rels i x (Or.inr (Or.inl h)))
  obtain ⟨t', ht'⟩ := pf f (fun i x h => funs i x (Or.inr (Or.inr h)))
    (fun i x h => rels i x (Or.inr (Or.inr h)))
  let : S.Structure M := f.reduct M
  let : f.IsExpansionOn M := f.isExpansionOn_reduct M
  obtain ⟨A, str, e, hc, hw⟩ := small_closed hs _
    (hC.union ((Set.countable_range p.parameters).union
      (U.finite_toSet.countable.union V.finite_toSet.countable))) W hW
  choose par hpar using fun i => hc (show p.parameters i ∈ _ from
    Or.inr (Or.inl (Set.mem_range_self i)))
  let a : UnaryFormula S A := ⟨p.arity, q, par⟩
  have eq : f.onFormula q = p.formula := hq
  refine ⟨S, A, str, ⟨e,e.injective⟩, a, ?_, ?_, ?_, ?_, fun x hx => hc (Or.inl hx), hw⟩
  · ext x
    change Formula.Realize q (fun i => i.elim x par) ↔
      p.formula.Realize (fun i => i.elim (e x) p.parameters)
    have ev : (fun i : Option (Fin p.arity) => i.elim (e x) p.parameters) =
        e ∘ fun i => Option.elim i x par := by
      funext i
      cases i with
      | none => rfl
      | some j => exact (hpar j).symm
    rw [← eq, f.realize_onFormula, ev, e.map_formula]
  · intro ha
    have hl := rank_lift f n e a ha
    apply hp
    change HasMorleyRankAtLeast L n (M := M) ⟨p.arity, f.onFormula q, e ∘ par⟩ at hl
    rwa [eq, show (e ∘ par) = p.parameters from funext hpar] at hl
  · exact graph_pull f e (↑U) (fun _ h => hc (Or.inr (Or.inr (Or.inl h)))) R r'
      (by rw [show f.onFormula r' = r from hr']; exact er)
  · exact graph_pull f e (↑V) (fun _ h => hc (Or.inr (Or.inr (Or.inr h)))) T t'
      (by rw [show f.onFormula t' = t from ht']; exact et)

end

section
variable {M Y Z : Type u} {A D E : Type}

lemma shrink_sort (e : A ↪ M) (j : Y ↪ M) (C : Set Y)
    (hc : ∀ y, y ∈ C ↔ j y ∈ Set.range e) :
    ∃ (D : Type) (b : D ≃ ↥C) (i : D ↪ A),
      (∀ x, e (i x) = j (b x)) ∧ Set.range i = e ⁻¹' Set.range j := by
  classical
  choose f hf using fun y : ↥C => (hc y).mp y.property
  have fi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (j.injective ((hf x).symm.trans ((congrArg e h).trans (hf y))))
  have : Small.{0} ↥C := small_of_injective fi
  let b := (equivShrink.{0} ↥C).symm
  refine ⟨_, b, ⟨f ∘ b, fi.comp b.injective⟩, fun x => hf (b x), ?_⟩
  ext x
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨b d, (hf _).symm⟩
  · rintro ⟨y, hy⟩
    let c : ↥C := ⟨y, (hc y).mpr ⟨x, hy.symm⟩⟩
    refine ⟨b.symm c, e.injective ?_⟩
    change e (f (b (b.symm c))) = _
    rw [b.apply_symm_apply, hf]
    exact hy

lemma graph_restrict {S : FirstOrder.Language.{0,0}} [S.Structure A] (e : A ↪ M)
    (j : Y ↪ M) (k : Z ↪ M) (i : D ↪ A) (l : E ↪ A)
    (p : D → Y) (q : E → Z) (pj : ∀ x, e (i x) = j (p x)) (qk : ∀ y, e (l y) = k (q y))
    (ri : Set.range i = e ⁻¹' Set.range j) (rl : Set.range l = e ⁻¹' Set.range k)
    (op : Y → Z → Z) (op' : D → E → E) (hp : ∀ x y, q (op' x y) = op (p x) (q y))
    (hd : (Set.univ : Set A).Definable S {v : Fin 3 → A | ∃ x y, e ∘ v = ![j x,k y,k (op x y)]}) :
    (Set.univ : Set A).Definable S {v : Fin 3 → A | ∃ x y, v = ![i x,l y,l (op' x y)]} := by
  convert hd using 1
  ext v
  constructor
  · rintro ⟨x,y,rfl⟩
    refine ⟨p x,q y,?_⟩
    funext n
    fin_cases n <;> simp [pj, qk, hp]
  · rintro ⟨x,y,h⟩
    have h0 : e (v 0) = j x := congrFun h 0
    have h1 : e (v 1) = k y := congrFun h 1
    have h2 : e (v 2) = k (op x y) := congrFun h 2
    obtain ⟨r, hr⟩ := (show v 0 ∈ Set.range i by rw [ri]; exact ⟨x, h0.symm⟩)
    obtain ⟨s, hs⟩ := (show v 1 ∈ Set.range l by rw [rl]; exact ⟨y, h1.symm⟩)
    have ex : p r = x := j.injective (by rw [← pj, hr, h0])
    have ey : q s = y := k.injective (by rw [← qk, hs, h1])
    have ez : v 2 = l (op' r s) := e.injective (by rw [h2, qk, hp, ex, ey])
    exact ⟨r, s, funext fun n => by fin_cases n <;> simp [hr, hs, ez]⟩

lemma infinite_retained [Infinite Y] (e : A ↪ M) (j : Y ↪ M) (C : Set Y)
    (hc : ∀ y, y ∈ C ↔ j y ∈ Set.range e)
    (h : Set.range (j ∘ Infinite.natEmbedding Y) ⊆ Set.range e)
    (b : D ≃ ↥C) : Infinite D := by
  let i : ℕ → ↥C := fun n => ⟨Infinite.natEmbedding Y n, (hc _).mpr (h ⟨n,rfl⟩)⟩
  exact Infinite.of_injective (b.symm ∘ i) (b.symm.injective.comp
    (fun _ _ he => (Infinite.natEmbedding Y).injective (congrArg Subtype.val he)))

end

section
variable {G X : Type} [Group G] [MulAction G X] {L : FirstOrder.Language.{0,0}}
    {A : Type} [L.Structure A]

lemma points_def (i : G ↪ A) (k : X ↪ A)
    (h : (Set.univ : Set A).Definable L
      {v : Fin 3 → A | ∃ (g : G) (x : X), v = ![i g,k x,k (g • x)]}) :
    (Set.univ : Set A).Definable₁ L (Set.range k) := by
  let P := fun (v : Fin 1 → A) (w : Fin 2 → A) =>
    ∃ (g : G) (x : X), i g = w 0 ∧ k x = v 0 ∧ k (g • x) = w 1
  have hd : (Set.univ : Set A).Definable L {v | ∃ w, P v w} := by
    apply project_vars P
    exact (graph_def i k k (· • ·) h).preimage_comp
      ![(Sum.inr 0 : Fin 1 ⊕ Fin 2), Sum.inl 0, Sum.inr 1]
  unfold Set.Definable₁
  convert hd using 1
  ext v
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨![i 1,k ((1 : G) • x)], 1, x, rfl, hx, rfl⟩
  · rintro ⟨w,g,x,_,hx,_⟩
    exact ⟨x,hx⟩

end

section
variable {G X : Type u} [Group G] [MulAction G X] [Infinite G] [Infinite X]

/-- Retain a prescribed finite part of the action. Besides the group operations,
close under witnesses for double transitivity and nontrivial pair stabilizers. -/
lemma small_action (hz : IsZassenhaus G X) (hm : HasFiniteMorleyRank G X)
    (P : Set G) (Q : Set X) (hp : P.Finite) (hq : Q.Finite) :
    ∃ (H Y : Type) (_ : Group H) (_ : MulAction H Y) (_ : Infinite H) (_ : Infinite Y)
      (r : H ↪ G) (s : Y ↪ X), IsZassenhaus H Y ∧ HasFiniteMorleyRank H Y ∧
      r 1 = 1 ∧ (∀ g h, r (g * h) = r g * r h) ∧ (∀ g y, s (g • y) = r g • s y) ∧
      P ⊆ Set.range r ∧ Q ⊆ Set.range s := by
  classical
  obtain ⟨L, M, m, i, j, p, n, pi, bound, _, hg, hx⟩ := hm
  have : Infinite M := Infinite.of_injective i i.injective
  have choosePair (a b c d : X) : ∃ g : G, a ≠ b → c ≠ d → g • a = c ∧ g • b = d := by
    by_cases h : a ≠ b ∧ c ≠ d
    · obtain ⟨g, h⟩ := hz.1 a b c d h.1 h.2
      exact ⟨g, fun _ _ => h⟩
    exact ⟨1, fun e f => (h ⟨e,f⟩).elim⟩
  have chooseFix (a b : X) : ∃ g : G, a ≠ b → g ≠ 1 ∧ g • a = a ∧ g • b = b := by
    by_cases h : a ≠ b
    · obtain ⟨g, h⟩ := hz.2.1 a b h
      exact ⟨g, fun _ => h⟩
    exact ⟨1, fun e => (h e).elim⟩
  choose pair hpair using choosePair
  choose fix hfix using chooseFix
  let u := Function.invFun i
  let v := Function.invFun j
  have ui : ∀ g, u (i g) = g := Function.leftInverse_invFun i.injective
  have vj : ∀ x, v (j x) = x := Function.leftInverse_invFun j.injective
  let W : Set (M → M → M → M → M) :=
    {fun x y _ _ => i (u x * u y), fun x _ _ _ => i ((u x)⁻¹),
     fun x y _ _ => j (u x • v y), fun x y _ _ => i (fix (v x) (v y)),
     fun x y z t => i (pair (v x) (v y) (v z) (v t))}
  have hW : W.Finite := by unfold W; exact Set.toFinite _
  let C := insert (i 1) ((i '' P ∪ j '' Q) ∪
    (Set.range (i ∘ Infinite.natEmbedding G) ∪ Set.range (j ∘ Infinite.natEmbedding X)))
  have hC : C.Countable := (((hp.image i).countable.union (hq.image j).countable).union
    ((Set.countable_range _).union (Set.countable_range _))).insert _
  obtain ⟨S, A, st, e, q, qeq, qb, dg, dx, ce, we⟩ := small_part p n bound _ _ hg hx C hC W hW
  let B := Set.range e
  have idm : i 1 ∈ B := ce (Set.mem_insert _ _)
  have mul {g h : G} (a : i g ∈ B) (b : i h ∈ B) : i (g * h) ∈ B := by
    simpa only [ui] using we (fun x y _ _ => i (u x * u y))
      (by simp [W]) _ a _ b _ idm _ idm
  have inv {g : G} (a : i g ∈ B) : i (g⁻¹) ∈ B := by
    simpa only [ui] using we (fun x _ _ _ => i ((u x)⁻¹))
      (by simp [W]) _ a _ idm _ idm _ idm
  have act {g : G} {x : X} (a : i g ∈ B) (b : j x ∈ B) : j (g • x) ∈ B := by
    simpa only [ui, vj] using we (fun x y _ _ => j (u x • v y))
      (by simp [W]) _ a _ b _ idm _ idm
  let U : Subgroup G := { carrier := i ⁻¹' B, one_mem' := idm, mul_mem' := mul, inv_mem' := inv }
  let V := j ⁻¹' B
  obtain ⟨H, b, k, ek, rk⟩ := shrink_sort e i (U : Set G) (fun _ => Iff.rfl)
  obtain ⟨Y, d, l, el, rl⟩ := shrink_sort e j V (fun _ => Iff.rfl)
  let : Group H := (show H ≃ ↥U from b).group
  let r : H ↪ G := b.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  let s : Y ↪ X := d.toEmbedding.trans (Function.Embedding.subtype (· ∈ V))
  have ro : r 1 = 1 := congrArg Subtype.val (b.apply_symm_apply (1 : U))
  have rm (g h : H) : r (g * h) = r g * r h :=
    congrArg Subtype.val (b.apply_symm_apply (show U from (b g : U) * (b h : U)))
  have rmemb (g : H) : i (r g) ∈ B := (b g).property
  have smemb (y : Y) : j (s y) ∈ B := (d y).property
  let : SMul H Y := ⟨fun g y => d.symm ⟨r g • s y, act (rmemb g) (smemb y)⟩⟩
  have sm (g : H) (y : Y) : s (g • y) = r g • s y := congrArg Subtype.val
    (d.apply_symm_apply ⟨r g • s y, act (rmemb g) (smemb y)⟩)
  let : MulAction H Y :=
    { one_smul := fun y => s.injective (by rw [sm, ro, one_smul])
      mul_smul := fun g h y => s.injective (by rw [sm, rm, mul_smul, sm, sm]) }
  have hH : Infinite H := infinite_retained e i (U : Set G) (fun _ => Iff.rfl)
    (fun _ h => ce (Or.inr (Or.inr (Or.inl h)))) b
  have hY : Infinite Y := infinite_retained e j V (fun _ => Iff.rfl)
    (fun _ h => ce (Or.inr (Or.inr (Or.inr h)))) d
  have liftG (g : G) (h : i g ∈ B) : ∃ t, r t = g :=
    ⟨b.symm ⟨g, h⟩, congrArg Subtype.val (b.apply_symm_apply ⟨g, h⟩)⟩
  have liftX (x : X) (h : j x ∈ B) : ∃ y, s y = x :=
    ⟨d.symm ⟨x, h⟩, congrArg Subtype.val (d.apply_symm_apply ⟨x, h⟩)⟩
  refine ⟨H, Y, inferInstance, inferInstance, hH, hY, r, s, ⟨?_, ?_, ?_⟩, ?_, ro, rm, sm, ?_, ?_⟩
  · intro x y z t hxy hzt
    have he : i (pair (s x) (s y) (s z) (s t)) ∈ B := by
      simpa only [vj] using we (fun x y z t => i (pair (v x) (v y) (v z) (v t)))
        (by simp [W]) _ (smemb x) _ (smemb y) _ (smemb z) _ (smemb t)
    obtain ⟨g, eg⟩ := liftG _ he
    obtain ⟨hx, hy⟩ := hpair _ _ _ _ (s.injective.ne hxy) (s.injective.ne hzt)
    exact ⟨g,s.injective (by rw [sm, eg, hx]),s.injective (by rw [sm, eg, hy])⟩
  · intro x y hxy
    have he : i (fix (s x) (s y)) ∈ B := by
      simpa only [vj] using we (fun x y _ _ => i (fix (v x) (v y)))
        (by simp [W]) _ (smemb x) _ (smemb y) _ idm _ idm
    obtain ⟨g, eg⟩ := liftG _ he
    obtain ⟨hn, hx, hy⟩ := hfix _ _ (s.injective.ne hxy)
    refine ⟨g, ?_, s.injective (by rw [sm, eg, hx]), s.injective (by rw [sm, eg, hy])⟩
    exact fun eq => hn (eg.symm.trans ((congrArg r eq).trans ro))
  · intro x y z g hxy hxz hyz hx hy hz'
    apply r.injective
    rw [ro]
    exact hz.2.2 _ _ _ _ (s.injective.ne hxy) (s.injective.ne hxz) (s.injective.ne hyz)
      (by rw [← sm, hx]) (by rw [← sm, hy]) (by rw [← sm, hz'])
  · have hm := graph_restrict e i i k k r r ek ek rk rk (· * ·) (· * ·) rm dg
    have ha := graph_restrict e i j k l r s ek el rk rl (· • ·) (· • ·) sm dx
    exact ⟨S, A, st, k, l, q, n, by rw [rk, pi, qeq], qb, points_def k l ha, hm, ha⟩
  · intro g h
    exact liftG _ (ce (Or.inr (Or.inl (Or.inl (Set.mem_image_of_mem i h)))))
  · intro x h
    exact liftX _ (ce (Or.inr (Or.inl (Or.inr (Set.mem_image_of_mem j h)))))

end

section
variable {G X : Type u} [Group G] [MulAction G X] [Infinite G] [Infinite X]

lemma local_transfer (hz : IsZassenhaus G X) (hm : HasFiniteMorleyRank G X) (h : H1)
    (a b c : X) (ba : b ≠ a) (ca : c ≠ a) (cb : c ≠ b) :
    ∃ w : G, w • a = b ∧ w • b = a ∧ w • c = c := by
  obtain ⟨H,Y,g,m,ih,iy,r,s,hz',hm',_,_,sm,_,q⟩ :=
    small_action hz hm ∅ {a,b,c} Set.finite_empty (by exact Set.toFinite _)
  obtain ⟨x, rfl⟩ := q (show a ∈ _ by simp)
  obtain ⟨y, rfl⟩ := q (show b ∈ _ by simp)
  obtain ⟨z, rfl⟩ := q (show c ∈ _ by simp)
  obtain ⟨w, wx, wy, wz⟩ := h H Y hz' hm' x y z
    (fun e => ba (congrArg s e)) (fun e => ca (congrArg s e)) (fun e => cb (congrArg s e))
  exact ⟨r w, by rw [← sm, wx], by rw [← sm, wy], by rw [← sm, wz]⟩

lemma order_transfer (hz : IsZassenhaus G X) (hm : HasFiniteMorleyRank G X) (h : H2)
    (a b : X) (ab : a ≠ b) (w : G) (wa : w • a = b) (wb : w • b = a) : w * w = 1 := by
  obtain ⟨H,Y,g,m,ih,iy,r,s,hz',hm',ro,rm,sm,p,q⟩ :=
    small_action hz hm {w} {a,b} (Set.finite_singleton _) (by exact Set.toFinite _)
  obtain ⟨x, rfl⟩ := q (show a ∈ _ by simp)
  obtain ⟨y, rfl⟩ := q (show b ∈ _ by simp)
  obtain ⟨t, rfl⟩ := p (Set.mem_singleton _)
  have tt := h H Y hz' hm' x y (fun e => ab (congrArg s e)) t
    (s.injective (by rw [sm, wa])) (s.injective (by rw [sm, wb]))
  rw [← rm, tt, ro]

lemma square_transfer (hz : IsZassenhaus G X) (hm : HasFiniteMorleyRank G X) (h : H3)
    (a b : X) (ba : b ≠ a) (w : G) (wa : w • a = a) (wb : w • b = b) :
    ∃ t : G, t * t = w := by
  obtain ⟨H,Y,g,m,ih,iy,r,s,hz',hm',_,rm,sm,p,q⟩ :=
    small_action hz hm {w} {a,b} (Set.finite_singleton _) (by exact Set.toFinite _)
  obtain ⟨x, rfl⟩ := q (show a ∈ _ by simp)
  obtain ⟨y, rfl⟩ := q (show b ∈ _ by simp)
  obtain ⟨t, rfl⟩ := p (Set.mem_singleton _)
  obtain ⟨u, hu⟩ := h H Y hz' hm' x y (fun e => ba (congrArg s e)) t
    (s.injective (by rw [sm, wa])) (s.injective (by rw [sm, wb]))
  exact ⟨r u, by rw [← rm, hu]⟩

end

/-- Retain all coefficients of one polynomial. A splitting in the smaller
field gives a splitting in the original field. -/
lemma field_transfer (h : H4) (K : Type u) [Field K] [Infinite K]
    (L : FirstOrder.Language.{u,u}) (M : Type u) [L.Structure M] (i : K ↪ M)
    (p : UnaryFormula L M) (n : ℕ) (sub : Set.range i ⊆ p.realize)
    (bound : ¬ HasMorleyRankAtLeast L n p)
    (ha : (Set.univ : Set M).Definable L {v : Fin 3 → M | ∃ x y, v = ![i x, i y, i (x + y)]})
    (hm : (Set.univ : Set M).Definable L {v : Fin 3 → M | ∃ x y, v = ![i x, i y, i (x * y)]}) :
    IsAlgClosed K := by
  classical
  constructor
  intro r
  have : Infinite M := Infinite.of_injective i i.injective
  let u := Function.invFun i
  have ui : ∀ x, u (i x) = x := Function.leftInverse_invFun i.injective
  let W : Set (M → M → M → M → M) :=
    {fun x y _ _ => i (u x + u y), fun x y _ _ => i (u x * u y),
      fun x _ _ _ => i (-(u x)), fun x _ _ _ => i ((u x)⁻¹)}
  have hw : W.Finite := by unfold W; exact Set.toFinite _
  let C := insert (i 0) (insert (i 1) (Set.range (i ∘ Infinite.natEmbedding K) ∪
    Set.range (i ∘ r.coeff)))
  have hc : C.Countable := (((Set.countable_range _).union
    (Set.countable_range _)).insert _).insert _
  obtain ⟨S, A, st, e, q, eq, qb, da, dm, ce, we⟩ := small_part p n bound _ _ ha hm C hc W hw
  let B := Set.range e
  have iz : i 0 ∈ B := ce (Set.mem_insert _ _)
  have io : i 1 ∈ B := ce (Or.inr (Set.mem_insert _ _))
  let U : Subfield K :=
    { carrier := i ⁻¹' B
      zero_mem' := iz
      one_mem' := io
      add_mem' := by
        intro x y hx hy
        simpa only [ui, Set.mem_preimage, B] using we (fun x y _ _ => i (u x + u y))
          (by simp [W]) (i x) hx (i y) hy _ io _ io
      mul_mem' := by
        intro x y hx hy
        simpa only [ui, Set.mem_preimage, B] using we (fun x y _ _ => i (u x * u y))
          (by simp [W]) (i x) hx (i y) hy _ io _ io
      neg_mem' := by
        intro x hx
        simpa only [ui, Set.mem_preimage, B] using we (fun x _ _ _ => i (-(u x)))
          (by simp [W]) (i x) hx _ io _ io _ io
      inv_mem' := by
        intro x hx
        simpa only [ui, Set.mem_preimage, B] using we (fun x _ _ _ => i ((u x)⁻¹))
          (by simp [W]) (i x) hx _ io _ io _ io }
  obtain ⟨D, b, k, ek, rk⟩ := shrink_sort e i (U : Set K) (fun _ => Iff.rfl)
  let d : D ≃ U := b
  let : Field D := d.field
  have id' : Infinite D := infinite_retained e i (U : Set K) (fun _ => Iff.rfl)
    (fun _ h => ce (Or.inr (Or.inr (Or.inl h)))) b
  let f : D →+* K := U.subtype.comp d.ringEquiv.toRingHom
  have add := graph_restrict e i i k k f f ek ek rk rk (· + ·) (· + ·) (map_add f) da
  have mul := graph_restrict e i i k k f f ek ek rk rk (· * ·) (· * ·) (map_mul f) dm
  have sub' : Set.range k ⊆ q.realize := by
    rw [eq, rk]
    exact Set.preimage_mono sub
  have closed := h D S A k q n sub' qb add mul
  have lift : r ∈ Polynomial.lifts f := by
    apply (Polynomial.lifts_iff_coeff_lifts r).mpr
    intro t
    have ht : r.coeff t ∈ U := ce (Or.inr (Or.inr (Or.inr ⟨t,rfl⟩)))
    exact ⟨d.symm ⟨_,ht⟩, congrArg Subtype.val (d.apply_symm_apply ⟨_,ht⟩)⟩
  obtain ⟨s, hs⟩ := (Polynomial.mem_lifts r).mp lift
  rw [← hs]
  exact (IsAlgClosed.splits s).map f

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_113813.main := by
  classical
  intro h1 h2 h3 h4 G X _ _ _ _ hz hm
  have flip := local_transfer hz hm h1
  have short := order_transfer hz hm h2
  have roots := square_transfer hz hm h3
  obtain ⟨a⟩ := (inferInstance : Nonempty X)
  obtain ⟨b, ba⟩ := exists_ne a
  obtain ⟨c, h⟩ := Infinite.exists_notMem_finset ({a, b} : Finset X)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  obtain ⟨ca, cb⟩ := h
  have move (x y z : X) (xa : x ≠ a) (ya : y ≠ a) (yx : y ≠ x) (za : z ≠ a) (zx : z ≠ x) :
      ∃ t : G, t • a = a ∧ t • x = x ∧ t • y = z := by
    obtain ⟨w, wa, wx, wy⟩ := flip a x y xa ya yx
    obtain ⟨v, va, vx, vz⟩ := flip a x z xa za zx
    exact scalar_orbit a x y z xa ya yx hz.1 hz.2.2 short (roots a x xa)
      w v wa wx wy va vx vz
  have ab (x : X) (xa : x ≠ a) : ∀ g h : G,
      g • a = a → g • x = x → h • a = a → h • x = x → g * h = h * g := by
    obtain ⟨w, wa, wx⟩ := hz.1 a x x a xa.symm xa
    exact scalar_comm a x xa short w wa wx
  have pair (x y z t : X) (xa : x ≠ a) (ya : y ≠ a) (xy : x ≠ y)
      (za : z ≠ a) (ta : t ≠ a) (zt : z ≠ t) :
      ∃ g : G, g • a = a ∧ g • x = z ∧ g • y = t := by
    obtain ⟨g, ga, gx⟩ := hz.1 a x a z xa.symm za.symm
    have yz : g • y ≠ z := fun e => xy (smul_left_cancel g (gx.trans e.symm))
    obtain ⟨k, ka, kz, ky⟩ := move z (g • y) t za (moves_away ga ya) yz ta zt.symm
    exact ⟨k * g, by rw [mul_smul, ga, ka], by rw [mul_smul, gx, kz], by rw [mul_smul, ky]⟩
  obtain ⟨U, hu, hn, hr⟩ := root_group a b ba (fun x y xa ya yx =>
    regular_at a x y xa ya yx pair hz.2.2 (ab x xa))
  obtain ⟨K, field, f, fi, fa, onto, f0, f1, aff⟩ :=
    coordinates a b c ba ca cb U hu hn hr (fun x => move b c x ba ca cb) (ab b ba)
  have rig (g : G) := hz.2.2 a (f 0) (f 1) g (fa 0).symm (fa 1).symm (fi.ne zero_ne_one)
  obtain ⟨w, wa, wb, wc⟩ := flip a (f 0) (f 1) (fa _) (fa _) (fi.ne one_ne_zero)
  have inv := swap_chart a f fa short w wa wb wc aff
  have infK : Infinite K := by
    have : Infinite {x : X // x ≠ a} := (Set.finite_singleton a).infinite_compl.to_subtype
    apply Infinite.of_surjective (fun t : K => (⟨f t, fa t⟩ : {x : X // x ≠ a}))
    intro x
    obtain ⟨t, ht⟩ := onto x x.property
    exact ⟨t, Subtype.ext ht⟩
  obtain ⟨τ, _, add, cent, mult⟩ := translation_model a f fi fa onto rig aff
  obtain ⟨L, M, str, ι, η, φ, n, hφ, bound, _, hg, hx⟩ := hm
  obtain ⟨ha, hp⟩ := field_graphs a (f 0) ι η hg hx τ add cent mult
  have sub : Set.range (τ.trans ι) ⊆ φ.realize := by
    rw [← hφ]
    rintro _ ⟨t, rfl⟩
    exact ⟨τ t, rfl⟩
  have closed := field_transfer h4 K L M (τ.trans ι) φ n sub bound ha hp
  obtain ⟨q, j, ji, jq, cover, fixed, affine, swap⟩ := projective_chart (K := K)
  obtain ⟨e, p, he⟩ := identify a f fi fa onto rig aff ⟨w, wa, wb, inv⟩ q j ji jq cover
    fixed affine swap
  exact ⟨K, field, closed, e, p, he⟩

end OMA.R_mo_113813_R1
