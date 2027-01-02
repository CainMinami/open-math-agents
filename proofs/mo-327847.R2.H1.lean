import OMAReductions.R_mo_327847_R2

/-!
# Finite regular actions for the number-field poset

A collaboration by @deetilya and @mjkang-estrella. The reduction and the idea
of using two regular families and matching diagonals are due to @mjkang-estrella.

We work on the dual poset of open subgroups of the absolute Galois group.
The modular identities and a chain condition detect relative normality
after passage to a suitable finite quotient. We construct those quotients
by two elementary abelian lifts, first in characteristic three and then two.

In the resulting wreath product, each copy of the translation subgroup
labels a coordinate. Transported conjugation permutes the labels. Orbits
recover field membership, and diagonals between the two rows force the
new permutations to commute with every right translation.
-/

noncomputable section

namespace Matching327847

open Function Subgroup

section Lattice
variable {P Q R : Type} [Lattice P] [Lattice Q] [Lattice R]

/-- An order embedding with convex image. -/
structure Seg (P Q : Type) [Lattice P] [Lattice Q] where
  f : P → Q
  le : ∀ {a b}, f a ≤ f b ↔ a ≤ b
  fill : ∀ {a b y}, f a ≤ y → y ≤ f b → ∃ c, f c = y

instance : CoeFun (Seg P Q) (fun _ => P → Q) := ⟨Seg.f⟩

namespace Seg
variable (e : Seg P Q)

theorem mono : Monotone e := fun _ _ h => e.le.mpr h

theorem inj : Injective e := fun _ _ h =>
  le_antisymm (e.le.mp h.le) (e.le.mp h.ge)

theorem sup (a b) : e (a ⊔ b) = e a ⊔ e b := by
  obtain ⟨c,hc⟩ := e.fill (le_sup_left : e a ≤ e a ⊔ e b)
    (sup_le (e.mono le_sup_left) (e.mono le_sup_right) : _ ≤ e (a ⊔ b))
  refine le_antisymm ?_ (sup_le (e.mono le_sup_left) (e.mono le_sup_right))
  rw [← hc, e.le]
  exact sup_le (e.le.mp (hc.symm ▸ le_sup_left)) (e.le.mp (hc.symm ▸ le_sup_right))

theorem inf (a b) : e (a ⊓ b) = e a ⊓ e b := by
  obtain ⟨c,hc⟩ := e.fill
    (le_inf (e.mono inf_le_left) (e.mono inf_le_right) : e (a ⊓ b) ≤ e a ⊓ e b)
    inf_le_left
  refine le_antisymm (le_inf (e.mono inf_le_left) (e.mono inf_le_right)) ?_
  rw [← hc, e.le]
  exact le_inf (e.le.mp (hc.symm ▸ inf_le_left)) (e.le.mp (hc.symm ▸ inf_le_right))

def post (u : Q ≃o R) : Seg P R where
  f a := u (e a)
  le := by simp [e.le]
  fill := by
    intro a b y ha hb
    obtain ⟨c, hc⟩ := e.fill (u.le_symm_apply.mpr ha) (u.symm_apply_le.mpr hb)
    exact ⟨c, by simp [hc]⟩

def ofIso (u : P ≃o Q) : Seg P Q where
  f := u
  le := u.le_iff_le
  fill := fun {_ _ y} _ _ => u.surjective y

variable [BoundedOrder P] [BoundedOrder R]

/-- Compare two presentations of intervals in a common poset. -/
theorem factor (d : Seg R Q) (lo : e ⊥ ≤ d ⊥) (hi : d ⊤ ≤ e ⊤) :
    ∃ k : Seg R P, ∀ x, e (k x) = d x := by
  choose k hk using fun x : R =>
    e.fill (lo.trans (d.mono (bot_le : ⊥ ≤ x))) ((d.mono le_top).trans hi)
  have le {x y} : k x ≤ k y ↔ x ≤ y := by rw [← e.le, hk, hk, d.le]
  refine ⟨⟨k, le, ?_⟩, hk⟩
  intro x y z hx hy
  obtain ⟨w, hw⟩ := d.fill (y := e z) (by rw [← hk x]; exact e.mono hx)
    (by rw [← hk y]; exact e.mono hy)
  exact ⟨w, e.inj ((hk w).trans hw)⟩

end Seg

def Modular (l d : P) : Prop :=
  (∀ x z, l ≤ x → x ≤ z → (x ⊔ d) ⊓ z = x ⊔ (d ⊓ z)) ∧
  (∀ y z, l ≤ y → d ≤ z → (y ⊔ d) ⊓ z = (y ⊓ z) ⊔ d)

def Thin (l d : P) : Prop :=
  ∀ x y, l ≤ x → x ≤ d → l ≤ y → y ≤ d → x ≤ y ∨ y ≤ x

theorem Modular.pull {l d : P} (e : Seg P Q) (h : Modular (e l) (e d)) :
    Modular l d := by
  constructor
  · intro x z hx hz
    apply e.inj
    simp only [e.sup, e.inf]
    exact h.1 _ _ (e.mono hx) (e.mono hz)
  · intro y z hy hz
    apply e.inj
    simp only [e.sup, e.inf]
    exact h.2 _ _ (e.mono hy) (e.mono hz)

theorem Thin.pull {l d : P} (e : Seg P Q) (h : Thin (e l) (e d)) : Thin l d := by
  intro x y hl hd hl' hd'
  exact (h _ _ (e.mono hl) (e.mono hd) (e.mono hl') (e.mono hd')).imp e.le.mp e.le.mp

variable [OrderBot P]

theorem Modular.up {d : P} (h : Modular ⊥ d) (l : P) : Modular l (l ⊔ d) := by
  constructor
  · intro x z hx hz
    rw [← sup_assoc, sup_eq_left.mpr hx, h.1 x z bot_le hz, h.1 l z bot_le (hx.trans hz),
      ← sup_assoc, sup_eq_left.mpr hx]
  · intro y z hy hz
    rw [← sup_assoc, sup_eq_left.mpr hy, h.2 y z bot_le (le_sup_right.trans hz),
      ← sup_assoc, sup_eq_left.mpr (le_inf hy (le_sup_left.trans hz))]

theorem Modular.cut {d : P} (h : Modular ⊥ d) (s : P) :
    (∀ x z, x ≤ z → z ≤ s → (x ⊔ (d ⊓ s)) ⊓ z = x ⊔ (d ⊓ s ⊓ z)) ∧
    (∀ y z, y ≤ s → z ≤ s → d ⊓ s ≤ z →
      (y ⊔ (d ⊓ s)) ⊓ z = (y ⊓ z) ⊔ (d ⊓ s)) := by
  constructor
  · intro x z hx hz
    rw [← h.1 x s bot_le (hx.trans hz), inf_assoc, inf_eq_right.mpr hz,
      h.1 x z bot_le hx, inf_assoc, inf_eq_right.mpr hz]
  · intro y z hy hz hd
    have hs : (z ⊔ d) ⊓ s = z := by
      rw [h.1 z s bot_le hz, sup_eq_left.mpr hd]
    have he : y ⊓ (z ⊔ d) = y ⊓ z := by
      calc
        _ = y ⊓ ((z ⊔ d) ⊓ s) := by rw [inf_left_comm, inf_eq_left.mpr hy, inf_comm]
        _ = _ := by rw [hs]
    calc
      _ = ((y ⊔ d) ⊓ (z ⊔ d)) ⊓ s := by
        rw [← h.1 y s bot_le hy, inf_assoc, inf_eq_right.mpr hz, inf_assoc, hs]
      _ = _ := by rw [h.2 _ _ bot_le le_sup_right, he, h.1 _ _ bot_le (inf_le_left.trans hy)]

end Lattice

section Chain

variable {G : Type} [Group G]

def inner (g : G) : Subgroup G ≃o Subgroup G where
  toFun H := H.map (MulAut.conj g)
  invFun H := H.comap (MulAut.conj g)
  left_inv H := H.comap_map_eq_self_of_injective (MulAut.conj g).injective
  right_inv H := H.map_comap_eq_self_of_surjective (MulAut.conj g).surjective
  map_rel_iff' := map_le_map_iff_of_injective (MulAut.conj g).injective

theorem inner_mod {M : Subgroup G} (hm : Modular ⊥ M) (x : G) :
    Modular ⊥ (inner x M) := by
  apply Modular.pull (Seg.ofIso (inner x).symm)
  change Modular ((inner x).symm ⊥) ((inner x).symm (inner x M))
  simpa using hm

theorem cyclic_le [Finite G] [IsCyclic G] (A B : Subgroup G)
    (h : Nat.card A ∣ Nat.card B) : A ≤ B := by
  let := IsCyclic.commGroup (α := G)
  let K := (powMonoidHom (Nat.card B) : G →* G).ker
  have sub (X : Subgroup G) (hx : Nat.card X ∣ Nat.card B) : X ≤ K := by
    intro x hxx
    exact orderOf_dvd_iff_pow_eq_one.mp ((X.orderOf_dvd_natCard hxx).trans hx)
  have hb : B = K := Subgroup.eq_of_le_of_card_ge (sub B dvd_rfl)
    (by rw [show Nat.card K = _ from IsCyclic.card_powMonoidHom_ker (G := G) _]
        exact Nat.le_of_dvd Nat.card_pos (Nat.gcd_dvd_right _ _))
  exact (sub A h).trans hb.ge

theorem cyclic_chain [Finite G] (C : Subgroup G) [IsCyclic C] {p n : ℕ} (hp : p.Prime)
    (hc : Nat.card C ∣ p ^ n) (A B : Subgroup G) (ha : A ≤ C) (hb : B ≤ C) :
    A ≤ B ∨ B ≤ A := by
  have cmp (X Y : Subgroup C) : Nat.card X ∣ Nat.card Y ∨ Nat.card Y ∣ Nat.card X := by
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp (X.card_subgroup_dvd_card.trans hc)
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (Y.card_subgroup_dvd_card.trans hc)
    rw [hi,hj]
    exact (le_total i j).imp (pow_dvd_pow p) (pow_dvd_pow p)
  rcases cmp (A.subgroupOf C) (B.subgroupOf C) with h|h
  · exact .inl fun x hx => cyclic_le _ _ h (show (⟨x,ha hx⟩ : C) ∈ A.subgroupOf C from hx)
  · exact .inr fun x hx => cyclic_le _ _ h (show (⟨x,hb hx⟩ : C) ∈ B.subgroupOf C from hx)

def Rigid (G : Type) [Group G] : Prop :=
  ∀ D : Subgroup G, Modular ⊥ D → Thin ⊥ D → D = ⊥

/-- A failed normality test gives a conjugate whose join cuts out a nontrivial
modular chain in the interval. A cyclic group of prime power order supplies the chain. -/
theorem normal_segment [Finite G] {W : Type} [Group W] (hw : Rigid W)
    (e : Seg (Subgroup W) (Subgroup G)) (ht : e ⊤ = ⊤)
    (hm : Modular ⊥ (e ⊥)) : (e ⊥).Normal := by
  let M := e ⊥
  by_contra bad
  have hne : (normalizer (M : Set G)).index ≠ 1 := by
    rw [Ne, index_eq_one, normalizer_eq_top_iff]
    exact bad
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hne
  let := Fact.mk hp
  let S := Classical.arbitrary (Sylow p G)
  apply S.not_dvd_index
  refine hd.trans (index_dvd_of_le ?_)
  apply le_normalizer_iff.mpr
  intro x hx y hy
  obtain ⟨n,hn⟩ := S.isPGroup' ⟨x,hx⟩
  have hpow : x ^ p ^ n = 1 := congrArg Subtype.val hn
  let C := zpowers x
  have hc : Nat.card C ∣ p ^ n := by
    rw [show Nat.card C = orderOf x from Nat.card_zpowers x]
    exact orderOf_dvd_of_pow_eq_one hpow
  let D := M ⊔ inner x M
  have hdle : D ≤ M ⊔ C := by
    refine sup_le le_sup_left ?_
    rintro _ ⟨z,hz,rfl⟩
    have tx : x ∈ M ⊔ C := (le_sup_right : C ≤ M ⊔ C) (mem_zpowers x)
    exact mul_mem (mul_mem tx ((le_sup_left : M ≤ M ⊔ C) hz)) (inv_mem tx)
  have thin : Thin M D := by
    intro A B a₁ a₂ b₁ b₂
    have aux (X : Subgroup G) (hl : M ≤ X) (hu : X ≤ D) : X = (X ⊓ C) ⊔ M := by
      have hh : X ≤ C ⊔ M := (hu.trans hdle).trans_eq (sup_comm _ _)
      have h := hm.2 C X bot_le hl
      rw [inf_eq_right.mpr hh, inf_comm C X] at h
      exact h
    rw [aux A a₁ a₂, aux B b₁ b₂]
    exact (cyclic_chain C hp hc _ _ inf_le_right inf_le_right).imp
      (fun h => sup_le_sup h le_rfl) (fun h => sup_le_sup h le_rfl)
  obtain ⟨d, ed⟩ := e.fill (show e ⊥ ≤ D from le_sup_left) (by rw [ht]; exact le_top)
  have hdb : d = ⊥ := by
    apply hw
    · apply Modular.pull e
      rw [ed]
      exact (inner_mod hm x).up M
    · apply Thin.pull e
      rw [ed]
      exact thin
  have hde : D = M := ed.symm.trans (congrArg e.f hdb)
  exact (show inner x M ≤ M from le_sup_right.trans hde.le)
    (show x * y * x⁻¹ ∈ M.map (MulAut.conj x) from ⟨y,hy,rfl⟩)

end Chain

/-! The affine group on four points. -/

abbrev Three := Multiplicative (Fin 3)
abbrev Plane := Fin 2 × Fin 2

structure Aff where
  v : Plane
  r : Three
  deriving DecidableEq, Fintype

namespace Aff

def turn (c : Three) (v : Plane) : Plane :=
  if c.toAdd = 0 then v else if c.toAdd = 1 then (v.2, v.1 + v.2) else (v.1 + v.2, v.1)

instance : One Aff := ⟨⟨0,1⟩⟩
instance : Mul Aff := ⟨fun a b => ⟨a.v + turn a.r b.v, a.r * b.r⟩⟩
instance : Inv Aff := ⟨fun a => ⟨turn a.r⁻¹ a.v, a.r⁻¹⟩⟩

theorem turn_mul (i j : Three) (a b : Plane) :
    turn i (a + turn j b) = turn i a + turn (i*j) b := by
  revert i j a b
  decide +kernel

instance : Group Aff where
  mul_assoc a b c := by
    change Aff.mk ((a.v + turn a.r b.v) + turn (a.r*b.r) c.v) ((a.r*b.r)*c.r) =
      Aff.mk (a.v + turn a.r (b.v + turn b.r c.v)) (a.r*(b.r*c.r))
    rw [turn_mul, add_assoc, mul_assoc]
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  inv_mul_cancel := by decide +kernel

def pr : Aff →* Three where
  toFun x := x.r
  map_one' := rfl
  map_mul' _ _ := rfl

def sec : Three →* Aff where
  toFun i := ⟨0,i⟩
  map_one' := rfl
  map_mul' := by decide +kernel

abbrev V := pr.ker

def t := sec (Multiplicative.ofAdd (1 : Fin 3))
def a : Aff := ⟨(1,0),1⟩

theorem v_comm : ∀ x y : Aff, x.r = 1 → y.r = 1 → x*y = y*x := by decide +kernel
theorem v_sq : ∀ x : Aff, x.r = 1 → x^2 = 1 := by decide +kernel
theorem three_cube : ∀ x : Three, x^3 = 1 := by decide +kernel

theorem move : ∀ x y : Aff, x.r ≠ 1 → y.r = 1 → y ≠ 1 →
    (x*y*x⁻¹).r = 1 ∧ x*y*x⁻¹ ≠ 1 ∧ x*y*x⁻¹ ≠ y := by decide +kernel

theorem span : ∀ x y : Aff, x.r = 1 → x ≠ 1 → y.r = 1 →
    y = 1 ∨ y = x ∨ y = t*x*t⁻¹ ∨ y = t⁻¹*x*t := by decide +kernel

theorem twist : ∀ x : Aff, x.r = 1 → x ≠ 1 →
    (x*t*x⁻¹).v ≠ 0 := by decide +kernel

theorem notCentral : ∀ x : Aff, x ≠ 1 →
    x*a ≠ a*x ∨ x*t ≠ t*x := by decide +kernel

theorem ta : t.r ≠ 1 ∧ a.r = 1 ∧ a ≠ 1 := by decide +kernel


def line (x : Aff) (hx : x ∈ V) : Subgroup Aff where
  carrier := {y | y = 1 ∨ y = x}
  one_mem' := .inl rfl
  mul_mem' := by
    rintro y z (rfl|rfl) (rfl|rfl) <;> simp [← sq, v_sq _ hx]
  inv_mem' := by
    rintro y (rfl|rfl)
    · exact .inl inv_one
    · exact .inr (inv_eq_of_mul_eq_one_right (by rw [← sq]; exact v_sq _ hx))

theorem line_le {x : Aff} (hx : x ∈ V) {D : Subgroup Aff} (hd : x ∈ D) : line x hx ≤ D := by
  rintro y (rfl|rfl)
  · exact one_mem D
  · exact hd

theorem uniq {D : Subgroup Aff} (hd : Thin ⊥ D)
    {x y : Aff} (hx : x ∈ D) (hy : y ∈ D)
    (vx : x ∈ V) (vy : y ∈ V) (nx : x ≠ 1) (ny : y ≠ 1) : y = x := by
  rcases hd _ _ bot_le (line_le vx hx) bot_le (line_le vy hy) with h|h
  · exact (Or.resolve_left (h (show x ∈ line x vx from .inr rfl)) nx).symm
  · exact Or.resolve_left (h (show y ∈ line y vy from .inr rfl)) ny

theorem fixed_all (x : Aff) (h : ∀ D : Subgroup Aff, ∀ y ∈ D, x*y*x⁻¹ ∈ D) : x = 1 := by
  have xr : x.r = 1 := by
    by_contra hn
    have hm := move x a hn ta.2.1 ta.2.2
    exact (h (line a ta.2.1) a (.inr rfl) : x*a*x⁻¹ = 1 ∨ x*a*x⁻¹ = a).elim hm.2.1 hm.2.2
  by_contra hn
  obtain ⟨c,hc⟩ := h sec.range t ⟨_,rfl⟩
  exact twist x xr hn ((congrArg Aff.v hc).symm)

theorem sec_inf : sec.range ⊓ V = ⊥ := by
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨⟨c,rfl⟩,hc⟩
  exact mem_bot.mpr (congrArg sec (show c = 1 from hc))

theorem rigid : Rigid Aff := by
  intro D hm hd
  have hv : D ≤ V := by
    intro x hx
    change x.r = 1
    by_contra hn
    have hi : D ⊓ V = ⊥ := by
      refine eq_bot_iff.mpr ?_
      rintro y ⟨hy,vy⟩
      apply mem_bot.mpr
      by_contra ny
      rcases hd _ _ bot_le (zpowers_le_of_mem hx) bot_le (line_le vy hy) with h|h
      · exact hn (show x ∈ V from line_le vy vy (h (mem_zpowers x)))
      obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp (h (show y ∈ line y vy from .inr rfl))
      exact (move x _ hn vy ny).2.2 (by rw [(Commute.refl x).zpow_right k |>.eq, mul_inv_cancel_right])
    have ha : a ∈ V := ta.2.1
    have h := hm.1 (line a ha) V bot_le (line_le ha ha)
    rw [hi, sup_bot_eq] at h
    have hh := move x a hn ha ta.2.2
    have hz : x*a*x⁻¹ ∈ (line a ha ⊔ D) ⊓ V :=
      ⟨mul_mem (mul_mem (mem_sup_right hx) (mem_sup_left (.inr rfl)))
        (mem_sup_right (inv_mem hx)), hh.1⟩
    rw [h] at hz
    exact (show x*a*x⁻¹ = 1 ∨ x*a*x⁻¹ = a from hz).elim hh.2.1 hh.2.2
  refine eq_bot_iff.mpr ?_
  intro x hx
  apply mem_bot.mpr
  by_contra hn
  have h := hm.2 sec.range V bot_le hv
  rw [sec_inf, bot_sup_eq] at h
  have ht : t ∈ sec.range := ⟨_,rfl⟩
  have hh := move t x ta.1 (hv hx) hn
  have hz : t*x*t⁻¹ ∈ (sec.range ⊔ D) ⊓ V :=
    ⟨mul_mem (mul_mem (mem_sup_left ht) (mem_sup_right hx)) (mem_sup_left (inv_mem ht)), hh.1⟩
  rw [h] at hz
  exact hh.2.2 (uniq hd hx hz (hv hx) hh.1 hn hh.2.1)

theorem min_normal {D : Subgroup Aff} (hd : D.Normal) {x : Aff} (hx : x ∈ D) (hn : x ≠ 1) :
    V ≤ D := by
  have nc : ∃ y : Aff, x*y ≠ y*x :=
    (notCentral x hn).elim (fun h => ⟨a,h⟩) (fun h => ⟨t,h⟩)
  obtain ⟨y,hy⟩ := nc
  let z := x * (y*x⁻¹*y⁻¹)
  have hz : z ∈ D := mul_mem hx (hd.conj_mem _ (inv_mem hx) _)
  have hv : z ∈ V := by
    rw [MonoidHom.mem_ker]
    simp only [z, map_mul, map_inv]
    rw [mul_assoc (pr y), mul_left_comm (pr y), mul_inv_cancel, mul_one, mul_inv_cancel]
  have hne : z ≠ 1 := by
    intro h
    apply hy
    have : x*y*x⁻¹*y⁻¹ = 1 := by simpa [z, mul_assoc] using h
    exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp this)
  intro w hw
  rcases span z w hv hne hw with rfl|rfl|rfl|rfl
  · exact one_mem D
  · exact hz
  · exact hd.conj_mem _ hz t
  · simpa using hd.conj_mem _ hz t⁻¹

end Aff

section Embedded

variable {G H : Type} [Group G] [Group H] {u : G →* H} (hu : Injective u)

include hu in
theorem mod_comap {D : Subgroup H} (h : Modular ⊥ D) : Modular ⊥ (D.comap u) := by
  have hi : (D.comap u).map u = D ⊓ u.range := (map_comap_eq u D).trans (inf_comm _ _)
  have c := h.cut u.range
  constructor
  · intro x z _ hx
    apply (map_injective hu)
    rw [map_inf _ _ _ hu, Subgroup.map_sup, Subgroup.map_sup, map_inf _ _ _ hu, hi]
    exact c.1 _ _ (map_mono hx) (map_le_range _ _)
  · intro y z _ hz
    apply (map_injective hu)
    rw [map_inf _ _ _ hu, Subgroup.map_sup, Subgroup.map_sup, map_inf _ _ _ hu, hi]
    exact c.2 _ _ (map_le_range _ _) (map_le_range _ _) (hi.symm.le.trans (map_mono hz))

include hu in
theorem thin_comap {D : Subgroup H} (h : Thin ⊥ D) : Thin ⊥ (D.comap u) := by
  intro x y _ hx _ hy
  exact (h _ _ bot_le (map_le_iff_le_comap.mpr hx) bot_le (map_le_iff_le_comap.mpr hy)).imp
    (map_le_map_iff_of_injective hu).mp (map_le_map_iff_of_injective hu).mp

theorem fixed_mod {D S : Subgroup H} (h : Modular ⊥ D) (hd : D ⊓ S = ⊥)
    {X : Subgroup H} (hx : X ≤ S) {g y : H} (hg : g ∈ D) (hy : y ∈ X)
    (hs : g*y*g⁻¹ ∈ S) : g*y*g⁻¹ ∈ X := by
  have hh := h.1 X S bot_le hx
  rw [hd, sup_bot_eq] at hh
  rw [← hh]
  exact ⟨mul_mem (mul_mem (mem_sup_right hg) (mem_sup_left hy)) (mem_sup_right (inv_mem hg)), hs⟩

end Embedded

namespace Wr

abbrev W (I H : Type) [Group H] := (I → Aff) ≀ᵣ H

variable {I H : Type} [Group H]

abbrev topMap : W I H →* H := RegularWreathProduct.rightHom
abbrev B : Subgroup (W I H) := topMap.ker

def base : (H → I → Aff) →* W I H where
  toFun f := ⟨f,1⟩
  map_one' := rfl
  map_mul' _ _ := by
    apply RegularWreathProduct.ext
    · funext i j
      simp [RegularWreathProduct.mul_left]
    · simp

open scoped Classical in
def atPos (j : I) (i : H) : Aff →* W I H :=
  base.comp ((MonoidHom.mulSingle (fun _ : H => I → Aff) i).comp
    (MonoidHom.mulSingle (fun _ : I => Aff) j))

@[simp] theorem at_right (j : I) (i : H) (x : Aff) : (atPos j i x).right = 1 := rfl

theorem at_left (j k : I) (i h : H) (x : Aff) [Decidable (h = i)] [Decidable (k = j)] :
    (atPos j i x).left h k = if h = i then (if k = j then x else 1) else 1 := by
  classical
  change (Pi.mulSingle i (Pi.mulSingle j x : I → Aff) : H → I → Aff) h k = _
  by_cases hh : h = i
  · subst h
    by_cases hk : k = j
    · subst k; simp
    · simp [hk]
  · simp [hh]

@[simp] theorem at_same (j : I) (i : H) (x : Aff) : (atPos j i x).left i j = x := by
  classical
  simp [at_left]

theorem at_inj (j : I) (i : H) : Injective (atPos j i) := by
  intro x y h
  simpa using congrArg (fun w : W I H => w.left i j) h

theorem at_base (j : I) (i : H) (x : Aff) : atPos j i x ∈ B := rfl

theorem conj_at (g : W I H) (j : I) (i : H) (x : Aff) :
    g * atPos j i x * g⁻¹ = atPos j (g.right*i) (g.left (g.right*i) j * x *
      (g.left (g.right*i) j)⁻¹) := by
  classical
  apply RegularWreathProduct.ext
  · funext h k
    simp only [RegularWreathProduct.mul_left, RegularWreathProduct.inv_left, Pi.mul_apply,
      Pi.inv_apply, RegularWreathProduct.mul_right, at_right, mul_one, mul_inv_cancel_left]
    by_cases hh : h = g.right*i
    · subst h
      by_cases hk : k = j <;> simp [at_left, hk]
    · have hh' : g.right⁻¹ * h ≠ i := fun he => hh (inv_mul_eq_iff_eq_mul.mp he)
      simp [at_left, hh, hh']
  · simp

theorem conj_base_at {g : W I H} (hg : g ∈ B) (j : I) (i : H) (x : Aff) :
    g * atPos j i x * g⁻¹ = atPos j i (g.left i j * x * (g.left i j)⁻¹) := by
  rw [conj_at, show g.right = 1 from hg, one_mul]

theorem eq_one {g : W I H} (hg : g ∈ B) (h : ∀ i j, g.left i j = 1) : g = 1 :=
  RegularWreathProduct.ext (funext fun i => funext (h i)) hg

theorem rigid [Nonempty I] : Rigid (W I H) := by
  intro D hm ht
  have hd (j : I) (i : H) : D.comap (atPos j i) = ⊥ :=
    Aff.rigid _ (mod_comap (at_inj j i) hm) (thin_comap (at_inj j i) ht)
  have he : D ⊓ B = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro g ⟨hg,hb⟩
    apply mem_bot.mpr
    apply eq_one hb
    intro i j
    apply Aff.fixed_all
    intro X x hx
    have hi : D ⊓ (atPos j i).range = ⊥ := by
      rw [inf_comm, ← map_comap_eq, hd, Subgroup.map_bot]
    have h := fixed_mod hm hi (map_le_range (atPos j i) X) hg
      (mem_map_of_mem (atPos j i) hx) (by rw [conj_base_at hb]; exact ⟨_,rfl⟩)
    rw [conj_base_at hb] at h
    exact (mem_map_iff_mem (at_inj j i)).mp h
  refine eq_bot_iff.mpr ?_
  intro g hg
  have hb : g ∈ B := by
    let j : I := Classical.arbitrary I
    have hsub : (atPos j (1 : H)).range ≤ B := by
      rintro _ ⟨x,rfl⟩
      exact at_base _ _ _
    let a := g.left (g.right*1) j
    have h := fixed_mod hm he hsub hg
      (show atPos j 1 Aff.a ∈ (atPos j 1).range from ⟨_,rfl⟩)
      (by rw [conj_at]; exact at_base _ _ _)
    rw [conj_at] at h
    obtain ⟨x,hx⟩ := h
    change g.right = 1
    by_contra hn
    have heq := congrArg (fun w : W I H => w.left (g.right*1) j) hx
    have hz : a*Aff.a*a⁻¹ = 1 := by
      classical
      simpa [a, at_left, hn] using heq.symm
    exact Aff.ta.2.2 (mul_left_cancel (mul_inv_eq_one.mp hz |>.trans (mul_one a).symm))
  exact he.le (show g ∈ D ⊓ B from ⟨hg,hb⟩)

def label (j : I) (i : H) : Subgroup (W I H) := Aff.V.map (atPos j i)

theorem label_le (j : I) (i : H) : label j i ≤ B := by
  rintro _ ⟨x,_,rfl⟩
  exact at_base _ _ _

theorem at_a_mem (j : I) (i : H) : atPos j i Aff.a ∈ label j i :=
  mem_map_of_mem _ Aff.ta.2.1

theorem at_a_ne (j : I) (i : H) : atPos j i Aff.a ≠ 1 :=
  fun h => Aff.ta.2.2 (at_inj j i (h.trans (map_one _).symm))

theorem label_ne (j : I) (i : H) : label j i ≠ ⊥ :=
  fun h => at_a_ne j i (mem_bot.mp (h.le (at_a_mem j i)))

theorem act_label (g : W I H) (j : I) (i : H) :
    inner g (label j i) = label j (g.right*i) := by
  have aux (u : W I H) (k : H) : inner u (label j k) ≤ label j (u.right*k) := by
    rintro _ ⟨_, ⟨x,hx,rfl⟩, rfl⟩
    change u * atPos j k x * u⁻¹ ∈ _
    rw [conj_at]
    exact mem_map_of_mem _ ((show Aff.V.Normal by infer_instance).conj_mem _ hx _)
  apply le_antisymm (aux g i)
  intro x hx
  have h := aux g⁻¹ (g.right*i) (show g⁻¹*x*g⁻¹⁻¹ ∈ inner g⁻¹ (label j (g.right*i))
    from ⟨x,hx,rfl⟩)
  rw [RegularWreathProduct.inv_right, inv_mul_cancel_left, inv_inv] at h
  exact ⟨_,h,by simp [MulAut.conj_apply, mul_assoc]⟩

def missing (j : I) (i : H) : Subgroup (W I H) where
  carrier := {w | w.right = 1 ∧ w.left i j = 1}
  one_mem' := ⟨rfl,rfl⟩
  mul_mem' := by
    rintro g h ⟨a,b⟩ ⟨c,d⟩
    simp [a,b,c,d]
  inv_mem' := by
    rintro g ⟨a,b⟩
    simp [a,b]

theorem label_omit {j k : I} {i h : H} (hjk : j = k → i = h → False) :
    label j i ≤ missing k h := by
  classical
  rintro _ ⟨x,_,rfl⟩
  refine ⟨rfl,?_⟩
  rw [at_left]
  split
  · split
    · exact (hjk (by symm; assumption) (by symm; assumption)).elim
    · rfl
  · rfl

theorem label_nle (j : I) (i : H) : ¬ label j i ≤ missing j i := by
  intro h
  exact Aff.ta.2.2 ((at_same j i Aff.a).symm.trans (h (at_a_mem j i)).2)

theorem label_cmp {j k : I} {i h : H} (hsub : label j i ≤ label k h) : j = k ∧ i = h := by
  by_contra hn
  exact label_nle j i (hsub.trans (label_omit fun h₁ h₂ => hn ⟨h₁.symm,h₂.symm⟩))

theorem label_norm (j : I) (i : H) : normalizer (label j i : Set (W I H)) = B := by
  ext g
  rw [mem_normalizer_iff_map_conj_eq]
  change inner g (label j i) = label j i ↔ g.right = 1
  rw [act_label]
  exact ⟨fun h => mul_right_cancel ((label_cmp h.le).2.trans (one_mul i).symm),
    fun h => by rw [h,one_mul]⟩

theorem find_label {D : Subgroup (W I H)} (hd : D ≤ B)
    (hn : B ≤ normalizer (D : Set (W I H))) (hne : D ≠ ⊥) :
    ∃ j i, label j i ≤ D := by
  rw [Ne, eq_bot_iff_forall] at hne
  push Not at hne
  obtain ⟨g,hg,ng⟩ := hne
  have bad : ¬∀ i j, g.left i j = 1 := fun h => ng (eq_one (hd hg) h)
  push Not at bad
  obtain ⟨i,j,ij⟩ := bad
  let f := atPos j i
  have hnorm : (D.comap f).Normal := by
    constructor
    intro z hz x
    rw [mem_comap, map_mul, map_mul, map_inv]
    exact le_normalizer_iff.mp hn _ (at_base j i x) _ hz
  obtain ⟨x,hx⟩ : ∃ x, g.left i j*x ≠ x*g.left i j :=
    (Aff.notCentral _ ij).elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  let z := g.left i j*x*(g.left i j)⁻¹*x⁻¹
  have nz : z ≠ 1 := fun h => hx (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h))
  have hz : z ∈ D.comap f := by
    rw [mem_comap]
    change atPos j i (g.left i j*x*(g.left i j)⁻¹*x⁻¹) ∈ D
    rw [map_mul, ← conj_base_at (hd hg), map_inv, mul_assoc, mul_assoc, ← mul_assoc (atPos j i x)]
    exact D.mul_mem hg (le_normalizer_iff.mp hn _ (at_base j i x) _ (D.inv_mem hg))
  exact ⟨j,i,map_le_iff_le_comap.mpr (Aff.min_normal hnorm hz nz)⟩

def family (j : I) (s : Set H) : Subgroup (W I H) := ⨆ i ∈ s, label j i

theorem family_le (j : I) (s : Set H) : family j s ≤ B :=
  iSup_le fun i => iSup_le fun _ => label_le j i

theorem in_family {j k : I} {i : H} {s : Set H} :
    label j i ≤ family k s ↔ j = k ∧ i ∈ s := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hn
    apply label_nle j i
    refine h.trans (show family k s ≤ missing j i from iSup_le fun h => iSup_le fun hh =>
      label_omit (k := j) (h := i) fun e t => ?_)
    exact hn ⟨e.symm, t ▸ hh⟩
  · rintro ⟨rfl,hi⟩
    exact le_iSup₂_of_le i hi le_rfl

theorem family_norm {j : I} {s : Set H} {D : Subgroup (W I H)} :
    D ≤ normalizer (family j s : Set (W I H)) ↔
      ∀ g ∈ D, ∀ i ∈ s, g.right*i ∈ s := by
  constructor
  · intro h g hg i hi
    have e : inner g (family j s) = family j s := mem_normalizer_iff_map_conj_eq.mp (h hg)
    have hh := (inner g).monotone (in_family.mpr (show j = j ∧ i ∈ s from ⟨rfl,hi⟩))
    rw [act_label, e] at hh
    exact (in_family.mp hh).2
  · intro h
    apply le_normalizer_iff.mpr
    intro g hg x hx
    have he : inner g (family j s) ≤ family j s := by
      unfold family
      rw [OrderIso.map_iSup]
      refine iSup_le fun i => ?_
      rw [OrderIso.map_iSup]
      refine iSup_le fun hi => ?_
      rw [act_label]
      exact in_family.mpr ⟨rfl,h g hg i hi⟩
    exact he (show g*x*g⁻¹ ∈ inner g (family j s) from ⟨x,hx,rfl⟩)

end Wr

/-- The subgroup interval carried to a quotient by an isomorphism of posets. -/
structure Model (A G : Type) [Group A] [Group G] where
  e : Seg (Subgroup A) (Subgroup G)
  top : e ⊤ = ⊤
  norm : ∀ X : Subgroup A, e (normalizer (X : Set A)) = normalizer (e X : Set G)

namespace Model
variable {A G : Type} [Group A] [Group G] (m : Model A G)

theorem fixed {X : Subgroup A} {g : G} :
    inner g (m.e X) = m.e X ↔ g ∈ m.e (normalizer (X : Set A)) := by
  rw [m.norm]
  exact mem_normalizer_iff_map_conj_eq.symm

theorem bot_normal : (m.e ⊥).Normal := by
  rw [← normalizer_eq_top_iff, ← m.norm, normalizer_eq_top, m.top]

theorem exists_act (g : G) (X : Subgroup A) :
    ∃ Y, m.e Y = inner g (m.e X) := by
  have h : inner g (m.e ⊥) = m.e ⊥ := m.fixed.mpr (by
    rw [normalizer_eq_top, m.top]; exact mem_top _)
  exact m.e.fill (a := ⊥) (b := ⊤) (h.ge.trans ((inner g).monotone (m.e.mono bot_le)))
    (by rw [m.top]; exact le_top)

def tr (g : G) (X : Subgroup A) : Subgroup A := (m.exists_act g X).choose

theorem tr_spec (g : G) (X : Subgroup A) : m.e (m.tr g X) = inner g (m.e X) :=
  (m.exists_act g X).choose_spec

theorem tr_one (X : Subgroup A) : m.tr 1 X = X := by
  apply m.e.inj
  rw [tr_spec, m.fixed]
  exact one_mem _

theorem tr_mul (g h : G) (X : Subgroup A) : m.tr (g*h) X = m.tr g (m.tr h X) := by
  apply m.e.inj
  rw [tr_spec, tr_spec, tr_spec]
  change (m.e X).map (MulAut.conj (g*h)).toMonoidHom = ((m.e X).map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom
  rw [map_map]
  congr 1
  ext x
  simp [mul_assoc]

def act (g : G) : Subgroup A ≃o Subgroup A where
  toFun := m.tr g
  invFun := m.tr g⁻¹
  left_inv X := by rw [← tr_mul, inv_mul_cancel, tr_one]
  right_inv X := by rw [← tr_mul, mul_inv_cancel, tr_one]
  map_rel_iff' := by
    intro X Y
    change m.tr g X ≤ m.tr g Y ↔ X ≤ Y
    rw [← m.e.le, tr_spec, tr_spec, OrderIso.le_iff_le, m.e.le]

theorem act_one (X : Subgroup A) : m.act 1 X = X := m.tr_one X

theorem act_mul (g h : G) (X : Subgroup A) : m.act (g*h) X = m.act g (m.act h X) :=
  m.tr_mul g h X

theorem act_fixed {g : G} {X : Subgroup A} :
    m.act g X = X ↔ g ∈ m.e (normalizer (X : Set A)) := by
  change m.tr g X = X ↔ _
  rw [← m.e.inj.eq_iff, m.tr_spec, m.fixed]

theorem act_norm (g : G) (X : Subgroup A) :
    m.act g (normalizer (X : Set A)) = normalizer (m.act g X : Set A) := by
  apply m.e.inj
  change m.e (m.tr g _) = _
  rw [tr_spec, m.norm, m.norm]
  exact (map_equiv_normalizer_eq (m.e X) (MulAut.conj g)).trans
    (by rw [show m.e (m.act g X) = _ from m.tr_spec g X]; rfl)

theorem act_of_norm {X : Subgroup A} (hx : normalizer (X : Set A) = ⊤) (g : G) :
    m.act g X = X := m.act_fixed.mpr (by rw [hx, m.top]; exact mem_top _)

theorem act_sub {D X : Subgroup A} :
    D ≤ normalizer (X : Set A) ↔ ∀ g ∈ m.e D, m.act g X = X := by
  rw [← m.e.le]
  exact forall_congr' fun _ => forall_congr' fun _ => m.act_fixed.symm

end Model

namespace Wr
variable {G H I : Type} [Group G] [Group H] (m : Model (W I H) G)

theorem act_B (g : G) : m.act g B = B :=
  m.act_of_norm (normalizer_eq_top _) g

theorem act_family (g : G) (j : I) :
    m.act g (family j Set.univ) = family j Set.univ :=
  m.act_of_norm (top_unique (family_norm.mpr fun _ _ _ _ => Set.mem_univ _)) g

theorem find_moved (g : G) (j : I) (i : H) :
    ∃ h, label j h ≤ m.act g (label j i) := by
  have hle : m.act g (label j i) ≤ B :=
    ((m.act g).monotone (label_le j i)).trans_eq (act_B m g)
  have hn : B ≤ normalizer (m.act g (label j i) : Set (W I H)) := by
    rw [← m.act_norm, label_norm, act_B]
  obtain ⟨k,h,ht⟩ := find_label hle hn (by
    rw [← (m.act g).map_bot, (m.act g).injective.ne_iff]; exact label_ne j i)
  have hh := ht.trans (((m.act g).monotone
    (in_family.mpr (show j = j ∧ i ∈ Set.univ from ⟨rfl,Set.mem_univ _⟩))).trans_eq
      (act_family m g j))
  obtain rfl := (in_family.mp hh).1
  exact ⟨h,ht⟩

theorem moved (g : G) (j : I) (i : H) :
    ∃ h, m.act g (label j i) = label j h := by
  obtain ⟨h,hh⟩ := find_moved m g j i
  obtain ⟨k,hk⟩ := find_moved m g⁻¹ j h
  have hki := hk.trans ((m.act g).symm_apply_le.mpr hh)
  obtain rfl := (label_cmp hki).2
  exact ⟨h,le_antisymm ((m.act g).le_symm_apply.mp hk) hh⟩

def idx (j : I) (g : G) (i : H) : H := (moved m g j i).choose

theorem act_idx (g : G) (j : I) (i : H) :
    m.act g (label j i) = label j (idx m j g i) := (moved m g j i).choose_spec

theorem idx_one (j : I) (i : H) : idx m j 1 i = i :=
  (label_cmp (((act_idx m 1 j i).symm.trans (m.act_one _)).le)).2

theorem idx_mul (j : I) (g h : G) (i : H) :
    idx m j (g*h) i = idx m j g (idx m j h i) := by
  have e := m.act_mul g h (label j i)
  rw [act_idx, act_idx, act_idx] at e
  exact (label_cmp e.le).2

def b (j : I) : G →* Equiv.Perm H where
  toFun g :=
    { toFun := idx m j g
      invFun := idx m j g⁻¹
      left_inv := fun i => by rw [← idx_mul, inv_mul_cancel, idx_one]
      right_inv := fun i => by rw [← idx_mul, mul_inv_cancel, idx_one] }
  map_one' := Equiv.ext (idx_one m j)
  map_mul' g h := Equiv.ext (idx_mul m j g h)

theorem act_b (g : G) (j : I) (i : H) :
    m.act g (label j i) = label j (b m j g i) := act_idx m g j i

theorem b_fixed (j : I) (g : G) (i : H) :
    b m j g i = i ↔ g ∈ m.e B := by
  rw [← label_norm j i, ← m.act_fixed, act_b]
  exact ⟨fun h => by rw [h],fun h => (label_cmp h.le).2⟩

theorem b_norm {j : I} {s : Set H} {D : Subgroup (W I H)} :
    D ≤ normalizer (family j s : Set (W I H)) ↔
      ∀ g ∈ m.e D, ∀ i ∈ s, b m j g i ∈ s := by
  rw [m.act_sub]
  constructor
  · intro h g hg i hi
    have hh := (m.act g).monotone (in_family.mpr (show j = j ∧ i ∈ s from ⟨rfl,hi⟩))
    rw [act_b, h g hg] at hh
    exact (in_family.mp hh).2
  · intro h
    have aux (g : G) (hg : g ∈ m.e D) : m.act g (family j s) ≤ family j s := by
      unfold family
      rw [OrderIso.map_iSup]
      refine iSup_le fun i => ?_
      rw [OrderIso.map_iSup]
      refine iSup_le fun hi => ?_
      rw [act_b]
      exact in_family.mpr ⟨rfl,h g hg i hi⟩
    intro g hg
    exact le_antisymm (aux g hg) ((m.act g).symm_apply_le.mp (aux _ ((m.e D).inv_mem hg)))

theorem orbit (j : I) (D : Subgroup (W I H)) (i : H) :
    (∃ w ∈ D, w.right = i) ↔ ∃ g ∈ m.e D, b m j g 1 = i := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    let s := {y | ∃ g ∈ m.e D, b m j g 1 = y}
    have hn : D ≤ normalizer (family j s : Set (W I H)) := by
      apply (b_norm m).mpr
      rintro g hg _ ⟨h,hh,rfl⟩
      exact ⟨g*h,(m.e D).mul_mem hg hh, by rw [map_mul]; rfl⟩
    have ho : (1 : H) ∈ s := ⟨1,one_mem _,by rw [map_one (b m j)]; rfl⟩
    change w.right ∈ s
    simpa only [mul_one] using family_norm.mp hn w hw 1 ho
  · rintro ⟨g,hg,rfl⟩
    let s := {y | ∃ w ∈ D, w.right = y}
    have hn : D ≤ normalizer (family j s : Set (W I H)) := by
      apply family_norm.mpr
      rintro w hw _ ⟨v,hv,rfl⟩
      exact ⟨w*v,D.mul_mem hw hv,rfl⟩
    exact (b_norm m).mp hn g hg 1 ⟨1,one_mem _,rfl⟩

theorem b_trans (j : I) (y : H) : ∃ g, b m j g 1 = y := by
  obtain ⟨g,_,h⟩ := (orbit m j ⊤ y).mp ⟨⟨1,y⟩,mem_top _,rfl⟩
  exact ⟨g,h⟩

theorem test (j : I) {D : Subgroup (W I H)} (hd : B ≤ D) {w : W I H} {g : G}
    (he : w.right = b m j g 1) : w ∈ D ↔ g ∈ m.e D := by
  constructor
  · intro hw
    obtain ⟨h,hh,hhg⟩ := (orbit m j D _).mp ⟨w,hw,he⟩
    have hk : h⁻¹*g ∈ m.e B := (b_fixed m j _ 1).mp (by
      rw [map_mul,Equiv.Perm.mul_apply,← hhg,← Equiv.Perm.mul_apply,← map_mul,
        inv_mul_cancel,map_one (b m j)]; rfl)
    simpa using (m.e D).mul_mem hh (m.e.mono hd hk)
  · intro hg
    obtain ⟨v,hv,hvw⟩ := (orbit m j D _).mpr ⟨g,hg,he.symm⟩
    have hk : v⁻¹*w ∈ B := by
      change (v⁻¹*w).right = 1
      simp [hvw]
    simpa using D.mul_mem hv (hd hk)

/-- The subgroup where the two rows are matched by right translation by r. -/
def diag (r : H) : Subgroup (W Bool H) where
  carrier := {w | ∀ i, w.left i false = w.left (i*r) true}
  one_mem' _ := rfl
  mul_mem' := by
    intro x y hx hy i
    change x.left i false * y.left (x.right⁻¹*i) false =
      x.left (i*r) true * y.left (x.right⁻¹*(i*r)) true
    rw [hx i,hy _,mul_assoc]
  inv_mem' := by
    intro x hx i
    change (x.left (x.right*i) false)⁻¹ = (x.left (x.right*(i*r)) true)⁻¹
    rw [hx _,mul_assoc]

theorem diag_sup (r : H) : diag r ⊔ B = ⊤ := by
  apply top_unique
  intro x _
  let w : W Bool H := ⟨1,x.right⟩
  have hw : w ∈ diag r := fun _ => rfl
  have hb : w⁻¹*x ∈ B := by
    change x.right⁻¹*x.right = 1
    exact inv_mul_cancel _
  simpa using mul_mem_sup hw hb

theorem pair (r i j : H) : diag r ⊓ (label false i ⊔ label true j) ≠ ⊥ ↔ j = i*r := by
  classical
  constructor
  · intro h
    by_contra ne
    apply h
    rw [eq_bot_iff_forall]
    rintro w ⟨hw,hw'⟩
    have off (k : Bool) (l : H) (a : false = k → i = l → False)
        (b : true = k → j = l → False) : w.left l k = 1 :=
      (show w ∈ missing k l from sup_le (label_omit a) (label_omit b) hw').2
    apply eq_one (sup_le (label_le false i) (label_le true j) hw')
    have zero (l : H) : w.left l false = 1 := by
      by_cases e : i = l
      · subst l
        rw [hw i]
        exact off _ _ (by simp) (fun _ => ne)
      · exact off _ _ (fun _ => e) (by simp)
    intro l k
    cases k
    · exact zero l
    · have hh := hw (l*r⁻¹)
      rw [inv_mul_cancel_right] at hh
      exact hh.symm.trans (zero _)
  · rintro rfl
    let w := atPos false i Aff.a * atPos true (i*r) Aff.a
    have hm : w ∈ diag r := by
      intro l
      simp [w,at_left]
    have hn : w ≠ 1 := by
      intro h
      have he := congrArg (fun v : W Bool H => v.left i false) h
      apply Aff.ta.2.2
      simpa [w,at_left] using he
    exact fun h => hn (mem_bot.mp (h.le (show w ∈ _ ⊓ (_ ⊔ _) from
      ⟨hm,mul_mem_sup (at_a_mem false i) (at_a_mem true (i*r))⟩)))

variable (n : Model (W Bool H) G)

theorem paired (r i : H) {g : G} (hg : g ∈ n.e (diag r)) :
    b n true g (i*r) = b n false g i * r := by
  have ed : n.act g (diag r) = diag r := n.act_fixed.mpr (n.e.mono le_normalizer hg)
  have h := (n.act g).injective.ne ((pair r i _).mpr rfl)
  rw [(n.act g).map_inf,(n.act g).map_sup,ed,act_b,act_b,OrderIso.map_bot] at h
  exact (pair _ _ _).mp h

theorem all_paired (r i : H) (g : G) : b n true g (i*r) = b n false g i * r := by
  have hn : (n.e B).Normal := normalizer_eq_top_iff.mp (by
    rw [← n.norm, normalizer_eq_top, n.top])
  have h : g ∈ n.e (diag r) ⊔ n.e B := by rw [← n.e.sup, diag_sup, n.top]; exact mem_top _
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup_of_normal_right.mp h
  rw [map_mul (b n true),map_mul (b n false),Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,
    (b_fixed n true y _).mpr hy,(b_fixed n false y _).mpr hy]
  exact paired n r i hx

theorem match_right (g : G) (i r : H) : b n false g (i*r) = b n false g i * r := by
  have h := all_paired n 1 (i*r) g
  rw [mul_one,mul_one] at h
  exact h.symm.trans (all_paired n r i g)

end Wr

/-! ## Free prime orbits and independent radicals

Choose a primitive integral element θ. The product D includes its conjugate
differences and all primes to be avoided. The norm polynomial of 1 + nDθ
gives a nonunit for a suitable n. A prime dividing it has trivial stabilizer.
We then use simultaneous congruences modulo squares of the chosen primes. -/

section Primes

open NumberField

variable {E : Type} [Field E] [NumberField E]

private abbrev rEquiv (σ : E ≃ₐ[ℚ] E) : 𝓞 E ≃+* 𝓞 E :=
  RingOfIntegers.mapRingEquiv σ.toRingEquiv

private theorem rEquiv_one (x : 𝓞 E) : rEquiv (1 : E ≃ₐ[ℚ] E) x = x :=
  Subtype.ext rfl

private theorem rEquiv_mul (σ τ : E ≃ₐ[ℚ] E) (x : 𝓞 E) :
    rEquiv (σ * τ) x = rEquiv σ (rEquiv τ x) :=
  Subtype.ext rfl

private theorem rEquiv_coe (σ : E ≃ₐ[ℚ] E) (x : 𝓞 E) :
    (rEquiv σ x : E) = σ (x : E) := rfl

private theorem map_rEquiv_one (I : Ideal (𝓞 E)) :
    Ideal.map (rEquiv (1 : E ≃ₐ[ℚ] E) : 𝓞 E →+* 𝓞 E) I = I := by
  have h : (rEquiv (1 : E ≃ₐ[ℚ] E) : 𝓞 E →+* 𝓞 E) = RingHom.id (𝓞 E) :=
    RingHom.ext rEquiv_one
  rw [h, Ideal.map_id]

private theorem map_rEquiv_mul (σ τ : E ≃ₐ[ℚ] E) (I : Ideal (𝓞 E)) :
    Ideal.map (rEquiv (σ * τ) : 𝓞 E →+* 𝓞 E) I =
      Ideal.map (rEquiv σ : 𝓞 E →+* 𝓞 E) (Ideal.map (rEquiv τ : 𝓞 E →+* 𝓞 E) I) := by
  rw [Ideal.map_map]
  rfl

private theorem mem_map_rEquiv {σ : E ≃ₐ[ℚ] E} {I : Ideal (𝓞 E)} {x : 𝓞 E} :
    x ∈ Ideal.map (rEquiv σ : 𝓞 E →+* 𝓞 E) I ↔ rEquiv σ⁻¹ x ∈ I := by
  constructor
  · intro hx
    rw [show x = rEquiv σ (rEquiv σ⁻¹ x) by rw [← rEquiv_mul, mul_inv_cancel, rEquiv_one]] at hx
    obtain ⟨y, hy, heq⟩ := (Ideal.mem_map_iff_of_surjective _ (rEquiv σ).surjective).mp hx
    exact (rEquiv σ).injective heq ▸ hy
  · intro hx
    rw [show x = rEquiv σ (rEquiv σ⁻¹ x) by rw [← rEquiv_mul, mul_inv_cancel, rEquiv_one]]
    exact Ideal.mem_map_of_mem _ hx

private theorem exists_prim_int :
    ∃ θ : 𝓞 E, θ ≠ 0 ∧ ∀ σ τ : E ≃ₐ[ℚ] E, σ (θ : E) = τ (θ : E) → σ = τ := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ E
  let α' : E := if α = 0 then 1 else α
  have hα'_ne : α' ≠ 0 := by
    dsimp [α']
    split_ifs with h
    · exact one_ne_zero
    · exact h
  have hα'_sep : ∀ σ τ : E ≃ₐ[ℚ] E, σ α' = τ α' → σ = τ := by
    intro σ τ hst
    ext x
    have hx : x ∈ IntermediateField.adjoin ℚ {α} := hα.symm ▸ IntermediateField.mem_top
    refine IntermediateField.adjoin_induction ℚ (p := fun y _ => σ y = τ y) ?_ ?_ ?_ ?_ ?_ hx
    · intro y hy
      rw [show y = α from hy]
      by_cases h0 : α = 0
      · simp [h0]
      · simpa [α', h0] using hst
    · intro q; simp
    · intro a b _ _ ha hb; simp [ha, hb]
    · intro a _ ha; simp [ha]
    · intro a b _ _ ha hb; simp [ha, hb]
  obtain ⟨⟨θ, d, hd⟩, hmul⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 E) (nonZeroDivisors ℤ)) α'
  obtain ⟨m, hm, hmd⟩ := hd
  have hm0 : (m : E) ≠ 0 := by
    exact_mod_cast nonZeroDivisors.ne_zero hm
  have hEq : α' * (m : E) = (θ : E) := by
    change α' * (d : E) = (θ : E) at hmul
    have hd' : d = (m : 𝓞 E) := by simpa using hmd.symm
    simpa [hd'] using hmul
  refine ⟨θ, ?_, ?_⟩
  · intro h0
    have : α' * (m : E) = 0 := by simpa [h0] using hEq
    exact (mul_ne_zero hα'_ne hm0) this
  · intro σ τ hst
    apply hα'_sep
    apply mul_right_cancel₀ hm0
    have h1 : σ (α' * (m : E)) = τ (α' * (m : E)) := by rw [hEq]; exact hst
    simpa [map_mul, map_intCast] using h1

variable [IsGalois ℚ E]

private theorem prod_unit_eq_one_or_neg_one (x : 𝓞 E) (hx : IsUnit x) :
    (∏ σ : E ≃ₐ[ℚ] E, (rEquiv σ x : E)) = 1 ∨
      (∏ σ : E ≃ₐ[ℚ] E, (rEquiv σ x : E)) = -1 := by
  have h : IsUnit (Algebra.norm ℤ x) := hx.map (Algebra.norm ℤ)
  simp only [rEquiv_coe, ← Algebra.norm_eq_prod_automorphisms, ← Algebra.coe_norm_int]
  rcases Int.isUnit_iff.mp h with h1 | h1 <;> simp [h1]

set_option maxHeartbeats 800000 in
private theorem exists_free_prime (S : Finset (Ideal (𝓞 E))) (hS : ∀ Q ∈ S, Q ≠ ⊥) :
    ∃ P : Ideal (𝓞 E), P.IsMaximal ∧ P ≠ ⊥ ∧
      (∀ Q ∈ S, ∀ σ : E ≃ₐ[ℚ] E, Ideal.map (rEquiv σ : 𝓞 E →+* 𝓞 E) P ≠ Q) ∧
      (∀ σ : E ≃ₐ[ℚ] E, Ideal.map (rEquiv σ : 𝓞 E →+* 𝓞 E) P = P → σ = 1) := by
  classical
  obtain ⟨θ, hθ0, hθsep⟩ := exists_prim_int (E := E)
  choose bQ hbQ_mem hbQ_ne using fun Q : {Q // Q ∈ S} =>
    Submodule.exists_mem_ne_zero_of_ne_bot (hS Q.1 Q.2)
  let b : 𝓞 E := ∏ Q : {Q // Q ∈ S}, bQ Q
  have hb0 : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q _ => hbQ_ne Q
  have hb_mem : ∀ Q ∈ S, b ∈ Q := by
    intro Q hQ
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun x : {Q // Q ∈ S} => bQ x)
      (Finset.mem_univ ⟨Q, hQ⟩)
    change b = bQ ⟨Q, hQ⟩ * c at hc
    rw [hc]
    exact Q.mul_mem_right c (hbQ_mem ⟨Q, hQ⟩)
  let d₁ : 𝓞 E := b * ∏ τ ∈ Finset.univ.erase (1 : E ≃ₐ[ℚ] E), (θ - rEquiv τ θ)
  have hd₁0 : d₁ ≠ 0 := by
    apply mul_ne_zero hb0
    apply Finset.prod_ne_zero_iff.mpr
    intro τ hτ
    rw [sub_ne_zero]
    intro heq
    have := congrArg (algebraMap (𝓞 E) E) heq
    exact (Finset.mem_erase.mp hτ).1 (hθsep 1 τ (by simpa [rEquiv_coe] using this)).symm
  let D : 𝓞 E := ∏ σ : E ≃ₐ[ℚ] E, rEquiv σ d₁
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun σ _ => fun hz => hd₁0 ((rEquiv σ).injective (hz.trans (map_zero _).symm))
  have hD_inv : ∀ σ : E ≃ₐ[ℚ] E, rEquiv σ D = D := by
    intro σ
    simp only [D, map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft σ) _ _ fun τ => (rEquiv_mul σ τ d₁).symm
  have hDb : ∀ σ : E ≃ₐ[ℚ] E, rEquiv σ b ∣ D := by
    intro σ
    have h1 : rEquiv σ b ∣ rEquiv σ d₁ := ⟨rEquiv σ (∏ τ ∈ Finset.univ.erase 1, (θ - rEquiv τ θ)),
      by simp [d₁, map_mul]⟩
    exact h1.trans (Finset.dvd_prod_of_mem (fun τ => rEquiv τ d₁) (Finset.mem_univ σ))
  have hDdiff : ∀ τ : E ≃ₐ[ℚ] E, τ ≠ 1 → (θ - rEquiv τ θ) ∣ D := by
    intro τ hτ
    have h1 : θ - rEquiv τ θ ∣ d₁ :=
      (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hτ, Finset.mem_univ τ⟩)).mul_left b
    have h2 : d₁ ∣ D := by
      simpa [rEquiv_one] using Finset.dvd_prod_of_mem (fun σ => rEquiv σ d₁) (Finset.mem_univ 1)
    exact h1.trans h2
  let cCoeff (σ : E ≃ₐ[ℚ] E) : E := σ ((D * θ : 𝓞 E) : E)
  let Ppoly : Polynomial E :=
    ∏ σ : E ≃ₐ[ℚ] E, (1 + Polynomial.C (cCoeff σ) * Polynomial.X)
  have hfac_deg (σ : E ≃ₐ[ℚ] E) :
      (1 + Polynomial.C (cCoeff σ) * Polynomial.X).natDegree = 1 := by
    have hc : cCoeff σ ≠ 0 := by
      apply (map_ne_zero σ).mpr
      exact mt RingOfIntegers.coe_eq_zero_iff.mp (mul_ne_zero hD0 hθ0)
    have hcx : (Polynomial.C (cCoeff σ) * Polynomial.X).natDegree = 1 :=
      Polynomial.natDegree_C_mul_X _ hc
    rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hcx
    · rw [hcx]; simp
  have hfac_ne (σ : E ≃ₐ[ℚ] E) :
      (1 + Polynomial.C (cCoeff σ) * Polynomial.X) ≠ 0 := by
    intro h0
    have h1 := hfac_deg σ
    rw [h0, Polynomial.natDegree_zero] at h1
    exact zero_ne_one h1
  have hP_deg : Ppoly.natDegree = Fintype.card (E ≃ₐ[ℚ] E) := by
    rw [Polynomial.natDegree_prod _ _ fun σ _ => hfac_ne σ]
    simp [hfac_deg]
  have hP_pos : 0 < Ppoly.natDegree := by
    rw [hP_deg]
    exact Fintype.card_pos
  have hP_ne_C (c : E) : Ppoly - Polynomial.C c ≠ 0 := by
    intro h0
    have : Ppoly = Polynomial.C c := sub_eq_zero.mp h0
    rw [this, Polynomial.natDegree_C] at hP_pos
    exact lt_irrefl 0 hP_pos
  let bad : Finset E :=
    (Ppoly - Polynomial.C 0).roots.toFinset ∪
    (Ppoly - Polynomial.C 1).roots.toFinset ∪
    (Ppoly - Polynomial.C (-1)).roots.toFinset
  have hinf : (Set.range (Nat.cast : ℕ → E)).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  obtain ⟨_, ⟨n, rfl⟩, hn_bad⟩ := hinf.exists_notMem_finset bad
  let x : 𝓞 E := 1 + (n : 𝓞 E) * D * θ
  have heval : Ppoly.eval (n : E) = ∏ σ : E ≃ₐ[ℚ] E, (rEquiv σ x : E) := by
    simp only [Ppoly, cCoeff, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, x, rEquiv_coe]
    refine Finset.prod_congr rfl fun σ _ => ?_
    simp
    ring
  have hval_ne : ∀ c ∈ ({(0 : E), 1, -1} : Set E), Ppoly.eval (n : E) ≠ c := by
    rintro c (rfl | rfl | rfl) heq <;> apply hn_bad
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hP_ne_C 0)).mpr (by simp [heq]))))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hP_ne_C 1)).mpr (by simp [heq]))))
    · exact Finset.mem_union_right _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hP_ne_C (-1))).mpr (by simp [heq])))
  have hx0 : x ≠ 0 := by
    intro h0
    apply hval_ne 0 (by simp)
    rw [heval]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [h0, rEquiv_one])
  have hx_nu : ¬ IsUnit x := by
    intro hu
    rcases prod_unit_eq_one_or_neg_one x hu with h1 | h2
    · exact hval_ne 1 (by simp) (heval.trans h1)
    · exact hval_ne (-1) (by simp) (heval.trans h2)
  have hspan_ne : Ideal.span {x} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact hx_nu
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hspan_ne
  have hxP : x ∈ P := hle (Ideal.subset_span (Set.mem_singleton x))
  have hP0 : P ≠ ⊥ := fun hb => hx0 (by simpa [hb] using hxP)
  have hD_nP : D ∉ P := by
    intro hDP
    have h1 : (1 : 𝓞 E) ∈ P := by
      have : (1 : 𝓞 E) = x - (n : 𝓞 E) * D * θ := by simp [x]
      rw [this]
      exact P.sub_mem hxP (P.mul_mem_right _ (P.mul_mem_left _ hDP))
    exact hPmax.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
  have hn_nP : (n : 𝓞 E) ∉ P := by
    intro hnP
    have h1 : (1 : 𝓞 E) ∈ P := by
      have : (1 : 𝓞 E) = x - (n : 𝓞 E) * D * θ := by simp [x]
      rw [this]
      exact P.sub_mem hxP (P.mul_mem_right _ (P.mul_mem_right _ hnP))
    exact hPmax.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
  refine ⟨P, hPmax, hP0, ?_, ?_⟩
  · intro Q hQ σ heq
    have hbP : rEquiv σ⁻¹ b ∈ P := mem_map_rEquiv.mp (heq.symm ▸ hb_mem Q hQ)
    obtain ⟨c, hc⟩ := hDb σ⁻¹
    exact hD_nP (hc ▸ P.mul_mem_right c hbP)
  · intro σ heq
    by_contra hne
    have hσx : rEquiv σ x ∈ P := by
      rw [← heq]
      exact Ideal.mem_map_of_mem _ hxP
    have hdiff : (n : 𝓞 E) * D * (θ - rEquiv σ θ) ∈ P := by
      have : (n : 𝓞 E) * D * (θ - rEquiv σ θ) = x - rEquiv σ x := by
        simp only [x, map_add, map_one, map_mul, map_natCast, hD_inv]
        ring
      rw [this]
      exact P.sub_mem hxP hσx
    rcases hPmax.isPrime.mem_or_mem hdiff with h1 | h2
    · rcases hPmax.isPrime.mem_or_mem h1 with h1a | h1b
      · exact hn_nP h1a
      · exact hD_nP h1b
    · obtain ⟨c, hc⟩ := hDdiff σ hne
      exact hD_nP (hc ▸ P.mul_mem_right c h2)

private theorem exists_free_prime_fin (n : ℕ) :
    ∃ P₀ : Fin n → Ideal (𝓞 E),
      (∀ i, (P₀ i).IsMaximal ∧ P₀ i ≠ ⊥) ∧
      ∀ (i j : Fin n) (g h : E ≃ₐ[ℚ] E), Ideal.map (rEquiv g : 𝓞 E →+* 𝓞 E) (P₀ i) =
        Ideal.map (rEquiv h : 𝓞 E →+* 𝓞 E) (P₀ j) → i = j ∧ g = h := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    obtain ⟨P₀, hmax, hfree⟩ := ih
    let S : Finset (Ideal (𝓞 E)) := Finset.univ.image P₀
    have hS : ∀ Q ∈ S, Q ≠ ⊥ := by
      intro Q hQ
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ
      exact (hmax i).2
    obtain ⟨P, hPmax, hP0, hPdisj, hPfree⟩ := exists_free_prime (E := E) S hS
    refine ⟨Fin.cons P P₀, ?_, ?_⟩
    · intro i
      refine Fin.cases ⟨hPmax, hP0⟩ hmax i
    · intro i j g h heq
      let A : Fin (k + 1) → Ideal (𝓞 E) := Fin.cons P P₀
      have shift {x y : Ideal (𝓞 E)} {s t : E ≃ₐ[ℚ] E}
          (he : Ideal.map (rEquiv s : 𝓞 E →+* 𝓞 E) x =
            Ideal.map (rEquiv t : 𝓞 E →+* 𝓞 E) y) :
          Ideal.map (rEquiv (t⁻¹ * s) : 𝓞 E →+* 𝓞 E) x = y := by
        rw [map_rEquiv_mul, he, ← map_rEquiv_mul, inv_mul_cancel, map_rEquiv_one]
      change Ideal.map (rEquiv g : 𝓞 E →+* 𝓞 E) (A i) =
        Ideal.map (rEquiv h : 𝓞 E →+* 𝓞 E) (A j) at heq
      revert heq
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro he
          exact ⟨rfl, (inv_mul_eq_one.mp (hPfree _ (shift he))).symm⟩
        · intro he
          exact (hPdisj (P₀ j') (Finset.mem_image_of_mem P₀ (Finset.mem_univ j')) _ (shift he)).elim
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro he
          exact (hPdisj (P₀ i') (Finset.mem_image_of_mem P₀ (Finset.mem_univ i')) _ (shift he.symm)).elim
        · intro he
          obtain ⟨hij, hgh⟩ := hfree i' j' g h he
          exact ⟨congrArg Fin.succ hij, hgh⟩

set_option maxHeartbeats 1000000 in
theorem exists_indep_elements {I : Type} [Fintype I] :
    ∃ a : I → (E ≃ₐ[ℚ] E) → 𝓞 E,
      (∀ i h g, rEquiv g (a i h) = a i (g * h)) ∧
      (∀ i h, a i h ≠ 0) ∧
      ∀ {p : ℕ}, 2 ≤ p → ∀ (m : I × (E ≃ₐ[ℚ] E) → ℕ) (x₀ : I × (E ≃ₐ[ℚ] E)),
        m x₀ = 1 → ∀ y : E, y ^ p ≠ ∏ x : I × (E ≃ₐ[ℚ] E), ((a x.1 x.2 : 𝓞 E) : E) ^ m x := by
  classical
  let eI := Fintype.equivFin I
  obtain ⟨Pfin, hPfin_max, hPfin_free⟩ := exists_free_prime_fin (E := E) (Fintype.card I)
  let P₀ : I → Ideal (𝓞 E) := fun i => Pfin (eI i)
  let Q : I × (E ≃ₐ[ℚ] E) → Ideal (𝓞 E) :=
    fun x => Ideal.map (rEquiv x.2 : 𝓞 E →+* 𝓞 E) (P₀ x.1)
  have hQ_max : ∀ x, (Q x).IsMaximal := fun x =>
    (Ideal.isMaximal_map_iff_of_bijective (rEquiv x.2 : 𝓞 E →+* 𝓞 E) (rEquiv x.2).bijective).mpr (hPfin_max (eI x.1)).1
  have hQ_ne_bot : ∀ x, Q x ≠ ⊥ := fun x hbot => by
    have := congrArg (Ideal.map (rEquiv x.2⁻¹ : 𝓞 E →+* 𝓞 E)) hbot
    unfold Q at this
    rw [← map_rEquiv_mul, inv_mul_cancel, map_rEquiv_one, Ideal.map_bot] at this
    exact (hPfin_max (eI x.1)).2 this
  have hQ_inj : Injective Q := by
    rintro ⟨i, g⟩ ⟨j, h⟩ heq
    obtain ⟨hij, rfl⟩ := hPfin_free (eI i) (eI j) g h heq
    exact Prod.ext (eI.injective hij) rfl
  have hQ_coprime : Pairwise (IsCoprime on fun x => (Q x) ^ 2) := by
    intro x y hne
    have hc : IsCoprime (Q x) (Q y) :=
      Ideal.isCoprime_iff_sup_eq.mpr ((hQ_max x).coprime_of_ne (hQ_max y) (hQ_inj.ne hne))
    exact (hc.pow_left).pow_right
  have hlt (i : I) : P₀ i ^ 2 < P₀ i :=
    Ideal.pow_lt_self _ (hPfin_max (eI i)).2 (hPfin_max (eI i)).1.ne_top 2 le_rfl
  choose b hb_mem hb_nmem using fun i => SetLike.exists_of_lt (hlt i)
  choose α hα using fun i : I =>
    Ideal.exists_forall_sub_mem_ideal hQ_coprime (fun x => if x = (i, 1) then b i else 1)
  let a : I → (E ≃ₐ[ℚ] E) → 𝓞 E := fun i h => rEquiv h (α i)
  have hα_in : ∀ i, α i ∈ P₀ i := by
    intro i
    have h1 : α i - b i ∈ P₀ i ^ 2 := by simpa [Q, map_rEquiv_one] using hα i (i, 1)
    have h2 : α i - b i ∈ P₀ i := (Ideal.pow_le_self (by norm_num : 2 ≠ 0)) h1
    simpa using (P₀ i).add_mem h2 (hb_mem i)
  have hα_nin2 : ∀ i, α i ∉ P₀ i ^ 2 := by
    intro i hmem
    have h1 : α i - b i ∈ P₀ i ^ 2 := by simpa [Q, map_rEquiv_one] using hα i (i, 1)
    have : b i ∈ P₀ i ^ 2 := by simpa using (P₀ i ^ 2).sub_mem hmem h1
    exact hb_nmem i this
  have hα_other : ∀ i x, x ≠ (i, 1) → α i ∉ Q x := by
    intro i x hx hmem
    have h1 : α i - 1 ∈ Q x ^ 2 := by simpa [hx] using hα i x
    have h2 : α i - 1 ∈ Q x := (Ideal.pow_le_self (by norm_num : 2 ≠ 0)) h1
    have hunit : (1 : 𝓞 E) ∈ Q x := by simpa using (Q x).sub_mem hmem h2
    exact (hQ_max x).ne_top (Ideal.eq_top_of_isUnit_mem _ hunit isUnit_one)
  have ha_in : ∀ x : I × (E ≃ₐ[ℚ] E), a x.1 x.2 ∈ Q x := fun x =>
    Ideal.mem_map_of_mem _ (hα_in x.1)
  have ha_nin2 : ∀ x : I × (E ≃ₐ[ℚ] E), a x.1 x.2 ∉ Q x ^ 2 := by
    intro x hmem
    unfold Q at hmem
    rw [← Ideal.map_pow] at hmem
    exact hα_nin2 x.1 (by simpa [a, ← rEquiv_mul, rEquiv_one] using mem_map_rEquiv.mp hmem)
  have ha_other : ∀ x y : I × (E ≃ₐ[ℚ] E), x ≠ y → a x.1 x.2 ∉ Q y := by
    intro x y hne hmem
    have h1 : α x.1 ∈ Q (y.1, x.2⁻¹ * y.2) := by
      have : rEquiv x.2⁻¹ (a x.1 x.2) ∈ Ideal.map (rEquiv x.2⁻¹ : 𝓞 E →+* 𝓞 E) (Q y) :=
        Ideal.mem_map_of_mem _ hmem
      simpa [a, Q, ← rEquiv_mul, rEquiv_one, ← map_rEquiv_mul] using this
    apply hα_other x.1 (y.1, x.2⁻¹ * y.2) _ h1
    intro heq
    apply hne
    rcases Prod.ext_iff.mp heq with ⟨hy1, hy2⟩
    exact Prod.ext hy1.symm (inv_mul_eq_one.mp hy2)
  refine ⟨a, fun i h g => (rEquiv_mul g h (α i)).symm, fun i h h0 =>
    ha_nin2 (i, h) (h0.symm ▸ (Q (i, h) ^ 2).zero_mem), ?_⟩
  intro p hp m x₀ hx₀ y hy
  let A : 𝓞 E := ∏ x : I × (E ≃ₐ[ℚ] E), a x.1 x.2 ^ m x
  have hAE : (A : E) = ∏ x : I × (E ≃ₐ[ℚ] E), ((a x.1 x.2 : 𝓞 E) : E) ^ m x := by
    simp [A, map_prod, map_pow]
  have hy_int : IsIntegral ℤ y := by
    have hpow : IsIntegral ℤ (y ^ p) := by
      rw [hy, ← hAE]
      exact A.2
    exact IsIntegral.of_pow (by omega : 0 < p) hpow
  let y₀ : 𝓞 E := ⟨y, hy_int⟩
  have hy₀_pow : y₀ ^ p = A := by
    rw [RingOfIntegers.ext_iff]
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, hAE]
    exact hy
  have hA_in : A ∈ Q x₀ := by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun x : I × (E ≃ₐ[ℚ] E) => a x.1 x.2 ^ m x)
      (Finset.mem_univ x₀)
    unfold A
    rw [hc, hx₀, pow_one]
    exact (Q x₀).mul_mem_right c (ha_in x₀)
  have hy₀_in : y₀ ∈ Q x₀ := (hQ_max x₀).isPrime.mem_of_pow_mem p (hy₀_pow.symm ▸ hA_in)
  have hA_in2 : A ∈ Q x₀ ^ 2 := by
    rw [← hy₀_pow, show p = 2 + (p - 2) by omega, pow_add]
    exact (Q x₀ ^ 2).mul_mem_right _ (Ideal.pow_mem_pow hy₀_in 2)
  -- The distinguished factor occurs once. Every other factor is a unit modulo Q².
  let R : 𝓞 E := ∏ x ∈ Finset.univ.erase x₀, a x.1 x.2 ^ m x
  have hA_eq : A = a x₀.1 x₀.2 * R := by
    have := Finset.mul_prod_erase Finset.univ (fun x : I × (E ≃ₐ[ℚ] E) => a x.1 x.2 ^ m x)
      (Finset.mem_univ x₀)
    simpa [A, R, hx₀] using this.symm
  have hR_nin : R ∉ Q x₀ := by
    intro hR
    have : (Q x₀).IsPrime := (hQ_max x₀).isPrime
    unfold R at hR
    obtain ⟨x, hx_er, hxm⟩ := Ideal.IsPrime.prod_mem_iff.mp hR
    exact ha_other x x₀ (Finset.mem_erase.mp hx_er).1 ((hQ_max x₀).isPrime.mem_of_pow_mem _ hxm)
  have hcop : IsCoprime (Ideal.span {R}) (Q x₀ ^ 2) := by
    have h1 : Ideal.span {R} ⊔ Q x₀ = ⊤ :=
      by
        by_contra hne
        have heq := (hQ_max x₀).eq_of_le hne le_sup_right
        apply hR_nin
        rw [heq]
        exact (show Ideal.span {R} ≤ Ideal.span {R} ⊔ Q x₀ from le_sup_left)
          (Ideal.subset_span (Set.mem_singleton R))
    exact (Ideal.isCoprime_iff_sup_eq.mpr h1).pow_right
  have htop2 : Ideal.span {R} ⊔ Q x₀ ^ 2 = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hcop
  have h1mem : (1 : 𝓞 E) ∈ Ideal.span {R} ⊔ Q x₀ ^ 2 := by rw [htop2]; trivial
  rcases Submodule.mem_sup.mp h1mem with ⟨u, hu, v, hv, huv⟩
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hu
  have ha_in2 : a x₀.1 x₀.2 ∈ Q x₀ ^ 2 := by
    have : a x₀.1 x₀.2 = t * A + a x₀.1 x₀.2 * v := by
      rw [hA_eq]
      calc a x₀.1 x₀.2 = a x₀.1 x₀.2 * 1 := (mul_one _).symm
        _ = a x₀.1 x₀.2 * (R * t + v) := by rw [← huv]
        _ = t * (a x₀.1 x₀.2 * R) + a x₀.1 x₀.2 * v := by ring
    rw [this]
    exact (Q x₀ ^ 2).add_mem ((Q x₀ ^ 2).mul_mem_left t hA_in2) ((Q x₀ ^ 2).mul_mem_left _ hv)
  exact ha_nin2 x₀ ha_in2

end Primes

/-! ## Solving the split embedding problems

Index the radicals by the kernel and the whole finite Galois group. At each
target coordinate use the corresponding conjugate of ζ as the generator
of the roots of unity. This makes the cocycle law a permutation of indices. -/

section Lift

open OMA.S_mo_327847 InfiniteGalois

local instance : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
local instance : IsGalois ℚ Qbar :=
  { to_isSeparable := inferInstance, to_normal := inferInstance }

private theorem open_normal_sub {W : Subgroup (Qbar ≃ₐ[ℚ] Qbar)}
    (hW : IsOpen (W : Set (Qbar ≃ₐ[ℚ] Qbar))) :
    ∃ R : OpenNormalSubgroup (Qbar ≃ₐ[ℚ] Qbar), (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) ≤ W := by
  let U : OpenSubgroup (Qbar ≃ₐ[ℚ] Qbar) := ⟨W, hW⟩
  obtain ⟨R, hR⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    U.isClopen (one_mem U)
  exact ⟨R, hR⟩

private theorem isPrimitiveRoot_of_prime {R : Type} [CommRing R] [IsDomain R]
    {p : ℕ} (hp : p.Prime) {ζ : R} (hpow : ζ ^ p = 1) (hne : ζ ≠ 1) :
    IsPrimitiveRoot ζ p := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨hpow, fun l hl => ?_⟩
  have hord : orderOf ζ = p := by
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow) with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1) hne
    · exact h2
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one hl

private theorem exists_prim_root {p : ℕ} (hp : p.Prime) :
    ∃ ζ : Qbar, IsPrimitiveRoot ζ p := by
  let f : Polynomial Qbar := ∑ i ∈ Finset.range p, Polynomial.X ^ i
  have hf1 : f.eval 1 = (p : Qbar) := by
    simp [f]
  have hf0 : f.eval 0 = 1 := by
    simp only [f, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [zero_pow hi]
    · intro h0; exact absurd (Finset.mem_range.mpr hp.pos) h0
  have hdeg : f.degree ≠ 0 := by
    intro h0
    have hC := Polynomial.eq_C_of_degree_eq_zero h0
    have heq : f.eval 1 = f.eval 0 := by rw [hC]; simp
    rw [hf1, hf0] at heq
    have : p = 1 := by exact_mod_cast heq
    exact hp.ne_one this
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root f hdeg
  have hζne : ζ ≠ 1 := by
    intro h1
    rw [Polynomial.IsRoot.def, h1, hf1] at hζ
    have : p = 0 := by exact_mod_cast hζ
    exact hp.ne_zero this
  have hζpow : ζ ^ p = 1 := by
    apply sub_eq_zero.mp
    have hgeom := geom_sum_mul ζ p
    have hfev : ∑ i ∈ Finset.range p, ζ ^ i = f.eval ζ := by
      simp [f]
    rw [← hgeom, hfev, Polynomial.IsRoot.def.mp hζ, zero_mul]
  exact ⟨ζ, isPrimitiveRoot_of_prime hp hζpow hζne⟩

private theorem pow_val_add {M : Type} [Monoid M] {p : ℕ} [NeZero p]
    {w : M} (hw : w ^ p = 1) (a b : ZMod p) :
    w ^ (a + b).val = w ^ a.val * w ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  have hdiv := Nat.div_add_mod (a.val + b.val) p
  conv_rhs => rw [← hdiv, pow_add, pow_mul, hw, one_pow, one_mul]

private theorem pow_val_mul {M : Type} [Monoid M] {p : ℕ} [NeZero p]
    {w : M} (hw : w ^ p = 1) (a b : ZMod p) :
    (w ^ a.val) ^ b.val = w ^ (a * b).val := by
  rw [← pow_mul, ZMod.val_mul]
  have hdiv := Nat.div_add_mod (a.val * b.val) p
  conv_lhs => rw [← hdiv, pow_add, pow_mul, hw, one_pow, one_mul]

private theorem pow_val_sum {ι M : Type} [CommMonoid M] {p : ℕ} [NeZero p]
    {w : M} (hw : w ^ p = 1) (s : Finset ι) (g : ι → ZMod p) :
    (∏ i ∈ s, w ^ (g i).val) = w ^ (∑ i ∈ s, g i).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, pow_val_add hw]

private theorem exists_unique_zmod {p : ℕ} [NeZero p]
    {w : Qbar} (hw : IsPrimitiveRoot w p) {x : Qbar} (hx : x ^ p = 1) :
    ∃! c : ZMod p, w ^ c.val = x := by
  obtain ⟨i, hi, rfl⟩ := hw.eq_pow_of_pow_eq_one hx
  refine ⟨(i : ZMod p), ?_, ?_⟩
  · exact congrArg (fun n : ℕ => w ^ n) (ZMod.val_natCast_of_lt hi)
  · intro c hc
    apply ZMod.val_injective p
    rw [ZMod.val_natCast_of_lt hi]
    exact hw.pow_inj c.val_lt hi hc

set_option maxHeartbeats 3000000 in
theorem split_lift (U : OpenSubgroup (Qbar ≃ₐ[ℚ] Qbar))
    {H T : Type} [Group H] [Finite H] [Group T] [Finite T]
    (f : U →* H) (hf : Surjective f)
    (hker : IsOpen ((f.ker.map U.subtype : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) : Set (Qbar ≃ₐ[ℚ] Qbar)))
    (q : T →* H) (s : H →* T) (hqs : ∀ h, q (s h) = h)
    {p : ℕ} (hp : p.Prime)
    (hcomm : ∀ x y : q.ker, x * y = y * x)
    (hpow : ∀ x : q.ker, x ^ p = 1) :
    ∃ ψ : U →* T, Surjective ψ ∧
      IsOpen ((ψ.ker.map U.subtype : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) : Set (Qbar ≃ₐ[ℚ] Qbar)) ∧
      ∀ u, q (ψ u) = f u := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  obtain ⟨ζ, hζ⟩ := exists_prim_root hp
  let Kζ : IntermediateField ℚ Qbar := IntermediateField.adjoin ℚ {ζ}
  have hKζ_fin : FiniteDimensional ℚ Kζ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  have hKζ_open : IsOpen (Kζ.fixingSubgroup : Set (Qbar ≃ₐ[ℚ] Qbar)) :=
    (InfiniteGalois.isOpen_iff_finite Kζ).mpr hKζ_fin
  have hinter_open : IsOpen (((f.ker.map U.subtype) ⊓ Kζ.fixingSubgroup :
      Subgroup (Qbar ≃ₐ[ℚ] Qbar)) : Set (Qbar ≃ₐ[ℚ] Qbar)) := hker.inter hKζ_open
  obtain ⟨R, hR⟩ := open_normal_sub hinter_open
  have hR_ker : (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) ≤ f.ker.map U.subtype := hR.trans inf_le_left
  have hR_ζ : (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) ≤ Kζ.fixingSubgroup := hR.trans inf_le_right
  have hR_U : (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) ≤ (U : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) :=
    hR_ker.trans (Subgroup.map_subtype_le _)
  let E : IntermediateField ℚ Qbar := IntermediateField.fixedField (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar))
  have hR_fix : E.fixingSubgroup = (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨R.toSubgroup, R.toOpenSubgroup.isClosed⟩
  have hE_fin : FiniteDimensional ℚ E :=
    (InfiniteGalois.isOpen_iff_finite E).mp (hR_fix.symm ▸ R.isOpen)
  have hE_gal : IsGalois ℚ E :=
    (InfiniteGalois.normal_iff_isGalois E).mp (hR_fix.symm ▸ R.isNormal')
  have : NumberField E := { to_charZero := inferInstance, to_finiteDimensional := hE_fin }
  let res : (Qbar ≃ₐ[ℚ] Qbar) →* (E ≃ₐ[ℚ] E) := AlgEquiv.restrictNormalHom E
  have hres_ker : res.ker = (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) :=
    E.restrictNormalHom_ker.trans hR_fix
  have res_one {r : Qbar ≃ₐ[ℚ] Qbar} (hr : r ∈ (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar))) : res r = 1 :=
    MonoidHom.mem_ker.mp (hres_ker.symm ▸ hr)
  have hres_apply : ∀ (g : Qbar ≃ₐ[ℚ] Qbar) (x : E), ((res g x : E) : Qbar) = g (x : Qbar) :=
    fun g x => AlgEquiv.restrictNormalHom_apply E g x
  have hζE_mem : ζ ∈ E := by
    rw [IntermediateField.mem_fixedField_iff]
    intro r hr
    exact (IntermediateField.mem_fixingSubgroup_iff Kζ r).mp (hR_ζ hr) ζ
      (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  let ζE : E := ⟨ζ, hζE_mem⟩
  let : Fintype q.ker := Fintype.ofFinite _
  let Δ : Subgroup (E ≃ₐ[ℚ] E) := (U : Subgroup (Qbar ≃ₐ[ℚ] Qbar)).map res
  have hf_eq_of_res {u₁ u₂ : U} (heq : res u₁.1 = res u₂.1) : f u₁ = f u₂ := by
    have hmem : u₁.1⁻¹ * u₂.1 ∈ (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) := by
      rw [← hres_ker, MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
    obtain ⟨w, hw, hweq⟩ := hR_ker hmem
    have hwu : w = u₁⁻¹ * u₂ := Subtype.ext hweq
    have hker' : u₁⁻¹ * u₂ ∈ f.ker := hwu ▸ hw
    rw [MonoidHom.mem_ker, map_mul, map_inv] at hker'
    exact inv_mul_eq_one.mp hker'
  have hex_lift (h : Δ) : ∃ u : U, res u.1 = h.1 := by
    obtain ⟨g, hg, heq⟩ := h.2
    exact ⟨⟨g, hg⟩, heq⟩
  let fbarFun (h : Δ) : H := f (hex_lift h).choose
  have hfbar_res (u : U) : fbarFun ⟨res u.1, Subgroup.mem_map_of_mem res u.2⟩ = f u :=
    hf_eq_of_res (hex_lift ⟨res u.1, Subgroup.mem_map_of_mem res u.2⟩).choose_spec
  let fbar : Δ →* H :=
    { toFun := fbarFun
      map_one' := by
        have h := hfbar_res 1
        simpa using h.trans (map_one f)
      map_mul' := fun h₁ h₂ => by
        obtain ⟨u₁, hu₁⟩ := hex_lift h₁
        obtain ⟨u₂, hu₂⟩ := hex_lift h₂
        have h1 : h₁ = ⟨res u₁.1, Subgroup.mem_map_of_mem res u₁.2⟩ := Subtype.ext hu₁.symm
        have h2 : h₂ = ⟨res u₂.1, Subgroup.mem_map_of_mem res u₂.2⟩ := Subtype.ext hu₂.symm
        have h12 : h₁ * h₂ = ⟨res (u₁ * u₂).1, Subgroup.mem_map_of_mem res (u₁ * u₂).2⟩ := by
          apply Subtype.ext
          simp [hu₁, hu₂, map_mul]
        rw [h12, h1, h2, hfbar_res, hfbar_res, hfbar_res, map_mul] }
  obtain ⟨a, ha_eq, ha_ne, ha_npow⟩ := exists_indep_elements (E := E) (I := q.ker)
  let aQ (i : q.ker) (h : E ≃ₐ[ℚ] E) : Qbar := ((a i h : NumberField.RingOfIntegers E) : E)
  have haQ_ne (i : q.ker) (h : E ≃ₐ[ℚ] E) : aQ i h ≠ 0 := by
    intro h0
    have hE0 : ((a i h : NumberField.RingOfIntegers E) : E) = 0 := by
      exact Subtype.ext h0
    exact ha_ne i h (Subtype.ext hE0)
  have haQ_act (g : Qbar ≃ₐ[ℚ] Qbar) (i : q.ker) (h : E ≃ₐ[ℚ] E) :
      g (aQ i h) = aQ i (res g * h) := by
    change g (((a i h : NumberField.RingOfIntegers E) : E) : Qbar) = _
    rw [← hres_apply g ((a i h : NumberField.RingOfIntegers E) : E)]
    congr 1
    exact congrArg (fun z : NumberField.RingOfIntegers E => (z : E)) (ha_eq i h (res g))
  choose β hβ using fun (i : q.ker) (h : E ≃ₐ[ℚ] E) =>
    IsAlgClosed.exists_pow_nat_eq (aQ i h) hp.pos
  have hβ_ne (i : q.ker) (h : E ≃ₐ[ℚ] E) : β i h ≠ 0 := by
    intro h0
    have := hβ i h
    rw [h0, zero_pow hp.ne_zero] at this
    exact haQ_ne i h this.symm
  let ζh (h : E ≃ₐ[ℚ] E) : Qbar := (h ζE : Qbar)
  have hζh_act (g : Qbar ≃ₐ[ℚ] Qbar) (h : E ≃ₐ[ℚ] E) : g (ζh h) = ζh (res g * h) := by
    change g ((h ζE : E) : Qbar) = _
    rw [← hres_apply g (h ζE)]
    rfl
  have hζh_prim (h : E ≃ₐ[ℚ] E) : IsPrimitiveRoot (ζh h) p := by
    apply isPrimitiveRoot_of_prime hp
    · change ((h ζE : E) : Qbar) ^ p = 1
      rw [← IntermediateField.coe_pow, ← map_pow]
      have h1 : ζE ^ p = 1 := Subtype.ext hζ.pow_eq_one
      rw [h1, map_one]; rfl
    · intro h1
      have h2 : h ζE = 1 := Subtype.ext h1
      have h3 : ζE = 1 := h.injective (h2.trans (map_one h).symm)
      exact hζ.ne_one hp.one_lt (congrArg Subtype.val h3)
  have hratio_pow (g : Qbar ≃ₐ[ℚ] Qbar) (x : q.ker × (E ≃ₐ[ℚ] E)) :
      (g (β x.1 ((res g)⁻¹ * x.2)) / β x.1 x.2) ^ p = 1 := by
    rw [div_pow, ← map_pow, hβ, hβ, haQ_act, mul_inv_cancel_left, div_self (haQ_ne x.1 x.2)]
  choose c hc_spec hc_uniq using fun (g : Qbar ≃ₐ[ℚ] Qbar) (x : q.ker × (E ≃ₐ[ℚ] E)) =>
    exists_unique_zmod (hζh_prim x.2) (hratio_pow g x)
  have hc_eq (g : Qbar ≃ₐ[ℚ] Qbar) (x : q.ker × (E ≃ₐ[ℚ] E)) :
      g (β x.1 ((res g)⁻¹ * x.2)) = ζh x.2 ^ (c g x).val * β x.1 x.2 :=
    ((eq_div_iff (hβ_ne x.1 x.2)).mp (hc_spec g x)).symm
  have hc_one (x : q.ker × (E ≃ₐ[ℚ] E)) : c 1 x = 0 := by
    apply (hc_uniq 1 x 0 _).symm
    simp [div_self (hβ_ne x.1 x.2)]
  have hc_mul (g₁ g₂ : Qbar ≃ₐ[ℚ] Qbar) (x : q.ker × (E ≃ₐ[ℚ] E)) :
      c (g₁ * g₂) x = c g₁ x + c g₂ (x.1, (res g₁)⁻¹ * x.2) := by
    apply (hc_uniq (g₁ * g₂) x (c g₁ x + c g₂ (x.1, (res g₁)⁻¹ * x.2)) _).symm
    rw [eq_div_iff (hβ_ne x.1 x.2)]
    have hstep : (g₁ * g₂) (β x.1 ((res (g₁ * g₂))⁻¹ * x.2)) =
        g₁ (g₂ (β x.1 ((res g₂)⁻¹ * ((res g₁)⁻¹ * x.2)))) := by
      simp [map_mul, mul_assoc]
    rw [hstep, hc_eq g₂ (x.1, (res g₁)⁻¹ * x.2), map_mul, map_pow, hζh_act,
      mul_inv_cancel_left, hc_eq g₁ x, pow_val_add (hζh_prim x.2).pow_eq_one]
    ring
  have hc_R_mul {r₁ r₂ : Qbar ≃ₐ[ℚ] Qbar} (hr₁ : r₁ ∈ (R : Subgroup _))
      (hr₂ : r₂ ∈ (R : Subgroup _)) : c (r₁ * r₂) = c r₁ + c r₂ := by
    funext x
    have hres1 : res r₁ = 1 := res_one hr₁
    simpa [hres1] using hc_mul r₁ r₂ x
  have hc_R_pow {r : Qbar ≃ₐ[ℚ] Qbar} (hr : r ∈ (R : Subgroup _)) (n : ℕ) :
      c (r ^ n) = (n : ZMod p) • c r := by
    induction n with
    | zero =>
      funext x
      simp [hc_one]
    | succ k ih =>
      rw [pow_succ, hc_R_mul (R.pow_mem hr k) hr, ih]
      funext x
      simp [add_mul]
  let M : Submodule (ZMod p) (q.ker × (E ≃ₐ[ℚ] E) → ZMod p) :=
    { carrier := {v | ∃ r ∈ (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar)), c r = v}
      zero_mem' := ⟨1, one_mem _, funext hc_one⟩
      add_mem' := by
        rintro _ _ ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, rfl⟩
        exact ⟨r₁ * r₂, R.mul_mem hr₁ hr₂, hc_R_mul hr₁ hr₂⟩
      smul_mem' := by
        rintro k _ ⟨r, hr, rfl⟩
        refine ⟨r ^ k.val, R.pow_mem hr k.val, ?_⟩
        rw [hc_R_pow hr k.val]
        simp }
  -- A functional annihilating the image would give a forbidden p-th power in E.
  have hM_top : M = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφne, hMle⟩ := Submodule.exists_le_ker_of_lt_top M (lt_top_iff_ne_top.mpr hne)
    let bCoeff : q.ker × (E ≃ₐ[ℚ] E) → ZMod p := fun x => φ (Pi.single x 1)
    have hφ_eq (v : q.ker × (E ≃ₐ[ℚ] E) → ZMod p) :
        φ v = ∑ x : q.ker × (E ≃ₐ[ℚ] E), bCoeff x * v x := by
      have hv : v = ∑ x : q.ker × (E ≃ₐ[ℚ] E), v x • Pi.single x (1 : ZMod p) := by
        funext y
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hex_nz : ∃ x₀, bCoeff x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hφne
      ext v
      simp [hφ_eq, hall]
    obtain ⟨x₀, hx₀⟩ := hex_nz
    choose d hd_spec _ using fun h : E ≃ₐ[ℚ] E =>
      exists_unique_zmod hζ (hζh_prim h).pow_eq_one
    have hd_ne (h : E ≃ₐ[ℚ] E) : d h ≠ 0 := by
      intro h0
      have := hd_spec h
      rw [h0, ZMod.val_zero, pow_zero] at this
      exact (hζh_prim h).ne_one hp.one_lt this.symm
    -- Divide by the change of generator before normalizing one exponent to 1.
    let m' : q.ker × (E ≃ₐ[ℚ] E) → ZMod p := fun x => bCoeff x / d x.2
    have hm'_ne : m' x₀ ≠ 0 := div_ne_zero hx₀ (hd_ne x₀.2)
    let m : q.ker × (E ≃ₐ[ℚ] E) → ZMod p := fun x => (m' x₀)⁻¹ * m' x
    have hm_one : m x₀ = 1 := inv_mul_cancel₀ hm'_ne
    have hm_orth (r : Qbar ≃ₐ[ℚ] Qbar) (hr : r ∈ (R : Subgroup _)) :
        ∑ x : q.ker × (E ≃ₐ[ℚ] E), m x * d x.2 * c r x = 0 := by
      have h0 : φ (c r) = 0 := hMle ⟨r, hr, rfl⟩
      rw [hφ_eq] at h0
      have hterm (x : q.ker × (E ≃ₐ[ℚ] E)) :
          m x * d x.2 * c r x = (m' x₀)⁻¹ * (bCoeff x * c r x) := by
        dsimp [m, m']
        rw [mul_assoc _ _ (d x.2), div_mul_cancel₀ _ (hd_ne x.2), mul_assoc]
      simp_rw [hterm, ← Finset.mul_sum, h0, mul_zero]
    let y : Qbar := ∏ x : q.ker × (E ≃ₐ[ℚ] E), (β x.1 x.2) ^ (m x).val
    have hy_in_E : y ∈ E := by
      rw [IntermediateField.mem_fixedField_iff]
      intro r hr
      have hresr : res r = 1 := res_one hr
      have hrβ (x : q.ker × (E ≃ₐ[ℚ] E)) :
          r (β x.1 x.2) = ζ ^ (d x.2 * c r x).val * β x.1 x.2 := by
        have h1 := hc_eq r x
        rw [hresr, inv_one, one_mul] at h1
        rw [h1, ← hd_spec x.2, pow_val_mul hζ.pow_eq_one]
      have hcalc : r y = (∏ x : q.ker × (E ≃ₐ[ℚ] E), ζ ^ (m x * d x.2 * c r x).val) * y := by
        dsimp [y]
        rw [map_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun x _ => ?_
        rw [map_pow, hrβ x, mul_pow, pow_val_mul hζ.pow_eq_one]
        rw [mul_comm _ (m x), ← mul_assoc]
      rw [hcalc, pow_val_sum hζ.pow_eq_one, hm_orth r hr, ZMod.val_zero, pow_zero, one_mul]
    let yE : E := ⟨y, hy_in_E⟩
    have hyE_pow : yE ^ p = ∏ x : q.ker × (E ≃ₐ[ℚ] E),
        ((a x.1 x.2 : NumberField.RingOfIntegers E) : E) ^ (m x).val := by
      apply Subtype.ext
      simp only [IntermediateField.coe_pow, IntermediateField.coe_prod]
      change y ^ p = ∏ x : q.ker × (E ≃ₐ[ℚ] E), aQ x.1 x.2 ^ (m x).val
      dsimp [y]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [← pow_mul, mul_comm, pow_mul, hβ]
    exact ha_npow hp.two_le (fun x => (m x).val) x₀ (by rw [hm_one, ZMod.val_one]) yE hyE_pow
  have hc_surj : ∀ v : q.ker × (E ≃ₐ[ℚ] E) → ZMod p,
      ∃ r ∈ (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar)), c r = v := fun v => by
    have hv : v ∈ M := hM_top.symm ▸ Submodule.mem_top
    exact hv
  let : CommGroup q.ker := { toGroup := inferInstance, mul_comm := hcomm }
  -- Project the regular family onto the kernel using conjugation by the section.
  let conjGen (x : q.ker × (E ≃ₐ[ℚ] E)) : q.ker :=
    if hh : x.2 ∈ Δ then
      ⟨s (fbar ⟨x.2, hh⟩) * (x.1 : T) * (s (fbar ⟨x.2, hh⟩))⁻¹,
        (MonoidHom.normal_ker q).conj_mem _ x.1.2 _⟩
    else 1
  let lam (v : q.ker × (E ≃ₐ[ℚ] E) → ZMod p) : q.ker :=
    ∏ x : q.ker × (E ≃ₐ[ℚ] E), conjGen x ^ (v x).val
  have hlam_add (v w : q.ker × (E ≃ₐ[ℚ] E) → ZMod p) :
      lam (v + w) = lam v * lam w := by
    dsimp [lam]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    exact pow_val_add (hpow (conjGen x)) (v x) (w x)
  have hlam_zero : lam 0 = 1 := by
    simp [lam]
  have hlam_equivar (u : U) (v : q.ker × (E ≃ₐ[ℚ] E) → ZMod p) :
      (lam (fun x => v (x.1, (res u.1)⁻¹ * x.2)) : T) =
        s (f u) * (lam v : T) * (s (f u))⁻¹ := by
    let eShift : q.ker × (E ≃ₐ[ℚ] E) ≃ q.ker × (E ≃ₐ[ℚ] E) :=
      Equiv.prodCongr (Equiv.refl q.ker) (Equiv.mulLeft (res u.1))
    have hreindex : lam (fun x => v (x.1, (res u.1)⁻¹ * x.2)) =
        ∏ x : q.ker × (E ≃ₐ[ℚ] E), conjGen (x.1, res u.1 * x.2) ^ (v x).val := by
      dsimp [lam]
      symm
      exact Fintype.prod_equiv eShift _ _ fun ⟨i,h⟩ => by simp [eShift]
    have hconj_eq (x : q.ker × (E ≃ₐ[ℚ] E)) :
        (conjGen (x.1, res u.1 * x.2) : T) = s (f u) * (conjGen x : T) * (s (f u))⁻¹ := by
      have huΔ : res u.1 ∈ Δ := Subgroup.mem_map_of_mem res u.2
      have hiff : res u.1 * x.2 ∈ Δ ↔ x.2 ∈ Δ := Δ.mul_mem_cancel_left huΔ
      by_cases hx : x.2 ∈ Δ
      · have hux : res u.1 * x.2 ∈ Δ := hiff.mpr hx
        simp only [conjGen, hux, hx, ↓reduceDIte]
        have hfprod : fbar ⟨res u.1 * x.2, hux⟩ = f u * fbar ⟨x.2, hx⟩ := by
          have : (⟨res u.1 * x.2, hux⟩ : Δ) = ⟨res u.1, huΔ⟩ * ⟨x.2, hx⟩ := rfl
          rw [this, map_mul, show fbar ⟨res u.1, huΔ⟩ = f u from hfbar_res u]
        rw [hfprod, map_mul]
        group
      · have hux : res u.1 * x.2 ∉ Δ := mt hiff.mp hx
        simp [conjGen, hux, hx]
    rw [hreindex]
    rw [← MulAut.conjNormal_apply (s (f u)) (lam v)]
    apply congrArg (fun z : q.ker => (z : T))
    unfold lam
    rw [map_prod]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_pow]
    exact congrArg (fun z : q.ker => z ^ (v x).val) (Subtype.ext (hconj_eq x))
  have hlam_surj (z : q.ker) : ∃ v, lam v = z := by
    refine ⟨Pi.single (z, (1 : E ≃ₐ[ℚ] E)) (1 : ZMod p), ?_⟩
    dsimp [lam]
    rw [Finset.prod_eq_single (z, (1 : E ≃ₐ[ℚ] E))]
    · rw [Pi.single_eq_same, ZMod.val_one, pow_one]
      apply Subtype.ext
      have h1 : fbar ⟨1, one_mem Δ⟩ = 1 := map_one fbar
      simp [conjGen, one_mem Δ, h1]
    · intro x _ hx
      rw [Pi.single_eq_of_ne hx, ZMod.val_zero, pow_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  let ψ : U →* T :=
    { toFun := fun u => (lam (c u.1) : T) * s (f u)
      map_one' := by
        have h1 : c (1 : Qbar ≃ₐ[ℚ] Qbar) = 0 := funext hc_one
        simp [h1, hlam_zero]
      map_mul' := fun u₁ u₂ => by
        have hcm : c (u₁.1 * u₂.1) = c u₁.1 + fun x => c u₂.1 (x.1, (res u₁.1)⁻¹ * x.2) :=
          funext (hc_mul u₁.1 u₂.1)
        change (lam (c (u₁.1 * u₂.1)) : T) * s (f (u₁ * u₂)) = _
        rw [hcm, hlam_add, Subgroup.coe_mul, hlam_equivar u₁ (c u₂.1), map_mul, map_mul]
        group }
  have hproj (u : U) : q (ψ u) = f u := by
    change q ((lam (c u.1) : T) * s (f u)) = f u
    rw [map_mul, MonoidHom.mem_ker.mp (lam (c u.1)).2, hqs, one_mul]
  refine ⟨ψ, ?_, ?_, hproj⟩
  · intro t
    obtain ⟨u, hu⟩ := hf (q t)
    have hz : t * (ψ u)⁻¹ ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv]
      have : q (ψ u) = q t := (hproj u).trans hu
      rw [this, mul_inv_cancel]
    obtain ⟨v, hv⟩ := hlam_surj ⟨t * (ψ u)⁻¹, hz⟩
    obtain ⟨r, hr, hcr⟩ := hc_surj v
    let rU : U := ⟨r, hR_U hr⟩
    have hfrU : f rU = 1 := by
      obtain ⟨w, hw, hweq⟩ := hR_ker hr
      have : w = rU := Subtype.ext hweq
      exact this ▸ hw
    refine ⟨rU * u, ?_⟩
    rw [map_mul]
    have hψr : ψ rU = t * (ψ u)⁻¹ := by
      change (lam (c r) : T) * s (f rU) = _
      rw [hcr, hv, hfrU, map_one, mul_one]
    rw [hψr, inv_mul_cancel_right]
  · let Kopen : Subgroup (Qbar ≃ₐ[ℚ] Qbar) :=
      (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) ⊓
        ⨅ x : q.ker × (E ≃ₐ[ℚ] E), (IntermediateField.adjoin ℚ {β x.1 x.2}).fixingSubgroup
    have hKopen_open : IsOpen (Kopen : Set (Qbar ≃ₐ[ℚ] Qbar)) := by
      have hfin : IsOpen (⋂ x : q.ker × (E ≃ₐ[ℚ] E),
          ((IntermediateField.adjoin ℚ {β x.1 x.2}).fixingSubgroup : Set (Qbar ≃ₐ[ℚ] Qbar))) :=
        isOpen_iInter_of_finite fun x =>
          (InfiniteGalois.isOpen_iff_finite _).mpr
            (IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (β x.1 x.2)))
      have hcoe : (Kopen : Set (Qbar ≃ₐ[ℚ] Qbar)) =
          (R : Set (Qbar ≃ₐ[ℚ] Qbar)) ∩ ⋂ x : q.ker × (E ≃ₐ[ℚ] E),
            ((IntermediateField.adjoin ℚ {β x.1 x.2}).fixingSubgroup : Set (Qbar ≃ₐ[ℚ] Qbar)) := by
        ext g
        simp only [Kopen, SetLike.mem_coe, Subgroup.mem_inf, Subgroup.mem_iInf,
          Set.mem_inter_iff, Set.mem_iInter]
        rfl
      rw [hcoe]
      exact R.isOpen.inter hfin
    refine Subgroup.isOpen_mono ?_ hKopen_open
    intro g hg
    have hgR : g ∈ (R : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) := hg.1
    have hgU : g ∈ U := hR_U hgR
    refine ⟨⟨g, hgU⟩, ?_, rfl⟩
    change ψ ⟨g, hgU⟩ = 1
    have hfg : f ⟨g, hgU⟩ = 1 := by
      obtain ⟨w, hw, hweq⟩ := hR_ker hgR
      have : w = ⟨g, hgU⟩ := Subtype.ext hweq
      exact this ▸ hw
    have hcg : c g = 0 := by
      funext x
      apply (hc_uniq g x 0 _).symm
      have hresg : res g = 1 := res_one hgR
      have hfix : g (β x.1 x.2) = β x.1 x.2 :=
        (IntermediateField.mem_fixingSubgroup_iff _ g).mp (Subgroup.mem_iInf.mp hg.2 x)
          (β x.1 x.2) (IntermediateField.mem_adjoin_simple_self ℚ (β x.1 x.2))
      simp [hresg, hfix, div_self (hβ_ne x.1 x.2)]
    change (lam (c g) : T) * s (f ⟨g, hgU⟩) = 1
    rw [hcg, hlam_zero, hfg, map_one, Subgroup.coe_one, mul_one]

private abbrev W3 (H : Type) [Group H] := (Bool → Three) ≀ᵣ H

private instance finite_wreath {D H : Type} [Group D] [Group H] [Finite D] [Finite H] :
    Finite (D ≀ᵣ H) :=
  (RegularWreathProduct.equivProd D H).symm.finite_iff.mp inferInstance

theorem realize_double_wreath (U : OpenSubgroup (Qbar ≃ₐ[ℚ] Qbar))
    {H : Type} [Group H] [Finite H]
    (f : U →* H) (hf : Surjective f)
    (hker : IsOpen ((f.ker.map U.subtype : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) : Set (Qbar ≃ₐ[ℚ] Qbar))) :
    ∃ π : U →* Wr.W Bool H, Surjective π ∧
      IsOpen ((π.ker.map U.subtype : Subgroup (Qbar ≃ₐ[ℚ] Qbar)) : Set (Qbar ≃ₐ[ℚ] Qbar)) ∧
      ∀ u, Wr.topMap (π u) = f u := by
  let q₁ : W3 H →* H := RegularWreathProduct.rightHom
  let s₁ : H →* W3 H := RegularWreathProduct.inl
  have hq₁s₁ : ∀ h : H, q₁ (s₁ h) = h := fun _ => rfl
  have hcomm₁ : ∀ x y : q₁.ker, x * y = y * x := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    apply Subtype.ext
    apply RegularWreathProduct.ext
    · funext i k
      change x.left i k * y.left (x.right⁻¹ * i) k = y.left i k * x.left (y.right⁻¹ * i) k
      rw [show x.right = 1 from hx, show y.right = 1 from hy, inv_one, one_mul, mul_comm]
    · change x.right * y.right = y.right * x.right
      rw [show x.right = 1 from hx, show y.right = 1 from hy]
  have hpow₁ : ∀ x : q₁.ker, x ^ 3 = 1 := by
    rintro ⟨x, hx⟩
    apply Subtype.ext
    have hr : x.right = 1 := hx
    have hmul (n : ℕ) : (x ^ n).right = 1 ∧ ∀ i k, (x ^ n).left i k = (x.left i k) ^ n := by
      induction n with
      | zero => exact ⟨rfl, fun _ _ => rfl⟩
      | succ n ih =>
        refine ⟨by simp [pow_succ, ih.1, hr], fun i k => ?_⟩
        change (x ^ n).left i k * x.left ((x ^ n).right⁻¹ * i) k = _
        rw [ih.1, inv_one, one_mul, ih.2, pow_succ]
    apply RegularWreathProduct.ext
    · funext i k
      change (x ^ 3).left i k = 1
      rw [(hmul 3).2 i k]
      exact Aff.three_cube (x.left i k)
    · exact (hmul 3).1
  obtain ⟨ψ₁, hψ₁_surj, hψ₁_open, hψ₁_proj⟩ :=
    split_lift U f hf hker q₁ s₁ hq₁s₁ Nat.prime_three hcomm₁ hpow₁
  let q₂ : Wr.W Bool H →* W3 H :=
    { toFun := fun w => ⟨fun i k => Aff.pr (w.left i k), w.right⟩
      map_one' := rfl
      map_mul' := fun x y => by
        apply RegularWreathProduct.ext
        · funext i k
          simp [RegularWreathProduct.mul_left, map_mul]
        · rfl }
  let s₂ : W3 H →* Wr.W Bool H :=
    { toFun := fun w => ⟨fun i k => Aff.sec (w.left i k), w.right⟩
      map_one' := by
        apply RegularWreathProduct.ext
        · funext i k; rfl
        · rfl
      map_mul' := fun x y => by
        apply RegularWreathProduct.ext
        · funext i k
          simp [RegularWreathProduct.mul_left, map_mul]
        · rfl }
  have hq₂s₂ : ∀ w : W3 H, q₂ (s₂ w) = w := fun w => by
    apply RegularWreathProduct.ext
    · funext i k; rfl
    · rfl
  have hcomm₂ : ∀ x y : q₂.ker, x * y = y * x := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hxr : x.right = 1 := congrArg RegularWreathProduct.right hx
    have hyr : y.right = 1 := congrArg RegularWreathProduct.right hy
    have hxl (i : H) (k : Bool) : (x.left i k).r = 1 :=
      congrFun (congrFun (congrArg RegularWreathProduct.left hx) i) k
    have hyl (i : H) (k : Bool) : (y.left i k).r = 1 :=
      congrFun (congrFun (congrArg RegularWreathProduct.left hy) i) k
    apply Subtype.ext
    apply RegularWreathProduct.ext
    · funext i k
      change x.left i k * y.left (x.right⁻¹ * i) k = y.left i k * x.left (y.right⁻¹ * i) k
      rw [hxr, hyr, inv_one, one_mul]
      exact Aff.v_comm _ _ (hxl i k) (hyl i k)
    · change x.right * y.right = y.right * x.right
      rw [hxr, hyr]
  have hpow₂ : ∀ x : q₂.ker, x ^ 2 = 1 := by
    rintro ⟨x, hx⟩
    have hxr : x.right = 1 := congrArg RegularWreathProduct.right hx
    have hxl (i : H) (k : Bool) : (x.left i k).r = 1 :=
      congrFun (congrFun (congrArg RegularWreathProduct.left hx) i) k
    apply Subtype.ext
    apply RegularWreathProduct.ext
    · funext i k
      change (x ^ 2).left i k = 1
      rw [sq]
      change x.left i k * x.left (x.right⁻¹ * i) k = 1
      rw [hxr, inv_one, one_mul, ← sq]
      exact Aff.v_sq _ (hxl i k)
    · change (x ^ 2).right = 1
      simp [sq, hxr]
  obtain ⟨π, hπ_surj, hπ_open, hπ_proj⟩ :=
    split_lift U ψ₁ hψ₁_surj hψ₁_open q₂ s₂ hq₂s₂ Nat.prime_two hcomm₂ hpow₂
  refine ⟨π, hπ_surj, hπ_open, fun u => ?_⟩
  change q₁ (q₂ (π u)) = f u
  rw [hπ_proj u, hψ₁_proj u]

end Lift

/-! ## From the finite tests to the poset of fields -/

section Main

open OMA.S_mo_327847 InfiniteGalois

local instance : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
local instance : IsGalois ℚ Qbar :=
  { to_isSeparable := inferInstance, to_normal := inferInstance }

private def nfEquivOpen : NumberFields ≃o (OpenSubgroup (Qbar ≃ₐ[ℚ] Qbar))ᵒᵈ where
  toFun K := OrderDual.toDual ⟨K.val.fixingSubgroup, (isOpen_iff_finite K.val).mpr K.property⟩
  invFun U :=
    ⟨IntermediateField.fixedField ((OrderDual.ofDual U : OpenSubgroup _) : Subgroup _),
      (isOpen_iff_finite _).mp (by
        rw [fixingSubgroup_fixedField ⟨(OrderDual.ofDual U).toSubgroup, (OrderDual.ofDual U).isClosed⟩]
        exact (OrderDual.ofDual U).isOpen)⟩
  left_inv K := Subtype.ext (fixedField_fixingSubgroup K.val)
  right_inv U := by
    apply OrderDual.ofDual_inj.mp
    apply OpenSubgroup.toSubgroup_injective
    exact fixingSubgroup_fixedField ⟨(OrderDual.ofDual U).toSubgroup, (OrderDual.ofDual U).isClosed⟩
  map_rel_iff' {K L} := by
    change ((L.val.fixingSubgroup : Subgroup _) ≤ K.val.fixingSubgroup) ↔ K.val ≤ L.val
    exact (IntermediateFieldEquivClosedSubgroup (k := ℚ) (K := Qbar)).map_rel_iff'

private def openIso (φ : NumberFields ≃o NumberFields) :
    OpenSubgroup (Qbar ≃ₐ[ℚ] Qbar) ≃o OpenSubgroup (Qbar ≃ₐ[ℚ] Qbar) :=
  OrderIso.dual (nfEquivOpen.symm.trans (φ.trans nfEquivOpen))

private theorem openIso_fixing (φ : NumberFields ≃o NumberFields) (K : NumberFields) :
    ((openIso φ ⟨K.val.fixingSubgroup, (isOpen_iff_finite K.val).mpr K.property⟩ :
      OpenSubgroup _) : Subgroup _) = (φ K).val.fixingSubgroup := by
  change (OrderDual.ofDual (nfEquivOpen (φ (nfEquivOpen.symm (nfEquivOpen K))))).toSubgroup = _
  rw [nfEquivOpen.symm_apply_apply]
  rfl

private theorem openIso_symm (φ : NumberFields ≃o NumberFields) :
    (openIso φ).symm = openIso φ.symm := by
  ext U g
  rfl

private theorem openIso_top (φ : NumberFields ≃o NumberFields) :
    openIso φ ⊤ = ⊤ :=
  le_antisymm le_top ((openIso φ).symm_apply_le.mp le_top)

private theorem mem_sup_of_le_normalizer {G : Type} [Group G] {X K : Subgroup G}
    (h : X ≤ normalizer (K : Set G)) {g : G} (hg : g ∈ X ⊔ K) :
    ∃ x ∈ X, ∃ k ∈ K, x * k = g := by
  let S : Subgroup G :=
    { carrier := {g | ∃ x ∈ X, ∃ k ∈ K, x * k = g}
      one_mem' := ⟨1, one_mem X, 1, one_mem K, one_mul 1⟩
      mul_mem' := by
        rintro _ _ ⟨x₁, hx₁, k₁, hk₁, rfl⟩ ⟨x₂, hx₂, k₂, hk₂, rfl⟩
        have hconj : x₂⁻¹ * k₁ * x₂ ∈ K := by
          have := (le_normalizer_iff.mp h) x₂⁻¹ (inv_mem hx₂) k₁ hk₁
          simpa [inv_inv] using this
        refine ⟨x₁ * x₂, mul_mem hx₁ hx₂, (x₂⁻¹ * k₁ * x₂) * k₂, mul_mem hconj hk₂, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨x, hx, k, hk, rfl⟩
        have hconj : x * k⁻¹ * x⁻¹ ∈ K := (le_normalizer_iff.mp h) x hx k⁻¹ (inv_mem hk)
        refine ⟨x⁻¹, inv_mem hx, x * k⁻¹ * x⁻¹, hconj, ?_⟩
        group }
  have hle : X ⊔ K ≤ S := sup_le (fun x hx => ⟨x, hx, 1, one_mem K, mul_one x⟩)
    (fun k hk => ⟨1, one_mem X, k, hk, one_mul k⟩)
  exact hle hg

private theorem modular_of_le_normalizer {G : Type} [Group G] {U K : Subgroup G}
    (hnorm : U ≤ normalizer (K : Set G)) :
    (∀ X Z : Subgroup G, X ≤ Z → Z ≤ U → (X ⊔ K) ⊓ Z = X ⊔ (K ⊓ Z)) ∧
    (∀ Y Z : Subgroup G, Y ≤ U → Z ≤ U → K ≤ Z → (Y ⊔ K) ⊓ Z = (Y ⊓ Z) ⊔ K) := by
  constructor
  · intro X Z hXZ hZU
    apply le_antisymm
    · intro g ⟨hg1, hg2⟩
      obtain ⟨x, hx, k, hk, rfl⟩ := mem_sup_of_le_normalizer (hXZ.trans (hZU.trans hnorm)) hg1
      have hkZ : k ∈ Z := by
        have := Z.mul_mem (Z.inv_mem (hXZ hx)) hg2
        simpa using this
      exact mul_mem_sup hx ⟨hk, hkZ⟩
    · exact le_inf (sup_le le_sup_left (inf_le_left.trans le_sup_right)) (sup_le hXZ inf_le_right)
  · intro Y Z hYU hZU hKZ
    apply le_antisymm
    · intro g ⟨hg1, hg2⟩
      obtain ⟨y, hy, k, hk, rfl⟩ := mem_sup_of_le_normalizer (hYU.trans hnorm) hg1
      have hyZ : y ∈ Z := by
        have := Z.mul_mem hg2 (Z.inv_mem (hKZ hk))
        simpa using this
      exact mul_mem_sup ⟨hy, hyZ⟩ hk
    · exact le_inf (sup_le (inf_le_left.trans le_sup_left) le_sup_right) (sup_le inf_le_right hKZ)

private abbrev AbsGal := Qbar ≃ₐ[ℚ] Qbar

private theorem finite_quotient_of_open (U N : OpenSubgroup AbsGal) :
    Finite (U ⧸ N.toSubgroup.subgroupOf U.toSubgroup) := by
  have : N.toSubgroup.FiniteIndex := N.finiteIndex_of_finite_quotient
  exact Subgroup.finiteIndex_iff_finite_quotient.mp
    (Subgroup.instFiniteIndex_subgroupOf N.toSubgroup U.toSubgroup)

/-- The whole interval from the kernel to U, viewed inside the open subgroups. -/
private theorem quotient_segment {U K : OpenSubgroup AbsGal} (hKU : K ≤ U)
    {W : Type} [Group W] (π : U →* W) (hπ : Surjective π)
    (hk : π.ker = K.toSubgroup.subgroupOf U.toSubgroup) :
    ∃ d : Seg (Subgroup W) (OpenSubgroup AbsGal),
      d ⊥ = K ∧ d ⊤ = U ∧ ∀ A, (d A).toSubgroup = (A.comap π).map U.subtype := by
  have hker : π.ker.map U.subtype = K.toSubgroup := by
    rw [hk, Subgroup.map_subgroupOf_eq_of_le (show K.toSubgroup ≤ U.toSubgroup from hKU)]
  have hlow (A : Subgroup W) : K.toSubgroup ≤ (A.comap π).map U.subtype :=
    hker ▸ Subgroup.map_mono (f := U.subtype) (MonoidHom.ker_le_comap π A)
  let pull (A : Subgroup W) : OpenSubgroup AbsGal :=
    ⟨(A.comap π).map U.subtype, Subgroup.isOpen_mono (hlow A) K.isOpen⟩
  refine ⟨⟨pull, ?_, ?_⟩, OpenSubgroup.toSubgroup_injective hker, ?_, fun _ => rfl⟩
  · intro A B
    change (A.comap π).map U.subtype ≤ (B.comap π).map U.subtype ↔ A ≤ B
    rw [Subgroup.map_le_map_iff_of_injective U.subtype_injective,
      Subgroup.comap_le_comap_of_surjective hπ]
  · intro A B Z hAZ hZB
    have hKZ : K.toSubgroup ≤ Z.toSubgroup := (hlow A).trans hAZ
    have hZU : Z.toSubgroup ≤ U.toSubgroup :=
      le_trans hZB (Subgroup.map_subtype_le (B.comap π))
    have h : π.ker ≤ Z.toSubgroup.subgroupOf U.toSubgroup := by
      rw [hk]
      exact fun _ hx => hKZ hx
    refine ⟨(Z.toSubgroup.subgroupOf U.toSubgroup).map π, OpenSubgroup.toSubgroup_injective ?_⟩
    change (((Z.toSubgroup.subgroupOf U.toSubgroup).map π).comap π).map U.subtype = Z.toSubgroup
    rw [Subgroup.comap_map_eq_self h, Subgroup.map_subgroupOf_eq_of_le hZU]
  · apply OpenSubgroup.toSubgroup_injective
    change ((⊤ : Subgroup W).comap π).map U.subtype = U.toSubgroup
    rw [Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

/- Normality can be detected in a larger finite interval by the modular chain test. -/
set_option maxHeartbeats 800000 in
private theorem normal_of_rigid_quotient (φ : NumberFields ≃o NumberFields)
    {U K : OpenSubgroup AbsGal} (hKU : K ≤ U)
    {W : Type} [Group W] (hw : Rigid W)
    (π : U →* W) (hπ_surj : Surjective π)
    (hπ_ker : π.ker = K.toSubgroup.subgroupOf U.toSubgroup) :
    (openIso φ U).toSubgroup ≤ normalizer ((openIso φ K).toSubgroup : Set AbsGal) := by
  let F := openIso φ
  let V := F U
  let M := F K
  have hMV : M ≤ V := F.monotone hKU
  obtain ⟨C, hCM⟩ := open_normal_sub M.isOpen
  have hCV : C.toOpenSubgroup ≤ V := hCM.trans hMV
  let CV := C.toSubgroup.subgroupOf V.toSubgroup
  have : CV.Normal := Subgroup.normal_subgroupOf_of_le_normalizer
    (by rw [normalizer_eq_top_iff.mpr C.isNormal']; exact le_top)
  let P := V ⧸ CV
  have : Finite P := finite_quotient_of_open V C.toOpenSubgroup
  let q : V →* P := QuotientGroup.mk' CV
  obtain ⟨d, db, dt, _⟩ := quotient_segment hKU π hπ_surj hπ_ker
  obtain ⟨l, lb, lt, lmap⟩ := quotient_segment hCV q (QuotientGroup.mk'_surjective CV)
    (QuotientGroup.ker_mk' CV)
  obtain ⟨e, he⟩ := l.factor (d.post F)
    (by change l ⊥ ≤ F (d ⊥); rw [lb, db]; exact hCM)
    (by change F (d ⊤) ≤ l ⊤; rw [dt, lt])
  have ht : e ⊤ = ⊤ := by
    apply l.inj
    rw [he, lt]
    change F (d ⊤) = V
    rw [dt]
  have hb : l (e ⊥) = M := by
    rw [he]
    change F (d ⊥) = M
    rw [db]
  have hnorm : U.toSubgroup ≤ normalizer (K.toSubgroup : Set AbsGal) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer (show K.toSubgroup ≤ U.toSubgroup from hKU)).mp
      (hπ_ker ▸ MonoidHom.normal_ker π)
  let j := l.post F.symm
  have hj : j (e ⊥) = K := by
    change F.symm (l (e ⊥)) = K
    rw [hb]
    exact F.symm_apply_apply K
  have hjU (Y : Subgroup P) : j Y ≤ U := by
    change F.symm (l Y) ≤ U
    exact F.symm_apply_le.mpr ((l.mono le_top).trans_eq lt)
  have hmod : Modular ⊥ (e ⊥) := by
    have h := modular_of_le_normalizer hnorm
    constructor
    · intro X Z _ hXZ
      apply j.inj
      simp only [j.inf, j.sup, hj]
      exact OpenSubgroup.toSubgroup_injective
        (h.1 (j X).toSubgroup (j Z).toSubgroup (j.mono hXZ) (hjU Z))
    · intro Y Z _ hKZ
      apply j.inj
      simp only [j.inf, j.sup, hj]
      have hz : K ≤ j Z := hj ▸ j.mono hKZ
      exact OpenSubgroup.toSubgroup_injective
        (h.2 (j Y).toSubgroup (j Z).toSubgroup (hjU Y) (hjU Z) hz)
  have hn := normal_segment hw e ht hmod
  have heq : (e ⊥).comap q = M.toSubgroup.subgroupOf V.toSubgroup := by
    rw [← Subgroup.comap_map_eq_self_of_injective V.subtype_injective ((e ⊥).comap q),
      ← lmap, hb]
    rfl
  apply (Subgroup.normal_subgroupOf_iff_le_normalizer
    (show M.toSubgroup ≤ V.toSubgroup from hMV)).mp
  rw [← heq]
  exact Subgroup.Normal.comap hn q

private def projSingle {H : Type} [Group H] (k : Bool) : Wr.W Bool H →* Wr.W Unit H where
  toFun w := ⟨fun i _ => w.left i k, w.right⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem projSingle_surj {H : Type} [Group H] (k : Bool) :
    Surjective (projSingle (H := H) k) := by
  intro w
  refine ⟨⟨fun i _ => w.left i (), w.right⟩, ?_⟩
  apply RegularWreathProduct.ext
  · funext i u; cases u; rfl
  · rfl

private theorem projSingle_ker_sup {H : Type} [Group H] :
    (projSingle (H := H) false).ker ⊔ (projSingle (H := H) true).ker = Wr.B := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · intro w hw; exact congrArg RegularWreathProduct.right hw
    · intro w hw; exact congrArg RegularWreathProduct.right hw
  · intro w hw
    let w₁ : Wr.W Bool H := ⟨fun i k => if k then w.left i true else 1, 1⟩
    let w₂ : Wr.W Bool H := ⟨fun i k => if k then 1 else w.left i false, 1⟩
    have hw₁ : w₁ ∈ (projSingle (H := H) false).ker := by
      rw [MonoidHom.mem_ker]
      apply RegularWreathProduct.ext
      · funext i _; rfl
      · rfl
    have hw₂ : w₂ ∈ (projSingle (H := H) true).ker := by
      rw [MonoidHom.mem_ker]
      apply RegularWreathProduct.ext
      · funext i _; rfl
      · rfl
    have heq : w₁ * w₂ = w := by
      apply RegularWreathProduct.ext
      · funext i k
        cases k <;> simp [w₁, w₂, RegularWreathProduct.mul_left]
      · simpa [w₁, w₂] using hw.symm
    rw [← heq]
    exact mul_mem_sup hw₁ hw₂

/-- The kernels of the two projections generate the original kernel.
Both smaller kernels pass the modular chain test. -/
private theorem openIso_normal (φ : NumberFields ≃o NumberFields)
    {U N : OpenSubgroup AbsGal} (hNU : N ≤ U)
    (hnorm : U.toSubgroup ≤ normalizer (N.toSubgroup : Set AbsGal)) :
    (openIso φ U).toSubgroup ≤ normalizer ((openIso φ N).toSubgroup : Set AbsGal) := by
  let NU := N.toSubgroup.subgroupOf U.toSubgroup
  have : NU.Normal := Subgroup.normal_subgroupOf_of_le_normalizer hnorm
  let H := U ⧸ NU
  have : Finite H := finite_quotient_of_open U N
  let f : U →* H := QuotientGroup.mk' NU
  have hf_ker : f.ker.map U.subtype = N.toSubgroup := by
    rw [show f.ker = NU from QuotientGroup.ker_mk' NU]
    exact Subgroup.map_subgroupOf_eq_of_le (show N.toSubgroup ≤ U.toSubgroup from hNU)
  obtain ⟨π, hπ_surj, hπ_open, hπ_proj⟩ :=
    realize_double_wreath U f (QuotientGroup.mk'_surjective NU) (hf_ker.symm ▸ N.isOpen)
  let D (k : Bool) := (projSingle (H := H) k).ker
  let K (k : Bool) : OpenSubgroup AbsGal :=
    ⟨((D k).comap π).map U.subtype,
      Subgroup.isOpen_mono (Subgroup.map_mono (MonoidHom.ker_le_comap π (D k))) hπ_open⟩
  have hnorm_k (k : Bool) :
      (openIso φ U).toSubgroup ≤ normalizer ((openIso φ (K k)).toSubgroup : Set AbsGal) := by
    have hk : K k ≤ U := Subgroup.map_subtype_le ((D k).comap π)
    apply normal_of_rigid_quotient φ hk Wr.rigid ((projSingle k).comp π)
      ((projSingle_surj k).comp hπ_surj)
    exact (Subgroup.comap_map_eq_self_of_injective U.subtype_injective ((D k).comap π)).symm
  have hsup : K false ⊔ K true = N := by
    apply OpenSubgroup.toSubgroup_injective
    change ((D false).comap π).map U.subtype ⊔ ((D true).comap π).map U.subtype = N.toSubgroup
    rw [← Subgroup.map_sup, Subgroup.comap_sup_eq π _ _ hπ_surj,
      show D false ⊔ D true = Wr.B from projSingle_ker_sup, ← hf_ker]
    have heq : Wr.B.comap π = f.ker := by
      ext u
      change Wr.topMap (π u) = 1 ↔ f u = 1
      rw [hπ_proj]
    rw [heq]
  rw [← hsup, (openIso φ).map_sup, OpenSubgroup.toSubgroup_sup]
  exact (le_inf (hnorm_k false) (hnorm_k true)).trans
    (Subgroup.normalizer_inf_normalizer_le_normalizer_sup _ _)

private def opNorm (N : OpenSubgroup AbsGal) : OpenSubgroup AbsGal :=
  ⟨normalizer (N.toSubgroup : Set AbsGal), Subgroup.isOpen_mono le_normalizer N.isOpen⟩

private theorem openIso_normalizer (φ : NumberFields ≃o NumberFields)
    (N : OpenSubgroup AbsGal) :
    (openIso φ (opNorm N)).toSubgroup = normalizer ((openIso φ N).toSubgroup : Set AbsGal) := by
  have h (ψ : NumberFields ≃o NumberFields) (A : OpenSubgroup AbsGal) :
      openIso ψ (opNorm A) ≤ opNorm (openIso ψ A) :=
    openIso_normal ψ (U := opNorm A) (N := A) le_normalizer le_rfl
  change (openIso φ (opNorm N)).toSubgroup = (opNorm (openIso φ N)).toSubgroup
  apply congrArg OpenSubgroup.toSubgroup
  refine le_antisymm (h φ N) ((openIso φ).symm_apply_le.mp ?_)
  have back := h φ.symm (openIso φ N)
  rwa [← openIso_symm, OrderIso.symm_apply_apply] at back

end Main

end Matching327847

set_option maxHeartbeats 900000 in
theorem OMA.solution : OMA.R_mo_327847_R2.H1 := by
  let : Algebra ℚ OMA.S_mo_327847.Qbar := AlgebraicClosure.instAlgebra ℚ
  let : IsGalois ℚ OMA.S_mo_327847.Qbar :=
    { to_isSeparable := inferInstance, to_normal := inferInstance }
  intro φ s
  let G := OMA.S_mo_327847.Qbar ≃ₐ[ℚ] OMA.S_mo_327847.Qbar
  let F := Matching327847.openIso φ
  let W : Subgroup G := ⨅ K ∈ s, K.val.fixingSubgroup
  have hW_open : IsOpen (W : Set G) := by
    have hcoe : (W : Set G) = ⋂ K ∈ s, (K.val.fixingSubgroup : Set G) := by
      ext g; simp [W]
    rw [hcoe]
    exact s.finite_toSet.isOpen_biInter fun K _ =>
      (InfiniteGalois.isOpen_iff_finite K.val).mpr K.property
  obtain ⟨N, hNW⟩ := Matching327847.open_normal_sub hW_open
  let H := G ⧸ (N : Subgroup G)
  have : (N : Subgroup G).FiniteIndex := N.toOpenSubgroup.finiteIndex_of_finite_quotient
  have : Finite H := (Subgroup.finiteIndex_iff_finite_quotient).mp inferInstance
  let q : G →* H := QuotientGroup.mk' (N : Subgroup G)
  have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective (N : Subgroup G)
  let topU : OpenSubgroup G := ⊤
  let fTop : topU →* H := q.comp topU.subtype
  have hfTop_surj : Function.Surjective fTop := fun h => by
    obtain ⟨g, rfl⟩ := hq_surj h
    exact ⟨⟨g, trivial⟩, rfl⟩
  have hfTop_ker : fTop.ker.map topU.subtype = (N : Subgroup G) := by
    ext g
    simp [fTop, topU, q]
    exact QuotientGroup.eq_one_iff (N := N.toSubgroup) g
  obtain ⟨πTop, hπTop_surj, hπTop_open, hπTop_proj⟩ :=
    Matching327847.realize_double_wreath topU fTop hfTop_surj (hfTop_ker.symm ▸ N.isOpen)
  let π : G →* Matching327847.Wr.W Bool H :=
    { toFun := fun g => πTop ⟨g, trivial⟩
      map_one' := map_one πTop
      map_mul' := fun g h => map_mul πTop ⟨g, trivial⟩ ⟨h, trivial⟩ }
  have hπ_surj : Function.Surjective π := fun w => by
    obtain ⟨⟨g, _⟩, hg⟩ := hπTop_surj w
    exact ⟨g, hg⟩
  have hπ_proj (g : G) : Matching327847.Wr.topMap (π g) = q g := hπTop_proj ⟨g, trivial⟩
  have hπ_ker_open : IsOpen (π.ker : Set G) := by
    have heq : π.ker = πTop.ker.map topU.subtype := by
      ext g
      simp [π, topU]
    rw [heq]
    exact hπTop_open
  let pull (D : Subgroup (Matching327847.Wr.W Bool H)) : OpenSubgroup G :=
    ⟨D.comap π, Subgroup.isOpen_mono (MonoidHom.ker_le_comap π D) hπ_ker_open⟩
  let e : Matching327847.Seg (Subgroup (Matching327847.Wr.W Bool H)) (Subgroup G) :=
    { f := fun D => (F (pull D) : Subgroup G)
      le := fun {A B} => by
        change (F (pull A) : Subgroup G) ≤ (F (pull B) : Subgroup G) ↔ A ≤ B
        rw [OpenSubgroup.toSubgroup_le, F.le_iff_le]
        exact Subgroup.comap_le_comap_of_surjective hπ_surj
      fill := fun {A _ Z} hAZ _ => by
        have hZopen : IsOpen (Z : Set G) := Subgroup.isOpen_mono hAZ (F (pull A)).isOpen
        let Zo : OpenSubgroup G := ⟨Z, hZopen⟩
        let Z' : OpenSubgroup G := F.symm Zo
        have hkerZ' : π.ker ≤ (Z' : Subgroup G) := by
          have h1 : pull A ≤ Z' := F.le_symm_apply.mpr hAZ
          exact (show π.ker ≤ (pull A : Subgroup G) from fun g hg => by
            change π g ∈ A; rw [MonoidHom.mem_ker.mp hg]; exact one_mem A).trans h1
        let D : Subgroup (Matching327847.Wr.W Bool H) := (Z' : Subgroup G).map π
        refine ⟨D, ?_⟩
        have hpullD : pull D = Z' := OpenSubgroup.toSubgroup_injective
          (Subgroup.comap_map_eq_self hkerZ')
        change (F (pull D) : Subgroup G) = Z
        rw [hpullD]
        exact congrArg OpenSubgroup.toSubgroup (F.apply_symm_apply Zo) }
  let n : Matching327847.Model (Matching327847.Wr.W Bool H) G :=
    { e := e
      top := by
        change (F (pull ⊤) : Subgroup G) = ⊤
        have htop : pull ⊤ = ⊤ := OpenSubgroup.toSubgroup_injective (Subgroup.comap_top π)
        rw [htop, Matching327847.openIso_top]
        rfl
      norm := fun D => by
        change (F (pull (Subgroup.normalizer (D : Set _))) : Subgroup G) =
          Subgroup.normalizer ((F (pull D) : Subgroup G) : Set G)
        have hcomap : pull (Subgroup.normalizer (D : Set _)) =
            ⟨Subgroup.normalizer ((pull D : Subgroup G) : Set G),
              Subgroup.isOpen_mono Subgroup.le_normalizer (pull D).isOpen⟩ :=
          OpenSubgroup.toSubgroup_injective (Subgroup.comap_normalizer_eq_of_surjective D hπ_surj)
        rw [hcomap]
        exact Matching327847.openIso_normalizer φ (pull D) }
  let a : G →* Equiv.Perm H :=
    { toFun := fun g => Equiv.mulLeft (q g)
      map_one' := by ext y; simp
      map_mul' := fun g₁ g₂ => by ext y; simp }
  let b : G →* Equiv.Perm H := Matching327847.Wr.b n false
  refine ⟨H, inferInstance, (1 : H), a, b, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨g, rfl⟩ := hq_surj y
    exact ⟨g, mul_one (q g)⟩
  · intro g h hgh
    have hqeq : q g = q h := by simpa [a] using hgh
    ext y
    simp [a, hqeq]
  · intro y
    exact Matching327847.Wr.b_trans n false y
  · intro u hu h y
    have hu_mul (z : H) : u z = z * u 1 := by
      obtain ⟨g, rfl⟩ := hq_surj z
      have := hu g 1
      simpa [a] using this
    rw [hu_mul (b h y), hu_mul y]
    exact (Matching327847.Wr.match_right n h y (u 1)).symm
  · intro K hK g h hgh
    have hNK : (N : Subgroup G) ≤ K.val.fixingSubgroup :=
      hNW.trans (iInf₂_le K hK)
    have hkerK : π.ker ≤ K.val.fixingSubgroup := by
      intro x hx
      apply hNK
      apply (QuotientGroup.eq_one_iff x).mp
      change q x = 1
      rw [← hπ_proj x, MonoidHom.mem_ker.mp hx, map_one]
    let D : Subgroup (Matching327847.Wr.W Bool H) := K.val.fixingSubgroup.map π
    have hD_comap : D.comap π = K.val.fixingSubgroup := Subgroup.comap_map_eq_self hkerK
    have hBD : Matching327847.Wr.B ≤ D := by
      rw [← Subgroup.comap_le_comap_of_surjective hπ_surj, hD_comap]
      intro x hx
      apply hNK
      apply (QuotientGroup.eq_one_iff x).mp
      change q x = 1
      rw [← hπ_proj x]
      exact hx
    have hright : (π g).right = Matching327847.Wr.b n false h 1 := by
      change Matching327847.Wr.topMap (π g) = b h 1
      rw [hπ_proj g]
      simpa [a] using hgh
    have htest := Matching327847.Wr.test n false hBD hright
    have hleft : π g ∈ D ↔ g ∈ K.val.fixingSubgroup := by
      rw [← hD_comap]; exact Iff.rfl
    have hneD : n.e D = (φ K).val.fixingSubgroup := by
      change (F (pull D) : Subgroup G) = (φ K).val.fixingSubgroup
      have hpullK : pull D = ⟨K.val.fixingSubgroup,
          (InfiniteGalois.isOpen_iff_finite K.val).mpr K.property⟩ :=
        OpenSubgroup.toSubgroup_injective hD_comap
      rw [hpullK]
      exact Matching327847.openIso_fixing φ K
    rw [← hleft, htest, hneD]
