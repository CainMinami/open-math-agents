-- Credit: @Qwert-ly
import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

namespace E64Trace

private lemma commutator_comm {Q : Type} [Group Q]
    (hmet : ∀ u v w z : Q, Commute (u*v*u⁻¹*v⁻¹) (w*z*w⁻¹*z⁻¹))
    {x y : Q} (hx : x ∈ commutator Q) (hy : y ∈ commutator Q) : Commute x y := by
  have hgen : ∀ g ∈ commutator Q, ∀ u v : Q, Commute g (u * v * u⁻¹ * v⁻¹) := by
    intro g hg u v
    rw [commutator_eq_closure] at hg
    induction hg using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with ⟨s, t, rfl⟩
      exact hmet s t u v
    | one => exact Commute.one_left _
    | mul z1 z2 _ _ ih1 ih2 => exact ih1.mul_left ih2
    | inv z _ ih => exact ih.inv_left
  rw [commutator_eq_closure] at hy
  induction hy using Subgroup.closure_induction with
  | mem z hz =>
    rcases hz with ⟨u, v, rfl⟩
    exact hgen x hx u v
  | one => exact Commute.one_right _
  | mul z1 z2 _ _ ih1 ih2 => exact ih1.mul_right ih2
  | inv z _ ih => exact ih.inv_right

section GroupFacts

variable {Q : Type} [Group Q] {a b : Q}

private def RailGenerated (a b : Q) := Subgroup.closure ({a,b} : Set Q) = ⊤

private def RailMinimal (a b : Q) :=
  ∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → a*b*a⁻¹*b⁻¹ ∈ N

private lemma in_closure (gen : RailGenerated a b) (u : Q) :
    u ∈ Subgroup.closure ({a,b} : Set Q) := by
  unfold RailGenerated at gen
  rw [gen]
  exact Subgroup.mem_top _

private lemma on_generators (gen : RailGenerated a b) {H : Type} [Group H] (f : Q →* H)
    {z : H} (ha : Commute z (f a)) (hb : Commute z (f b)) (u : Q) :
    Commute z (f u) := by
  have hu := in_closure gen u
  induction hu using Subgroup.closure_induction with
  | mem x hx =>
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ha
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact hb
  | one => rw [map_one]; exact Commute.one_right _
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul_right hy
  | inv x _ hx => rw [map_inv]; exact hx.inv_right

private lemma contains_derived (gen : RailGenerated a b) (minQ : RailMinimal a b)
    (N : Subgroup Q) [hn : N.Normal] (ne : N ≠ ⊥) : commutator Q ≤ N := by
  let f := QuotientGroup.mk' N
  have eq : f a * f b * (f a)⁻¹ * (f b)⁻¹ = 1 := by
    have h : f (a*b*a⁻¹*b⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr (minQ N hn ne)
    rwa [map_mul, map_mul, map_mul, map_inv, map_inv] at h
  have ab : Commute (f a) (f b) := by
    change f a * f b = f b * f a
    calc
      _ = f a * f b * (f a)⁻¹ * (f b)⁻¹ * f b * f a := by group
      _ = _ := by rw [eq, one_mul]
  have comm (u v : Q) : Commute (f u) (f v) :=
    on_generators gen f (on_generators gen f (Commute.refl _) ab u).symm
      (on_generators gen f ab.symm (Commute.refl _) u).symm v
  intro x hx
  rw [commutator_eq_closure] at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨u,v,rfl⟩
    apply (QuotientGroup.eq_one_iff _).mp
    change f (u*v*u⁻¹*v⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, (comm u v).eq,
      mul_inv_cancel_right, mul_inv_cancel]
  | one => exact N.one_mem
  | mul _ _ _ _ h k => exact N.mul_mem h k
  | inv _ _ h => exact N.inv_mem h

private lemma fixed_trivial (gen : RailGenerated a b) (minQ : RailMinimal a b)
    (nc : ¬ Commute a b) (hb : b ∈ commutator Q)
    {x : Q} (ha : Commute a x) (hc : Commute x b) : x = 1 := by
  by_contra hx
  have h : x ∈ Subgroup.center Q := Subgroup.mem_center_iff.mpr fun u =>
    (on_generators gen (MonoidHom.id Q) (z := x) ha.symm hc u).eq.symm
  have ne : Subgroup.center Q ≠ ⊥ := by
    intro e
    rw [e] at h
    exact hx h
  exact nc (Subgroup.mem_center_iff.mp (contains_derived gen minQ _ ne hb) a)

private lemma quotient_size [Fintype Q] (gen : RailGenerated a b)
    (hb : QuotientGroup.mk' (commutator Q) b = 1) :
    (commutator Q).index = orderOf (QuotientGroup.mk' (commutator Q) a) := by
  let q := QuotientGroup.mk' (commutator Q)
  have image (u : Q) : q u ∈ Subgroup.zpowers (q a) := by
    have hu := in_closure gen u
    induction hu using Subgroup.closure_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact ⟨1, zpow_one _⟩
      · rw [Set.mem_singleton_iff.mp hx, show q b = 1 from hb]
        exact Subgroup.one_mem _
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul _ _ _ _ h k => rw [map_mul]; exact Subgroup.mul_mem _ h k
    | inv _ _ h => rw [map_inv]; exact Subgroup.inv_mem _ h
  have all : Subgroup.zpowers (q a) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (commutator Q) y
    exact image u
  have card : Nat.card (Subgroup.zpowers (q a)) = orderOf (q a) := by rw [Nat.card_zpowers]
  rw [all, Subgroup.card_top] at card
  rw [Subgroup.index_eq_card]
  exact card

private def preserves (N : Subgroup Q) (g : Q) : Prop :=
  ∀ x ∈ N, g⁻¹ * x * g ∈ N

private lemma preserves_mul {N : Subgroup Q} {g h : Q}
    (hg : preserves N g) (hh : preserves N h) : preserves N (g*h) := by
  intro x hx
  simpa only [mul_inv_rev, mul_assoc] using hh _ (hg x hx)

private lemma normal_orbit (gen : RailGenerated a b) (ha : a ^ 3 = 1)
    (hs : a⁻¹ * b * a ∈ Subgroup.zpowers b) : (Subgroup.zpowers b).Normal := by
  let N := Subgroup.zpowers b
  have pa : preserves N a := by
    intro x hx
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have h := N.zpow_mem hs i
    have e := map_zpow (MulAut.conj a⁻¹) b i
    change a⁻¹ * b ^ i * (a⁻¹)⁻¹ = (a⁻¹ * b * (a⁻¹)⁻¹) ^ i at e
    rw [inv_inv] at e
    rwa [e]
  have pai : preserves N a⁻¹ := by
    have e : a⁻¹ = a*a := by
      calc
        a⁻¹ = (a*a*a)*a⁻¹ := by rw [← sq, ← pow_succ, ha, one_mul]
        _ = a*a := by group
    rw [e]
    exact preserves_mul pa pa
  have inside {g : Q} (hg : g ∈ N) : preserves N g :=
    fun _ hx => N.mul_mem (N.mul_mem (N.inv_mem hg) hx) hg
  have pb : b ∈ N := ⟨1, zpow_one _⟩
  have both (g : Q) : preserves N g ∧ preserves N g⁻¹ := by
    have hg := in_closure gen g
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact ⟨pa,pai⟩
      · obtain rfl := Set.mem_singleton_iff.mp hx
        exact ⟨inside pb, inside (N.inv_mem pb)⟩
    | one => exact ⟨inside N.one_mem, inside (N.inv_mem N.one_mem)⟩
    | mul _ _ _ _ h k =>
      rw [mul_inv_rev]
      exact ⟨preserves_mul h.1 k.1, preserves_mul k.2 h.2⟩
    | inv _ _ h => rw [inv_inv]; exact ⟨h.2, h.1⟩
  constructor
  intro x hx g
  simpa only [inv_inv] using (both g).2 x hx

private lemma exclude_scalar [Fintype Q] (gen : RailGenerated a b) (minQ : RailMinimal a b)
    (nc : ¬ Commute a b) (hne : Nat.card Q ≠ 21)
    (hb : QuotientGroup.mk' (commutator Q) b = 1)
    (ho : orderOf (QuotientGroup.mk' (commutator Q) a) = 3)
    (ha : a^3 = 1) (h7 : b^7 = 1) (hs : a⁻¹*b*a ∈ Subgroup.zpowers b) : False := by
  have nb : b ≠ 1 := by
    intro e
    rw [e] at nc
    exact nc (Commute.one_right _)
  have ob : orderOf b = 7 := by
    have hd : orderOf b ∣ 7 := orderOf_dvd_of_pow_eq_one h7
    exact ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hd).resolve_left
      (fun h => nb (orderOf_eq_one_iff.mp h))
  let _ : (Subgroup.zpowers b).Normal := normal_orbit gen ha hs
  have ne : Subgroup.zpowers b ≠ ⊥ := by
    intro e
    have h : b ∈ Subgroup.zpowers b := ⟨1, zpow_one _⟩
    rw [e] at h
    exact nb h
  have eq : commutator Q = Subgroup.zpowers b := by
    refine le_antisymm (contains_derived gen minQ _ ne) ?_
    rintro x ⟨i, rfl⟩
    exact (commutator Q).zpow_mem ((QuotientGroup.eq_one_iff b).mp hb) i
  apply hne
  rw [← Subgroup.card_mul_index (commutator Q), quotient_size gen hb, ho, eq,
    Nat.card_zpowers]
  exact congrArg (fun n : ℕ => n * 3) ob

end GroupFacts

-- Additive coordinates on the derived subgroup.  T moves a coefficient
-- across one copy of a, from left to right.
private structure Rail (Q V : Type) [Group Q] [AddCommGroup V] (a b : Q) (m : ℕ) where
  j : V → Q
  inj : Function.Injective j
  zero : j 0 = 1
  add : ∀ u v, j (u + v) = j u * j v
  mem : ∀ v, j v ∈ commutator Q
  x : V
  base : j x = b
  T : V →+ V
  act : ∀ v, a * j (T v) = j v * a
  fixed : ∀ v, T v = v → v = 0
  per : a ^ m = 1
  ord : orderOf (QuotientGroup.mk' (commutator Q) a) = m
  nc : ¬ Commute a b

section Rails

variable {Q V : Type} [Group Q] [AddCommGroup V] {a b : Q} {m : ℕ}

private def orbit (R : Rail Q V a b m) (n : ℕ) : V :=
  (R.T^[n]) R.x

private lemma slide (R : Rail Q V a b m) (n : ℕ) :
    a ^ n * R.j (orbit R n) = b * a ^ n := by
  induction n with
  | zero => change a ^ 0 * R.j R.x = _; rw [R.base, pow_zero, one_mul, mul_one]
  | succ n ih =>
    have s : orbit R (n+1) = R.T (orbit R n) := Function.iterate_succ_apply' _ _ _
    rw [s, pow_succ, mul_assoc, R.act, ← mul_assoc, ih, mul_assoc]

private lemma back (R : Rail Q V a b m) : orbit R m = R.x := by
  have h := slide R m
  rw [R.per, one_mul, mul_one] at h
  exact R.inj (h.trans R.base.symm)

private lemma multiple (R : Rail Q V a b m) (n : ℕ) :
    R.j ((n : ℤ) • R.x) = b ^ n := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_smul, R.zero, pow_zero]
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, R.add, ih, R.base, pow_succ]

private lemma nonzero (R : Rail Q V a b m) : R.x ≠ 0 := by
  intro h
  have e := R.base.symm.trans ((congrArg R.j h).trans R.zero)
  exact R.nc (by rw [e]; exact Commute.one_right _)

private lemma twice [Fintype Q] (R : Rail Q V a b m) (odd : Odd (Nat.card Q)) :
    (2 : ℤ) • R.x ≠ 0 := by
  intro h
  have p : b ^ 2 = 1 := (multiple R 2).symm.trans ((congrArg R.j h).trans R.zero)
  have d : orderOf b ∣ 2 := orderOf_dvd_of_pow_eq_one p
  have o := odd.of_dvd_nat (orderOf_dvd_natCard b)
  have le := Nat.le_of_dvd (by decide : 0 < 2) d
  obtain ⟨k,hk⟩ := o
  have e := orderOf_eq_one_iff.mp (show orderOf b = 1 by omega)
  exact R.nc (by rw [e]; exact Commute.one_right _)

private lemma scalar [Fintype Q] (R : Rail Q V a b 3)
    (gen : RailGenerated a b) (minQ : RailMinimal a b) (hne : Nat.card Q ≠ 21)
    (k : ℕ) (hs : R.T R.x = (k : ℤ) • R.x) (h7 : (7 : ℤ) • R.x = 0) : False := by
  have hb : QuotientGroup.mk' (commutator Q) b = 1 :=
    (QuotientGroup.eq_one_iff b).mpr (by rw [← R.base]; exact R.mem _)
  refine exclude_scalar gen minQ R.nc hne hb R.ord R.per
    ((multiple R 7).symm.trans ((congrArg R.j h7).trans R.zero)) ?_
  have e : a⁻¹*b*a = b^k := by
    calc
      _ = a⁻¹ * (R.j R.x * a) := by rw [R.base, mul_assoc]
      _ = b^k := by rw [← R.act, inv_mul_cancel_left, hs, multiple]
  rw [e]
  exact (Subgroup.zpowers b).pow_mem (show b ∈ Subgroup.zpowers b from ⟨1, zpow_one _⟩) k

private lemma sum_three (R : Rail Q V a b 3) :
    R.T (R.T R.x) = -(R.x + R.T R.x) := by
  have e : R.T (R.T (R.T R.x)) = R.x := back R
  have h : R.T (R.T R.x) + (R.x + R.T R.x) = 0 := by
    apply R.fixed
    rw [map_add, map_add, e]
    abel
  exact eq_neg_of_add_eq_zero_left h

private lemma sum_five (R : Rail Q V a b 5) :
    R.T (R.T (R.T (R.T R.x))) = -(R.x + R.T R.x + R.T (R.T R.x) +
      R.T (R.T (R.T R.x))) := by
  have e : R.T (R.T (R.T (R.T (R.T R.x)))) = R.x := back R
  apply eq_neg_of_add_eq_zero_left
  apply R.fixed
  simp only [map_add, e]
  abel

end Rails

-- Four slots in the power basis. For order three the last two
-- basis vectors are zero.  The last power is eliminated by the orbit sum.
private structure C where
  u : ℤ
  v : ℤ
  w : ℤ
  t : ℤ

private def diff (f g : C) : C :=
  ⟨f.u - g.u, f.v - g.v, f.w - g.w, f.t - g.t⟩

private def opposite (f : C) : C := ⟨-f.u, -f.v, -f.w, -f.t⟩

private def same (f g : C) : Bool :=
  ((f.u == g.u && f.v == g.v) && f.w == g.w) && f.t == g.t

private lemma same_eq {f g : C} (h : same f g = true) : f = g := by
  cases f
  cases g
  simp only [same, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

private def roll3 (f : C) : C := ⟨-f.v, f.u - f.v, 0, 0⟩
private def roll5 (f : C) : C := ⟨-f.t, f.u - f.t, f.v - f.t, f.w - f.t⟩

private def seed3 (f : C) : Bool :=
  same f ⟨1,0,0,0⟩ || (same f ⟨2,0,0,0⟩ || (same f ⟨3,0,0,0⟩ ||
  (same f ⟨1,-1,0,0⟩ || (same f ⟨2,-2,0,0⟩ ||
  (same f ⟨-2,1,0,0⟩ || same f ⟨3,1,0,0⟩)))))

private def seed5 (f : C) : Bool :=
  same f ⟨1,0,0,0⟩ || (same f ⟨1,-1,0,0⟩ || (same f ⟨1,1,0,0⟩ ||
  (same f ⟨1,0,1,0⟩ || same f ⟨1,-1,1,0⟩)))

private def test (seed : C → Bool) (roll : C → C) : ℕ → C → Bool
  | 0, _ => false
  | n+1, f => (seed f || seed (opposite f)) || test seed roll n (roll f)

section Evaluation

variable {V : Type} [AddCommGroup V]

private def ev (x y z w : V) (f : C) : V :=
  f.u • x + f.v • y + f.w • z + f.t • w

private lemma ev_diff (x y z w : V) (f g : C) :
    ev x y z w (diff f g) = ev x y z w f - ev x y z w g := by
  simp only [ev, diff, sub_smul]
  abel

private lemma test_sound (x y z w : V) (T : V →+ V) (seed : C → Bool) (roll : C → C)
    (hs : ∀ f, seed f = true → ev x y z w f ≠ 0)
    (hr : ∀ f, ev x y z w (roll f) = T (ev x y z w f))
    (n : ℕ) (f : C) (h : test seed roll n f = true) : ev x y z w f ≠ 0 := by
  induction n generalizing f with
  | zero => cases h
  | succ n ih =>
    simp only [test, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact hs _ h
    · intro e
      apply hs _ h
      calc
        _ = -ev x y z w f := by simp only [opposite, ev, neg_smul]; abel
        _ = 0 := by rw [e, neg_zero]
    · intro e
      exact ih _ h (by rw [hr, e, map_zero])

private lemma shift3 (x y : V) (T : V →+ V) (h : T x = y) (s : T y = -(x+y)) (f : C) :
    ev x y 0 0 (roll3 f) = T (ev x y 0 0 f) := by
  simp only [ev, roll3, smul_zero, add_zero, map_add, map_zsmul, h, s,
    smul_neg, smul_add, neg_smul, sub_smul]
  abel

private lemma shift5 (x y z w : V) (T : V →+ V)
    (h : T x = y) (i : T y = z) (j : T z = w) (s : T w = -(x+y+z+w)) (f : C) :
    ev x y z w (roll5 f) = T (ev x y z w f) := by
  simp only [ev, roll5, map_add, map_zsmul, h, i, j, s, smul_neg, smul_add,
    neg_smul, sub_smul]
  abel

-- The two norm-seven relations are resolved separately.  In each
-- case the displayed integer combination kills 7x and fixes the scalar.
private lemma seeds_three (x y : V) (T : V →+ V)
    (h : T x = y) (s : T y = -(x+y)) (fix : ∀ v, T v = v → v = 0)
    (nz : x ≠ 0) (two : (2 : ℤ) • x ≠ 0)
    (bad : ∀ k : ℕ, y = (k : ℤ) • x → (7 : ℤ) • x = 0 → False)
    (f : C) (hf : seed3 f = true) : ev x y 0 0 f ≠ 0 := by
  have xy : x - y ≠ 0 := fun e => nz (fix x (h.trans (sub_eq_zero.mp e).symm))
  have three : (3 : ℤ) • x ≠ 0 := by
    intro e
    have ey : (3 : ℤ) • y = 0 := by rw [← h, ← map_zsmul, e, map_zero]
    apply xy
    apply fix
    rw [map_sub, h, s]
    calc
      _ = (x-y) + (3 : ℤ) • y := by abel
      _ = _ := by rw [ey, add_zero]
  have twiceXY : (2 : ℤ) • x + (-2 : ℤ) • y ≠ 0 := by
    intro e
    apply two
    apply fix
    rw [map_zsmul, h]
    calc
      _ = (2 : ℤ) • x - ((2 : ℤ) • x + (-2 : ℤ) • y) := by abel
      _ = _ := by rw [e, sub_zero]
  have left : (-2 : ℤ) • x + y ≠ 0 := by
    intro e
    have r := congrArg T e
    rw [map_add, map_zsmul, h, s, map_zero] at r
    apply bad 2
    · change y = (2 : ℤ) • x
      calc
        y = (2 : ℤ) • x + ((-2 : ℤ) • x + y) := by abel
        _ = _ := by rw [e, add_zero]
    · calc
        _ = -((-2 : ℤ) • y + -(x+y)) - (3 : ℤ) • ((-2 : ℤ) • x + y) := by abel
        _ = 0 := by rw [r, e, neg_zero, smul_zero, sub_zero]
  have right : (3 : ℤ) • x + y ≠ 0 := by
    intro e
    have r := congrArg T e
    rw [map_add, map_zsmul, h, s, map_zero] at r
    have seven : (7 : ℤ) • x = 0 := by
      calc
        _ = (2 : ℤ) • ((3 : ℤ) • x + y) - ((3 : ℤ) • y + -(x+y)) := by abel
        _ = 0 := by rw [e, r, smul_zero, sub_zero]
    refine bad 4 ?_ seven
    change y = (4 : ℤ) • x
    calc
      y = (4 : ℤ) • x + ((3 : ℤ) • x + y) - (7 : ℤ) • x := by abel
      _ = _ := by rw [e, seven, add_zero, sub_zero]
  simp only [seed3, Bool.or_eq_true] at hf
  rcases hf with hf | hf | hf | hf | hf | hf | hf <;> rw [same_eq hf]
  · simpa only [ev, one_smul, zero_smul, add_zero] using nz
  · simpa only [ev, zero_smul, add_zero] using two
  · simpa only [ev, zero_smul, add_zero] using three
  · simpa only [ev, one_smul, neg_one_smul, zero_smul, add_zero, sub_eq_add_neg] using xy
  · simpa only [ev, zero_smul, add_zero] using twiceXY
  · simpa only [ev, one_smul, zero_smul, add_zero] using left
  · simpa only [ev, one_smul, zero_smul, add_zero] using right

private lemma seeds_five (x y z w : V) (T : V →+ V)
    (h : T x = y) (i : T y = z) (j : T z = w) (s : T w = -(x+y+z+w))
    (fix : ∀ v, T v = v → v = 0) (nz : x ≠ 0)
    (f : C) (hf : seed5 f = true) : ev x y z w f ≠ 0 := by
  have xy : x - y ≠ 0 := fun e => nz (fix x (h.trans (sub_eq_zero.mp e).symm))
  have plus : x + y ≠ 0 := by
    intro e
    have r := congrArg T e
    rw [map_add, h, i, map_zero] at r
    have t := congrArg T r
    rw [map_add, i, j, map_zero] at t
    have u := congrArg T t
    rw [map_add, j, s, map_zero] at u
    apply nz
    calc
      x = -(y+z) - (w + -(x+y+z+w)) := by abel
      _ = 0 := by rw [r, u, neg_zero, sub_zero]
  have spaced : x + z ≠ 0 := by
    intro e
    have r := congrArg T e
    rw [map_add, h, j, map_zero] at r
    have t := congrArg T r
    rw [map_add, i, s, map_zero] at t
    apply nz
    calc
      x = -(y+w) - (z + -(x+y+z+w)) := by abel
      _ = 0 := by rw [r, t, neg_zero, sub_zero]
  have alt : x - y + z ≠ 0 := by
    intro e
    have r := congrArg T e
    rw [map_add, map_sub, h, i, j, map_zero] at r
    have u : x+w = 0 := by
      calc
        _ = (x-y+z) + (y-z+w) := by abel
        _ = 0 := by rw [e, r, add_zero]
    have t := congrArg T u
    rw [map_add, h, s, map_zero] at t
    apply nz
    have ez : z = 0 := by
      calc
        _ = -(x+w) - (y + -(x+y+z+w)) := by abel
        _ = 0 := by rw [u, t, neg_zero, sub_zero]
    have ew : w = 0 := by rw [← j, ez, map_zero]
    rwa [ew, add_zero] at u
  simp only [seed5, Bool.or_eq_true] at hf
  rcases hf with hf | hf | hf | hf | hf <;> rw [same_eq hf]
  · simpa only [ev, one_smul, zero_smul, add_zero] using nz
  · simpa only [ev, one_smul, neg_one_smul, zero_smul, add_zero, sub_eq_add_neg] using xy
  · simpa only [ev, one_smul, zero_smul, add_zero] using plus
  · simpa only [ev, one_smul, zero_smul, add_zero] using spaced
  · simpa only [ev, one_smul, neg_one_smul, zero_smul, add_zero, sub_eq_add_neg] using alt

end Evaluation

private structure P where
  layer : Bool
  i : ℕ
  f : C

private def basis (m i : ℕ) : C :=
  if i + 1 = m then
    if m = 3 then ⟨-1,-1,0,0⟩ else ⟨-1,-1,-1,-1⟩
  else match i with
    | 0 => ⟨1,0,0,0⟩
    | 1 => ⟨0,1,0,0⟩
    | 2 => ⟨0,0,1,0⟩
    | _ => ⟨0,0,0,1⟩

private def inc (m i : ℕ) : ℕ := if i+1 = m then 0 else i+1

private def forward (m : ℕ) (p q : P) : Bool :=
  (p.layer == false && (q.layer == true && (p.i == q.i && same p.f q.f))) ||
  ((p.layer == false && (q.layer == false && (inc m p.i == q.i && same p.f q.f))) ||
   (p.layer == true && (q.layer == true && (p.i == q.i &&
    (decide (p.i < m) && same (diff q.f p.f) (basis m p.i))))))

private def apart (m : ℕ) (ok : C → Bool) (p q : P) : Bool :=
  if p.layer = q.layer then
    if p.i = q.i then ok (diff p.f q.f)
    else decide (p.i < m) && decide (q.i < m)
  else true

private def link {Q : Type} [Group Q] (a b : Q) (p q : Bool × Q) :=
  (p.1 = false ∧ q.1 = true ∧ q.2 = p.2) ∨
  (p.1 = q.1 ∧ q.2 = (if p.1 then b else a) * p.2)

private def graph {Q : Type} [Group Q] (a b : Q) := SimpleGraph.fromRel (link a b)

section Coordinates

variable {Q V : Type} [Group Q] [AddCommGroup V] {a b : Q} {m : ℕ}

private def point (R : Rail Q V a b m) (y z w : V) (p : P) : Bool × Q :=
  (p.layer, a ^ p.i * R.j (ev R.x y z w p.f))

private lemma forward_sound (R : Rail Q V a b m) (y z w : V)
    (unit : ∀ i < m, ev R.x y z w (basis m i) = orbit R i)
    (p q : P) (h : forward m p q = true) :
    link a b (point R y z w p) (point R y z w q) := by
  simp only [forward, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  change (p.layer = false ∧ q.layer = true ∧
      a ^ q.i * R.j (ev R.x y z w q.f) = a ^ p.i * R.j (ev R.x y z w p.f)) ∨
    (p.layer = q.layer ∧ a ^ q.i * R.j (ev R.x y z w q.f) =
      (if p.layer then b else a) * (a ^ p.i * R.j (ev R.x y z w p.f)))
  rcases h with ⟨hp,hq,hi,hf⟩ | ⟨hp,hq,hi,hf⟩ | ⟨hp,hq,hi,lt,hf⟩
  · exact Or.inl ⟨hp,hq, by rw [hi, same_eq hf]⟩
  · right
    refine ⟨hp.trans hq.symm, ?_⟩
    have e : a ^ inc m p.i = a * a ^ p.i := by
      rw [← pow_succ']
      unfold inc
      split
      · rename_i he
        rw [he, R.per, pow_zero]
      · rfl
    rw [hp, if_neg (by decide : false ≠ true), ← hi, e, same_eq hf, mul_assoc]
  · right
    refine ⟨hp.trans hq.symm, ?_⟩
    have e := congrArg (ev R.x y z w) (same_eq hf)
    rw [ev_diff, unit p.i lt] at e
    rw [hp, if_pos rfl, ← hi, sub_eq_iff_eq_add.mp e, R.add, ← mul_assoc, slide, mul_assoc]

private lemma edge_sound (R : Rail Q V a b m) (y z w : V)
    (unit : ∀ i < m, ev R.x y z w (basis m i) = orbit R i)
    (p q : P) (h : (forward m p q || forward m q p) = true) :
    (graph a b).Adj (point R y z w p) (point R y z w q) := by
  have noLoop (u : Bool × Q) : ¬ link a b u u := by
    rintro (⟨hf,ht,_⟩ | ⟨_,e⟩)
    · rw [hf] at ht
      cases ht
    · have t : (if u.1 then b else a) = 1 :=
        mul_right_cancel (e.symm.trans (one_mul u.2).symm)
      cases hl : u.1
      · have ha : a = 1 := by simpa [hl] using t
        exact R.nc (by rw [ha]; exact Commute.one_left _)
      · have hb : b = 1 := by simpa [hl] using t
        exact R.nc (by rw [hb]; exact Commute.one_right _)
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · have e := forward_sound R y z w unit p q h
    exact ⟨by intro eq; rw [eq] at e; exact noLoop _ e, Or.inl e⟩
  · have e := forward_sound R y z w unit q p h
    exact ⟨by intro eq; rw [eq] at e; exact noLoop _ e, Or.inr e⟩

private lemma apart_sound (R : Rail Q V a b m) (y z w : V)
    (ok : C → Bool) (safe : ∀ f, ok f = true → ev R.x y z w f ≠ 0)
    (p q : P) (h : apart m ok p q = true) : point R y z w p ≠ point R y z w q := by
  intro eq
  have hl : p.layer = q.layer := congrArg Prod.fst eq
  have e : a ^ p.i * R.j (ev R.x y z w p.f) =
      a ^ q.i * R.j (ev R.x y z w q.f) := congrArg Prod.snd eq
  unfold apart at h
  rw [if_pos hl] at h
  by_cases hi : p.i = q.i
  · rw [if_pos hi] at h
    rw [hi] at e
    apply safe _ h
    rw [ev_diff, sub_eq_zero]
    exact R.inj (mul_left_cancel e)
  · rw [if_neg hi] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    let proj := QuotientGroup.mk' (commutator Q)
    have kill (v : V) : proj (R.j v) = 1 := (QuotientGroup.eq_one_iff _).mpr (R.mem v)
    have t := congrArg proj e
    rw [map_mul, map_mul, map_pow, map_pow, kill, kill, mul_one, mul_one] at t
    have ho : orderOf (proj a) = m := R.ord
    exact hi (pow_injOn_Iio_orderOf (ho.symm ▸ h.1) (ho.symm ▸ h.2) t)

end Coordinates

-- The connector occupies slots 0 through 16, then each loop
-- contributes exactly its fifteen interior slots.
private def slot (e : Fin 3) (i : ℕ) : ℕ :=
  if e.val = 0 then i else
  if i = 0 ∨ i = 16 then (if e.val = 1 then 0 else 16) else
  if e.val = 1 then 16+i else 31+i

private def endpoint (c : Bool) : ℕ := if c then 16 else 0

private lemma interior (e : Fin 3) (i : ℕ) (lo : 0 < i) (hi : i < 16) :
    slot e i = (if e.val = 0 then i else if e.val = 1 then 16+i else 31+i) := by
  unfold slot
  rw [if_neg (show ¬ (i = 0 ∨ i = 16) by omega)]

private lemma interior_lt (e : Fin 3) (i : ℕ) (lo : 0 < i) (hi : i < 16) :
    slot e i < 47 := by
  rw [interior e i lo hi]
  split_ifs <;> omega

private lemma interior_ne (e : Fin 3) (i : ℕ) (lo : 0 < i) (hi : i < 16) (c : Bool) :
    slot e i ≠ endpoint c := by
  rw [interior e i lo hi]
  unfold endpoint
  split_ifs <;> omega

private lemma interior_inj (e d : Fin 3) (i j : ℕ)
    (li : 0 < i) (hi : i < 16) (lj : 0 < j) (hj : j < 16)
    (h : slot e i = slot d j) : e = d ∧ i = j := by
  rw [interior e i li hi, interior d j lj hj] at h
  split_ifs at h <;> omega

private def readP : List P → ℕ → P
  | [], _ => ⟨false, 0, ⟨0,0,0,0⟩⟩
  | p :: _, 0 => p
  | _ :: ps, i+1 => readP ps i

private lemma read_mem (ps : List P) (i : ℕ) (hi : i < ps.length) :
    readP ps i ∈ ps := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero => exact List.mem_cons.mpr (Or.inl rfl)
    | succ i => exact List.mem_cons.mpr (Or.inr (ih i (Nat.lt_of_succ_lt_succ hi)))

private lemma unique_slot {A : Type} (v : P → A) (r : P → P → Bool)
    (sep : ∀ p q, r p q = true → v p ≠ v q)
    (ps : List P) (pairs : ps.Pairwise (fun p q => r p q = true))
    (i j : ℕ) (hi : i < ps.length) (hj : j < ps.length)
    (eq : v (readP ps i) = v (readP ps j)) : i = j := by
  induction ps generalizing i j with
  | nil => simp at hi
  | cons p ps ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp pairs
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        exact (sep p _ (head _ (read_mem ps j (Nat.lt_of_succ_lt_succ hj))) eq).elim
    | succ i =>
      cases j with
      | zero =>
        exact (sep p _ (head _ (read_mem ps i (Nat.lt_of_succ_lt_succ hi))) eq.symm).elim
      | succ j =>
        exact congrArg Nat.succ (ih tail i j (Nat.lt_of_succ_lt_succ hi)
          (Nat.lt_of_succ_lt_succ hj) eq)

private lemma add_row {r : P → P → Bool} {p : P} {ps : List P}
    (h : ps.all (r p) = true) (t : ps.Pairwise (fun x y => r x y = true)) :
    (p :: ps).Pairwise (fun x y => r x y = true) :=
  List.pairwise_cons.mpr ⟨List.all_eq_true.mp h, t⟩

private def chain (m : ℕ) (v : ℕ → P) : ℕ → Bool
  | 0 => true
  | n+1 => (forward m (v n) (v (n+1)) || forward m (v (n+1)) (v n)) && chain m v n

private lemma consecutive (m : ℕ) (v : ℕ → P) (n : ℕ) (hc : chain m v n = true)
    (i : ℕ) (hi : i < n) :
    (forward m (v i) (v (i+1)) || forward m (v (i+1)) (v i)) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [chain, Bool.and_eq_true] at hc
    by_cases h : i = n
    · subst i; exact hc.1
    · exact ih hc.2 (by omega)

private def Walks {Q : Type} [Group Q] (a b : Q) : Prop :=
  ∃ (U : Bool → Bool × Q) (W : Fin 3 → ℕ → Bool × Q),
    Function.Injective U ∧
    (∀ e, W e 0 = U (![false,false,true] e)) ∧
    (∀ e, W e 16 = U (![true,false,true] e)) ∧
    (∀ e i, i < 16 → (graph a b).Adj (W e i) (W e (i+1))) ∧
    (∀ e i, 0 < i → i < 16 → ∀ c, W e i ≠ U c) ∧
    (∀ e i, 0 < i → i < 16 → ∀ d j, 0 < j → j < 16 →
      W e i = W d j → e = d ∧ i = j)

private lemma build {Q V : Type} [Group Q] [AddCommGroup V] {a b : Q} {m : ℕ}
    (R : Rail Q V a b m) (y z w : V)
    (unit : ∀ i < m, ev R.x y z w (basis m i) = orbit R i)
    (ok : C → Bool) (safe : ∀ f, ok f = true → ev R.x y z w f ≠ 0)
    (ps : List P) (size : ps.length = 47)
    (pairs : ps.Pairwise (fun p q => apart m ok p q = true))
    (paths : ∀ e, chain m (fun i => readP ps (slot e i)) 16 = true) :
    Walks a b := by
  let v := point R y z w
  have uniq (i j : ℕ) (hi : i < 47) (hj : j < 47)
      (eq : v (readP ps i) = v (readP ps j)) : i = j :=
    unique_slot v _ (apart_sound R y z w ok safe) ps pairs i j
      (by rwa [size]) (by rwa [size]) eq
  have bound (c : Bool) : endpoint c < 47 := by cases c <;> decide
  refine ⟨fun c => v (readP ps (endpoint c)), fun e i => v (readP ps (slot e i)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c d h
    have t := uniq _ _ (bound c) (bound d) h
    cases c <;> cases d <;> first | rfl | cases t
  · intro e
    fin_cases e <;> rfl
  · intro e
    fin_cases e <;> rfl
  · intro e i hi
    exact edge_sound R y z w unit _ _ (consecutive m _ 16 (paths e) i hi)
  · intro e i lo hi c h
    exact interior_ne e i lo hi c (uniq _ _ (interior_lt e i lo hi) (bound c) h)
  · intro e i li hi d j lj hj h
    exact interior_inj e d i j li hi lj hj
      (uniq _ _ (interior_lt e i li hi) (interior_lt d j lj hj) h)

private def ok3 := test seed3 roll3 3

private def row3_42 : List P :=
  ⟨false, 0, ⟨-1,-1,0,0⟩⟩ ::
  ⟨false, 1, ⟨-1,-1,0,0⟩⟩ ::
  ⟨true, 1, ⟨-1,-1,0,0⟩⟩ ::
  ⟨true, 1, ⟨-1,0,0,0⟩⟩ ::
  ⟨false, 1, ⟨-1,0,0,0⟩⟩ ::
  []

private lemma row3_42_pairs :
    row3_42.Pairwise (fun p q => apart 3 ok3 p q = true) := by
  unfold row3_42
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  exact List.Pairwise.nil

private def row3_36 : List P :=
  ⟨true, 1, ⟨-2,0,0,0⟩⟩ ::
  ⟨true, 1, ⟨-2,-1,0,0⟩⟩ ::
  ⟨false, 1, ⟨-2,-1,0,0⟩⟩ ::
  ⟨false, 0, ⟨-2,-1,0,0⟩⟩ ::
  ⟨true, 0, ⟨-2,-1,0,0⟩⟩ ::
  ⟨true, 0, ⟨-1,-1,0,0⟩⟩ ::
  row3_42

private lemma row3_36_pairs :
    row3_36.Pairwise (fun p q => apart 3 ok3 p q = true) := by
  unfold row3_36
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  exact row3_42_pairs

private def row3_30 : List P :=
  ⟨true, 2, ⟨0,0,0,0⟩⟩ ::
  ⟨false, 2, ⟨0,0,0,0⟩⟩ ::
  ⟨true, 0, ⟨-1,0,0,0⟩⟩ ::
  ⟨true, 0, ⟨-2,0,0,0⟩⟩ ::
  ⟨false, 0, ⟨-2,0,0,0⟩⟩ ::
  ⟨false, 1, ⟨-2,0,0,0⟩⟩ ::
  row3_36

private lemma row3_30_pairs :
    row3_30.Pairwise (fun p q => apart 3 ok3 p q = true) := by
  unfold row3_30
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  exact row3_36_pairs

private def row3_24 : List P :=
  ⟨true, 0, ⟨-1,-2,0,0⟩⟩ ::
  ⟨true, 0, ⟨-2,-2,0,0⟩⟩ ::
  ⟨false, 0, ⟨-2,-2,0,0⟩⟩ ::
  ⟨false, 2, ⟨-2,-2,0,0⟩⟩ ::
  ⟨true, 2, ⟨-2,-2,0,0⟩⟩ ::
  ⟨true, 2, ⟨-1,-1,0,0⟩⟩ ::
  row3_30

private lemma row3_24_pairs :
    row3_24.Pairwise (fun p q => apart 3 ok3 p q = true) := by
  unfold row3_24
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  exact row3_30_pairs

private def row3_18 : List P :=
  ⟨true, 1, ⟨0,0,0,0⟩⟩ ::
  ⟨true, 1, ⟨0,-1,0,0⟩⟩ ::
  ⟨true, 1, ⟨0,-2,0,0⟩⟩ ::
  ⟨false, 1, ⟨0,-2,0,0⟩⟩ ::
  ⟨false, 0, ⟨0,-2,0,0⟩⟩ ::
  ⟨true, 0, ⟨0,-2,0,0⟩⟩ ::
  row3_24

private lemma row3_18_pairs :
    row3_18.Pairwise (fun p q => apart 3 ok3 p q = true) := by
  unfold row3_18
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  exact row3_24_pairs

private def row3_12 : List P :=
  ⟨false, 2, ⟨0,1,0,0⟩⟩ ::
  ⟨true, 2, ⟨0,1,0,0⟩⟩ ::
  ⟨true, 2, ⟨-1,0,0,0⟩⟩ ::
  ⟨false, 2, ⟨-1,0,0,0⟩⟩ ::
  ⟨false, 0, ⟨-1,0,0,0⟩⟩ ::
  ⟨false, 1, ⟨0,0,0,0⟩⟩ ::
  row3_18

private lemma row3_12_pairs :
    row3_12.Pairwise (fun p q => apart 3 ok3 p q = true) := by
  unfold row3_12
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  exact row3_18_pairs

private def row3_6 : List P :=
  ⟨true, 1, ⟨1,1,0,0⟩⟩ ::
  ⟨false, 1, ⟨1,1,0,0⟩⟩ ::
  ⟨false, 0, ⟨1,1,0,0⟩⟩ ::
  ⟨true, 0, ⟨1,1,0,0⟩⟩ ::
  ⟨true, 0, ⟨0,1,0,0⟩⟩ ::
  ⟨false, 0, ⟨0,1,0,0⟩⟩ ::
  row3_12

private lemma row3_6_pairs :
    row3_6.Pairwise (fun p q => apart 3 ok3 p q = true) := by
  unfold row3_6
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  exact row3_12_pairs

private def row3_0 : List P :=
  ⟨false, 0, ⟨0,0,0,0⟩⟩ ::
  ⟨true, 0, ⟨0,0,0,0⟩⟩ ::
  ⟨true, 0, ⟨1,0,0,0⟩⟩ ::
  ⟨false, 0, ⟨1,0,0,0⟩⟩ ::
  ⟨false, 1, ⟨1,0,0,0⟩⟩ ::
  ⟨true, 1, ⟨1,0,0,0⟩⟩ ::
  row3_6

private lemma row3_0_pairs :
    row3_0.Pairwise (fun p q => apart 3 ok3 p q = true) := by
  unfold row3_0
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  exact row3_6_pairs

private lemma path3_0 :
    chain 3 (fun i => readP row3_0 (slot 0 i)) 16 = true := by rfl

private lemma path3_1 :
    chain 3 (fun i => readP row3_0 (slot 1 i)) 16 = true := by rfl

private lemma path3_2 :
    chain 3 (fun i => readP row3_0 (slot 2 i)) 16 = true := by rfl

private def ok5 := test seed5 roll5 5

private def row5_42 : List P :=
  ⟨false, 2, ⟨0,0,1,-1⟩⟩ ::
  ⟨false, 3, ⟨0,0,1,-1⟩⟩ ::
  ⟨true, 3, ⟨0,0,1,-1⟩⟩ ::
  ⟨true, 3, ⟨0,0,1,0⟩⟩ ::
  ⟨false, 3, ⟨0,0,1,0⟩⟩ ::
  []

private lemma row5_42_pairs :
    row5_42.Pairwise (fun p q => apart 5 ok5 p q = true) := by
  unfold row5_42
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  exact List.Pairwise.nil

private def row5_36 : List P :=
  ⟨true, 3, ⟨0,0,0,0⟩⟩ ::
  ⟨true, 3, ⟨0,0,0,-1⟩⟩ ::
  ⟨false, 3, ⟨0,0,0,-1⟩⟩ ::
  ⟨false, 2, ⟨0,0,0,-1⟩⟩ ::
  ⟨true, 2, ⟨0,0,0,-1⟩⟩ ::
  ⟨true, 2, ⟨0,0,1,-1⟩⟩ ::
  row5_42

private lemma row5_36_pairs :
    row5_36.Pairwise (fun p q => apart 5 ok5 p q = true) := by
  unfold row5_36
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  exact row5_42_pairs

private def row5_30 : List P :=
  ⟨true, 4, ⟨0,0,0,0⟩⟩ ::
  ⟨false, 4, ⟨0,0,0,0⟩⟩ ::
  ⟨true, 2, ⟨0,0,1,0⟩⟩ ::
  ⟨true, 2, ⟨0,0,0,0⟩⟩ ::
  ⟨false, 2, ⟨0,0,0,0⟩⟩ ::
  ⟨false, 3, ⟨0,0,0,0⟩⟩ ::
  row5_36

private lemma row5_30_pairs :
    row5_30.Pairwise (fun p q => apart 5 ok5 p q = true) := by
  unfold row5_30
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  exact row5_36_pairs

private def row5_24 : List P :=
  ⟨false, 0, ⟨0,1,1,1⟩⟩ ::
  ⟨true, 0, ⟨0,1,1,1⟩⟩ ::
  ⟨true, 0, ⟨1,1,1,1⟩⟩ ::
  ⟨false, 0, ⟨1,1,1,1⟩⟩ ::
  ⟨false, 4, ⟨1,1,1,1⟩⟩ ::
  ⟨true, 4, ⟨1,1,1,1⟩⟩ ::
  row5_30

private lemma row5_24_pairs :
    row5_24.Pairwise (fun p q => apart 5 ok5 p q = true) := by
  unfold row5_24
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  exact row5_30_pairs

private def row5_18 : List P :=
  ⟨true, 0, ⟨-1,0,0,0⟩⟩ ::
  ⟨false, 0, ⟨-1,0,0,0⟩⟩ ::
  ⟨false, 4, ⟨-1,0,0,0⟩⟩ ::
  ⟨true, 4, ⟨-1,0,0,0⟩⟩ ::
  ⟨true, 4, ⟨0,1,1,1⟩⟩ ::
  ⟨false, 4, ⟨0,1,1,1⟩⟩ ::
  row5_24

private lemma row5_18_pairs :
    row5_18.Pairwise (fun p q => apart 5 ok5 p q = true) := by
  unfold row5_18
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  exact row5_24_pairs

private def row5_12 : List P :=
  ⟨false, 1, ⟨0,1,1,0⟩⟩ ::
  ⟨true, 1, ⟨0,1,1,0⟩⟩ ::
  ⟨true, 1, ⟨0,0,1,0⟩⟩ ::
  ⟨false, 1, ⟨0,0,1,0⟩⟩ ::
  ⟨false, 2, ⟨0,0,1,0⟩⟩ ::
  ⟨true, 0, ⟨0,0,0,0⟩⟩ ::
  row5_18

private lemma row5_12_pairs :
    row5_12.Pairwise (fun p q => apart 5 ok5 p q = true) := by
  unfold row5_12
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  exact row5_18_pairs

private def row5_6 : List P :=
  ⟨true, 2, ⟨0,1,0,0⟩⟩ ::
  ⟨true, 2, ⟨0,1,1,0⟩⟩ ::
  ⟨false, 2, ⟨0,1,1,0⟩⟩ ::
  ⟨false, 3, ⟨0,1,1,0⟩⟩ ::
  ⟨false, 4, ⟨0,1,1,0⟩⟩ ::
  ⟨false, 0, ⟨0,1,1,0⟩⟩ ::
  row5_12

private lemma row5_6_pairs :
    row5_6.Pairwise (fun p q => apart 5 ok5 p q = true) := by
  unfold row5_6
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  exact row5_12_pairs

private def row5_0 : List P :=
  ⟨false, 0, ⟨0,0,0,0⟩⟩ ::
  ⟨false, 1, ⟨0,0,0,0⟩⟩ ::
  ⟨true, 1, ⟨0,0,0,0⟩⟩ ::
  ⟨true, 1, ⟨0,1,0,0⟩⟩ ::
  ⟨false, 1, ⟨0,1,0,0⟩⟩ ::
  ⟨false, 2, ⟨0,1,0,0⟩⟩ ::
  row5_6

private lemma row5_0_pairs :
    row5_0.Pairwise (fun p q => apart 5 ok5 p q = true) := by
  unfold row5_0
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  refine add_row ?_ ?_
  · rfl
  exact row5_6_pairs

private lemma path5_0 :
    chain 5 (fun i => readP row5_0 (slot 0 i)) 16 = true := by rfl

private lemma path5_1 :
    chain 5 (fun i => readP row5_0 (slot 1 i)) 16 = true := by rfl

private lemma path5_2 :
    chain 5 (fun i => readP row5_0 (slot 2 i)) 16 = true := by rfl

section Rows

variable {Q V : Type} [Group Q] [AddCommGroup V] {a b : Q}

private lemma realize3 [Fintype Q] (R : Rail Q V a b 3)
    (gen : RailGenerated a b) (minQ : RailMinimal a b) (hne : Nat.card Q ≠ 21)
    (odd : Odd (Nat.card Q)) : Walks a b := by
  let x := R.x
  let y := R.T x
  have s : R.T y = -(x+y) := sum_three R
  have unit : ∀ i < 3, ev x y 0 0 (basis 3 i) = orbit R i := by
    intro i hi
    interval_cases i
    · change ev x y 0 0 ⟨1,0,0,0⟩ = x
      simp [ev]
    · change ev x y 0 0 ⟨0,1,0,0⟩ = y
      simp [ev]
    · change ev x y 0 0 ⟨-1,-1,0,0⟩ = R.T y
      rw [s]
      simp only [ev, neg_one_smul, zero_smul, add_zero]
      abel
  have safe := test_sound x y 0 0 R.T seed3 roll3
    (seeds_three x y R.T rfl s R.fixed (nonzero R) (twice R odd) (scalar R gen minQ hne))
    (shift3 x y R.T rfl s) 3
  refine build R y 0 0 unit ok3 safe row3_0 rfl row3_0_pairs ?_
  intro e
  fin_cases e
  · exact path3_0
  · exact path3_1
  · exact path3_2

private lemma realize5 (R : Rail Q V a b 5) : Walks a b := by
  let x := R.x
  let y := R.T x
  let z := R.T y
  let w := R.T z
  have s : R.T w = -(x+y+z+w) := sum_five R
  have unit : ∀ i < 5, ev x y z w (basis 5 i) = orbit R i := by
    intro i hi
    interval_cases i
    · change ev x y z w ⟨1,0,0,0⟩ = x
      simp [ev]
    · change ev x y z w ⟨0,1,0,0⟩ = y
      simp [ev]
    · change ev x y z w ⟨0,0,1,0⟩ = z
      simp [ev]
    · change ev x y z w ⟨0,0,0,1⟩ = w
      simp [ev]
    · change ev x y z w ⟨-1,-1,-1,-1⟩ = R.T w
      rw [s]
      simp only [ev, neg_one_smul]
      abel
  have safe := test_sound x y z w R.T seed5 roll5
    (seeds_five x y z w R.T rfl rfl rfl s R.fixed (nonzero R))
    (shift5 x y z w R.T rfl rfl rfl s) 5
  refine build R y z w unit ok5 safe row5_0 rfl row5_0_pairs ?_
  intro e
  fin_cases e
  · exact path5_0
  · exact path5_1
  · exact path5_2

end Rows

section Finish

variable {Q : Type} [Group Q] {a b : Q}

private lemma oriented [Fintype Q] (gen : RailGenerated a b) (odd : Odd (Nat.card Q))
    (nc : ¬ Commute a b)
    (met : ∀ u v w z : Q, Commute (u*v*u⁻¹*v⁻¹) (w*z*w⁻¹*z⁻¹))
    (minQ : RailMinimal a b) (hne : Nat.card Q ≠ 21)
    (ho : orderOf (QuotientGroup.mk' (commutator Q) a) = 3 ∨
          orderOf (QuotientGroup.mk' (commutator Q) a) = 5)
    (hb : QuotientGroup.mk' (commutator Q) b = 1) : Walks a b := by
  have bm : b ∈ commutator Q := (QuotientGroup.eq_one_iff b).mp hb
  let _ : CommGroup (commutator Q) :=
    { (inferInstance : Group (commutator Q)) with
      mul_comm := fun u v => Subtype.ext (commutator_comm met u.property v.property).eq }
  let V := Additive (commutator Q)
  let j : V → Q := fun v => (Additive.toMul v).val
  have inj : Function.Injective j := by
    intro u v e
    exact congrArg Additive.ofMul (show Additive.toMul u = Additive.toMul v from Subtype.ext e)
  have mem (v : V) : j v ∈ commutator Q := (Additive.toMul v).property
  have conj (v : V) : a⁻¹ * j v * a ∈ commutator Q := by
    have hn : (commutator Q).Normal := inferInstance
    simpa only [inv_inv] using hn.conj_mem _ (mem v) a⁻¹
  let T : V →+ V :=
    { toFun := fun v => Additive.ofMul (⟨a⁻¹ * j v * a, conj v⟩ : commutator Q)
      map_zero' := by
        apply inj
        change a⁻¹ * 1 * a = 1
        group
      map_add' := by
        intro u v
        apply inj
        change a⁻¹ * (j u * j v) * a = (a⁻¹ * j u * a) * (a⁻¹ * j v * a)
        group }
  have act (v : V) : a * j (T v) = j v * a := by
    change a * (a⁻¹ * j v * a) = j v * a
    group
  have fix (v : V) (h : T v = v) : v = 0 := by
    have e := act v
    rw [h] at e
    exact inj (fixed_trivial gen minQ nc bm e (commutator_comm met (mem v) bm))
  let q := QuotientGroup.mk' (commutator Q)
  have makeRail (m : ℕ) (hm : orderOf (q a) = m) : Nonempty (Rail Q V a b m) := by
    have am : a ^ m ∈ commutator Q := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (a ^ m) = 1
      rw [map_pow, ← hm, pow_orderOf_eq_one]
    have per : a ^ m = 1 := fixed_trivial gen minQ nc bm
      ((Commute.refl a).pow_right m) (commutator_comm met am bm)
    exact ⟨⟨j, inj, rfl, fun _ _ => rfl, mem,
      Additive.ofMul (⟨b,bm⟩ : commutator Q), rfl, T, act, fix, per, hm, nc⟩⟩
  rcases ho with h | h
  · obtain ⟨R⟩ := makeRail 3 h
    exact realize3 R gen minQ hne odd
  · obtain ⟨R⟩ := makeRail 5 h
    exact realize5 R

private def flipLayer {A : Type} (p : Bool × A) : Bool × A := (!p.1, p.2)

private lemma flip_injective {A : Type} : Function.Injective (flipLayer (A := A)) := by
  intro p q h
  have undo (u : Bool × A) : flipLayer (flipLayer u) = u := by simp [flipLayer]
  exact (undo p).symm.trans ((congrArg flipLayer h).trans (undo q))

private lemma flip_link {p q : Bool × Q} (h : link b a p q) :
    link a b (flipLayer p) (flipLayer q) ∨ link a b (flipLayer q) (flipLayer p) := by
  rcases h with ⟨hp,hq,h⟩ | ⟨hl,h⟩
  · exact Or.inr (Or.inl ⟨by simp [flipLayer,hq], by simp [flipLayer,hp], h.symm⟩)
  · left
    right
    refine ⟨congrArg Bool.not hl, ?_⟩
    cases e : p.1 <;> simpa [flipLayer,e] using h

private lemma swap_walks (h : Walks b a) : Walks a b := by
  obtain ⟨U,W,inj,h0,h16,adj,avoid,disj⟩ := h
  refine ⟨fun c => flipLayer (U c), fun e i => flipLayer (W e i), flip_injective.comp inj,
    fun e => congrArg flipLayer (h0 e), fun e => congrArg flipLayer (h16 e), ?_,
    fun e i lo hi c eq => avoid e i lo hi c (flip_injective eq),
    fun e i lo hi d j lj hj eq => disj e i lo hi d j lj hj (flip_injective eq)⟩
  intro e i hi
  obtain ⟨ne,rel⟩ := adj e i hi
  refine ⟨fun eq => ne (flip_injective eq), ?_⟩
  rcases rel with h | h
  · exact flip_link h
  · exact (flip_link h).symm

end Finish

end E64Trace

open E64Trace

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro Q _ _ a b
  dsimp only
  intro gen odd nc met minQ _ hne casesQ
  have walks : Walks a b := by
    rcases casesQ with ⟨ho,hb⟩ | ⟨ho,ha⟩
    · exact oriented gen odd nc met minQ hne ho hb
    · have gen' : RailGenerated b a := by
        unfold RailGenerated
        rw [Set.pair_comm]
        exact gen
      have min' : RailMinimal b a := by
        intro N hn ne
        simpa only [mul_inv_rev, inv_inv, mul_assoc] using N.inv_mem (minQ N hn ne)
      exact swap_walks (oriented gen' odd (fun h => nc h.symm) met min' hne ho ha)
  obtain ⟨U,W,inj,h0,h16,adj,avoid,disj⟩ := walks
  exact ⟨Q, inferInstance, inferInstance, MonoidHom.id Q, 4, false, U, W,
    Function.surjective_id, by decide, by decide, by omega, inj, h0, h16, adj, avoid, disj⟩
