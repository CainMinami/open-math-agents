import OMAStatements.S_arxiv_1804_01480_c2
import Mathlib


open OMA.S_arxiv_1804_01480_c2

namespace GaudinAff

section lfs
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def LF (F : ℤ → Module.End ℂ V) : Prop := ∀ v, (Function.support fun n => F n v).Finite

noncomputable def lfs (F : ℤ → Module.End ℂ V) (h : LF F) : Module.End ℂ V where
  toFun v := ∑ᶠ n, F n v
  map_add' v w := by
    simp only [map_add]
    exact finsum_add_distrib (h v) (h w)
  map_smul' c v := by
    simp only [map_smul, RingHom.id_apply]
    exact (smul_finsum' c (h v)).symm

theorem lfs_apply (F : ℤ → Module.End ℂ V) (h : LF F) (v : V) : lfs F h v = ∑ᶠ n, F n v := rfl

theorem apply_lfs (X : Module.End ℂ V) (F : ℤ → Module.End ℂ V) (h : LF F) (v : V) :
    X (lfs F h v) = ∑ᶠ n, X (F n v) := by
  rw [lfs_apply]
  exact X.toAddMonoidHom.map_finsum (h v)

theorem commute_lfs (X : Module.End ℂ V) (F : ℤ → Module.End ℂ V) (h : LF F)
    (hc : ∀ n, Commute X (F n)) : Commute X (lfs F h) := by
  ext v
  simp only [Module.End.mul_apply]
  rw [apply_lfs, lfs_apply]
  refine finsum_congr fun n => ?_
  exact LinearMap.congr_fun (hc n) v

end lfs

section
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (A : AffineSites κ N V)
  {ι : Type} [Fintype ι] [DecidableEq ι] (I I' : Module.Basis ι ℂ g)

theorem lf1 {i j : Fin N} (hij : i ≠ j) (p : ℤ) (x y : g) :
    LF fun n => A.J i (p - n) x * A.J j n y := by
  intro v
  obtain ⟨M1, h1⟩ := A.smooth j y v
  obtain ⟨M2, h2⟩ := A.smooth i x v
  refine (Set.finite_Icc (p - M2) M1).subset fun n hn => ?_
  rw [Function.mem_support] at hn
  constructor
  · by_contra hc
    apply hn
    change (A.J i (p - n) x * A.J j n y) v = 0
    rw [(A.comm i j hij (p - n) n x y).eq, Module.End.mul_apply, h2 _ (by omega), map_zero]
  · by_contra hc
    apply hn
    change (A.J i (p - n) x * A.J j n y) v = 0
    rw [Module.End.mul_apply, h1 _ (by omega), map_zero]

theorem lf_sum (F : ι → ℤ → Module.End ℂ V) (h : ∀ a, LF (F a)) : LF fun n => ∑ a, F a n := by
  intro v
  refine (Set.finite_iUnion fun a => h a v).subset fun n hn => ?_
  rw [Function.mem_support, LinearMap.sum_apply] at hn
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  exact Set.mem_iUnion.2 ⟨a, ha⟩

noncomputable def P (i j : Fin N) (n : ℤ) : Module.End ℂ V :=
  ∑ a, A.J i (-n) (I' a) * A.J j n (I a)

theorem lfP {i j : Fin N} (hij : i ≠ j) : LF (P A I I' i j) := by
  refine lf_sum _ fun a => ?_
  simpa using lf1 A hij 0 (I' a) (I a)

noncomputable def Om (i j : Fin N) (hij : i ≠ j) : Module.End ℂ V :=
  A.level i • A.D j + A.level j • A.D i + lfs (P A I I' i j) (lfP A I I' hij)

theorem Om_apply (i j : Fin N) (hij : i ≠ j) (v : V) :
    Om A I I' i j hij v = pairTerm A I I' i j v := by
  simp [Om, pairTerm, lfs_apply, P, LinearMap.sum_apply]

variable (hs : ∀ x y, κ x y = κ y x) (hinv : ∀ x y w, κ ⁅x, y⁆ w = κ x ⁅y, w⁆)
  (hd : ∀ a b, κ (I a) (I' b) = if a = b then 1 else 0)

include hd in
theorem exp1 (y : g) : y = ∑ b, κ y (I' b) • I b := by
  have h : ∀ b, κ y (I' b) = I.repr y b := fun b => by
    have := congrArg (fun u => κ u (I' b)) (I.sum_repr y)
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hd] at this
    rw [← this]; simp
  simp only [h, I.sum_repr]

include hd in
theorem exp2 (y : g) : y = ∑ b, κ (I b) y • I' b := by
  have h : ∀ b, κ (I b) y = I'.repr y b := fun b => by
    have := congrArg (fun u => κ (I b) u) (I'.sum_repr y)
    simp only [map_sum, map_smul, hd] at this
    rw [← this]; simp
  simp only [h, I'.sum_repr]

include hinv hd in
theorem casimir (B : g →ₗ[ℂ] g →ₗ[ℂ] Module.End ℂ V) (x : g) :
    ∑ a, B ⁅I' a, x⁆ (I a) = - ∑ a, B (I' a) ⁅I a, x⁆ := by
  have h1 : ∀ a, B ⁅I' a, x⁆ (I a) = ∑ b, κ (I b) ⁅I' a, x⁆ • B (I' b) (I a) := fun a => by
    conv_lhs => rw [exp2 I I' hd ⁅I' a, x⁆]
    simp [LinearMap.sum_apply]
  have h2 : ∀ a, B (I' a) ⁅I a, x⁆ = ∑ b, κ ⁅I a, x⁆ (I' b) • B (I' a) (I b) := fun a => by
    conv_lhs => rw [exp1 I I' hd ⁅I a, x⁆]
    simp
  simp only [h1, h2]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hinv, ← lie_skew x (I' a), map_neg, neg_smul, neg_neg]

noncomputable def U (i j : Fin N) (m : ℤ) (x : g) (n : ℤ) : Module.End ℂ V :=
  ∑ a, A.J i (m - n) ⁅I' a, x⁆ * A.J j n (I a)

theorem lfU {i j : Fin N} (hij : i ≠ j) (m : ℤ) (x : g) : LF (U A I I' i j m x) :=
  lf_sum _ fun a => lf1 A hij m _ _

include hinv hd in
theorem U_shift (i j : Fin N) (m : ℤ) (x : g) (n : ℤ) :
    ∑ a, A.J i (-n) (I' a) * A.J j (n + m) ⁅I a, x⁆ = - U A I I' i j m x (n + m) := by
  let B : g →ₗ[ℂ] g →ₗ[ℂ] Module.End ℂ V :=
    (LinearMap.mul ℂ (Module.End ℂ V)).compl₁₂ (A.J i (-n)) (A.J j (n + m))
  have := casimir I I' hinv hd B x
  rw [U, show m - (n + m) = -n by ring]
  simpa [B] using (neg_eq_iff_eq_neg.2 this).symm

include hinv hs hd in
theorem P_comm {i j : Fin N} (hij : i ≠ j) (m : ℤ) (x : g) (n : ℤ) :
    P A I I' i j n * (A.J i m x + A.J j m x) - (A.J i m x + A.J j m x) * P A I I' i j n =
    U A I I' i j m x n - U A I I' i j m x (n + m)
     + ((if n = m then (-(m:ℂ) * A.level i) • A.J j m x else 0)
       + (if n = -m then (-(m:ℂ) * A.level j) • A.J i m x else 0)) := by
  have e : ∀ a, A.J i (-n) (I' a) * A.J j n (I a) * (A.J i m x + A.J j m x)
      - (A.J i m x + A.J j m x) * (A.J i (-n) (I' a) * A.J j n (I a)) =
      A.J i (m - n) ⁅I' a, x⁆ * A.J j n (I a) + A.J i (-n) (I' a) * A.J j (n + m) ⁅I a, x⁆
      + ((if n = m then (-(m:ℂ) * A.level i) • A.J j m (κ x (I' a) • I a) else 0)
       + (if n = -m then (-(m:ℂ) * A.level j) • A.J i m (κ (I a) x • I' a) else 0)) := by
    intro a
    have r1 := A.rel i (-n) m (I' a) x
    have r2 := A.rel j n m (I a) x
    have c1 := (A.comm i j hij m n x (I a)).eq
    have c2 := (A.comm i j hij (-n) m (I' a) x).eq
    have s1 : A.J i (-n) (I' a) * A.J j n (I a) * (A.J i m x + A.J j m x)
      - (A.J i m x + A.J j m x) * (A.J i (-n) (I' a) * A.J j n (I a)) =
      (A.J i (-n) (I' a) * A.J i m x - A.J i m x * A.J i (-n) (I' a)) * A.J j n (I a)
      + A.J i (-n) (I' a) * (A.J j n (I a) * A.J j m x - A.J j m x * A.J j n (I a))
      + A.J i (-n) (I' a) * (A.J j n (I a) * A.J i m x - A.J i m x * A.J j n (I a))
      + (A.J i (-n) (I' a) * A.J j m x - A.J j m x * A.J i (-n) (I' a)) * A.J j n (I a) := by
      noncomm_ring
    rw [s1, r1, r2, c1, c2, sub_self, sub_self, mul_zero, zero_mul, add_zero, add_zero,
      add_mul, mul_add, show -n + m = m - n by ring]
    have t1 : ((if m - n = 0 then ((-n : ℤ) : ℂ) * κ (I' a) x * A.level i else 0) •
        (1 : Module.End ℂ V)) * A.J j n (I a) =
        if n = m then (-(m:ℂ) * A.level i) • A.J j m (κ x (I' a) • I a) else 0 := by
      by_cases h : n = m
      · subst h
        simp only [sub_self, if_true, smul_mul_assoc, one_mul, map_smul, smul_smul]
        rw [hs x]; congr 1; push_cast; ring
      · rw [if_neg h, if_neg (by omega)]; simp
    have t2 : A.J i (-n) (I' a) * ((if n + m = 0 then (n : ℂ) * κ (I a) x * A.level j else 0) •
        (1 : Module.End ℂ V)) =
        if n = -m then (-(m:ℂ) * A.level j) • A.J i m (κ (I a) x • I' a) else 0 := by
      by_cases h : n = -m
      · subst h
        simp only [neg_add_cancel, if_true, mul_smul_comm, mul_one, map_smul, smul_smul, neg_neg]
        congr 1; push_cast; ring
      · rw [if_neg h, if_neg (by omega)]; simp
    rw [t1, t2]; abel
  rw [P, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [e, Finset.sum_add_distrib]
  rw [U_shift A I I' hinv hd, ← sub_eq_add_neg]
  congr 1
  congr 1
  · split_ifs
    · rw [← Finset.smul_sum, ← map_sum, ← exp1 I I' hd]
    · simp
  · split_ifs
    · rw [← Finset.smul_sum, ← map_sum, ← exp2 I I' hd]
    · simp

theorem finsum_ite (m : ℤ) (w : V) : ∑ᶠ n : ℤ, (if n = m then w else 0) = w := by
  rw [finsum_eq_single _ m (fun n hn => if_neg hn), if_pos rfl]

include hinv hs hd in
theorem Om_J {i j : Fin N} (hij : i ≠ j) (m : ℤ) (x : g) :
    Commute (Om A I I' i j hij) (A.J i m x + A.J j m x) := by
  have hq : lfs (P A I I' i j) (lfP A I I' hij) * (A.J i m x + A.J j m x)
      - (A.J i m x + A.J j m x) * lfs (P A I I' i j) (lfP A I I' hij) =
      (-(m:ℂ) * A.level i) • A.J j m x + (-(m:ℂ) * A.level j) • A.J i m x := by
    ext v
    set X := A.J i m x + A.J j m x
    have hU := lfU A I I' hij m x v
    have hU' : (Function.support fun n => U A I I' i j m x (n + m) v).Finite :=
      hU.preimage (add_left_injective m).injOn
    have hi : ∀ (p : ℤ) (w : V), (Function.support fun n : ℤ => if n = p then w else 0).Finite :=
      fun p w => (Set.finite_singleton p).subset fun n hn => by
        by_contra h
        exact hn (if_neg h)
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, apply_lfs, lfs_apply,
      ← finsum_sub_distrib (lfP A I I' hij _)
        (((lfP A I I' hij v)).subset fun n hn h => hn (by
          have h' : P A I I' i j n v = 0 := h
          simp only [h', map_zero]))]
    have : ∀ n, P A I I' i j n (X v) - X (P A I I' i j n v) =
        (U A I I' i j m x n v - U A I I' i j m x (n + m) v)
        + ((if n = m then (-(m:ℂ) * A.level i) • A.J j m x v else 0)
         + (if n = -m then (-(m:ℂ) * A.level j) • A.J i m x v else 0)) := by
      intro n
      have := LinearMap.congr_fun (P_comm A I I' hs hinv hd hij m x n) v
      simp only [LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply] at this
      refine Eq.trans this ?_
      congr 1
      congr 1 <;> split_ifs <;> simp
    simp only [this]
    rw [finsum_add_distrib ((hU.union hU').subset (Function.support_sub _ _))
      (((hi _ _).union (hi _ _)).subset (Function.support_add _ _)),
      finsum_sub_distrib hU hU', finsum_add_distrib (hi _ _) (hi _ _), finsum_ite, finsum_ite]
    have hsh : ∑ᶠ n, U A I I' i j m x (n + m) v = ∑ᶠ n, U A I I' i j m x n v :=
      finsum_comp_equiv (Equiv.addRight m) (f := fun n => U A I I' i j m x n v)
    rw [hsh, sub_self, zero_add]; rfl
  have d1 := A.relD i m x
  have d2 := A.relD j m x
  have c1 := (A.commD i j hij m x).eq
  have c2 := (A.commD j i hij.symm m x).eq
  rw [commute_iff_eq, ← sub_eq_zero, Om]
  have s : ∀ (Q X Y D E : Module.End ℂ V) (a b : ℂ),
      (a • E + b • D + Q) * (X + Y) - (X + Y) * (a • E + b • D + Q) =
      (Q * (X + Y) - (X + Y) * Q) + a • (E * X - X * E) + a • (E * Y - Y * E)
       + b • (D * X - X * D) + b • (D * Y - Y * D) := by
    intros
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add]
    abel
  rw [s, hq, d1, d2, c1, c2, sub_self, sub_self]
  module

theorem Om_D {i j : Fin N} (hij : i ≠ j) : Commute (Om A I I' i j hij) (A.D i + A.D j) := by
  have hc := (A.commDD i j hij).eq
  refine Commute.add_left (Commute.add_left ?_ ?_) (Commute.symm (commute_lfs _ _ _ fun n => ?_))
  · exact ((A.commDD j i hij.symm).add_right (Commute.refl _)).smul_left _
  · exact ((Commute.refl _).add_right (A.commDD i j hij)).smul_left _
  · refine Commute.sum_right _ _ _ fun a _ => ?_
    have d1 := A.relD i (-n) (I' a)
    have d2 := A.relD j n (I a)
    have c1 := (A.commD i j hij n (I a)).eq
    have c2 := (A.commD j i hij.symm (-n) (I' a)).eq
    rw [commute_iff_eq, ← sub_eq_zero]
    have s : ∀ X Y D E : Module.End ℂ V, (D + E) * (X * Y) - (X * Y) * (D + E) =
      (D * X - X * D) * Y + X * (D * Y - Y * D) + (E * X - X * E) * Y + X * (E * Y - Y * E) := by
      intros; noncomm_ring
    rw [s, d1, d2, c1, c2, sub_self, sub_self]
    simp

theorem Om_J' {i j k : Fin N} (hij : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) (m : ℤ) (x : g) :
    Commute (Om A I I' i j hij) (A.J k m x) := by
  refine Commute.add_left (Commute.add_left ?_ ?_) (Commute.symm (commute_lfs _ _ _ fun n => ?_))
  · exact (A.commD j k hj m x).smul_left _
  · exact (A.commD i k hi m x).smul_left _
  · exact Commute.sum_right _ _ _ fun a _ =>
      (A.comm k i hi.symm _ _ _ _).mul_right (A.comm k j hj.symm _ _ _ _)

theorem Om_D' {i j k : Fin N} (hij : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) :
    Commute (Om A I I' i j hij) (A.D k) := by
  refine Commute.add_left (Commute.add_left ?_ ?_) (Commute.symm (commute_lfs _ _ _ fun n => ?_))
  · exact (A.commDD j k hj).smul_left _
  · exact (A.commDD i k hi).smul_left _
  · exact Commute.sum_right _ _ _ fun a _ =>
      (A.commD k i hi.symm _ _).mul_right (A.commD k j hj.symm _ _)

theorem Om4 {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l) (h1 : i ≠ k) (h2 : i ≠ l) (h3 : j ≠ k)
    (h4 : j ≠ l) : Commute (Om A I I' i j hij) (Om A I I' k l hkl) := by
  refine Commute.add_right (Commute.add_right ?_ ?_) (commute_lfs _ _ _ fun n => ?_)
  · exact (Om_D' A I I' hij h2 h4).smul_right _
  · exact (Om_D' A I I' hij h1 h3).smul_right _
  · exact Commute.sum_right _ _ _ fun a _ =>
      (Om_J' A I I' hij h1 h3 _ _).mul_right (Om_J' A I I' hij h2 h4 _ _)

include hinv hs hd in
theorem Om3 {i j k : Fin N} (hij : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) :
    Commute (Om A I I' i j hij) (Om A I I' i k hi + Om A I I' j k hj) := by
  have : Om A I I' i k hi + Om A I I' j k hj =
      (A.level i + A.level j) • A.D k + A.level k • (A.D i + A.D j) +
      lfs (fun n => P A I I' i k n + P A I I' j k n) (fun v =>
        ((lfP A I I' hi v).union (lfP A I I' hj v)).subset (Function.support_add _ _)) := by
    have : lfs (fun n => P A I I' i k n + P A I I' j k n) (fun v =>
        ((lfP A I I' hi v).union (lfP A I I' hj v)).subset (Function.support_add _ _)) =
        lfs _ (lfP A I I' hi) + lfs _ (lfP A I I' hj) := by
      ext v
      exact finsum_add_distrib (lfP A I I' hi v) (lfP A I I' hj v)
    rw [this, Om, Om]; module
  rw [this]
  refine Commute.add_right (Commute.add_right ?_ ?_) (commute_lfs _ _ _ fun n => ?_)
  · exact (Om_D' A I I' hij hi hj).smul_right _
  · exact (Om_D A I I' hij).smul_right _
  · rw [P, P, ← Finset.sum_add_distrib]
    refine Commute.sum_right _ _ _ fun a _ => ?_
    rw [← add_mul]
    exact (Om_J A I I' hs hinv hd hij _ _).mul_right (Om_J' A I I' hij hi hj _ _)

include hs hd in
theorem swap (B : g →ₗ[ℂ] g →ₗ[ℂ] Module.End ℂ V) :
    ∑ a, B (I' a) (I a) = ∑ a, B (I a) (I' a) := by
  have h1 : ∀ a, B (I' a) (I a) = ∑ b, κ (I' a) (I' b) • B (I b) (I a) := fun a => by
    conv_lhs => rw [exp1 I I' hd (I' a)]
    simp [LinearMap.sum_apply]
  have h2 : ∀ a, B (I a) (I' a) = ∑ b, κ (I' a) (I' b) • B (I a) (I b) := fun a => by
    conv_lhs => rw [exp1 I I' hd (I' a)]
    simp
  simp only [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [hs]

include hs hd in
theorem Om_symm {i j : Fin N} (hij : i ≠ j) : Om A I I' i j hij = Om A I I' j i hij.symm := by
  have hP : ∀ n, P A I I' i j (-n) = P A I I' j i n := by
    intro n
    have := swap I I' hs hd ((LinearMap.mul ℂ (Module.End ℂ V)).compl₁₂ (A.J j (-n)) (A.J i n))
    simp only [LinearMap.compl₁₂_apply, LinearMap.mul_apply'] at this
    rw [P, P, this, neg_neg]
    exact Finset.sum_congr rfl fun a _ => (A.comm i j hij _ _ _ _).eq
  have : lfs _ (lfP A I I' hij) = lfs _ (lfP A I I' hij.symm) := by
    ext v
    rw [lfs_apply, lfs_apply, ← finsum_comp_equiv (Equiv.neg ℤ)]
    exact finsum_congr fun n => by rw [Equiv.neg_apply, hP]
  rw [Om, Om, this, add_comm (A.level i • _)]

end

theorem gaudin {E : Type} [Ring E] [Algebra ℂ E] {N : ℕ} (W : Fin N → Fin N → E)
    (hsym : ∀ i j, W i j = W j i)
    (h3 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Commute (W i j) (W i k + W j k))
    (h4 : ∀ i j k l, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l → Commute (W i j) (W k l))
    (z : Fin N → ℂ) (hz : Function.Injective z) (i j : Fin N) :
    Commute (∑ k ∈ Finset.univ.erase i, (z i - z k)⁻¹ • W i k)
      (∑ k ∈ Finset.univ.erase j, (z j - z k)⁻¹ • W j k) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  have e1 : ∑ k ∈ Finset.univ.erase i, (z i - z k)⁻¹ • W i k = (z i - z j)⁻¹ • W i j +
      ∑ k ∈ (Finset.univ.erase i).erase j, (z i - z k)⁻¹ • W i k :=
    (Finset.add_sum_erase _ _ (by simp [Ne.symm hij])).symm
  have e2 : ∑ k ∈ Finset.univ.erase j, (z j - z k)⁻¹ • W j k = -((z i - z j)⁻¹ • W i j) +
      ∑ k ∈ (Finset.univ.erase i).erase j, (z j - z k)⁻¹ • W j k := by
    rw [Finset.erase_right_comm, ← Finset.add_sum_erase _ _ (show i ∈ Finset.univ.erase j by simp [hij]),
      hsym j i, ← neg_sub (z i) (z j), inv_neg, neg_smul]
  rw [e1, e2]
  set S := (Finset.univ.erase i).erase j
  have hS : ∀ k ∈ S, i ≠ k ∧ j ≠ k := fun k hk => by
    simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hk
    exact ⟨Ne.symm hk.2, Ne.symm hk.1⟩
  have hAB : (∑ k ∈ S, (z i - z k)⁻¹ • W i k) * (∑ k ∈ S, (z j - z k)⁻¹ • W j k) -
      (∑ k ∈ S, (z j - z k)⁻¹ • W j k) * (∑ k ∈ S, (z i - z k)⁻¹ • W i k) =
      ∑ k ∈ S, ((z i - z k)⁻¹ * (z j - z k)⁻¹) • (W i k * W j k - W j k * W i k) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := S) (t := S)
      (f := fun a b => ((z j - z a)⁻¹ • W j a) * ((z i - z b)⁻¹ • W i b)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
      rw [mul_comm (z j - z k)⁻¹]
    · intro l hl hlk
      have := (h4 i k j l (hS k hk).1 (hS l hl).2 hij (hS l hl).1 (hS k hk).2.symm (Ne.symm hlk)).eq
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, this]
      rw [mul_comm (z j - z l)⁻¹, sub_self]
    · exact fun h => absurd hk h
  have key : ∀ k ∈ S, (z i - z j)⁻¹ • (W i j * ((z j - z k)⁻¹ • W j k) - ((z j - z k)⁻¹ • W j k) * W i j)
      + (z i - z j)⁻¹ • (W i j * ((z i - z k)⁻¹ • W i k) - ((z i - z k)⁻¹ • W i k) * W i j)
      + ((z i - z k)⁻¹ * (z j - z k)⁻¹) • (W i k * W j k - W j k * W i k) = 0 := by
    intro k hk
    obtain ⟨hi, hj⟩ := hS k hk
    have a1 := (h3 i j k hij hi hj).eq
    have a2 := (h3 i k j hi hij hj.symm).eq
    rw [hsym k j] at a2
    have b1 : W i j * W j k - W j k * W i j = -(W i j * W i k - W i k * W i j) := by
      rw [mul_add, add_mul] at a1
      rw [eq_neg_iff_add_eq_zero, sub_add_sub_comm, sub_eq_zero, add_comm, a1, add_comm]
    have b2 : W i k * W j k - W j k * W i k = W i j * W i k - W i k * W i j := by
      rw [mul_add, add_mul] at a2
      rw [sub_eq_sub_iff_add_eq_add, add_comm, a2]
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    rw [b1, b2, smul_smul, smul_smul, smul_neg, ← neg_smul, ← add_smul, ← add_smul]
    have z1 : z i - z j ≠ 0 := sub_ne_zero.2 (hz.ne hij)
    have z2 : z i - z k ≠ 0 := sub_ne_zero.2 (hz.ne hi)
    have z3 : z j - z k ≠ 0 := sub_ne_zero.2 (hz.ne hj)
    have : -((z i - z j)⁻¹ * (z j - z k)⁻¹) + (z i - z j)⁻¹ * (z i - z k)⁻¹ +
        (z i - z k)⁻¹ * (z j - z k)⁻¹ = 0 := by
      field_simp; ring
    rw [this, zero_smul]
  rw [commute_iff_eq, ← sub_eq_zero]
  have s : ∀ (c : ℂ) (X A B : E), (c • X + A) * (-(c • X) + B) - (-(c • X) + B) * (c • X + A) =
      c • (X * B - B * X) + c • (X * A - A * X) + (A * B - B * A) := by
    intros
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub, smul_add, mul_neg, neg_mul]
    module
  rw [s, hAB, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero key

theorem comm_sum_all {E : Type} [Ring E] {N : ℕ} (X : E) (f : Fin N → E) (i j : Fin N) (hij : i ≠ j)
    (h : Commute X (f i + f j)) (h' : ∀ k, i ≠ k → j ≠ k → Commute X (f k)) :
    Commute X (∑ k, f k) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (show j ∈ Finset.univ.erase i by simp [hij.symm]), ← add_assoc]
  refine h.add_right (Commute.sum_right _ _ _ fun k hk => ?_)
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
  exact h' k (Ne.symm hk.2) (Ne.symm hk.1)

end GaudinAff

open GaudinAff in
theorem OMA.solution : type_of% @OMA.S_arxiv_1804_01480_c2.main := by
  intro g _ _ κ hs hinv ι _ _ I I' hd N V _ _ A z hz
  refine ⟨fun i j hij v => ?_, ?_⟩
  · have := lfP A I I' hij v
    simpa [Function.support, P, LinearMap.sum_apply] using this
  let W : Fin N → Fin N → Module.End ℂ V := fun i j => if h : i ≠ j then Om A I I' i j h else 0
  have hW : ∀ i j (h : i ≠ j), W i j = Om A I I' i j h := fun i j h => dif_pos h
  refine ⟨fun i => ∑ k ∈ Finset.univ.erase i, (z i - z k)⁻¹ • W i k, ?_, ?_, ?_, ?_⟩
  · intro i v
    rw [hamiltonian, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [LinearMap.smul_apply, hW i k (Finset.ne_of_mem_erase hk).symm, Om_apply]
  · refine gaudin W ?_ ?_ ?_ z hz
    · intro i j
      by_cases h : i = j
      · rw [h]
      · rw [hW i j h, hW j i (Ne.symm h)]; exact Om_symm A I I' hs hd h
    · intro i j k h1 h2 h3
      rw [hW _ _ h1, hW _ _ h2, hW _ _ h3]; exact Om3 A I I' hs hinv hd h1 h2 h3
    · intro i j k l h1 h2 h3 h4 h5 h6
      rw [hW _ _ h1, hW _ _ h2]; exact Om4 A I I' h1 h2 h3 h4 h5 h6
  · intro i n x
    refine Commute.sum_left _ _ _ fun k hk => Commute.smul_left ?_ _
    have h := (Finset.ne_of_mem_erase hk).symm
    rw [hW i k h]
    exact comm_sum_all _ (fun k => A.J k n x) i k h (Om_J A I I' hs hinv hd h n x)
      fun l h1 h2 => Om_J' A I I' h h1 h2 n x
  · intro i
    refine Commute.sum_left _ _ _ fun k hk => Commute.smul_left ?_ _
    have h := (Finset.ne_of_mem_erase hk).symm
    rw [hW i k h]
    exact comm_sum_all _ A.D i k h (Om_D A I I' h) fun l h1 h2 => Om_D' A I I' h h1 h2
