import OMAStatements.S_mo_236590_c2

open Polynomial OMA.S_mo_236590_c2

namespace PointedCover

variable {K F : Type} [Field K] [Field F] [Algebra K F]
  {A : Subalgebra K F} {d : F → ℕ}

lemma poly_mem (S : Subalgebra K F) {x : F} (hx : x ∈ S) (p : K[X]) :
    aeval x p ∈ S :=
  (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)) (p.aeval_mem_adjoin_singleton K x)

variable (h : PoleOrder A d)
include h

lemma dz : d 0 = 0 := by simpa using h.const 0

lemma nz {u : F} (hu : 0 < d u) : u ≠ 0 := by
  rintro rfl
  rw [dz h] at hu
  omega

lemma pole_pow {x : F} (hx : x ∈ A) (hpos : 0 < d x) (n : ℕ) :
    d (x ^ n) = n * d x := by
  induction n with
  | zero => simpa using h.const 1
  | succ n ih =>
    rw [pow_succ, h.mul (A.pow_mem hx n) hx (pow_ne_zero n (nz h hpos)) (nz h hpos),
      ih, Nat.succ_mul]

lemma eval_order {x : F} (hx : x ∈ A) (dx : d x = 2) (p : K[X]) :
    d (aeval x p) = 2 * p.natDegree := by
  have xn := nz h (show 0 < d x by omega)
  by_cases hp : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hp, aeval_C, h.const, natDegree_C, mul_zero]
  refine degree_pos_induction_on (P := fun t : K[X] => d (aeval x t) = 2 * t.natDegree)
    p (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hp)) ?_ ?_ ?_
  · intro a ha
    rw [map_mul, aeval_C, aeval_X, h.mul (A.algebraMap_mem _) hx
      ((map_ne_zero_iff _ (algebraMap K F).injective).mpr ha) xn,
      h.const, dx, natDegree_C_mul_X _ ha]
  · intro t ht ih
    have ht0 := natDegree_pos_iff_degree_pos.mpr ht
    rw [map_mul, aeval_X, h.mul (poly_mem A hx t) hx (nz h (by omega)) xn,
      ih, dx, natDegree_mul_X (ne_zero_of_degree_gt ht)]
    omega
  · intro t a ht ih
    have ht0 := natDegree_pos_iff_degree_pos.mpr ht
    rw [map_add, aeval_C, h.add (poly_mem A hx t) (A.algebraMap_mem a)
      (by rw [h.const]; omega), h.const, max_eq_left (Nat.zero_le _), ih, natDegree_add_C]

lemma trans_x {x : F} (hx : x ∈ A) (dx : d x = 2) : Transcendental K x := by
  apply transcendental_iff.mpr
  intro p hp
  have de := eval_order h hx dx p
  rw [hp, dz h] at de
  rw [eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega)] at hp ⊢
  rw [aeval_C] at hp
  rw [(map_eq_zero_iff _ (algebraMap K F).injective).mp hp, C_0]

/- The least odd pole order and the double pole give two generators
   over K[x]. Cancel the highest pole and proceed by descent. -/
lemma span_two {x z : F} (hx : x ∈ A) (dx : d x = 2) (hz : z ∈ A)
    (odd : d z % 2 = 1) (least : ∀ u ∈ A, d u % 2 = 1 → d z ≤ d u)
    (u : F) (hu : u ∈ A) :
    ∃ p q : K[X], u = aeval x p + aeval x q * z := by
  induction u using WellFounded.induction (measure d).wf with
  | h u ih =>
    by_cases du : d u = 0
    · obtain ⟨c, hc⟩ := h.regular hu du
      exact ⟨C c, 0, by simp [hc]⟩
    have lift : ∃ p q : K[X], d (aeval x p + aeval x q * z) = d u := by
      by_cases even : d u % 2 = 0
      · refine ⟨X ^ (d u / 2), 0, ?_⟩
        rw [map_zero, zero_mul, add_zero, eval_order h hx dx, natDegree_X_pow]
        omega
      · have lb := least u hu (by omega)
        let n := (d u - d z) / 2
        refine ⟨0, X ^ n, ?_⟩
        rw [map_zero, zero_add, map_pow, aeval_X, h.mul (A.pow_mem hx n) hz
          (pow_ne_zero _ (nz h (by omega))) (nz h (by omega)),
          pole_pow h hx (by omega), dx]
        dsimp [n]
        omega
    obtain ⟨p, q, he⟩ := lift
    have hm := A.add_mem (poly_mem A hx p) (A.mul_mem (poly_mem A hx q) hz)
    obtain ⟨c, hc⟩ := h.cancel hu hm (by omega) he.symm
    obtain ⟨r, s, hrs⟩ := ih _ hc (A.sub_mem hu (A.mul_mem (A.algebraMap_mem c) hm))
    refine ⟨r + C c * p, s + C c * q, ?_⟩
    simp only [map_add, map_mul, aeval_C]
    linear_combination hrs

/- The conjugate of z is q(x) - z. Its difference from z is a Kummer
   generator. Parity forces the trace q(x) to have smaller pole order. -/
lemma kummer {x z : F} (hx : x ∈ A) (dx : d x = 2) (hz : z ∈ A)
    (odd : d z % 2 = 1) (least : ∀ u ∈ A, d u % 2 = 1 → d z ≤ d u)
    (two : (2 : K) ≠ 0) :
    ∃ y ∈ A, ∃ f : K[X], d y = d z ∧ f.natDegree = d z ∧ y ^ 2 = aeval x f := by
  obtain ⟨p, q, hq⟩ := span_two h hx dx hz odd least _ (A.pow_mem hz 2)
  have zn := nz h (show 0 < d z by omega)
  have eq := eval_order h hx dx q
  have ep := eval_order h hx dx p
  have small : d (aeval x q) < d z := by
    by_contra! ge
    have dq : d (aeval x q * z) = d (aeval x q) + d z :=
      h.mul (poly_mem A hx q) hz (nz h (by omega)) zn
    have de := pole_pow h hz (by omega) 2
    rw [hq, h.add (poly_mem A hx p) (A.mul_mem (poly_mem A hx q) hz) (by omega)] at de
    omega
  let y := algebraMap K F 2 * z + aeval x (-q)
  have ym : y ∈ A := A.add_mem (A.mul_mem (A.algebraMap_mem _) hz) (poly_mem A hx _)
  have dy : d y = d z := by
    have dt := h.mul (A.algebraMap_mem 2) hz
      ((map_ne_zero_iff _ (algebraMap K F).injective).mpr two) zn
    rw [h.const, zero_add] at dt
    have en := eval_order h hx dx (-q)
    rw [natDegree_neg] at en
    unfold y
    rw [h.add (A.mul_mem (A.algebraMap_mem _) hz) (poly_mem A hx (-q)) (by omega), dt]
    omega
  let f := 4 * p + q ^ 2
  have rel : y ^ 2 = aeval x f := by
    simp only [y, f, map_ofNat, map_add, map_mul, map_neg, map_pow]
    linear_combination 4 * hq
  refine ⟨y, ym, f, dy, ?_, rel⟩
  have de := pole_pow h ym (by omega) 2
  rw [rel, eval_order h hx dx] at de
  omega

omit h in
lemma independent {x y : F} {f : K[X]} (tx : Transcendental K x)
    (odd : f.natDegree % 2 = 1) (rel : y ^ 2 = aeval x f)
    (p q : K[X]) (eq : aeval x p = aeval x q * y) : p = 0 ∧ q = 0 := by
  have pe : p ^ 2 = q ^ 2 * f := by
    apply (transcendental_iff_injective.mp tx)
    rw [map_pow, map_mul, map_pow, eq, mul_pow, rel]
  have fn : f ≠ 0 := by
    rintro rfl
    simp at odd
  by_cases qn : q = 0
  · rw [qn, map_zero, zero_mul] at eq
    exact ⟨transcendental_iff.mp tx _ eq, qn⟩
  have deg := congrArg natDegree pe
  rw [natDegree_mul (pow_ne_zero _ qn) fn, natDegree_pow, natDegree_pow] at deg
  omega

omit h in
lemma double_factor (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L]
    {f : K[X]} (bad : ¬ f.Separable) :
    ∃ a : L, ∃ t : L[X], f.map (algebraMap K L) = (X - C a) ^ 2 * t := by
  let := IsAlgClosure.isAlgClosed K (K := L)
  rw [← separable_map (algebraMap K L), separable_def,
    isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L] at bad
  push Not at bad
  obtain ⟨a, ha, hd⟩ := bad
  rw [coe_aeval_eq_eval] at ha hd
  obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr (show IsRoot _ a from ha)
  rw [hr, derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul,
    eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hd
  obtain ⟨t, ht⟩ := dvd_iff_isRoot.mpr (show IsRoot r a from hd)
  exact ⟨a, t, by rw [hr, ht, sq, mul_assoc]⟩

omit h in
lemma geometric_span (L : Type) [Field L] [Algebra K L] [Algebra L F] [IsScalarTower K L F]
    {x y : F} {f : K[X]} (rel : y ^ 2 = aeval x f)
    (span : ∀ u ∈ A, ∃ p q : K[X], u = aeval x p + aeval x q * y)
    (w : F) (hw : w ∈ Algebra.adjoin L (A : Set F)) :
    ∃ p q : L[X], w = aeval x p + aeval x q * y := by
  induction hw using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨p, q, he⟩ := span u hu
    exact ⟨p.map (algebraMap K L), q.map (algebraMap K L), by
      rw [aeval_map_algebraMap, aeval_map_algebraMap, he]⟩
  | algebraMap c => exact ⟨C c, 0, by simp⟩
  | add u v _ _ ihu ihv =>
    obtain ⟨p, q, rfl⟩ := ihu
    obtain ⟨r, s, rfl⟩ := ihv
    exact ⟨p + r, q + s, by rw [map_add, map_add]; ring⟩
  | mul u v _ _ ihu ihv =>
    obtain ⟨p, q, rfl⟩ := ihu
    obtain ⟨r, s, rfl⟩ := ihv
    refine ⟨p * r + q * s * f.map (algebraMap K L), p * s + q * r, ?_⟩
    simp only [map_add, map_mul, aeval_map_algebraMap, ← rel]
    ring

/- A repeated geometric root a would make y/(x-a) integral. Its
   coefficient of y cannot be polynomial, even over the algebraic closure. -/
omit h in
lemma smooth_model (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L]
    [Algebra L F] [IsScalarTower K L F]
    (normal : IsIntegrallyClosedIn (Algebra.adjoin L (A : Set F)) F)
    {x y : F} {f : K[X]} (hx : x ∈ A) (tx : Transcendental K x)
    (odd : f.natDegree % 2 = 1) (rel : y ^ 2 = aeval x f)
    (span : ∀ u ∈ A, ∃ p q : K[X], u = aeval x p + aeval x q * y) :
    f.Separable := by
  by_contra bad
  obtain ⟨a, t, fact⟩ := double_factor L bad
  let B := Algebra.adjoin L (A : Set F)
  have xB : x ∈ B := Algebra.subset_adjoin hx
  have tl : Transcendental L x := tx.extendScalars L
  have eq : y ^ 2 = aeval x (f.map (algebraMap K L)) := by
    rw [aeval_map_algebraMap, rel]
  let b : L[X] := X - C a
  have bn : aeval x b ≠ 0 := fun he =>
    X_sub_C_ne_zero a (transcendental_iff.mp tl b he)
  let w := y / aeval x b
  have sqmem : w ^ 2 ∈ B := by
    have we : w ^ 2 = aeval x t := by
      unfold w
      rw [div_pow, eq, fact, map_mul, map_pow]
      exact mul_div_cancel_left₀ _ (pow_ne_zero 2 bn)
    rw [we]
    exact poly_mem B xB t
  have wm : w ∈ B := by
    obtain ⟨u, hu⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_pow_mem_subalgebra
      (by decide : 0 < (2 : ℕ)) sqmem
    exact hu ▸ u.property
  obtain ⟨p, q, he⟩ := geometric_span L rel span w wm
  have mulw : aeval x b * w = y := mul_div_cancel₀ _ bn
  rw [he] at mulw
  have eo : (f.map (algebraMap K L)).natDegree % 2 = 1 := by
    rwa [natDegree_map]
  have impossible := (independent tl eo eq (b * p) (1 - b * q) (by
    rw [map_sub _ (1 : L[X]), map_one, map_mul, map_mul]
    linear_combination mulw)).2
  have ev := congrArg (Polynomial.eval a) impossible
  simp [b] at ev

lemma build (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L]
    [Algebra L F] [IsScalarTower K L F]
    (normal : IsIntegrallyClosedIn (Algebra.adjoin L (A : Set F)) F)
    (two : (2 : K) ≠ 0) {m : ℕ} (odd : m % 2 = 1)
    (h2 : 2 ∉ gaps A d) (hm : m ∉ gaps A d)
    (least : ∀ u ∈ A, d u % 2 = 1 → m ≤ d u) : OddModel A d m := by
  obtain ⟨x, hx, dx⟩ := not_not.mp h2
  obtain ⟨z, hz, dz'⟩ := not_not.mp hm
  have tx := trans_x h hx dx
  obtain ⟨y, hy, f, dy, df, rel⟩ :=
    kummer h hx dx hz (dz'.symm ▸ odd) (by rw [dz']; exact least) two
  rw [dz'] at dy df
  have ofd : f.natDegree % 2 = 1 := df.symm ▸ odd
  have span := span_two h hx dx hy (by rwa [dy]) (by rw [dy]; exact least)
  refine ⟨x, hx, y, hy, f, dx, dy, tx, df,
    smooth_model L normal hx tx ofd rel span, rel, ?_⟩
  intro u hu
  obtain ⟨p, q, he⟩ := span u hu
  refine ⟨(p, q), he, ?_⟩
  rintro ⟨r, s⟩ hrs
  change u = aeval x r + aeval x s * y at hrs
  obtain ⟨e₁, e₂⟩ := independent tx ofd rel (r - p) (q - s) (by
    rw [map_sub, map_sub]
    linear_combination he - hrs)
  exact Prod.ext (sub_eq_zero.mp e₁) (sub_eq_zero.mp e₂).symm

lemma gap_one (nonempty : (gaps A d).Nonempty) : 1 ∈ gaps A d := by
  rintro ⟨u, hu, du⟩
  obtain ⟨n, hn⟩ := nonempty
  exact hn ⟨u ^ n, A.pow_mem hu n, by rw [pole_pow h hu (by omega), du, mul_one]⟩

lemma gap_three (hg : (gaps A d).encard = 2) (h2 : 2 ∉ gaps A d) :
    3 ∈ gaps A d := by
  obtain ⟨x, hx, dx⟩ := not_not.mp h2
  rintro ⟨z, hz, dz'⟩
  have only : ∀ n ∈ gaps A d, n = 1 := by
    intro n hn
    by_contra ne
    by_cases even : n % 2 = 0
    · exact hn ⟨x ^ (n / 2), A.pow_mem hx _, by rw [pole_pow h hx (by omega), dx]; omega⟩
    · let i := (n - 3) / 2
      apply hn
      refine ⟨x ^ i * z, A.mul_mem (A.pow_mem hx _) hz, ?_⟩
      rw [h.mul (A.pow_mem hx i) hz (pow_ne_zero _ (nz h (by omega))) (nz h (by omega)),
        pole_pow h hx (by omega), dx, dz']
      dsimp [i]
      omega
  have le : (gaps A d).encard ≤ 1 :=
    Set.encard_le_one_iff.mpr fun a b ha hb => (only a ha).trans (only b hb).symm
  rw [hg] at le
  norm_num at le

end PointedCover

open PointedCover

theorem OMA.solution : type_of% @OMA.S_mo_236590_c2.main := by
  intro K L F _ _ _ _ _ _ _ _ A d two normal h
  constructor
  · intro hg
    have g1 := gap_one h (Set.nonempty_of_encard_ne_zero (by rw [hg]; simp))
    have only := Set.encard_le_one_iff.mp hg.le
    have g2 : 2 ∉ gaps A d := fun he => by have := only 2 1 he g1; omega
    have g3 : 3 ∉ gaps A d := fun he => by have := only 3 1 he g1; omega
    apply build h L normal two (by decide) g2 g3
    intro u hu odd
    have ne : d u ≠ 1 := fun e => g1 ⟨u, hu, e⟩
    omega
  · intro hg
    constructor
    · rintro ⟨x, hx, y, hy, f, dx, _⟩ he
      exact he ⟨x, hx, dx⟩
    intro g2
    have g1 := gap_one h (Set.nonempty_of_encard_ne_zero (by rw [hg]; simp))
    have g3 := gap_three h hg g2
    have g5 : 5 ∉ gaps A d := by
      obtain ⟨a, b, _, he⟩ := Set.encard_eq_two.mp hg
      rw [he] at g1 g3 ⊢
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at g1 g3 ⊢
      omega
    apply build h L normal two (by decide) g2 g5
    intro u hu odd
    have n1 : d u ≠ 1 := fun e => g1 ⟨u, hu, e⟩
    have n3 : d u ≠ 3 := fun e => g3 ⟨u, hu, e⟩
    omega
