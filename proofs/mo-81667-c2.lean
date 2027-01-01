import OMAStatements.S_mo_81667_c2

namespace OMA.P_mo_81667_c2

open OMA.S_mo_81667_c2
open scoped Pointwise

/-! ### Part 1: `r4Set` characterization and `r4` parity reduction -/

private lemma mem_r4Set_iff (n : ℕ) (a b c d : ℤ) :
    (a, b, c, d) ∈ r4Set n ↔ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (n : ℤ) := by
  unfold r4Set
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    have hb : ∀ x : ℤ, x ^ 2 ≤ (n : ℤ) → -(n : ℤ) ≤ x ∧ x ≤ (n : ℤ) := fun x hx => by
      have : x ^ 2 ≤ (n : ℤ) ^ 2 := by nlinarith
      constructor <;> nlinarith
    exact ⟨⟨hb a (by nlinarith), hb b (by nlinarith), hb c (by nlinarith), hb d (by nlinarith)⟩, h⟩

private lemma sq_mod_four (x : ℤ) : x ^ 2 % 4 = if x % 2 = 0 then 0 else 1 := by
  have h : x = 2 * (x / 2) + x % 2 := by omega
  have hr : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hr with hr | hr <;> (rw [h, hr]; ring_nf; omega)

private lemma r4_two_mul_even {m : ℕ} (hm : Even m) : r4 (2 * m) = r4 m := by
  unfold r4
  refine Finset.card_bij (fun q _ => ((q.1 + q.2.1) / 2, (q.1 - q.2.1) / 2,
      (q.2.2.1 + q.2.2.2) / 2, (q.2.2.1 - q.2.2.2) / 2)) ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩ hq
    rw [mem_r4Set_iff] at hq ⊢
    rcases hm with ⟨k, rfl⟩
    have ha := sq_mod_four a; have hb := sq_mod_four b; have hc := sq_mod_four c; have hd := sq_mod_four d
    have hpar : a % 2 = b % 2 ∧ c % 2 = d % 2 := by
      have hm4 : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 4 = 0 := by omega
      split_ifs at ha hb hc hd <;> omega
    have h1 : 2 * ((a + b) / 2) = a + b := by omega
    have h2 : 2 * ((a - b) / 2) = a - b := by omega
    have h3 : 2 * ((c + d) / 2) = c + d := by omega
    have h4 : 2 * ((c - d) / 2) = c - d := by omega
    have h4eq : 4 * (((a + b) / 2) ^ 2 + ((a - b) / 2) ^ 2 +
        ((c + d) / 2) ^ 2 + ((c - d) / 2) ^ 2) = 4 * ((k + k : ℕ) : ℤ) := by
      calc 4 * (((a + b) / 2) ^ 2 + ((a - b) / 2) ^ 2 +
            ((c + d) / 2) ^ 2 + ((c - d) / 2) ^ 2)
          = (2 * ((a + b) / 2)) ^ 2 + (2 * ((a - b) / 2)) ^ 2 +
            (2 * ((c + d) / 2)) ^ 2 + (2 * ((c - d) / 2)) ^ 2 := by ring
        _ = (a + b) ^ 2 + (a - b) ^ 2 + (c + d) ^ 2 + (c - d) ^ 2 := by rw [h1, h2, h3, h4]
        _ = 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by ring
        _ = 2 * ((2 * (k + k) : ℕ) : ℤ) := by rw [hq]
        _ = 4 * ((k + k : ℕ) : ℤ) := by push_cast; ring
    linarith
  · rintro ⟨a1, b1, c1, d1⟩ h1 ⟨a2, b2, c2, d2⟩ h2 heq
    rw [mem_r4Set_iff] at h1 h2
    rcases hm with ⟨k, rfl⟩
    have hpar : ∀ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (2 * (k + k) : ℕ) →
        a % 2 = b % 2 ∧ c % 2 = d % 2 := fun a b c d hq => by
      have ha := sq_mod_four a; have hb := sq_mod_four b; have hc := sq_mod_four c; have hd := sq_mod_four d
      have hm4 : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 4 = 0 := by omega
      split_ifs at ha hb hc hd <;> omega
    have hp1 := hpar a1 b1 c1 d1 h1
    have hp2 := hpar a2 b2 c2 d2 h2
    simp only [Prod.mk.injEq] at heq
    ext <;> dsimp only <;> omega
  · rintro ⟨x, y, z, w⟩ hq
    rw [mem_r4Set_iff] at hq
    rcases hm with ⟨k, rfl⟩
    refine ⟨(x + y, x - y, z + w, z - w), ?_, ?_⟩
    · rw [mem_r4Set_iff]; push_cast at hq ⊢; nlinarith
    · ext <;> dsimp only <;> omega

private lemma r4_two_mul_odd {m : ℕ} (hm : Odd m) : r4 (2 * m) = 3 * r4 m := by
  let S := r4Set (2 * m)
  let A := S.filter fun q => q.1 % 2 = q.2.1 % 2 ∧ q.2.2.1 % 2 = q.2.2.2 % 2
  let B := S.filter fun q => q.1 % 2 = q.2.2.1 % 2 ∧ q.2.1 % 2 = q.2.2.2 % 2
  let C := S.filter fun q => q.1 % 2 = q.2.2.2 % 2 ∧ q.2.1 % 2 = q.2.2.1 % 2
  have h2odd : ∀ q ∈ S, (q.1 % 2 = q.2.1 % 2 ∧ q.2.2.1 % 2 = q.2.2.2 % 2 ∧ q.1 % 2 ≠ q.2.2.1 % 2) ∨
      (q.1 % 2 = q.2.2.1 % 2 ∧ q.2.1 % 2 = q.2.2.2 % 2 ∧ q.1 % 2 ≠ q.2.1 % 2) ∨
      (q.1 % 2 = q.2.2.2 % 2 ∧ q.2.1 % 2 = q.2.2.1 % 2 ∧ q.1 % 2 ≠ q.2.1 % 2) := by
    rintro ⟨a, b, c, d⟩ hq
    rw [mem_r4Set_iff] at hq
    rcases hm with ⟨k, rfl⟩
    have ha := sq_mod_four a; have hb := sq_mod_four b; have hc := sq_mod_four c; have hd := sq_mod_four d
    have hm4 : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) % 4 = 2 := by omega
    dsimp only; split_ifs at ha hb hc hd <;> omega
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro q h1 h2
    rcases h2odd q (Finset.mem_filter.mp h1).1 with h | h | h <;>
      have := (Finset.mem_filter.mp h1).2 <;> have := (Finset.mem_filter.mp h2).2 <;> omega
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]; intro q h1 h2
    rcases h2odd q (Finset.mem_filter.mp h1).1 with h | h | h <;>
      have := (Finset.mem_filter.mp h1).2 <;> have := (Finset.mem_filter.mp h2).2 <;> omega
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]; intro q h1 h2
    rcases h2odd q (Finset.mem_filter.mp h1).1 with h | h | h <;>
      have := (Finset.mem_filter.mp h1).2 <;> have := (Finset.mem_filter.mp h2).2 <;> omega
  have hunion : S = A ∪ B ∪ C := by
    ext q; simp only [Finset.mem_union, A, B, C, Finset.mem_filter]
    constructor
    · intro hq
      rcases h2odd q hq with h | h | h
      · exact Or.inl (Or.inl ⟨hq, h.1, h.2.1⟩)
      · exact Or.inl (Or.inr ⟨hq, h.1, h.2.1⟩)
      · exact Or.inr ⟨hq, h.1, h.2.1⟩
    · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) <;> exact hq
  have hA_eq_B : A.card = B.card :=
    Finset.card_bij (fun q _ => (q.1, q.2.2.1, q.2.1, q.2.2.2))
      (by rintro ⟨a, b, c, d⟩ hq
          simp only [A, B, S, Finset.mem_filter, mem_r4Set_iff] at hq ⊢
          exact ⟨by linarith, hq.2.1, hq.2.2⟩)
      (by rintro ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h; simp only [Prod.mk.injEq] at h; ext <;> simp [h])
      (by rintro ⟨a, b, c, d⟩ hq
          exact ⟨(a, c, b, d), by
            simp only [A, B, S, Finset.mem_filter, mem_r4Set_iff] at hq ⊢
            exact ⟨by linarith, hq.2.1, hq.2.2⟩, rfl⟩)
  have hA_eq_C : A.card = C.card :=
    Finset.card_bij (fun q _ => (q.1, q.2.2.2, q.2.2.1, q.2.1))
      (by rintro ⟨a, b, c, d⟩ hq
          simp only [A, C, S, Finset.mem_filter, mem_r4Set_iff] at hq ⊢
          exact ⟨by linarith, hq.2.1, hq.2.2.symm⟩)
      (by rintro ⟨_, _, _, _⟩ _ ⟨_, _, _, _⟩ _ h; simp only [Prod.mk.injEq] at h; ext <;> simp [h])
      (by rintro ⟨a, b, c, d⟩ hq
          exact ⟨(a, d, c, b), by
            simp only [A, C, S, Finset.mem_filter, mem_r4Set_iff] at hq ⊢
            exact ⟨by linarith, hq.2.1, hq.2.2.symm⟩, rfl⟩)
  have hA_eq : A.card = r4 m := by
    unfold r4
    refine Finset.card_bij (fun q _ => ((q.1 + q.2.1) / 2, (q.1 - q.2.1) / 2,
        (q.2.2.1 + q.2.2.2) / 2, (q.2.2.1 - q.2.2.2) / 2)) ?_ ?_ ?_
    · rintro ⟨a, b, c, d⟩ hq
      simp only [A, S, Finset.mem_filter, mem_r4Set_iff] at hq ⊢
      have h1 : 2 * ((a + b) / 2) = a + b := by omega
      have h2 : 2 * ((a - b) / 2) = a - b := by omega
      have h3 : 2 * ((c + d) / 2) = c + d := by omega
      have h4 : 2 * ((c - d) / 2) = c - d := by omega
      have h4eq : 4 * (((a + b) / 2) ^ 2 + ((a - b) / 2) ^ 2 +
          ((c + d) / 2) ^ 2 + ((c - d) / 2) ^ 2) = 4 * (m : ℤ) := by
        calc 4 * (((a + b) / 2) ^ 2 + ((a - b) / 2) ^ 2 +
              ((c + d) / 2) ^ 2 + ((c - d) / 2) ^ 2)
            = (2 * ((a + b) / 2)) ^ 2 + (2 * ((a - b) / 2)) ^ 2 +
              (2 * ((c + d) / 2)) ^ 2 + (2 * ((c - d) / 2)) ^ 2 := by ring
          _ = (a + b) ^ 2 + (a - b) ^ 2 + (c + d) ^ 2 + (c - d) ^ 2 := by rw [h1, h2, h3, h4]
          _ = 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by ring
          _ = 2 * ((2 * m : ℕ) : ℤ) := by rw [hq.1]
          _ = 4 * (m : ℤ) := by push_cast; ring
      linarith
    · rintro ⟨a1, b1, c1, d1⟩ h1 ⟨a2, b2, c2, d2⟩ h2 heq
      simp only [A, S, Finset.mem_filter, mem_r4Set_iff] at h1 h2
      simp only [Prod.mk.injEq] at heq
      ext <;> dsimp only <;> omega
    · rintro ⟨x, y, z, w⟩ hq
      rw [mem_r4Set_iff] at hq
      refine ⟨(x + y, x - y, z + w, z - w), ?_, ?_⟩
      · simp only [A, S, Finset.mem_filter, mem_r4Set_iff]
        refine ⟨by push_cast; nlinarith, by omega, by omega⟩
      · ext <;> dsimp only <;> omega
  show S.card = 3 * r4 m
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
    Finset.card_union_of_disjoint hAB, ← hA_eq_B, ← hA_eq_C, hA_eq]
  omega

private lemma r4_pow_two_mul_odd {l m : ℕ} (hl : 1 ≤ l) (hm : Odd m) :
    r4 (2 ^ l * m) = 3 * r4 m := by
  induction l with
  | zero => omega
  | succ l ih =>
    cases l with
    | zero => simpa using r4_two_mul_odd hm
    | succ r =>
      rw [show 2 ^ (r + 1 + 1) * m = 2 * (2 ^ (r + 1) * m) by ring]
      rw [r4_two_mul_even ⟨2 ^ r * m, by ring⟩, ih (by omega)]

/-! ### Part 2: Hurwitz quaternions (doubled integer coordinates) -/

private structure Hurw where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  h1 : a % 2 = b % 2
  h2 : a % 2 = c % 2
  h3 : a % 2 = d % 2

private lemma Hurw.ext {x y : Hurw} (ha : x.a = y.a) (hb : x.b = y.b)
    (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp only at ha hb hc hd; subst ha hb hc hd; rfl

private lemma Hurw.mul_par_aux {xa xb xc xd ya yb yc yd : ℤ}
    (hx1 : xa % 2 = xb % 2) (hx2 : xa % 2 = xc % 2) (hx3 : xa % 2 = xd % 2)
    (hy1 : ya % 2 = yb % 2) (hy2 : ya % 2 = yc % 2) (hy3 : ya % 2 = yd % 2) :
    let u0 := xa * ya - xb * yb - xc * yc - xd * yd
    let u1 := xa * yb + xb * ya + xc * yd - xd * yc
    let u2 := xa * yc - xb * yd + xc * ya + xd * yb
    let u3 := xa * yd + xb * yc - xc * yb + xd * ya
    u0 % 2 = 0 ∧ u1 % 2 = 0 ∧ u2 % 2 = 0 ∧ u3 % 2 = 0 ∧
    (u0 / 2) % 2 = (u1 / 2) % 2 ∧ (u0 / 2) % 2 = (u2 / 2) % 2 ∧ (u0 / 2) % 2 = (u3 / 2) % 2 := by
  have hx : xa = 2 * (xa / 2) + xa % 2 ∧ xb = 2 * (xb / 2) + xa % 2 ∧
      xc = 2 * (xc / 2) + xa % 2 ∧ xd = 2 * (xd / 2) + xa % 2 := ⟨by omega, by omega, by omega, by omega⟩
  have hy : ya = 2 * (ya / 2) + ya % 2 ∧ yb = 2 * (yb / 2) + ya % 2 ∧
      yc = 2 * (yc / 2) + ya % 2 ∧ yd = 2 * (yd / 2) + ya % 2 := ⟨by omega, by omega, by omega, by omega⟩
  set px := xa % 2
  set py := ya % 2
  have hpx : px = 0 ∨ px = 1 := by omega
  have hpy : py = 0 ∨ py = 1 := by omega
  rcases hpx with hpx | hpx <;> rcases hpy with hpy | hpy <;>
    (rw [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2, hpx, hpy]
     dsimp only; refine ⟨by ring_nf; omega, by ring_nf; omega, by ring_nf; omega, by ring_nf; omega,
       by ring_nf; omega, by ring_nf; omega, by ring_nf; omega⟩)

private instance : Zero Hurw := ⟨⟨0, 0, 0, 0, rfl, rfl, rfl⟩⟩
private instance : One Hurw := ⟨⟨2, 0, 0, 0, by omega, by omega, by omega⟩⟩
private instance : Add Hurw := ⟨fun x y =>
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d,
   by have := x.h1; have := y.h1; omega,
   by have := x.h2; have := y.h2; omega,
   by have := x.h3; have := y.h3; omega⟩⟩
private instance : Neg Hurw := ⟨fun x =>
  ⟨-x.a, -x.b, -x.c, -x.d,
   by have := x.h1; omega, by have := x.h2; omega, by have := x.h3; omega⟩⟩
private instance : Sub Hurw := ⟨fun x y =>
  ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d,
   by have := x.h1; have := y.h1; omega,
   by have := x.h2; have := y.h2; omega,
   by have := x.h3; have := y.h3; omega⟩⟩
private instance : Mul Hurw := ⟨fun x y =>
  let hp := Hurw.mul_par_aux x.h1 x.h2 x.h3 y.h1 y.h2 y.h3
  ⟨(x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d) / 2,
   (x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c) / 2,
   (x.a * y.c - x.b * y.d + x.c * y.a + x.d * y.b) / 2,
   (x.a * y.d + x.b * y.c - x.c * y.b + x.d * y.a) / 2,
   hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩⟩

private lemma mul_a_eq (x y : Hurw) : 2 * (x * y).a = x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d := by
  have hp := Hurw.mul_par_aux x.h1 x.h2 x.h3 y.h1 y.h2 y.h3
  show 2 * ((x.a * y.a - x.b * y.b - x.c * y.c - x.d * y.d) / 2) = _; omega
private lemma mul_b_eq (x y : Hurw) : 2 * (x * y).b = x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c := by
  have hp := Hurw.mul_par_aux x.h1 x.h2 x.h3 y.h1 y.h2 y.h3
  show 2 * ((x.a * y.b + x.b * y.a + x.c * y.d - x.d * y.c) / 2) = _; omega
private lemma mul_c_eq (x y : Hurw) : 2 * (x * y).c = x.a * y.c - x.b * y.d + x.c * y.a + x.d * y.b := by
  have hp := Hurw.mul_par_aux x.h1 x.h2 x.h3 y.h1 y.h2 y.h3
  show 2 * ((x.a * y.c - x.b * y.d + x.c * y.a + x.d * y.b) / 2) = _; omega
private lemma mul_d_eq (x y : Hurw) : 2 * (x * y).d = x.a * y.d + x.b * y.c - x.c * y.b + x.d * y.a := by
  have hp := Hurw.mul_par_aux x.h1 x.h2 x.h3 y.h1 y.h2 y.h3
  show 2 * ((x.a * y.d + x.b * y.c - x.c * y.b + x.d * y.a) / 2) = _; omega

private lemma add_a (x y : Hurw) : (x + y).a = x.a + y.a := rfl
private lemma add_b (x y : Hurw) : (x + y).b = x.b + y.b := rfl
private lemma add_c (x y : Hurw) : (x + y).c = x.c + y.c := rfl
private lemma add_d (x y : Hurw) : (x + y).d = x.d + y.d := rfl
private lemma neg_a (x : Hurw) : (-x).a = -x.a := rfl
private lemma neg_b (x : Hurw) : (-x).b = -x.b := rfl
private lemma neg_c (x : Hurw) : (-x).c = -x.c := rfl
private lemma neg_d (x : Hurw) : (-x).d = -x.d := rfl
private lemma sub_a (x y : Hurw) : (x - y).a = x.a - y.a := rfl
private lemma sub_b (x y : Hurw) : (x - y).b = x.b - y.b := rfl
private lemma sub_c (x y : Hurw) : (x - y).c = x.c - y.c := rfl
private lemma sub_d (x y : Hurw) : (x - y).d = x.d - y.d := rfl
private lemma zero_a : (0 : Hurw).a = 0 := rfl
private lemma zero_b : (0 : Hurw).b = 0 := rfl
private lemma zero_c : (0 : Hurw).c = 0 := rfl
private lemma zero_d : (0 : Hurw).d = 0 := rfl
private lemma one_a : (1 : Hurw).a = 2 := rfl
private lemma one_b : (1 : Hurw).b = 0 := rfl
private lemma one_c : (1 : Hurw).c = 0 := rfl
private lemma one_d : (1 : Hurw).d = 0 := rfl

private instance : Ring Hurw where
  add_assoc x y z := Hurw.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := Hurw.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero x := Hurw.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  neg_add_cancel x := Hurw.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm x y := Hurw.ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg x y := Hurw.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib x y z := Hurw.ext
    (by have h := mul_a_eq x (y + z); rw [add_a, add_b, add_c, add_d] at h; rw [add_a]; linarith [mul_a_eq x y, mul_a_eq x z])
    (by have h := mul_b_eq x (y + z); rw [add_a, add_b, add_c, add_d] at h; rw [add_b]; linarith [mul_b_eq x y, mul_b_eq x z])
    (by have h := mul_c_eq x (y + z); rw [add_a, add_b, add_c, add_d] at h; rw [add_c]; linarith [mul_c_eq x y, mul_c_eq x z])
    (by have h := mul_d_eq x (y + z); rw [add_a, add_b, add_c, add_d] at h; rw [add_d]; linarith [mul_d_eq x y, mul_d_eq x z])
  right_distrib x y z := Hurw.ext
    (by have h := mul_a_eq (x + y) z; rw [add_a, add_b, add_c, add_d] at h; rw [add_a]; linarith [mul_a_eq x z, mul_a_eq y z])
    (by have h := mul_b_eq (x + y) z; rw [add_a, add_b, add_c, add_d] at h; rw [add_b]; linarith [mul_b_eq x z, mul_b_eq y z])
    (by have h := mul_c_eq (x + y) z; rw [add_a, add_b, add_c, add_d] at h; rw [add_c]; linarith [mul_c_eq x z, mul_c_eq y z])
    (by have h := mul_d_eq (x + y) z; rw [add_a, add_b, add_c, add_d] at h; rw [add_d]; linarith [mul_d_eq x z, mul_d_eq y z])
  zero_mul x := Hurw.ext
    (by have h := mul_a_eq 0 x; rw [zero_a, zero_b, zero_c, zero_d] at h; rw [zero_a]; linarith)
    (by have h := mul_b_eq 0 x; rw [zero_a, zero_b, zero_c, zero_d] at h; rw [zero_b]; linarith)
    (by have h := mul_c_eq 0 x; rw [zero_a, zero_b, zero_c, zero_d] at h; rw [zero_c]; linarith)
    (by have h := mul_d_eq 0 x; rw [zero_a, zero_b, zero_c, zero_d] at h; rw [zero_d]; linarith)
  mul_zero x := Hurw.ext
    (by have h := mul_a_eq x 0; rw [zero_a, zero_b, zero_c, zero_d] at h; rw [zero_a]; linarith)
    (by have h := mul_b_eq x 0; rw [zero_a, zero_b, zero_c, zero_d] at h; rw [zero_b]; linarith)
    (by have h := mul_c_eq x 0; rw [zero_a, zero_b, zero_c, zero_d] at h; rw [zero_c]; linarith)
    (by have h := mul_d_eq x 0; rw [zero_a, zero_b, zero_c, zero_d] at h; rw [zero_d]; linarith)
  mul_assoc x y z := by
    have hL1 := mul_a_eq (x * y) z; have hL2 := mul_b_eq (x * y) z; have hL3 := mul_c_eq (x * y) z; have hL4 := mul_d_eq (x * y) z
    have hR1 := mul_a_eq x (y * z); have hR2 := mul_b_eq x (y * z); have hR3 := mul_c_eq x (y * z); have hR4 := mul_d_eq x (y * z)
    have hxy1 := mul_a_eq x y; have hxy2 := mul_b_eq x y; have hxy3 := mul_c_eq x y; have hxy4 := mul_d_eq x y
    have hyz1 := mul_a_eq y z; have hyz2 := mul_b_eq y z; have hyz3 := mul_c_eq y z; have hyz4 := mul_d_eq y z
    exact Hurw.ext
      (by linarith [show 4 * ((x * y) * z).a = 4 * (x * (y * z)).a by linear_combination 2 * hL1 + z.a * hxy1 - z.b * hxy2 - z.c * hxy3 - z.d * hxy4 - 2 * hR1 - x.a * hyz1 + x.b * hyz2 + x.c * hyz3 + x.d * hyz4])
      (by linarith [show 4 * ((x * y) * z).b = 4 * (x * (y * z)).b by linear_combination 2 * hL2 + z.b * hxy1 + z.a * hxy2 + z.d * hxy3 - z.c * hxy4 - 2 * hR2 - x.a * hyz2 - x.b * hyz1 - x.c * hyz4 + x.d * hyz3])
      (by linarith [show 4 * ((x * y) * z).c = 4 * (x * (y * z)).c by linear_combination 2 * hL3 + z.c * hxy1 - z.d * hxy2 + z.a * hxy3 + z.b * hxy4 - 2 * hR3 - x.a * hyz3 + x.b * hyz4 - x.c * hyz1 - x.d * hyz2])
      (by linarith [show 4 * ((x * y) * z).d = 4 * (x * (y * z)).d by linear_combination 2 * hL4 + z.d * hxy1 + z.c * hxy2 - z.b * hxy3 + z.a * hxy4 - 2 * hR4 - x.a * hyz4 - x.b * hyz3 + x.c * hyz2 - x.d * hyz1])
  one_mul x := Hurw.ext
    (by have h := mul_a_eq 1 x; rw [one_a, one_b, one_c, one_d] at h; linarith)
    (by have h := mul_b_eq 1 x; rw [one_a, one_b, one_c, one_d] at h; linarith)
    (by have h := mul_c_eq 1 x; rw [one_a, one_b, one_c, one_d] at h; linarith)
    (by have h := mul_d_eq 1 x; rw [one_a, one_b, one_c, one_d] at h; linarith)
  mul_one x := Hurw.ext
    (by have h := mul_a_eq x 1; rw [one_a, one_b, one_c, one_d] at h; linarith)
    (by have h := mul_b_eq x 1; rw [one_a, one_b, one_c, one_d] at h; linarith)
    (by have h := mul_c_eq x 1; rw [one_a, one_b, one_c, one_d] at h; linarith)
    (by have h := mul_d_eq x 1; rw [one_a, one_b, one_c, one_d] at h; linarith)

private def conj (x : Hurw) : Hurw :=
  ⟨x.a, -x.b, -x.c, -x.d, by have := x.h1; omega, by have := x.h2; omega, by have := x.h3; omega⟩

private def ofInt (n : ℤ) : Hurw := ⟨2 * n, 0, 0, 0, by omega, by omega, by omega⟩

private def norm (x : Hurw) : ℤ := (x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2) / 4

private lemma four_norm (x : Hurw) : 4 * norm x = x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2 := by
  unfold norm
  have h : x.a = 2 * (x.a / 2) + x.a % 2 ∧ x.b = 2 * (x.b / 2) + x.a % 2 ∧
      x.c = 2 * (x.c / 2) + x.a % 2 ∧ x.d = 2 * (x.d / 2) + x.a % 2 :=
    ⟨by omega, by have := x.h1; omega, by have := x.h2; omega, by have := x.h3; omega⟩
  have hp : x.a % 2 = 0 ∨ x.a % 2 = 1 := by omega
  rcases hp with hp | hp <;> (rw [h.1, h.2.1, h.2.2.1, h.2.2.2, hp]; ring_nf; omega)

private lemma norm_nonneg (x : Hurw) : 0 ≤ norm x := by
  have := four_norm x; nlinarith

private def normNat (x : Hurw) : ℕ := (norm x).toNat

private lemma normNat_cast (x : Hurw) : (normNat x : ℤ) = norm x :=
  Int.toNat_of_nonneg (norm_nonneg x)

private lemma normNat_eq_zero {x : Hurw} : normNat x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h4 := four_norm x
    have hn : norm x = 0 := by have := normNat_cast x; omega
    exact Hurw.ext (by rw [zero_a]; nlinarith) (by rw [zero_b]; nlinarith) (by rw [zero_c]; nlinarith) (by rw [zero_d]; nlinarith)
  · rintro rfl; decide

private lemma norm_mul (x y : Hurw) : norm (x * y) = norm x * norm y := by
  have h1 := four_norm (x * y)
  have h2 := four_norm x
  have h3 := four_norm y
  have ha := mul_a_eq x y; have hb := mul_b_eq x y; have hc := mul_c_eq x y; have hd := mul_d_eq x y
  have h4 : 16 * norm (x * y) = 16 * (norm x * norm y) := by
    calc 16 * norm (x * y) = (2 * (x * y).a) ^ 2 + (2 * (x * y).b) ^ 2 +
            (2 * (x * y).c) ^ 2 + (2 * (x * y).d) ^ 2 := by linarith
      _ = (x.a ^ 2 + x.b ^ 2 + x.c ^ 2 + x.d ^ 2) * (y.a ^ 2 + y.b ^ 2 + y.c ^ 2 + y.d ^ 2) := by
          rw [ha, hb, hc, hd]; ring
      _ = 16 * (norm x * norm y) := by rw [← h2, ← h3]; ring
  omega

private lemma normNat_mul (x y : Hurw) : normNat (x * y) = normNat x * normNat y := by
  zify; rw [normNat_cast, normNat_cast, normNat_cast, norm_mul]

private lemma norm_conj (x : Hurw) : norm (conj x) = norm x := by
  have := four_norm (conj x); have := four_norm x; simp only [conj] at *; linarith

private lemma mul_conj (x : Hurw) : x * conj x = ofInt (norm x) := by
  have h4 := four_norm x
  refine Hurw.ext ?_ ?_ ?_ ?_
  · have := mul_a_eq x (conj x); simp only [conj, ofInt] at *; linarith
  · have := mul_b_eq x (conj x); simp only [conj, ofInt] at *; linarith
  · have := mul_c_eq x (conj x); simp only [conj, ofInt] at *; linarith
  · have := mul_d_eq x (conj x); simp only [conj, ofInt] at *; linarith

private lemma conj_mul (x : Hurw) : conj x * x = ofInt (norm x) := by
  have h4 := four_norm x
  refine Hurw.ext ?_ ?_ ?_ ?_
  · have := mul_a_eq (conj x) x; simp only [conj, ofInt] at *; linarith
  · have := mul_b_eq (conj x) x; simp only [conj, ofInt] at *; linarith
  · have := mul_c_eq (conj x) x; simp only [conj, ofInt] at *; linarith
  · have := mul_d_eq (conj x) x; simp only [conj, ofInt] at *; linarith

private lemma ofInt_mul_a (n : ℤ) (x : Hurw) : (ofInt n * x).a = n * x.a := by
  have h := mul_a_eq (ofInt n) x
  have ha : (ofInt n).a = 2 * n := rfl
  have hb : (ofInt n).b = 0 := rfl
  have hc : (ofInt n).c = 0 := rfl
  have hd : (ofInt n).d = 0 := rfl
  rw [ha, hb, hc, hd] at h; linarith
private lemma ofInt_mul_b (n : ℤ) (x : Hurw) : (ofInt n * x).b = n * x.b := by
  have h := mul_b_eq (ofInt n) x
  have ha : (ofInt n).a = 2 * n := rfl
  have hb : (ofInt n).b = 0 := rfl
  have hc : (ofInt n).c = 0 := rfl
  have hd : (ofInt n).d = 0 := rfl
  rw [ha, hb, hc, hd] at h; linarith
private lemma ofInt_mul_c (n : ℤ) (x : Hurw) : (ofInt n * x).c = n * x.c := by
  have h := mul_c_eq (ofInt n) x
  have ha : (ofInt n).a = 2 * n := rfl
  have hb : (ofInt n).b = 0 := rfl
  have hc : (ofInt n).c = 0 := rfl
  have hd : (ofInt n).d = 0 := rfl
  rw [ha, hb, hc, hd] at h; linarith
private lemma ofInt_mul_d (n : ℤ) (x : Hurw) : (ofInt n * x).d = n * x.d := by
  have h := mul_d_eq (ofInt n) x
  have ha : (ofInt n).a = 2 * n := rfl
  have hb : (ofInt n).b = 0 := rfl
  have hc : (ofInt n).c = 0 := rfl
  have hd : (ofInt n).d = 0 := rfl
  rw [ha, hb, hc, hd] at h; linarith

private lemma mul_ofInt (x : Hurw) (n : ℤ) : x * ofInt n = ofInt n * x := by
  have ha : (ofInt n).a = 2 * n := rfl
  have hb : (ofInt n).b = 0 := rfl
  have hc : (ofInt n).c = 0 := rfl
  have hd : (ofInt n).d = 0 := rfl
  refine Hurw.ext ?_ ?_ ?_ ?_
  · have h := mul_a_eq x (ofInt n); rw [ha, hb, hc, hd] at h; linarith [ofInt_mul_a n x]
  · have h := mul_b_eq x (ofInt n); rw [ha, hb, hc, hd] at h; linarith [ofInt_mul_b n x]
  · have h := mul_c_eq x (ofInt n); rw [ha, hb, hc, hd] at h; linarith [ofInt_mul_c n x]
  · have h := mul_d_eq x (ofInt n); rw [ha, hb, hc, hd] at h; linarith [ofInt_mul_d n x]

private lemma ofInt_add (m n : ℤ) : ofInt (m + n) = ofInt m + ofInt n :=
  Hurw.ext (by simp [ofInt, add_a]; ring) (by simp [ofInt, add_b]) (by simp [ofInt, add_c]) (by simp [ofInt, add_d])

private lemma ofInt_mul_ofInt (m n : ℤ) : ofInt (m * n) = ofInt m * ofInt n :=
  Hurw.ext (by rw [ofInt_mul_a]; dsimp [ofInt]; ring) (by rw [ofInt_mul_b]; dsimp [ofInt]; ring)
    (by rw [ofInt_mul_c]; dsimp [ofInt]; ring) (by rw [ofInt_mul_d]; dsimp [ofInt]; ring)

private lemma ofInt_one : ofInt 1 = 1 := rfl
private lemma ofInt_zero : ofInt 0 = 0 := rfl

private lemma norm_ofInt (n : ℤ) : norm (ofInt n) = n ^ 2 := by
  have := four_norm (ofInt n); simp only [ofInt] at *; linarith

private lemma left_euclidean (x y : Hurw) (hy : y ≠ 0) :
    ∃ q r : Hurw, x = q * y + r ∧ normNat r < normNat y := by
  set m : ℤ := norm y with hm_def
  have hm_pos : 0 < m := by
    have hne : normNat y ≠ 0 := mt normNat_eq_zero.mp hy
    have := normNat_cast y; omega
  set t : Hurw := x * conj y
  have hround : ∀ u : ℤ, ∃ a0 a1 : ℤ,
      (u - 2 * a0 * m) ^ 2 + (u - (2 * a1 + 1) * m) ^ 2 ≤ m ^ 2 ∧
      ((u - 2 * a0 * m) ^ 2 = m ^ 2 → (u - (2 * a1 + 1) * m) ^ 2 = 0) := fun u => by
    let r := u % (2 * m)
    have hr0 : 0 ≤ r := Int.emod_nonneg u (by omega)
    have hr1 : r < 2 * m := Int.emod_lt_of_pos u (by omega)
    have hu : u = 2 * m * (u / (2 * m)) + r := (Int.mul_ediv_add_emod u (2 * m)).symm
    by_cases hle : r ≤ m
    · refine ⟨u / (2 * m), u / (2 * m), ?_, ?_⟩
      · have h1 : u - 2 * (u / (2 * m)) * m = r := by linarith
        have h2 : u - (2 * (u / (2 * m)) + 1) * m = r - m := by linarith
        rw [h1, h2]; nlinarith
      · intro hsq
        have h1 : u - 2 * (u / (2 * m)) * m = r := by linarith
        have h2 : u - (2 * (u / (2 * m)) + 1) * m = r - m := by linarith
        rw [h1] at hsq; rw [h2]; nlinarith
    · refine ⟨u / (2 * m) + 1, u / (2 * m), ?_, ?_⟩
      · have h1 : u - 2 * (u / (2 * m) + 1) * m = r - 2 * m := by linarith
        have h2 : u - (2 * (u / (2 * m)) + 1) * m = r - m := by linarith
        rw [h1, h2]; nlinarith
      · intro hsq
        have h1 : u - 2 * (u / (2 * m) + 1) * m = r - 2 * m := by linarith
        have h2 : u - (2 * (u / (2 * m)) + 1) * m = r - m := by linarith
        rw [h1] at hsq; rw [h2]; nlinarith
  obtain ⟨a0, a1, ha_le, ha_eq⟩ := hround t.a
  obtain ⟨b0, b1, hb_le, hb_eq⟩ := hround t.b
  obtain ⟨c0, c1, hc_le, hc_eq⟩ := hround t.c
  obtain ⟨d0, d1, hd_le, hd_eq⟩ := hround t.d
  let q0 : Hurw := ⟨2 * a0, 2 * b0, 2 * c0, 2 * d0, by omega, by omega, by omega⟩
  let q1 : Hurw := ⟨2 * a1 + 1, 2 * b1 + 1, 2 * c1 + 1, 2 * d1 + 1, by omega, by omega, by omega⟩
  have hsum0 : 4 * norm (t - ofInt m * q0) =
      (t.a - 2 * a0 * m) ^ 2 + (t.b - 2 * b0 * m) ^ 2 + (t.c - 2 * c0 * m) ^ 2 + (t.d - 2 * d0 * m) ^ 2 := by
    have := four_norm (t - ofInt m * q0)
    simp only [sub_a, sub_b, sub_c, sub_d, ofInt_mul_a, ofInt_mul_b, ofInt_mul_c, ofInt_mul_d] at this
    dsimp only [q0] at this; linarith
  have hsum1 : 4 * norm (t - ofInt m * q1) =
      (t.a - (2 * a1 + 1) * m) ^ 2 + (t.b - (2 * b1 + 1) * m) ^ 2 +
      (t.c - (2 * c1 + 1) * m) ^ 2 + (t.d - (2 * d1 + 1) * m) ^ 2 := by
    have := four_norm (t - ofInt m * q1)
    simp only [sub_a, sub_b, sub_c, sub_d, ofInt_mul_a, ofInt_mul_b, ofInt_mul_c, ofInt_mul_d] at this
    dsimp only [q1] at this; linarith
  have hex : ∃ q : Hurw, norm (t - ofInt m * q) < m ^ 2 := by
    by_cases h0 : norm (t - ofInt m * q0) < m ^ 2
    · exact ⟨q0, h0⟩
    · refine ⟨q1, ?_⟩
      have htot : norm (t - ofInt m * q0) + norm (t - ofInt m * q1) ≤ m ^ 2 := by linarith
      have h0_nn := norm_nonneg (t - ofInt m * q0)
      have h1_nn := norm_nonneg (t - ofInt m * q1)
      nlinarith
  obtain ⟨q, hq⟩ := hex
  refine ⟨q, x - q * y, by abel, ?_⟩
  have hmul : (x - q * y) * conj y = t - ofInt m * q := by
    rw [sub_mul, mul_assoc, mul_conj, mul_ofInt]
  have hnorm_eq : norm (x - q * y) * m = norm (t - ofInt m * q) := by
    rw [← hmul, norm_mul, norm_conj]
  have hlt : norm (x - q * y) < m := by nlinarith
  have hc1 := normNat_cast (x - q * y); have hc2 := normNat_cast y
  omega

private lemma hurw_mul_left_cancel {a b c : Hurw} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have hsub : a * (b - c) = 0 := by rw [mul_sub, h, sub_self]
  have hn := congrArg normNat hsub
  rw [normNat_mul, normNat_eq_zero.mpr rfl] at hn
  have hbc : normNat (b - c) = 0 := (Nat.mul_eq_zero.mp hn).resolve_left (mt normNat_eq_zero.mp ha)
  exact sub_eq_zero.mp (normNat_eq_zero.mp hbc)

private lemma hurw_mul_right_cancel {a b c : Hurw} (ha : a ≠ 0) (h : b * a = c * a) : b = c := by
  have hsub : (b - c) * a = 0 := by rw [sub_mul, h, sub_self]
  have hn := congrArg normNat hsub
  rw [normNat_mul, normNat_eq_zero.mpr rfl] at hn
  have hbc : normNat (b - c) = 0 := (Nat.mul_eq_zero.mp hn).resolve_right (mt normNat_eq_zero.mp ha)
  exact sub_eq_zero.mp (normNat_eq_zero.mp hbc)

/-! ### Part 3: Units of `Hurw` (24 units) and `r_H(n) = 3 * r_4(n)` for odd `n` -/

private noncomputable def hurwSphere (n : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  let R : Finset ℤ := Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))
  (R ×ˢ R ×ˢ R ×ˢ R).filter fun q =>
    q.1 % 2 = q.2.1 % 2 ∧ q.1 % 2 = q.2.2.1 % 2 ∧ q.1 % 2 = q.2.2.2 % 2 ∧
    q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 = 4 * (n : ℤ)

private lemma mem_hurwSphere_iff (n : ℕ) (a b c d : ℤ) :
    (a, b, c, d) ∈ hurwSphere n ↔
      a % 2 = b % 2 ∧ a % 2 = c % 2 ∧ a % 2 = d % 2 ∧
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 4 * (n : ℤ) := by
  unfold hurwSphere
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · rintro ⟨h1, h2, h3, hs⟩
    have hb : ∀ x : ℤ, x ^ 2 ≤ 4 * (n : ℤ) → -(2 * (n : ℤ)) ≤ x ∧ x ≤ 2 * (n : ℤ) := fun x hx => by
      have hsq : x ^ 2 ≤ (2 * (n : ℤ)) ^ 2 := by
        cases n with
        | zero => simp at hx ⊢; exact hx
        | succ k => push_cast at hx ⊢; nlinarith
      constructor <;> nlinarith
    exact ⟨⟨hb a (by nlinarith), hb b (by nlinarith), hb c (by nlinarith), hb d (by nlinarith)⟩,
      h1, h2, h3, hs⟩

private lemma hurwUnit_card : (hurwSphere 1).card = 24 := by
  have : hurwSphere 1 =
      {(2, 0, 0, 0), (-2, 0, 0, 0), (0, 2, 0, 0), (0, -2, 0, 0),
       (0, 0, 2, 0), (0, 0, -2, 0), (0, 0, 0, 2), (0, 0, 0, -2),
       (1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, 1), (1, 1, -1, -1),
       (1, -1, 1, 1), (1, -1, 1, -1), (1, -1, -1, 1), (1, -1, -1, -1),
       (-1, 1, 1, 1), (-1, 1, 1, -1), (-1, 1, -1, 1), (-1, 1, -1, -1),
       (-1, -1, 1, 1), (-1, -1, 1, -1), (-1, -1, -1, 1), (-1, -1, -1, -1)} := by
    ext ⟨a, b, c, d⟩
    rw [mem_hurwSphere_iff]
    constructor
    · rintro ⟨h1, h2, h3, hs⟩
      norm_num at hs
      have hb : ∀ x : ℤ, x ^ 2 ≤ 4 → -2 ≤ x ∧ x ≤ 2 := fun x hx => ⟨by nlinarith, by nlinarith⟩
      have ha_b := hb a (by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d])
      have hb_b := hb b (by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d])
      have hc_b := hb c (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d])
      have hd_b := hb d (by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      have hp : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases hp with hp | hp
      · have hsq4 : ∀ x : ℤ, -2 ≤ x → x ≤ 2 → x % 2 = 0 → x ^ 2 = 0 ∨ x ^ 2 = 4 := fun x _ _ h => by
          have : x = -2 ∨ x = 0 ∨ x = 2 := by omega
          rcases this with rfl | rfl | rfl <;> norm_num
        have ha4 := hsq4 a ha_b.1 ha_b.2 hp
        have hb4 := hsq4 b hb_b.1 hb_b.2 (by omega)
        have hc4 := hsq4 c hc_b.1 hc_b.2 (by omega)
        have hd4 := hsq4 d hd_b.1 hd_b.2 (by omega)
        have hz : ∀ x : ℤ, x ^ 2 = 0 → x = 0 := fun x h => by nlinarith
        have htwo : ∀ x : ℤ, x ^ 2 = 4 → x = 2 ∨ x = -2 := fun x h => by
          rcases mul_eq_zero.mp (by linarith : (x - 2) * (x + 2) = 0) with h | h <;> [left; right] <;> linarith
        rcases ha4 with ha0 | ha4
        · have := hz a ha0; subst this
          rcases hb4 with hb0 | hb4
          · have := hz b hb0; subst this
            rcases hc4 with hc0 | hc4
            · have := hz c hc0; subst this
              rcases htwo d (by linarith) with rfl | rfl <;> simp
            · have := hz d (by nlinarith [sq_nonneg d]); subst this
              rcases htwo c hc4 with rfl | rfl <;> simp
          · have := hz c (by nlinarith [sq_nonneg c, sq_nonneg d]); subst this
            have := hz d (by nlinarith [sq_nonneg d]); subst this
            rcases htwo b hb4 with rfl | rfl <;> simp
        · have := hz b (by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]); subst this
          have := hz c (by nlinarith [sq_nonneg c, sq_nonneg d]); subst this
          have := hz d (by nlinarith [sq_nonneg d]); subst this
          rcases htwo a ha4 with rfl | rfl <;> simp
      · have h1a : a = -1 ∨ a = 1 := by omega
        have h1b : b = -1 ∨ b = 1 := by omega
        have h1c : c = -1 ∨ c = 1 := by omega
        have h1d : d = -1 ∨ d = 1 := by omega
        rcases h1a with rfl | rfl <;> rcases h1b with rfl | rfl <;>
          rcases h1c with rfl | rfl <;> rcases h1d with rfl | rfl <;> simp
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> norm_num
  rw [this]
  have h1 : (({(2, 0, 0, 0), (-2, 0, 0, 0), (0, 2, 0, 0), (0, -2, 0, 0),
       (0, 0, 2, 0), (0, 0, -2, 0), (0, 0, 0, 2), (0, 0, 0, -2)} : Finset (ℤ × ℤ × ℤ × ℤ))).card = 8 := by
    simp
  have h2 : (({(1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, 1), (1, 1, -1, -1),
       (1, -1, 1, 1), (1, -1, 1, -1), (1, -1, -1, 1), (1, -1, -1, -1),
       (-1, 1, 1, 1), (-1, 1, 1, -1), (-1, 1, -1, 1), (-1, 1, -1, -1),
       (-1, -1, 1, 1), (-1, -1, 1, -1), (-1, -1, -1, 1), (-1, -1, -1, -1)} : Finset (ℤ × ℤ × ℤ × ℤ))).card = 16 := by
    simp
  rw [show ({(2, 0, 0, 0), (-2, 0, 0, 0), (0, 2, 0, 0), (0, -2, 0, 0),
       (0, 0, 2, 0), (0, 0, -2, 0), (0, 0, 0, 2), (0, 0, 0, -2),
       (1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, 1), (1, 1, -1, -1),
       (1, -1, 1, 1), (1, -1, 1, -1), (1, -1, -1, 1), (1, -1, -1, -1),
       (-1, 1, 1, 1), (-1, 1, 1, -1), (-1, 1, -1, 1), (-1, 1, -1, -1),
       (-1, -1, 1, 1), (-1, -1, 1, -1), (-1, -1, -1, 1), (-1, -1, -1, -1)} : Finset (ℤ × ℤ × ℤ × ℤ)) =
      {(2, 0, 0, 0), (-2, 0, 0, 0), (0, 2, 0, 0), (0, -2, 0, 0),
       (0, 0, 2, 0), (0, 0, -2, 0), (0, 0, 0, 2), (0, 0, 0, -2)} ∪
      {(1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, 1), (1, 1, -1, -1),
       (1, -1, 1, 1), (1, -1, 1, -1), (1, -1, -1, 1), (1, -1, -1, -1),
       (-1, 1, 1, 1), (-1, 1, 1, -1), (-1, 1, -1, 1), (-1, 1, -1, -1),
       (-1, -1, 1, 1), (-1, -1, 1, -1), (-1, -1, -1, 1), (-1, -1, -1, -1)} by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]]
  rw [Finset.card_union_of_disjoint (by simp [Finset.disjoint_left]), h1, h2]

private def hω : Hurw := ⟨1, 1, 1, 1, rfl, rfl, rfl⟩
private def hω2 : Hurw := ⟨-1, 1, 1, 1, by omega, by omega, by omega⟩

private lemma hω_norm : normNat hω = 1 := by decide
private lemma hω2_norm : normNat hω2 = 1 := by decide
private lemma hω_a_eq : hω.a = 1 := rfl
private lemma hω_b_eq : hω.b = 1 := rfl
private lemma hω_c_eq : hω.c = 1 := rfl
private lemma hω_d_eq : hω.d = 1 := rfl
private lemma hω2_a_eq : hω2.a = -1 := rfl
private lemma hω2_b_eq : hω2.b = 1 := rfl
private lemma hω2_c_eq : hω2.c = 1 := rfl
private lemma hω2_d_eq : hω2.d = 1 := rfl

private lemma hω_mul_hω : hω * hω = hω2 :=
  Hurw.ext
    (by have h := mul_a_eq hω hω; rw [hω_a_eq, hω_b_eq, hω_c_eq, hω_d_eq] at h; rw [hω2_a_eq]; omega)
    (by have h := mul_b_eq hω hω; rw [hω_a_eq, hω_b_eq, hω_c_eq, hω_d_eq] at h; rw [hω2_b_eq]; omega)
    (by have h := mul_c_eq hω hω; rw [hω_a_eq, hω_b_eq, hω_c_eq, hω_d_eq] at h; rw [hω2_c_eq]; omega)
    (by have h := mul_d_eq hω hω; rw [hω_a_eq, hω_b_eq, hω_c_eq, hω_d_eq] at h; rw [hω2_d_eq]; omega)
private lemma hω_mul_hω2 : hω * hω2 = -1 :=
  Hurw.ext
    (by have h := mul_a_eq hω hω2; rw [hω_a_eq, hω_b_eq, hω_c_eq, hω_d_eq, hω2_a_eq, hω2_b_eq, hω2_c_eq, hω2_d_eq] at h; rw [neg_a, one_a]; omega)
    (by have h := mul_b_eq hω hω2; rw [hω_a_eq, hω_b_eq, hω_c_eq, hω_d_eq, hω2_a_eq, hω2_b_eq, hω2_c_eq, hω2_d_eq] at h; rw [neg_b, one_b]; omega)
    (by have h := mul_c_eq hω hω2; rw [hω_a_eq, hω_b_eq, hω_c_eq, hω_d_eq, hω2_a_eq, hω2_b_eq, hω2_c_eq, hω2_d_eq] at h; rw [neg_c, one_c]; omega)
    (by have h := mul_d_eq hω hω2; rw [hω_a_eq, hω_b_eq, hω_c_eq, hω_d_eq, hω2_a_eq, hω2_b_eq, hω2_c_eq, hω2_d_eq] at h; rw [neg_d, one_d]; omega)
private lemma hω2_mul_hω : hω2 * hω = -1 :=
  Hurw.ext
    (by have h := mul_a_eq hω2 hω; rw [hω_a_eq, hω_b_eq, hω_c_eq, hω_d_eq, hω2_a_eq, hω2_b_eq, hω2_c_eq, hω2_d_eq] at h; rw [neg_a, one_a]; omega)
    (by have h := mul_b_eq hω2 hω; rw [hω_a_eq, hω_b_eq, hω_c_eq, hω_d_eq, hω2_a_eq, hω2_b_eq, hω2_c_eq, hω2_d_eq] at h; rw [neg_b, one_b]; omega)
    (by have h := mul_c_eq hω2 hω; rw [hω_a_eq, hω_b_eq, hω_c_eq, hω_d_eq, hω2_a_eq, hω2_b_eq, hω2_c_eq, hω2_d_eq] at h; rw [neg_c, one_c]; omega)
    (by have h := mul_d_eq hω2 hω; rw [hω_a_eq, hω_b_eq, hω_c_eq, hω_d_eq, hω2_a_eq, hω2_b_eq, hω2_c_eq, hω2_d_eq] at h; rw [neg_d, one_d]; omega)

private lemma hω_a_diff (q : Hurw) : (hω * q).a - (hω2 * q).a = q.a := by
  have h1 := mul_a_eq hω q; have h2 := mul_a_eq hω2 q
  rw [hω_a_eq, hω_b_eq, hω_c_eq, hω_d_eq] at h1
  rw [hω2_a_eq, hω2_b_eq, hω2_c_eq, hω2_d_eq] at h2
  omega

private lemma hω_even_of_odd_norm (q : Hurw) (hn : Odd (normNat q)) (he : q.a % 2 = 0) :
    (hω * q).a % 2 = 1 ∧ (hω2 * q).a % 2 = 1 := by
  have h1 := mul_a_eq hω q; have h2 := mul_a_eq hω2 q
  rw [hω_a_eq, hω_b_eq, hω_c_eq, hω_d_eq] at h1
  rw [hω2_a_eq, hω2_b_eq, hω2_c_eq, hω2_d_eq] at h2
  have h4 := four_norm q; have hnc := normNat_cast q
  rcases hn with ⟨k, hk⟩
  have hq1 := q.h1; have hq2 := q.h2; have hq3 := q.h3
  have ha' : q.a = 2 * (q.a / 2) := by omega
  have hb' : q.b = 2 * (q.b / 2) := by omega
  have hc' : q.c = 2 * (q.c / 2) := by omega
  have hd' : q.d = 2 * (q.d / 2) := by omega
  have hsum : (q.a / 2) ^ 2 + (q.b / 2) ^ 2 + (q.c / 2) ^ 2 + (q.d / 2) ^ 2 = 2 * k + 1 := by
    rw [ha', hb', hc', hd'] at h4; linarith
  have hs : ∀ x : ℤ, x ^ 2 % 2 = x % 2 := fun x => by
    have := sq_mod_four x; split_ifs at this <;> omega
  have hsa := hs (q.a / 2); have hsb := hs (q.b / 2); have hsc := hs (q.c / 2); have hsd := hs (q.d / 2)
  have hpar : (q.a / 2 + q.b / 2 + q.c / 2 + q.d / 2) % 2 = 1 := by omega
  exact ⟨by omega, by omega⟩

private def toHurw (q : ℤ × ℤ × ℤ × ℤ) (n : ℕ) (h : q ∈ hurwSphere n) : Hurw :=
  let hm := (mem_hurwSphere_iff n q.1 q.2.1 q.2.2.1 q.2.2.2).mp h
  ⟨q.1, q.2.1, q.2.2.1, q.2.2.2, hm.1, hm.2.1, hm.2.2.1⟩

private def fromHurw (x : Hurw) : ℤ × ℤ × ℤ × ℤ := (x.a, x.b, x.c, x.d)

private lemma fromHurw_mem {x : Hurw} {n : ℕ} (hx : normNat x = n) :
    fromHurw x ∈ hurwSphere n := by
  rw [fromHurw, mem_hurwSphere_iff]
  exact ⟨x.h1, x.h2, x.h3, by rw [← four_norm x, ← normNat_cast x, hx]⟩

private lemma normNat_toHurw {q : ℤ × ℤ × ℤ × ℤ} {n : ℕ} (h : q ∈ hurwSphere n) :
    normNat (toHurw q n h) = n := by
  have h4 := four_norm (toHurw q n h)
  have hnc := normNat_cast (toHurw q n h)
  have hs := ((mem_hurwSphere_iff n q.1 q.2.1 q.2.2.1 q.2.2.2).mp h).2.2.2
  have h4' : 4 * norm (toHurw q n h) = 4 * (n : ℤ) := by
    rw [h4]; exact hs
  linarith [show normNat (toHurw q n h) = n by omega]

private lemma hurwSphere_odd_eq_three_r4 {n : ℕ} (hn : Odd n) :
    (hurwSphere n).card = 3 * r4 n := by
  let S0 := (hurwSphere n).filter fun q => q.1 % 2 = 0
  let S1 := (hurwSphere n).filter fun q => q.1 % 2 = 1 ∧ ((q.1 - q.2.1 - q.2.2.1 - q.2.2.2) / 2) % 2 = 0
  let S2 := (hurwSphere n).filter fun q => q.1 % 2 = 1 ∧ ((-q.1 - q.2.1 - q.2.2.1 - q.2.2.2) / 2) % 2 = 0
  have hS0_eq : S0.card = r4 n := by
    unfold r4
    refine Finset.card_bij (fun q _ => (q.1 / 2, q.2.1 / 2, q.2.2.1 / 2, q.2.2.2 / 2)) ?_ ?_ ?_
    · rintro ⟨a, b, c, d⟩ hq
      simp only [S0, Finset.mem_filter, mem_r4Set_iff, mem_hurwSphere_iff] at hq ⊢
      have hpar : 2 * (a / 2) = a ∧ 2 * (b / 2) = b ∧ 2 * (c / 2) = c ∧ 2 * (d / 2) = d := by omega
      have h4eq : 4 * ((a / 2) ^ 2 + (b / 2) ^ 2 + (c / 2) ^ 2 + (d / 2) ^ 2) = 4 * (n : ℤ) := by
        calc _ = (2 * (a / 2)) ^ 2 + (2 * (b / 2)) ^ 2 + (2 * (c / 2)) ^ 2 + (2 * (d / 2)) ^ 2 := by ring
          _ = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by rw [hpar.1, hpar.2.1, hpar.2.2.1, hpar.2.2.2]
          _ = 4 * (n : ℤ) := hq.1.2.2.2
      linarith
    · rintro ⟨a1, b1, c1, d1⟩ h1 ⟨a2, b2, c2, d2⟩ h2 heq
      simp only [S0, Finset.mem_filter, mem_hurwSphere_iff] at h1 h2
      simp only [Prod.mk.injEq] at heq
      ext <;> dsimp only <;> omega
    · rintro ⟨a, b, c, d⟩ hq
      rw [mem_r4Set_iff] at hq
      refine ⟨(2 * a, 2 * b, 2 * c, 2 * d), ?_, by ext <;> dsimp only <;> omega⟩
      simp only [S0, Finset.mem_filter, mem_hurwSphere_iff]
      exact ⟨⟨by omega, by omega, by omega, by nlinarith⟩, by omega⟩
  have hS1_eq : S1.card = S0.card := by
    refine Finset.card_bij (fun q hq => fromHurw (-(hω * toHurw q n (Finset.mem_filter.mp hq).1))) ?_ ?_ ?_
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqm, _, hpe⟩
      have hmem := fromHurw_mem (by
        have hneg : normNat (-(hω * toHurw q n hqm)) = normNat (hω * toHurw q n hqm) := by
          have hf1 := four_norm (-(hω * toHurw q n hqm))
          have hf2 := four_norm (hω * toHurw q n hqm)
          have h1 := normNat_cast (-(hω * toHurw q n hqm)); have h2 := normNat_cast (hω * toHurw q n hqm)
          rw [neg_a, neg_b, neg_c, neg_d] at hf1
          have hnorm_eq : norm (-(hω * toHurw q n hqm)) = norm (hω * toHurw q n hqm) := by linarith
          zify; rw [normNat_cast, normNat_cast, hnorm_eq]
        rw [hneg, normNat_mul, hω_norm, one_mul, normNat_toHurw])
      refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
      have := mul_a_eq hω (toHurw q n hqm)
      simp only [hω, toHurw, fromHurw, neg_a] at this ⊢; omega
    · intro q1 h1 q2 h2 heq
      have hm1 := (Finset.mem_filter.mp h1).1; have hm2 := (Finset.mem_filter.mp h2).1
      simp only [fromHurw, Prod.mk.injEq] at heq
      have hH : -(hω * toHurw q1 n hm1) = -(hω * toHurw q2 n hm2) := Hurw.ext heq.1 heq.2.1 heq.2.2.1 heq.2.2.2
      have hH' := hurw_mul_left_cancel (by intro hz; exact absurd (congrArg Hurw.a hz) (by decide)) (neg_inj.mp hH)
      rcases q1 with ⟨_, _, _, _⟩; rcases q2 with ⟨_, _, _, _⟩
      exact Prod.ext (congrArg Hurw.a hH') (Prod.ext (congrArg Hurw.b hH') (Prod.ext (congrArg Hurw.c hH') (congrArg Hurw.d hH')))
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hym, hye⟩
      let x := hω2 * toHurw y n hym
      have hxm : fromHurw x ∈ hurwSphere n := fromHurw_mem (by
        dsimp [x]; rw [normNat_mul, hω2_norm, one_mul, normNat_toHurw])
      have he1 := hω_even_of_odd_norm (toHurw y n hym) (by rwa [normNat_toHurw]) hye
      have hωx : hω * x = -toHurw y n hym := by
        dsimp [x]; rw [← mul_assoc, hω_mul_hω2, neg_one_mul]
      have hxa : x.a % 2 = 1 := he1.2
      have hωxa : (hω * x).a % 2 = 0 := by rw [hωx, neg_a]; dsimp [toHurw]; omega
      refine ⟨fromHurw x, Finset.mem_filter.mpr ⟨hxm, hxa, ?_⟩, ?_⟩
      · have hma := mul_a_eq hω x
        rw [hω_a_eq, hω_b_eq, hω_c_eq, hω_d_eq] at hma
        change ((x.a - x.b - x.c - x.d) / 2) % 2 = 0; omega
      · have hto : toHurw (fromHurw x) n hxm = x := Hurw.ext rfl rfl rfl rfl
        rw [hto, hωx, neg_neg]; rfl
  have hS2_eq : S2.card = S0.card := by
    refine Finset.card_bij (fun q hq => fromHurw (-(hω2 * toHurw q n (Finset.mem_filter.mp hq).1))) ?_ ?_ ?_
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqm, _, hpe⟩
      have hmem := fromHurw_mem (by
        have hneg : normNat (-(hω2 * toHurw q n hqm)) = normNat (hω2 * toHurw q n hqm) := by
          have hf1 := four_norm (-(hω2 * toHurw q n hqm))
          have hf2 := four_norm (hω2 * toHurw q n hqm)
          have h1 := normNat_cast (-(hω2 * toHurw q n hqm)); have h2 := normNat_cast (hω2 * toHurw q n hqm)
          rw [neg_a, neg_b, neg_c, neg_d] at hf1
          have hnorm_eq : norm (-(hω2 * toHurw q n hqm)) = norm (hω2 * toHurw q n hqm) := by linarith
          zify; rw [normNat_cast, normNat_cast, hnorm_eq]
        rw [hneg, normNat_mul, hω2_norm, one_mul, normNat_toHurw])
      refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
      have := mul_a_eq hω2 (toHurw q n hqm)
      simp only [hω2, toHurw, fromHurw, neg_a] at this ⊢; omega
    · intro q1 h1 q2 h2 heq
      have hm1 := (Finset.mem_filter.mp h1).1; have hm2 := (Finset.mem_filter.mp h2).1
      simp only [fromHurw, Prod.mk.injEq] at heq
      have hH : -(hω2 * toHurw q1 n hm1) = -(hω2 * toHurw q2 n hm2) := Hurw.ext heq.1 heq.2.1 heq.2.2.1 heq.2.2.2
      have hH' := hurw_mul_left_cancel (by intro hz; exact absurd (congrArg Hurw.a hz) (by decide)) (neg_inj.mp hH)
      rcases q1 with ⟨_, _, _, _⟩; rcases q2 with ⟨_, _, _, _⟩
      exact Prod.ext (congrArg Hurw.a hH') (Prod.ext (congrArg Hurw.b hH') (Prod.ext (congrArg Hurw.c hH') (congrArg Hurw.d hH')))
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hym, hye⟩
      let x := hω * toHurw y n hym
      have hxm : fromHurw x ∈ hurwSphere n := fromHurw_mem (by
        dsimp [x]; rw [normNat_mul, hω_norm, one_mul, normNat_toHurw])
      have he1 := hω_even_of_odd_norm (toHurw y n hym) (by rwa [normNat_toHurw]) hye
      have hω2x : hω2 * x = -toHurw y n hym := by
        dsimp [x]; rw [← mul_assoc, hω2_mul_hω, neg_one_mul]
      have hxa : x.a % 2 = 1 := he1.1
      have hω2xa : (hω2 * x).a % 2 = 0 := by rw [hω2x, neg_a]; dsimp [toHurw]; omega
      refine ⟨fromHurw x, Finset.mem_filter.mpr ⟨hxm, hxa, ?_⟩, ?_⟩
      · have hma := mul_a_eq hω2 x
        rw [hω2_a_eq, hω2_b_eq, hω2_c_eq, hω2_d_eq] at hma
        change ((-x.a - x.b - x.c - x.d) / 2) % 2 = 0; omega
      · have hto : toHurw (fromHurw x) n hxm = x := Hurw.ext rfl rfl rfl rfl
        rw [hto, hω2x, neg_neg]; rfl
  have hdiff_odd : ∀ q ∈ hurwSphere n, q.1 % 2 = 1 →
      ((q.1 - q.2.1 - q.2.2.1 - q.2.2.2) / 2) % 2 ≠ ((-q.1 - q.2.1 - q.2.2.1 - q.2.2.2) / 2) % 2 := by
    intro q hq hodd
    have h1 := mul_a_eq hω (toHurw q n hq)
    have h2 := mul_a_eq hω2 (toHurw q n hq)
    simp only [hω, hω2, toHurw] at h1 h2; omega
  have h01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun q h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
  have h02 : Disjoint S0 S2 := Finset.disjoint_left.mpr fun q h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
  have h12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun q h1 h2 => by
    rcases Finset.mem_filter.mp h1 with ⟨hq, ho, he1⟩
    rcases Finset.mem_filter.mp h2 with ⟨_, _, he2⟩
    exact hdiff_odd q hq ho (he1.trans he2.symm)
  have hunion : hurwSphere n = S0 ∪ S1 ∪ S2 := by
    ext q; simp only [Finset.mem_union, S0, S1, S2, Finset.mem_filter]
    constructor
    · intro hq
      by_cases h0 : q.1 % 2 = 0
      · exact Or.inl (Or.inl ⟨hq, h0⟩)
      · have ho : q.1 % 2 = 1 := by omega
        have hd := hdiff_odd q hq ho
        by_cases h1 : ((q.1 - q.2.1 - q.2.2.1 - q.2.2.2) / 2) % 2 = 0
        · exact Or.inl (Or.inr ⟨hq, ho, h1⟩)
        · exact Or.inr ⟨hq, ho, by omega⟩
    · rintro ((⟨hq, _⟩ | ⟨hq, _⟩) | ⟨hq, _⟩) <;> exact hq
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
    Finset.card_union_of_disjoint h01, hS1_eq, hS2_eq, hS0_eq]
  omega

/-! ### Part 4: `Hurw →+* M₂(ZMod (p^e))` and projective-line ideal counting -/

private lemma exists_sq_add_sq_eq_neg_one_prime {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    ∃ x y : ZMod p, x ^ 2 + y ^ 2 = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hodd ((Nat.le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le))
  let S : Finset (ZMod p) := Finset.univ.image fun x : ZMod p => x ^ 2
  let T : Finset (ZMod p) := Finset.univ.image fun y : ZMod p => -1 - y ^ 2
  have hsq_card : ∀ (f : ZMod p → ZMod p),
      (∀ x y : ZMod p, f x = f y ↔ x = y ∨ x = -y) →
      2 * (Finset.univ.image f).card = p + 1 := by
    intro f hf
    let nz := (Finset.univ : Finset (ZMod p)).erase 0
    have hsub : Finset.univ.image f = insert (f 0) (nz.image f) := by
      ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, nz, Finset.mem_erase]
      constructor
      · rintro ⟨x, rfl⟩
        by_cases hx : x = 0
        · exact Or.inl (by rw [hx])
        · exact Or.inr ⟨x, ⟨hx, trivial⟩, rfl⟩
      · rintro (rfl | ⟨x, _, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨x, rfl⟩
    have hnot : f 0 ∉ nz.image f := by
      simp only [Finset.mem_image, nz, Finset.mem_erase, Finset.mem_univ, and_true]
      rintro ⟨x, hx, hfx⟩
      rcases (hf x 0).mp hfx with h | h
      · exact hx h
      · rw [neg_zero] at h; exact hx h
    have h2to1 : 2 * (nz.image f).card = nz.card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := nz.image f) (fun x hx => Finset.mem_image_of_mem f hx)]
      have hfib : ∀ z ∈ nz.image f, (nz.filter fun x => f x = z).card = 2 := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        have hne : x ≠ -x := fun heq => by
          have : (2 : ZMod p) * x = 0 := by linear_combination heq
          exact (mul_eq_zero.mp this).elim h2ne hx0
        have heq_set : nz.filter (fun y => f y = f x) = {x, -x} := by
          ext y
          simp only [Finset.mem_filter, nz, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_insert, Finset.mem_singleton, hf]
          constructor
          · exact fun h => h.2
          · rintro (rfl | rfl)
            · exact ⟨hx0, Or.inl rfl⟩
            · exact ⟨neg_ne_zero.mpr hx0, Or.inr rfl⟩
        rw [heq_set, Finset.card_pair hne]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    have hnz : nz.card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    rw [hsub, Finset.card_insert_of_notMem hnot]
    have hp2 := hp.two_le
    omega
  have hS : 2 * S.card = p + 1 := hsq_card (fun x => x ^ 2) fun x y => by
    constructor
    · intro h
      have : (x - y) * (x + y) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    · rintro (rfl | rfl) <;> ring
  have hT : 2 * T.card = p + 1 := hsq_card (fun y => -1 - y ^ 2) fun x y => by
    constructor
    · intro h
      have : (x - y) * (x + y) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp this with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    · rintro (rfl | rfl) <;> ring
  have hinter : (S ∩ T).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hu := Finset.card_union_add_card_inter S T
    rw [h, Finset.card_empty, add_zero] at hu
    have hle : (S ∪ T).card ≤ p := by
      calc (S ∪ T).card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
        _ = p := ZMod.card p
    omega
  rcases hinter with ⟨z, hz⟩
  rcases Finset.mem_inter.mp hz with ⟨hzS, hzT⟩
  rcases Finset.mem_image.mp hzS with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp hzT with ⟨y, _, hy⟩
  exact ⟨x, y, by linear_combination -hy⟩

private lemma exists_sq_add_sq_eq_neg_one_prime_pow {p e : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (he : 1 ≤ e) : ∃ x y : ℤ, ((p : ℤ) ^ e) ∣ (x ^ 2 + y ^ 2 + 1) := by
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero =>
      obtain ⟨x0, y0, hxy⟩ := exists_sq_add_sq_eq_neg_one_prime hp hodd
      refine ⟨(x0.val : ℤ), (y0.val : ℤ), ?_⟩
      have hcast : (((x0.val : ℤ) ^ 2 + (y0.val : ℤ) ^ 2 + 1 : ℤ) : ZMod p) = 0 := by
        have : Fact p.Prime := ⟨hp⟩
        simp only [Int.cast_add, Int.cast_pow, Int.cast_one, Int.cast_natCast, ZMod.natCast_zmod_val]
        linear_combination hxy
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast
    | succ e =>
      obtain ⟨x, y, k, hk⟩ := ih (by omega)
      have hnotboth : ¬ ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y) := by
        rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
        have h1 : (p : ℤ) ∣ 1 := by
          refine ⟨k * (p : ℤ) ^ e - (p : ℤ) * a ^ 2 - (p : ℤ) * b ^ 2, ?_⟩
          have hp_eq : (p : ℤ) ^ (e + 1) = (p : ℤ) * (p : ℤ) ^ e := by ring
          rw [hp_eq] at hk
          calc (1 : ℤ) = ((p : ℤ) * a) ^ 2 + ((p : ℤ) * b) ^ 2 + 1 -
                  (p : ℤ) ^ 2 * a ^ 2 - (p : ℤ) ^ 2 * b ^ 2 := by ring
            _ = (p : ℤ) * (k * (p : ℤ) ^ e - (p : ℤ) * a ^ 2 - (p : ℤ) * b ^ 2) := by
                rw [hk]; ring
        have hpu : (p : ℕ) ∣ 1 := by exact_mod_cast h1
        exact hp.not_dvd_one hpu
      have : Fact p.Prime := ⟨hp⟩
      have hlift : ∀ u v : ℤ, u ^ 2 + v ^ 2 + 1 = (p : ℤ) ^ (e + 1) * k → ¬ ((p : ℤ) ∣ u) →
          ∃ u' : ℤ, (p : ℤ) ^ (e + 2) ∣ u' ^ 2 + v ^ 2 + 1 := by
        intro u v huv hnu
        have hu0 : (u : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hnu
        have h20 : (2 : ZMod p) ≠ 0 := by
          intro h
          have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
          exact hodd (Nat.le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
        let tz : ZMod p := -(k : ZMod p) * ((2 : ZMod p) * (u : ZMod p))⁻¹
        let t : ℤ := (tz.val : ℤ)
        have hdvd : (p : ℤ) ∣ 2 * u * t + k := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have htcast : ((t : ℤ) : ZMod p) = tz := by
            simp only [t, Int.cast_natCast, ZMod.natCast_zmod_val]
          push_cast; rw [htcast]
          dsimp only [tz]
          have h2u : (2 : ZMod p) * (u : ZMod p) ≠ 0 := mul_ne_zero h20 hu0
          field_simp [h2u]; ring
        rcases hdvd with ⟨q, hq⟩
        refine ⟨u + t * (p : ℤ) ^ (e + 1), q + t ^ 2 * (p : ℤ) ^ e, ?_⟩
        calc (u + t * (p : ℤ) ^ (e + 1)) ^ 2 + v ^ 2 + 1
            = (u ^ 2 + v ^ 2 + 1) + 2 * u * t * (p : ℤ) ^ (e + 1) + t ^ 2 * (p : ℤ) ^ (2 * (e + 1)) := by ring
          _ = (p : ℤ) ^ (e + 1) * (2 * u * t + k) + t ^ 2 * (p : ℤ) ^ (2 * (e + 1)) := by rw [huv]; ring
          _ = (p : ℤ) ^ (e + 1) * ((p : ℤ) * q) + t ^ 2 * (p : ℤ) ^ (2 * (e + 1)) := by rw [hq]
          _ = (p : ℤ) ^ (e + 2) * (q + t ^ 2 * (p : ℤ) ^ e) := by
              have : 2 * (e + 1) = (e + 2) + e := by omega
              rw [this, pow_add]; ring
      by_cases hpx : (p : ℤ) ∣ x
      · have hpy : ¬ ((p : ℤ) ∣ y) := fun h => hnotboth ⟨hpx, h⟩
        obtain ⟨y', hy'⟩ := hlift y x (by linarith) hpy
        exact ⟨x, y', by rwa [add_comm (x ^ 2) (y' ^ 2)]⟩
      · obtain ⟨x', hx'⟩ := hlift x y hk hpx
        exact ⟨x', y, hx'⟩

private lemma two_mul_inv_zmod {M : ℕ} (hodd : Odd M) :
    (2 : ZMod M) * (2 : ZMod M)⁻¹ = 1 := by
  have hcop : Nat.Coprime 2 M := Nat.coprime_two_left.mpr hodd
  refine (ZMod.mul_inv_eq_gcd (2 : ZMod M)).trans ?_
  have hval : (2 : ZMod M).val = 2 % M := by
    rw [← Nat.cast_ofNat (n := 2), ZMod.val_natCast]
  have hg : Nat.gcd (2 % M) M = Nat.gcd 2 M := by
    rw [← Nat.gcd_rec M 2, Nat.gcd_comm M 2]
  rw [hval, hg, hcop, Nat.cast_one]

private lemma mat2_00 {α : Type*} (a b c d : α) : !![a, b; c, d] 0 0 = a := rfl
private lemma mat2_01 {α : Type*} (a b c d : α) : !![a, b; c, d] 0 1 = b := rfl
private lemma mat2_10 {α : Type*} (a b c d : α) : !![a, b; c, d] 1 0 = c := rfl
private lemma mat2_11 {α : Type*} (a b c d : α) : !![a, b; c, d] 1 1 = d := rfl

private lemma mat2_eq {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j; fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

private def hurwMatMap (M : ℕ) (hodd : Odd M) (x y : ℤ)
    (hxy : ((M : ℤ)) ∣ x ^ 2 + y ^ 2 + 1) : Hurw →+* Matrix (Fin 2) (Fin 2) (ZMod M) :=
  have h2u : (2 : ZMod M) * (2 : ZMod M)⁻¹ = 1 := two_mul_inv_zmod hodd
  have hxyM : (x : ZMod M) ^ 2 + (y : ZMod M) ^ 2 = -1 := by
    have hz : ((x ^ 2 + y ^ 2 + 1 : ℤ) : ZMod M) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr hxy
    push_cast at hz; linear_combination hz
  let f : Hurw → Matrix (Fin 2) (Fin 2) (ZMod M) := fun q =>
    (2 : ZMod M)⁻¹ • !![
      (q.a : ZMod M) + q.b * x + q.d * y, (q.b : ZMod M) * y - q.c - q.d * x;
      (q.b : ZMod M) * y + q.c - q.d * x, (q.a : ZMod M) - q.b * x - q.d * y]
  { toFun := f
    map_one' := mat2_eq
      (by simp only [f, Matrix.smul_apply, mat2_00, smul_eq_mul, one_a, one_b, one_c, one_d,
            Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero, mul_comm (2 : ZMod M)⁻¹, h2u]; rfl)
      (by simp only [f, Matrix.smul_apply, mat2_01, smul_eq_mul, one_b, one_c, one_d,
            Int.cast_zero, zero_mul, sub_zero, mul_zero]; rfl)
      (by simp only [f, Matrix.smul_apply, mat2_10, smul_eq_mul, one_b, one_c, one_d,
            Int.cast_zero, zero_mul, add_zero, sub_zero, mul_zero]; rfl)
      (by simp only [f, Matrix.smul_apply, mat2_11, smul_eq_mul, one_a, one_b, one_c, one_d,
            Int.cast_ofNat, Int.cast_zero, zero_mul, sub_zero, mul_comm (2 : ZMod M)⁻¹, h2u]; rfl)
    map_zero' := mat2_eq
      (by simp only [f, Matrix.smul_apply, mat2_00, smul_eq_mul, zero_a, zero_b, zero_c, zero_d,
            Int.cast_zero, zero_mul, add_zero, mul_zero]; rfl)
      (by simp only [f, Matrix.smul_apply, mat2_01, smul_eq_mul, zero_b, zero_c, zero_d,
            Int.cast_zero, zero_mul, sub_zero, mul_zero]; rfl)
      (by simp only [f, Matrix.smul_apply, mat2_10, smul_eq_mul, zero_b, zero_c, zero_d,
            Int.cast_zero, zero_mul, add_zero, sub_zero, mul_zero]; rfl)
      (by simp only [f, Matrix.smul_apply, mat2_11, smul_eq_mul, zero_a, zero_b, zero_c, zero_d,
            Int.cast_zero, zero_mul, sub_zero, mul_zero]; rfl)
    map_add' := fun u v => mat2_eq
      (by simp only [f, Matrix.smul_apply, Matrix.add_apply, mat2_00, smul_eq_mul,
            add_a, add_b, add_d, Int.cast_add]; ring)
      (by simp only [f, Matrix.smul_apply, Matrix.add_apply, mat2_01, smul_eq_mul,
            add_b, add_c, add_d, Int.cast_add]; ring)
      (by simp only [f, Matrix.smul_apply, Matrix.add_apply, mat2_10, smul_eq_mul,
            add_b, add_c, add_d, Int.cast_add]; ring)
      (by simp only [f, Matrix.smul_apply, Matrix.add_apply, mat2_11, smul_eq_mul,
            add_a, add_b, add_d, Int.cast_add]; ring)
    map_mul' := fun u v => by
      have ha : (2 : ZMod M) * ((u * v).a : ZMod M) =
          u.a * v.a - u.b * v.b - u.c * v.c - u.d * v.d := by
        have h := congrArg (Int.cast (R := ZMod M)) (mul_a_eq u v); push_cast at h; exact h
      have hb : (2 : ZMod M) * ((u * v).b : ZMod M) =
          u.a * v.b + u.b * v.a + u.c * v.d - u.d * v.c := by
        have h := congrArg (Int.cast (R := ZMod M)) (mul_b_eq u v); push_cast at h; exact h
      have hc : (2 : ZMod M) * ((u * v).c : ZMod M) =
          u.a * v.c - u.b * v.d + u.c * v.a + u.d * v.b := by
        have h := congrArg (Int.cast (R := ZMod M)) (mul_c_eq u v); push_cast at h; exact h
      have hd : (2 : ZMod M) * ((u * v).d : ZMod M) =
          u.a * v.d + u.b * v.c - u.c * v.b + u.d * v.a := by
        have h := congrArg (Int.cast (R := ZMod M)) (mul_d_eq u v); push_cast at h; exact h
      have hi : ∀ z : ZMod M, (2 : ZMod M)⁻¹ * z = (2 : ZMod M)⁻¹ * ((2 : ZMod M)⁻¹ * ((2 : ZMod M) * z)) := by
        intro z; linear_combination -((2 : ZMod M)⁻¹ * z) * h2u
      refine mat2_eq ?_ ?_ ?_ ?_
      · simp only [f, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, mat2_00, mat2_01, mat2_10, smul_eq_mul]
        rw [hi ((u * v).a + (u * v).b * x + (u * v).d * y)]
        linear_combination (2 : ZMod M)⁻¹ * (2 : ZMod M)⁻¹ *
          (ha + x * hb + y * hd - (u.b * v.b + u.d * v.d) * hxyM)
      · simp only [f, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, mat2_00, mat2_01, mat2_11, smul_eq_mul]
        rw [hi ((u * v).b * y - (u * v).c - (u * v).d * x)]
        linear_combination (2 : ZMod M)⁻¹ * (2 : ZMod M)⁻¹ *
          (y * hb - hc - x * hd - (u.d * v.b - u.b * v.d) * hxyM)
      · simp only [f, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, mat2_00, mat2_10, mat2_11, smul_eq_mul]
        rw [hi ((u * v).b * y + (u * v).c - (u * v).d * x)]
        linear_combination (2 : ZMod M)⁻¹ * (2 : ZMod M)⁻¹ *
          (y * hb + hc - x * hd - (u.b * v.d - u.d * v.b) * hxyM)
      · simp only [f, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, mat2_01, mat2_10, mat2_11, smul_eq_mul]
        rw [hi ((u * v).a - (u * v).b * x - (u * v).d * y)]
        linear_combination (2 : ZMod M)⁻¹ * (2 : ZMod M)⁻¹ *
          (ha - x * hb - y * hd - (u.b * v.b + u.d * v.d) * hxyM) }

private lemma hurwMatMap_det (M : ℕ) (hodd : Odd M) (x y : ℤ)
    (hxy : (M : ℤ) ∣ x ^ 2 + y ^ 2 + 1) (q : Hurw) :
    (hurwMatMap M hodd x y hxy q).det = (norm q : ZMod M) := by
  have h2u : (2 : ZMod M) * (2 : ZMod M)⁻¹ = 1 := two_mul_inv_zmod hodd
  have hxyM : (x : ZMod M) ^ 2 + (y : ZMod M) ^ 2 = -1 := by
    have hz : ((x ^ 2 + y ^ 2 + 1 : ℤ) : ZMod M) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr hxy
    push_cast at hz; linear_combination hz
  have h4n : (4 : ZMod M) * (norm q : ZMod M) =
      (q.a : ZMod M) ^ 2 + q.b ^ 2 + q.c ^ 2 + q.d ^ 2 := by
    have h := congrArg (Int.cast (R := ZMod M)) (four_norm q); push_cast at h; exact h
  simp only [hurwMatMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.det_fin_two, Matrix.smul_apply, mat2_00, mat2_01, mat2_10, mat2_11, smul_eq_mul]
  have hmul4 : (2 : ZMod M) * (2 : ZMod M) * ((2 : ZMod M)⁻¹ * (2 : ZMod M)⁻¹) = 1 := by
    linear_combination (2 : ZMod M) * (2 : ZMod M)⁻¹ * h2u + h2u
  have hdet4 : 4 * (((2 : ZMod M)⁻¹ * (q.a + q.b * x + q.d * y)) *
        ((2 : ZMod M)⁻¹ * (q.a - q.b * x - q.d * y)) -
        ((2 : ZMod M)⁻¹ * (q.b * y - q.c - q.d * x)) *
        ((2 : ZMod M)⁻¹ * (q.b * y + q.c - q.d * x))) =
      4 * (norm q : ZMod M) := by
    calc _ = ((2 : ZMod M) * (2 : ZMod M) * ((2 : ZMod M)⁻¹ * (2 : ZMod M)⁻¹)) *
            ((q.a + q.b * x + q.d * y) * (q.a - q.b * x - q.d * y) -
             (q.b * y - q.c - q.d * x) * (q.b * y + q.c - q.d * x)) := by ring
      _ = (q.a : ZMod M) ^ 2 + q.c ^ 2 - (q.b ^ 2 + q.d ^ 2) * (x ^ 2 + y ^ 2) := by rw [hmul4]; ring
      _ = (q.a : ZMod M) ^ 2 + q.b ^ 2 + q.c ^ 2 + q.d ^ 2 := by rw [hxyM]; ring
      _ = 4 * (norm q : ZMod M) := h4n.symm
  have h4inv : (2 : ZMod M)⁻¹ * (2 : ZMod M)⁻¹ * 4 = 1 := by linear_combination hmul4
  linear_combination (2 : ZMod M)⁻¹ * (2 : ZMod M)⁻¹ * hdet4 -
    (((2 : ZMod M)⁻¹ * (q.a + q.b * x + q.d * y)) *
      ((2 : ZMod M)⁻¹ * (q.a - q.b * x - q.d * y)) -
      ((2 : ZMod M)⁻¹ * (q.b * y - q.c - q.d * x)) *
      ((2 : ZMod M)⁻¹ * (q.b * y + q.c - q.d * x)) - (norm q : ZMod M)) * h4inv

private lemma hurwMatMap_surjective (M : ℕ) (hodd : Odd M) (x y : ℤ)
    (hxy : (M : ℤ) ∣ x ^ 2 + y ^ 2 + 1) :
    Function.Surjective (hurwMatMap M hodd x y hxy) := by
  have : NeZero M := ⟨by rcases hodd with ⟨k, rfl⟩; omega⟩
  have h2u : (2 : ZMod M) * (2 : ZMod M)⁻¹ = 1 := two_mul_inv_zmod hodd
  have hxyM : (x : ZMod M) ^ 2 + (y : ZMod M) ^ 2 = -1 := by
    have hz : ((x ^ 2 + y ^ 2 + 1 : ℤ) : ZMod M) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr hxy
    push_cast at hz; linear_combination hz
  intro A
  let α := A 0 0; let β := A 0 1; let γ := A 1 0; let δ := A 1 1
  let u0 : ZMod M := (2 : ZMod M)⁻¹ * (α + δ)
  let u2 : ZMod M := (2 : ZMod M)⁻¹ * (γ - β)
  let u1 : ZMod M := (2 : ZMod M)⁻¹ * (-(α - δ) * x - (β + γ) * y)
  let u3 : ZMod M := (2 : ZMod M)⁻¹ * (-(α - δ) * y + (β + γ) * x)
  let q : Hurw := ⟨2 * (u0.val : ℤ), 2 * (u1.val : ℤ), 2 * (u2.val : ℤ), 2 * (u3.val : ℤ),
    by omega, by omega, by omega⟩
  refine ⟨q, ?_⟩
  have h2c : ∀ z : ZMod M, (2 : ZMod M)⁻¹ * ((2 : ZMod M) * z) = z := fun z => by
    linear_combination z * h2u
  have h2r : ∀ z : ZMod M, (2 : ZMod M) * ((2 : ZMod M)⁻¹ * z) = z := fun z => by
    linear_combination z * h2u
  refine mat2_eq ?_ ?_ ?_ ?_
  · simp only [hurwMatMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.smul_apply, mat2_00, smul_eq_mul, q, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      ZMod.natCast_zmod_val]
    rw [show (2 : ZMod M) * u0 + 2 * u1 * x + 2 * u3 * y = 2 * α from by
      dsimp only [u0, u1, u3]; rw [h2r, h2r, h2r]; linear_combination -(α - δ) * hxyM]
    exact h2c α
  · simp only [hurwMatMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.smul_apply, mat2_01, smul_eq_mul, q, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      ZMod.natCast_zmod_val]
    rw [show (2 : ZMod M) * u1 * y - 2 * u2 - 2 * u3 * x = 2 * β from by
      dsimp only [u1, u2, u3]; rw [h2r, h2r, h2r]; linear_combination -(β + γ) * hxyM]
    exact h2c β
  · simp only [hurwMatMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.smul_apply, mat2_10, smul_eq_mul, q, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      ZMod.natCast_zmod_val]
    rw [show (2 : ZMod M) * u1 * y + 2 * u2 - 2 * u3 * x = 2 * γ from by
      dsimp only [u1, u2, u3]; rw [h2r, h2r, h2r]; linear_combination -(β + γ) * hxyM]
    exact h2c γ
  · simp only [hurwMatMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.smul_apply, mat2_11, smul_eq_mul, q, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      ZMod.natCast_zmod_val]
    rw [show (2 : ZMod M) * u0 - 2 * u1 * x - 2 * u3 * y = 2 * δ from by
      dsimp only [u0, u1, u3]; rw [h2r, h2r, h2r]; linear_combination (α - δ) * hxyM]
    exact h2c δ

private lemma hurwMatMap_eq_zero_iff (M : ℕ) (hodd : Odd M) (x y : ℤ)
    (hxy : (M : ℤ) ∣ x ^ 2 + y ^ 2 + 1) (q : Hurw) :
    hurwMatMap M hodd x y hxy q = 0 ↔
      (M : ℤ) ∣ q.a ∧ (M : ℤ) ∣ q.b ∧ (M : ℤ) ∣ q.c ∧ (M : ℤ) ∣ q.d := by
  have h2u : (2 : ZMod M) * (2 : ZMod M)⁻¹ = 1 := two_mul_inv_zmod hodd
  have hxyM : (x : ZMod M) ^ 2 + (y : ZMod M) ^ 2 = -1 := by
    have hz : ((x ^ 2 + y ^ 2 + 1 : ℤ) : ZMod M) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr hxy
    push_cast at hz; linear_combination hz
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    simp only [hurwMatMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.smul_apply, mat2_00, mat2_01, mat2_10, mat2_11, smul_eq_mul,
      Matrix.zero_apply] at h00 h01 h10 h11
    have e00 : (q.a : ZMod M) + q.b * x + q.d * y = 0 := by
      linear_combination (2 : ZMod M) * h00 - ((q.a : ZMod M) + q.b * x + q.d * y) * h2u
    have e01 : (q.b : ZMod M) * y - q.c - q.d * x = 0 := by
      linear_combination (2 : ZMod M) * h01 - ((q.b : ZMod M) * y - q.c - q.d * x) * h2u
    have e10 : (q.b : ZMod M) * y + q.c - q.d * x = 0 := by
      linear_combination (2 : ZMod M) * h10 - ((q.b : ZMod M) * y + q.c - q.d * x) * h2u
    have e11 : (q.a : ZMod M) - q.b * x - q.d * y = 0 := by
      linear_combination (2 : ZMod M) * h11 - ((q.a : ZMod M) - q.b * x - q.d * y) * h2u
    have ha : (q.a : ZMod M) = 0 := by
      linear_combination (2 : ZMod M)⁻¹ * (e00 + e11) - (q.a : ZMod M) * h2u
    have hc : (q.c : ZMod M) = 0 := by
      linear_combination (2 : ZMod M)⁻¹ * (e10 - e01) - (q.c : ZMod M) * h2u
    have hbx : (q.b : ZMod M) * x + q.d * y = 0 := by linear_combination e00 - ha
    have hby : (q.b : ZMod M) * y - q.d * x = 0 := by linear_combination e10 - hc
    have hb : (q.b : ZMod M) = 0 := by
      linear_combination -((x : ZMod M) * hbx + (y : ZMod M) * hby) + (q.b : ZMod M) * hxyM
    have hd : (q.d : ZMod M) = 0 := by
      linear_combination -((y : ZMod M) * hbx - (x : ZMod M) * hby) + (q.d : ZMod M) * hxyM
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp ha,
           (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hb,
           (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hc,
           (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hd⟩
  · rintro ⟨ha, hb, hc, hd⟩
    have ha0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr ha
    have hb0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr hb
    have hc0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr hc
    have hd0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr hd
    refine mat2_eq ?_ ?_ ?_ ?_ <;>
      simp only [hurwMatMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        Matrix.smul_apply, mat2_00, mat2_01, mat2_10, mat2_11, smul_eq_mul,
        Matrix.zero_apply, ha0, hb0, hc0, hd0, zero_mul, add_zero, sub_zero, mul_zero]

private lemma hurw_dvd_ofInt_iff {M : ℕ} (hodd : Odd M) (q : Hurw) :
    (∃ r : Hurw, q = ofInt (M : ℤ) * r) ↔
      (M : ℤ) ∣ q.a ∧ (M : ℤ) ∣ q.b ∧ (M : ℤ) ∣ q.c ∧ (M : ℤ) ∣ q.d := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨⟨r.a, ofInt_mul_a _ _⟩, ⟨r.b, ofInt_mul_b _ _⟩, ⟨r.c, ofInt_mul_c _ _⟩, ⟨r.d, ofInt_mul_d _ _⟩⟩
  · rintro ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩, ⟨d', hd⟩⟩
    have hpar : ∀ u v : ℤ, (M : ℤ) * u % 2 = (M : ℤ) * v % 2 → u % 2 = v % 2 := fun u v h => by
      rcases hodd with ⟨k, rfl⟩; push_cast at h
      have hmul : ∀ z : ℤ, ((2 * (k : ℤ) + 1) * z) % 2 = z % 2 := fun z => by
        rw [add_mul, one_mul, mul_assoc]; omega
      rw [hmul u, hmul v] at h; exact h
    have h1 : a' % 2 = b' % 2 := hpar a' b' (by rw [← ha, ← hb]; exact q.h1)
    have h2 : a' % 2 = c' % 2 := hpar a' c' (by rw [← ha, ← hc]; exact q.h2)
    have h3 : a' % 2 = d' % 2 := hpar a' d' (by rw [← ha, ← hd]; exact q.h3)
    refine ⟨⟨a', b', c', d', h1, h2, h3⟩, Hurw.ext ?_ ?_ ?_ ?_⟩
    · rw [ofInt_mul_a, ha]
    · rw [ofInt_mul_b, hb]
    · rw [ofInt_mul_c, hc]
    · rw [ofInt_mul_d, hd]

private lemma hurw_principal_left_ideal (I : Hurw → Prop) (_h0 : I 0)
    (hsub : ∀ x y, I x → I y → I (x - y))
    (hlmul : ∀ q x, I x → I (q * x))
    (hne : ∃ x, I x ∧ x ≠ 0) :
    ∃ g : Hurw, g ≠ 0 ∧ ∀ x : Hurw, I x ↔ ∃ q : Hurw, x = q * g := by
  let P : ℕ → Prop := fun m => ∃ x : Hurw, I x ∧ x ≠ 0 ∧ normNat x = m
  have hex : ∃ m, P m := by rcases hne with ⟨x, hx, hxz⟩; exact ⟨normNat x, x, hx, hxz, rfl⟩
  classical
  let m0 := Nat.find hex
  obtain ⟨g, hgI, hgz, hgm⟩ := Nat.find_spec hex
  refine ⟨g, hgz, fun x => ⟨fun hx => ?_, fun ⟨q, hq⟩ => hq ▸ hlmul q g hgI⟩⟩
  obtain ⟨q, r, hqr, hlt⟩ := left_euclidean x g hgz
  have hrI : I r := by
    have heq : r = x - q * g := eq_sub_of_add_eq' hqr.symm
    rw [heq]; exact hsub x (q * g) hx (hlmul q g hgI)
  by_cases hrz : r = 0
  · exact ⟨q, by rw [hqr, hrz, add_zero]⟩
  · exfalso
    exact Nat.find_min hex (by rwa [hgm] at hlt) ⟨r, hrI, hrz, rfl⟩

/-- Canonical projective-line representatives in `(ZMod (p^e))²`. -/
private def projLine (p e : ℕ) : Type := ZMod (p ^ e) ⊕ ZMod (p ^ (e - 1))

private noncomputable def lineVec (p e : ℕ) : projLine p e → Fin 2 → ZMod (p ^ e)
  | Sum.inl b => ![1, b]
  | Sum.inr a => ![(p * a.val : ZMod (p ^ e)), 1]

private def lineIdeal (M : ℕ) (v : Fin 2 → ZMod M) : Set (Matrix (Fin 2) (Fin 2) (ZMod M)) :=
  {A | ∃ c1 c2 : ZMod M, A = !![c1 * v 0, c1 * v 1; c2 * v 0, c2 * v 1]}

private lemma lineVec_eq_iff {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (l1 l2 : projLine p e) (c1 c2 : ZMod (p ^ e))
    (h1 : lineVec p e l1 = c1 • lineVec p e l2)
    (h2 : lineVec p e l2 = c2 • lineVec p e l1) : l1 = l2 := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have : NeZero (p ^ (e - 1)) := ⟨pow_ne_zero (e - 1) hp.ne_zero⟩
  have h10 := congrFun h1 0; have h11 := congrFun h1 1
  have h20 := congrFun h2 0; have h21 := congrFun h2 1
  cases l1 with
  | inl b1 =>
    cases l2 with
    | inl b2 =>
      simp only [lineVec, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, mul_one] at h10 h11
      rw [← h10, one_mul] at h11; rw [h11]
    | inr a2 =>
      exfalso
      simp only [lineVec, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul] at h10
      have hd : p ∣ 1 := by
        have hz : ((1 : ℤ) : ZMod p) = 0 := by
          have hmap := congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)) h10
          rw [map_one, map_mul, map_mul, map_natCast, ZMod.natCast_self, zero_mul, mul_zero] at hmap
          rw [Int.cast_one]; exact hmap
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd 1 p).mp hz
      exact hp.not_dvd_one hd
  | inr a1 =>
    cases l2 with
    | inl b2 =>
      exfalso
      simp only [lineVec, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul] at h20
      have hz : ((1 : ℤ) : ZMod p) = 0 := by
        have hmap := congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)) h20
        rw [map_one, map_mul, map_mul, map_natCast, ZMod.natCast_self, zero_mul, mul_zero] at hmap
        rw [Int.cast_one]; exact hmap
      exact hp.not_dvd_one (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd 1 p).mp hz)
    | inr a2 =>
      simp only [lineVec, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul, mul_one] at h10 h11
      rw [← h11, one_mul] at h10
      have hsub : (p : ZMod (p ^ e)) * ((a1.val : ZMod (p ^ e)) - (a2.val : ZMod (p ^ e))) = 0 := by
        linear_combination h10
      have hdvd_pe : ((p : ℤ) ^ e) ∣ (p : ℤ) * ((a1.val : ℤ) - (a2.val : ℤ)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).mp (by
          rw [Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
          exact hsub)
      have hdvd_prev : ((p : ℤ) ^ (e - 1)) ∣ ((a1.val : ℤ) - (a2.val : ℤ)) := by
        rcases hdvd_pe with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hpe_eq : (p : ℤ) ^ e = (p : ℤ) * (p : ℤ) ^ (e - 1) := by
          rw [← pow_succ', show e - 1 + 1 = e by omega]
        rw [hpe_eq, mul_assoc] at hk
        exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) hk
      have heq_z : ((a1.val : ℤ) : ZMod (p ^ (e - 1))) = ((a2.val : ℤ) : ZMod (p ^ (e - 1))) := by
        exact sub_eq_zero.mp (by rw [← Int.cast_sub]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_prev)
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at heq_z
      exact congrArg Sum.inr heq_z

private lemma prim_mat_in_lineIdeal {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (A : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)))
    (hdet : A.det = 0)
    (hprim : ∃ i j : Fin 2, IsUnit (A i j)) :
    ∃ l : projLine p e, A ∈ lineIdeal (p ^ e) (lineVec p e l) ∧
      ∀ Q : Matrix (Fin 2) (Fin 2) (ZMod (p ^ e)),
        Q ∈ lineIdeal (p ^ e) (lineVec p e l) ↔ ∃ C, Q = C * A := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have : NeZero (p ^ (e - 1)) := ⟨pow_ne_zero (e - 1) hp.ne_zero⟩
  have hmk : ∀ (r0 r1 : ZMod (p ^ e)) (c1 c2 : ZMod (p ^ e)),
      (r0 = 1 ∨ r1 = 1) →
      A = !![c1 * r0, c1 * r1; c2 * r0, c2 * r1] →
      (∃ u : Fin 2 → ZMod (p ^ e), u 0 * c1 + u 1 * c2 = 1) →
      ∃ l : projLine p e, A ∈ lineIdeal (p ^ e) (lineVec p e l) ∧
        ∀ Q, Q ∈ lineIdeal (p ^ e) (lineVec p e l) ↔ ∃ C, Q = C * A := by
    intro r0 r1 c1 c2 hor hA ⟨u, hu⟩
    have hline : ∃ l : projLine p e, ∃ s : ZMod (p ^ e), IsUnit s ∧
        r0 = s * lineVec p e l 0 ∧ r1 = s * lineVec p e l 1 := by
      rcases hor with rfl | rfl
      · exact ⟨Sum.inl r1, 1, isUnit_one, by simp [lineVec], by simp [lineVec]⟩
      · by_cases hu0 : IsUnit r0
        · rcases hu0 with ⟨w, hw⟩
          refine ⟨Sum.inl (↑w⁻¹), ↑w, w.isUnit, by simp [lineVec, hw], by simp [lineVec]⟩
        · have hdiv : p ∣ r0.val := by
            by_contra hnp
            have hcop : Nat.Coprime r0.val (p ^ e) :=
              Nat.Coprime.pow_right e (hp.coprime_iff_not_dvd.mpr hnp).symm
            have hiu : IsUnit (r0.val : ZMod (p ^ e)) := ZMod.isUnit_iff_coprime _ _ |>.mpr hcop
            exact hu0 (by simpa [ZMod.natCast_zmod_val] using hiu)
          rcases hdiv with ⟨t, ht⟩
          refine ⟨Sum.inr (t : ZMod (p ^ (e - 1))), 1, isUnit_one, ?_, by simp [lineVec]⟩
          simp only [lineVec, Matrix.cons_val_zero, one_mul]
          have htdvd : ((p ^ (e - 1) : ℕ) : ℤ) ∣ ((t : ℤ) - ((t : ZMod (p ^ (e - 1))).val : ℤ)) :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd ((t : ℤ) - ((t : ZMod (p ^ (e - 1))).val : ℤ)) (p ^ (e - 1))).mp (by
              rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self])
          rcases htdvd with ⟨k, hk⟩
          have hpe : ((p : ZMod (p ^ e)) * (t : ZMod (p ^ e))) = (p * (t : ZMod (p ^ (e - 1))).val : ZMod (p ^ e)) := by
            have hd : ((p ^ e : ℕ) : ℤ) ∣ (p : ℤ) * ((t : ℤ) - ((t : ZMod (p ^ (e - 1))).val : ℤ)) := by
              refine ⟨k, ?_⟩
              have hpe_eq : ((p ^ e : ℕ) : ℤ) = (p : ℤ) * ((p ^ (e - 1) : ℕ) : ℤ) := by
                push_cast; rw [← pow_succ', show e - 1 + 1 = e by omega]
              rw [hk, hpe_eq]; ring
            have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).mpr hd
            push_cast at hz; linear_combination hz
          have hr0 : r0 = (p : ZMod (p ^ e)) * (t : ZMod (p ^ e)) := by
            have : (r0.val : ZMod (p ^ e)) = r0 := ZMod.natCast_zmod_val r0
            rw [← this, ht]; push_cast; rfl
          rw [hr0, hpe]
    obtain ⟨l, s, ⟨su, hsu⟩, hr0, hr1⟩ := hline
    refine ⟨l, ⟨c1 * s, c2 * s, ?_⟩, fun Q => ?_⟩
    · rw [hA, hr0, hr1]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    · constructor
      · rintro ⟨d1, d2, rfl⟩
        refine ⟨!![d1 * ↑su⁻¹ * u 0, d1 * ↑su⁻¹ * u 1; d2 * ↑su⁻¹ * u 0, d2 * ↑su⁻¹ * u 1], ?_⟩
        rw [hA, hr0, hr1]
        have hsinv : (↑su⁻¹ : ZMod (p ^ e)) * s = 1 := by rw [← hsu]; exact su.inv_val
        have hcoef : ∀ d : ZMod (p ^ e),
            (d * ↑su⁻¹ * u 0) * (c1 * s) + (d * ↑su⁻¹ * u 1) * (c2 * s) = d := fun d => by
          calc _ = d * (↑su⁻¹ * s) * (u 0 * c1 + u 1 * c2) := by ring
            _ = d := by rw [hsinv, hu, mul_one, mul_one]
        refine mat2_eq ?_ ?_ ?_ ?_
        · simp only [Matrix.mul_apply, Fin.sum_univ_two, mat2_00, mat2_01, mat2_10]
          linear_combination -lineVec p e l 0 * hcoef d1
        · simp only [Matrix.mul_apply, Fin.sum_univ_two, mat2_00, mat2_01, mat2_11]
          linear_combination -lineVec p e l 1 * hcoef d1
        · simp only [Matrix.mul_apply, Fin.sum_univ_two, mat2_00, mat2_10, mat2_11]
          linear_combination -lineVec p e l 0 * hcoef d2
        · simp only [Matrix.mul_apply, Fin.sum_univ_two, mat2_01, mat2_10, mat2_11]
          linear_combination -lineVec p e l 1 * hcoef d2
      · rintro ⟨C, rfl⟩
        refine ⟨C 0 0 * (c1 * s) + C 0 1 * (c2 * s), C 1 0 * (c1 * s) + C 1 1 * (c2 * s), ?_⟩
        rw [hA, hr0, hr1]
        exact mat2_eq
          (by simp only [Matrix.mul_apply, Fin.sum_univ_two, mat2_00, mat2_10]; ring)
          (by simp only [Matrix.mul_apply, Fin.sum_univ_two, mat2_01, mat2_11]; ring)
          (by simp only [Matrix.mul_apply, Fin.sum_univ_two, mat2_00, mat2_10]; ring)
          (by simp only [Matrix.mul_apply, Fin.sum_univ_two, mat2_01, mat2_11]; ring)
  rw [Matrix.det_fin_two] at hdet
  rcases hprim with ⟨i, j, ⟨w, hw⟩⟩
  fin_cases i <;> fin_cases j
  · have hA00 : A 0 0 = ↑w := hw.symm
    refine hmk 1 (↑w⁻¹ * A 0 1) (↑w) (A 1 0) (Or.inl rfl) ?_ ⟨![↑w⁻¹, 0], by simp⟩
    exact mat2_eq
      (by rw [mat2_00, hA00]; ring)
      (by rw [mat2_01]; linear_combination -A 0 1 * w.val_inv)
      (by rw [mat2_10]; ring)
      (by have hdet' := hdet; rw [hA00] at hdet'; rw [mat2_11]; linear_combination ↑w⁻¹ * hdet' - A 1 1 * w.val_inv)
  · have hA01 : A 0 1 = ↑w := hw.symm
    refine hmk (↑w⁻¹ * A 0 0) 1 (↑w) (A 1 1) (Or.inr rfl) ?_ ⟨![↑w⁻¹, 0], by simp⟩
    exact mat2_eq
      (by rw [mat2_00]; linear_combination -A 0 0 * w.val_inv)
      (by rw [mat2_01, hA01]; ring)
      (by have hdet' := hdet; rw [hA01] at hdet'; rw [mat2_10]; linear_combination -↑w⁻¹ * hdet' - A 1 0 * w.val_inv)
      (by rw [mat2_11]; ring)
  · have hA10 : A 1 0 = ↑w := hw.symm
    refine hmk 1 (↑w⁻¹ * A 1 1) (A 0 0) (↑w) (Or.inl rfl) ?_ ⟨![0, ↑w⁻¹], by simp⟩
    exact mat2_eq
      (by rw [mat2_00]; ring)
      (by have hdet' := hdet; rw [hA10] at hdet'; rw [mat2_01]; linear_combination -↑w⁻¹ * hdet' - A 0 1 * w.val_inv)
      (by rw [mat2_10, hA10]; ring)
      (by rw [mat2_11]; linear_combination -A 1 1 * w.val_inv)
  · have hA11 : A 1 1 = ↑w := hw.symm
    refine hmk (↑w⁻¹ * A 1 0) 1 (A 0 1) (↑w) (Or.inr rfl) ?_ ⟨![0, ↑w⁻¹], by simp⟩
    exact mat2_eq
      (by have hdet' := hdet; rw [hA11] at hdet'; rw [mat2_00]; linear_combination ↑w⁻¹ * hdet' - A 0 0 * w.val_inv)
      (by rw [mat2_01]; ring)
      (by rw [mat2_10]; linear_combination -A 1 0 * w.val_inv)
      (by rw [mat2_11, hA11]; ring)

private lemma zmod_pe_unit_or_p_dvd {p e : ℕ} (hp : p.Prime) (_he : 1 ≤ e) (z : ZMod (p ^ e)) :
    IsUnit z ∨ (p : ℕ) ∣ z.val := by
  by_cases h : p ∣ z.val
  · exact Or.inr h
  · left
    have hcop : Nat.Coprime z.val (p ^ e) :=
      Nat.Coprime.pow_right e (hp.coprime_iff_not_dvd.mpr h).symm
    have hiu : IsUnit (z.val : ZMod (p ^ e)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
    have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
    simpa [ZMod.natCast_zmod_val] using hiu

private lemma hurwMatMap_prim_iff {p e : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (he : 1 ≤ e)
    (x y : ℤ) (hxy : ((p ^ e : ℕ) : ℤ) ∣ x ^ 2 + y ^ 2 + 1) (q : Hurw) :
    (∃ i j : Fin 2, IsUnit (hurwMatMap (p ^ e) (hp.odd_of_ne_two hodd |>.pow) x y hxy q i j)) ↔
      ¬ ((p : ℤ) ∣ q.a ∧ (p : ℤ) ∣ q.b ∧ (p : ℤ) ∣ q.c ∧ (p : ℤ) ∣ q.d) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hdp : (p : ℕ) ∣ p ^ e := dvd_pow_self p (by omega)
  have hdp_z : (p : ℤ) ∣ x ^ 2 + y ^ 2 + 1 := dvd_trans (by exact_mod_cast hdp) hxy
  have hmap : ∀ i j, ZMod.castHom hdp (ZMod p) (hurwMatMap (p ^ e) (hp.odd_of_ne_two hodd |>.pow) x y hxy q i j) =
      hurwMatMap p (hp.odd_of_ne_two hodd) x y hdp_z q i j := by
    have h2pe : (2 : ZMod (p ^ e)) * (2 : ZMod (p ^ e))⁻¹ = 1 :=
      two_mul_inv_zmod ((hp.odd_of_ne_two hodd).pow)
    have h2p : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 :=
      two_mul_inv_zmod (hp.odd_of_ne_two hodd)
    have hinv_map : ZMod.castHom hdp (ZMod p) (2 : ZMod (p ^ e))⁻¹ = (2 : ZMod p)⁻¹ := by
      have h1 : (2 : ZMod p) * ZMod.castHom hdp (ZMod p) (2 : ZMod (p ^ e))⁻¹ = 1 := by
        simpa [map_mul, map_one, map_ofNat] using congrArg (ZMod.castHom hdp (ZMod p)) h2pe
      linear_combination (2 : ZMod p)⁻¹ * h1 - ZMod.castHom hdp (ZMod p) (2 : ZMod (p ^ e))⁻¹ * h2p
    have hmat : (hurwMatMap (p ^ e) (hp.odd_of_ne_two hodd |>.pow) x y hxy q).map (ZMod.castHom hdp (ZMod p)) =
        hurwMatMap p (hp.odd_of_ne_two hodd) x y hdp_z q :=
      mat2_eq
        (by simp only [Matrix.map_apply, hurwMatMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
              Matrix.smul_apply, mat2_00, smul_eq_mul, map_mul, map_add, map_intCast, hinv_map])
        (by simp only [Matrix.map_apply, hurwMatMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
              Matrix.smul_apply, mat2_01, smul_eq_mul, map_mul, map_sub, map_intCast, hinv_map])
        (by simp only [Matrix.map_apply, hurwMatMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
              Matrix.smul_apply, mat2_10, smul_eq_mul, map_mul, map_add, map_sub, map_intCast, hinv_map])
        (by simp only [Matrix.map_apply, hurwMatMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
              Matrix.smul_apply, mat2_11, smul_eq_mul, map_mul, map_sub, map_intCast, hinv_map])
    intro i j; exact congrFun (congrFun hmat i) j
  constructor
  · rintro ⟨i, j, hu⟩ hd
    have hz : hurwMatMap p (hp.odd_of_ne_two hodd) x y hdp_z q = 0 :=
      (hurwMatMap_eq_zero_iff p (hp.odd_of_ne_two hodd) x y hdp_z q).mpr hd
    have hu' : IsUnit (ZMod.castHom hdp (ZMod p) (hurwMatMap (p ^ e) _ x y hxy q i j)) := hu.map _
    rw [hmap, hz, Matrix.zero_apply] at hu'
    exact not_isUnit_zero hu'
  · intro hnp
    have hnz : hurwMatMap p (hp.odd_of_ne_two hodd) x y hdp_z q ≠ 0 :=
      mt (hurwMatMap_eq_zero_iff p (hp.odd_of_ne_two hodd) x y hdp_z q).mp hnp
    have hex : ∃ i j : Fin 2, hurwMatMap p (hp.odd_of_ne_two hodd) x y hdp_z q i j ≠ 0 := by
      by_contra hall; push Not at hall; exact hnz (Matrix.ext fun i j => hall i j)
    rcases hex with ⟨i, j, hij⟩
    refine ⟨i, j, ?_⟩
    rcases zmod_pe_unit_or_p_dvd hp he (hurwMatMap (p ^ e) _ x y hxy q i j) with hu | hd
    · exact hu
    · exfalso; apply hij; rw [← hmap i j]
      have hz : ((hurwMatMap (p ^ e) _ x y hxy q i j).val : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ p).mpr hd
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]; exact hz

private lemma hurw_line_ideal_gen {p e : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (he : 1 ≤ e)
    (x y : ℤ) (hxy : ((p ^ e : ℕ) : ℤ) ∣ x ^ 2 + y ^ 2 + 1) (l : projLine p e) :
    let φ := hurwMatMap (p ^ e) ((hp.odd_of_ne_two hodd).pow) x y hxy
    ∃ g : Hurw, normNat g = p ^ e ∧
      (∀ q : Hurw, φ q ∈ lineIdeal (p ^ e) (lineVec p e l) ↔ ∃ r : Hurw, q = r * g) := by
  intro φ
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  let I : Hurw → Prop := fun q => φ q ∈ lineIdeal (p ^ e) (lineVec p e l)
  have hI0 : I 0 := ⟨0, 0, by
    rw [map_zero]
    exact mat2_eq (by simp) (by simp) (by simp) (by simp)⟩
  have hIsub : ∀ a b, I a → I b → I (a - b) := by
    rintro a b ⟨c1, c2, ha⟩ ⟨d1, d2, hb⟩
    refine ⟨c1 - d1, c2 - d2, ?_⟩
    rw [map_sub, ha, hb]
    exact mat2_eq
      (by simp only [Matrix.sub_apply, mat2_00]; ring)
      (by simp only [Matrix.sub_apply, mat2_01]; ring)
      (by simp only [Matrix.sub_apply, mat2_10]; ring)
      (by simp only [Matrix.sub_apply, mat2_11]; ring)
  have hIlmul : ∀ q a, I a → I (q * a) := by
    rintro q a ⟨c1, c2, ha⟩
    refine ⟨φ q 0 0 * c1 + φ q 0 1 * c2, φ q 1 0 * c1 + φ q 1 1 * c2, ?_⟩
    rw [map_mul, ha]
    exact mat2_eq
      (by simp only [Matrix.mul_apply, Fin.sum_univ_two, mat2_00, mat2_10]; ring)
      (by simp only [Matrix.mul_apply, Fin.sum_univ_two, mat2_01, mat2_11]; ring)
      (by simp only [Matrix.mul_apply, Fin.sum_univ_two, mat2_00, mat2_10]; ring)
      (by simp only [Matrix.mul_apply, Fin.sum_univ_two, mat2_01, mat2_11]; ring)
  have hIM : I (ofInt ((p ^ e : ℕ) : ℤ)) :=
    (hurwMatMap_eq_zero_iff (p ^ e) _ x y hxy _).mpr
      ⟨⟨2, by show (ofInt ((p ^ e : ℕ) : ℤ)).a = _; dsimp [ofInt]; ring⟩,
       dvd_zero _, dvd_zero _, dvd_zero _⟩
      |> fun h => ⟨0, 0, by rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have hne : ∃ a, I a ∧ a ≠ 0 :=
    ⟨ofInt ((p ^ e : ℕ) : ℤ), hIM, fun hz => by
      have ha : (2 : ℤ) * ((p ^ e : ℕ) : ℤ) = 0 := congrArg Hurw.a hz
      have hpe0 : ((p ^ e : ℕ) : ℤ) = 0 := by omega
      exact pow_ne_zero e hp.ne_zero (by exact_mod_cast hpe0)⟩
  obtain ⟨g, hgz, hgen⟩ := hurw_principal_left_ideal I hI0 hIsub hIlmul hne
  refine ⟨g, ?_, hgen⟩
  have hdet0 : (φ g).det = 0 := by
    rcases (hgen g).mpr ⟨1, (one_mul g).symm⟩ with ⟨c1, c2, hg⟩
    rw [hg, Matrix.det_fin_two]; simp; ring
  have hdvd_pe : p ^ e ∣ normNat g := by
    rw [hurwMatMap_det] at hdet0
    have hz : ((normNat g : ℤ) : ZMod (p ^ e)) = 0 := by rwa [normNat_cast]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ e)).mp hz
  obtain ⟨h, hh⟩ := (hgen (ofInt ((p ^ e : ℕ) : ℤ))).mp hIM
  have hmul_norm : normNat (ofInt ((p ^ e : ℕ) : ℤ)) = normNat h * normNat g := by
    rw [hh, normNat_mul]
  have hnM : normNat (ofInt ((p ^ e : ℕ) : ℤ)) = (p ^ e) ^ 2 := by
    zify; rw [normNat_cast, norm_ofInt]
  have hdvd_sq : normNat g ∣ p ^ (2 * e) := by
    refine ⟨normNat h, ?_⟩
    rw [show p ^ (2 * e) = (p ^ e) ^ 2 by rw [← pow_mul, mul_comm], ← hnM, hmul_norm, mul_comm]
  have hnot_dvd_succ : ¬ (p ^ (e + 1) ∣ normNat g) := by
    intro hdvd
    have heq_conj : ofInt ((p ^ e : ℕ) : ℤ) * conj g = ofInt (norm g) * h := by
      calc ofInt ((p ^ e : ℕ) : ℤ) * conj g = h * (g * conj g) := by rw [hh, mul_assoc]
        _ = ofInt (norm g) * h := by rw [mul_conj, mul_ofInt]
    have hpdvd_g : (p : ℤ) ∣ g.a ∧ (p : ℤ) ∣ g.b ∧ (p : ℤ) ∣ g.c ∧ (p : ℤ) ∣ g.d := by
      rcases hdvd with ⟨k, hk⟩
      have hnc : norm g = ((p ^ e : ℕ) : ℤ) * ((p : ℤ) * (k : ℤ)) := by
        rw [← normNat_cast, hk]; push_cast; rw [pow_succ]; ring
      have hpe_ne : ((p ^ e : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero e hp.ne_zero
      refine ⟨⟨k * h.a, ?_⟩, ⟨-(k * h.b), ?_⟩, ⟨-(k * h.c), ?_⟩, ⟨-(k * h.d), ?_⟩⟩
      · have := congrArg Hurw.a heq_conj; simp only [ofInt_mul_a, conj, hnc] at this
        have := mul_left_cancel₀ hpe_ne (by linarith : ((p ^ e : ℕ) : ℤ) * g.a = ((p ^ e : ℕ) : ℤ) * (p * (k * h.a))); linarith
      · have := congrArg Hurw.b heq_conj; simp only [ofInt_mul_b, conj, hnc] at this
        have := mul_left_cancel₀ hpe_ne (by linarith : ((p ^ e : ℕ) : ℤ) * g.b = ((p ^ e : ℕ) : ℤ) * (p * (-(k * h.b)))); linarith
      · have := congrArg Hurw.c heq_conj; simp only [ofInt_mul_c, conj, hnc] at this
        have := mul_left_cancel₀ hpe_ne (by linarith : ((p ^ e : ℕ) : ℤ) * g.c = ((p ^ e : ℕ) : ℤ) * (p * (-(k * h.c)))); linarith
      · have := congrArg Hurw.d heq_conj; simp only [ofInt_mul_d, conj, hnc] at this
        have := mul_left_cancel₀ hpe_ne (by linarith : ((p ^ e : ℕ) : ℤ) * g.d = ((p ^ e : ℕ) : ℤ) * (p * (-(k * h.d)))); linarith
    have hA_in : !![lineVec p e l 0, lineVec p e l 1; 0, 0] ∈ lineIdeal (p ^ e) (lineVec p e l) :=
      ⟨1, 0, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    obtain ⟨q, hq⟩ := hurwMatMap_surjective (p ^ e) _ x y hxy !![lineVec p e l 0, lineVec p e l 1; 0, 0]
    have hq_in : I q := by change φ q ∈ _; change φ q = _ at hq; rwa [hq]
    obtain ⟨r, hr⟩ := (hgen q).mp hq_in
    have hprim_q : ∃ i j : Fin 2, IsUnit (φ q i j) := by
      change φ q = _ at hq; rw [hq]
      cases l with
      | inl b => exact ⟨0, 0, by simp [lineVec]⟩
      | inr a => exact ⟨0, 1, by simp [lineVec]⟩
    have hnp_q := (hurwMatMap_prim_iff hp hodd he x y hxy q).mp hprim_q
    apply hnp_q
    rw [hr]
    obtain ⟨g0, rfl⟩ := (hurw_dvd_ofInt_iff (hp.odd_of_ne_two hodd) g).mpr hpdvd_g
    rw [← mul_assoc, mul_ofInt, mul_assoc]
    exact ⟨⟨(r * g0).a, ofInt_mul_a _ _⟩, ⟨(r * g0).b, ofInt_mul_b _ _⟩,
           ⟨(r * g0).c, ofInt_mul_c _ _⟩, ⟨(r * g0).d, ofInt_mul_d _ _⟩⟩
  obtain ⟨s, hs_le, hs_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd_sq
  have hge : e ≤ s := by
    rw [hs_eq] at hdvd_pe
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd_pe
  have hle : s ≤ e := by
    by_contra hgt; push Not at hgt
    apply hnot_dvd_succ
    rw [hs_eq]; exact Nat.pow_dvd_pow p (by omega)
  rw [hs_eq, Nat.le_antisymm hle hge]

private def sigmaNat (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

private lemma sigmaNat_prime_pow {p e : ℕ} (hp : p.Prime) :
    sigmaNat (p ^ e) = ∑ k ∈ Finset.range (e + 1), p ^ k := by
  unfold sigmaNat
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma sigmaNat_mul_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    sigmaNat (m * n) = sigmaNat m * sigmaNat n := by
  unfold sigmaNat
  have hmul : (m * n).divisors = (m.divisors ×ˢ n.divisors).image (fun p => p.1 * p.2) := by
    rw [Nat.divisors_mul]
    ext d; simp only [Finset.mem_mul, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩; exact ⟨y, z, ⟨hy, hz⟩, rfl⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
      ((m.divisors ×ˢ n.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at h1 h2
    have hda1 : a1 ∣ a2 := (Nat.Coprime.dvd_of_dvd_mul_right
      (Nat.Coprime.coprime_dvd_left h1.1.1 (Nat.Coprime.coprime_dvd_right h2.2.1 hcop)))
      (heq ▸ dvd_mul_right a1 b1)
    have hda2 : a2 ∣ a1 := (Nat.Coprime.dvd_of_dvd_mul_right
      (Nat.Coprime.coprime_dvd_left h2.1.1 (Nat.Coprime.coprime_dvd_right h1.2.1 hcop)))
      (heq.symm ▸ dvd_mul_right a2 b2)
    have ha : a1 = a2 := Nat.dvd_antisymm hda1 hda2
    have hb : b1 = b2 := by
      subst ha
      have ha0 : a1 ≠ 0 := by rintro rfl; exact h1.1.2 (zero_dvd_iff.mp h1.1.1)
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ha0) heq
    exact Prod.ext ha hb
  rw [hmul, Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]

private lemma left_ideal_rep_prime_pow {p e : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    ∃ S : Finset Hurw, S.card = sigmaNat (p ^ e) ∧
      (∀ g ∈ S, normNat g = p ^ e) ∧
      (∀ g1 ∈ S, ∀ g2 ∈ S, (∃ u : Hurw, normNat u = 1 ∧ g1 = u * g2) → g1 = g2) ∧
      (∀ x : Hurw, normNat x = p ^ e → ∃ g ∈ S, ∃ u : Hurw, normNat u = 1 ∧ x = u * g) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero =>
      refine ⟨{1}, by simp [sigmaNat], by simp [show normNat (1 : Hurw) = 1 by decide],
        by intro g1 h1 g2 h2 _; simp at h1 h2; rw [h1, h2],
        fun x hx => ⟨1, by simp, x, hx, (mul_one x).symm⟩⟩
    | succ e' =>
      let e := e' + 1
      have he : 1 ≤ e := by omega
      obtain ⟨x0, y0, hxy0⟩ := exists_sq_add_sq_eq_neg_one_prime_pow hp hodd he
      have hxy : ((p ^ e : ℕ) : ℤ) ∣ x0 ^ 2 + y0 ^ 2 + 1 := by exact_mod_cast hxy0
      let φ := hurwMatMap (p ^ e) ((hp.odd_of_ne_two hodd).pow) x0 y0 hxy
      classical
      have hgen_f : ∀ l : projLine p e, ∃ g : Hurw, normNat g = p ^ e ∧
          ∀ q : Hurw, φ q ∈ lineIdeal (p ^ e) (lineVec p e l) ↔ ∃ r : Hurw, q = r * g :=
        fun l => hurw_line_ideal_gen hp hodd he x0 y0 hxy l
      let gOf : projLine p e → Hurw := fun l => Classical.choose (hgen_f l)
      have hgOf_norm : ∀ l, normNat (gOf l) = p ^ e := fun l => (Classical.choose_spec (hgen_f l)).1
      have hgOf_spec : ∀ l q, φ q ∈ lineIdeal (p ^ e) (lineVec p e l) ↔ ∃ r : Hurw, q = r * gOf l :=
        fun l q => (Classical.choose_spec (hgen_f l)).2 q
      have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
      have : NeZero (p ^ (e - 1)) := ⟨pow_ne_zero (e - 1) hp.ne_zero⟩
      let _ : Fintype (projLine p e) := inferInstanceAs (Fintype (ZMod (p ^ e) ⊕ ZMod (p ^ (e - 1))))
      have hgOf_inj : ∀ l1 l2 : projLine p e,
          (∃ u : Hurw, normNat u = 1 ∧ gOf l1 = u * gOf l2) → l1 = l2 := by
        intro l1 l2 ⟨u, hu_norm, hu⟩
        have hsub : ∀ a b : projLine p e,
            (∃ w : Hurw, gOf a = w * gOf b) →
            ∃ c : ZMod (p ^ e), lineVec p e a = c • lineVec p e b := by
          intro a b ⟨w, hw⟩
          have hmem_a : φ (gOf a) ∈ lineIdeal (p ^ e) (lineVec p e b) :=
            (hgOf_spec b (gOf a)).mpr ⟨w, hw⟩
          obtain ⟨q, hq⟩ := hurwMatMap_surjective (p ^ e) _ x0 y0 hxy
            !![lineVec p e a 0, lineVec p e a 1; 0, 0]
          have hq_in : φ q ∈ lineIdeal (p ^ e) (lineVec p e a) :=
            ⟨1, 0, by rw [hq]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
          obtain ⟨r, hr⟩ := (hgOf_spec a q).mp hq_in
          have hq_in_b : φ q ∈ lineIdeal (p ^ e) (lineVec p e b) :=
            (hgOf_spec b q).mpr ⟨r * w, by rw [hr, hw, mul_assoc]⟩
          rw [hq] at hq_in_b
          rcases hq_in_b with ⟨c1, _, hc1⟩
          refine ⟨c1, funext fun j => ?_⟩
          fin_cases j
          · simpa using congrFun (congrFun hc1 0) 0
          · simpa using congrFun (congrFun hc1 0) 1
        have hnu : normNat (conj u) = 1 := by zify; rw [normNat_cast, norm_conj, ← normNat_cast, hu_norm, Nat.cast_one]
        have hinv : gOf l2 = conj u * gOf l1 := by
          rw [hu, ← mul_assoc, conj_mul, ← normNat_cast, hu_norm, Nat.cast_one, ofInt_one, one_mul]
        obtain ⟨c1, hc1⟩ := hsub l1 l2 ⟨u, hu⟩
        obtain ⟨c2, hc2⟩ := hsub l2 l1 ⟨conj u, hinv⟩
        exact lineVec_eq_iff hp he l1 l2 c1 c2 hc1 hc2
      let Sprim : Finset Hurw := Finset.univ.image gOf
      have hSprim_card : Sprim.card = p ^ e + p ^ (e - 1) := by
        rw [Finset.card_image_of_injective _ (fun l1 l2 h => hgOf_inj l1 l2 ⟨1, by decide, by simpa using h⟩),
          Finset.card_univ]
        change Fintype.card (ZMod (p ^ e) ⊕ ZMod (p ^ (e - 1))) = _
        rw [Fintype.card_sum, ZMod.card, ZMod.card]
      have hSprim_prim : ∀ g ∈ Sprim, ¬ ((p : ℤ) ∣ g.a ∧ (p : ℤ) ∣ g.b ∧ (p : ℤ) ∣ g.c ∧ (p : ℤ) ∣ g.d) := by
        intro g hg
        rcases Finset.mem_image.mp hg with ⟨l, _, rfl⟩
        obtain ⟨q, hq⟩ := hurwMatMap_surjective (p ^ e) _ x0 y0 hxy
          !![lineVec p e l 0, lineVec p e l 1; 0, 0]
        obtain ⟨r, hr⟩ := (hgOf_spec l q).mp ⟨1, 0, by rw [hq]; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
        have hprim_q : ∃ i j : Fin 2, IsUnit (φ q i j) := by
          rw [hq]; cases l with
          | inl b => exact ⟨0, 0, by simp [lineVec]⟩
          | inr a => exact ⟨0, 1, by simp [lineVec]⟩
        intro hd
        apply (hurwMatMap_prim_iff hp hodd he x0 y0 hxy q).mp hprim_q
        rw [hr]
        obtain ⟨g0, hg0⟩ := (hurw_dvd_ofInt_iff (hp.odd_of_ne_two hodd) (gOf l)).mpr hd
        rw [hg0, ← mul_assoc, mul_ofInt, mul_assoc]
        exact ⟨⟨(r * g0).a, ofInt_mul_a _ _⟩, ⟨(r * g0).b, ofInt_mul_b _ _⟩,
               ⟨(r * g0).c, ofInt_mul_c _ _⟩, ⟨(r * g0).d, ofInt_mul_d _ _⟩⟩
      have hcover_prim : ∀ x : Hurw, normNat x = p ^ e →
          ¬ ((p : ℤ) ∣ x.a ∧ (p : ℤ) ∣ x.b ∧ (p : ℤ) ∣ x.c ∧ (p : ℤ) ∣ x.d) →
          ∃ g ∈ Sprim, ∃ u : Hurw, normNat u = 1 ∧ x = u * g := by
        intro x hxn hxp
        have hprim_x := (hurwMatMap_prim_iff hp hodd he x0 y0 hxy x).mpr hxp
        have hdet_x : (φ x).det = 0 := by
          rw [hurwMatMap_det, ← normNat_cast, hxn]; push_cast
          rw [← Nat.cast_pow]; exact ZMod.natCast_self (p ^ e)
        obtain ⟨l, hxin, _⟩ := prim_mat_in_lineIdeal hp he (φ x) hdet_x hprim_x
        obtain ⟨u, hu⟩ := (hgOf_spec l x).mp hxin
        have hnu : normNat u = 1 := by
          have := congrArg normNat hu; rw [hxn, normNat_mul, hgOf_norm l] at this
          exact mul_right_cancel₀ (pow_ne_zero e hp.ne_zero) (by linarith)
        exact ⟨gOf l, Finset.mem_image_of_mem _ (Finset.mem_univ _), u, hnu, hu⟩
      cases e' with
      | zero =>
        refine ⟨Sprim, ?_, ?_, ?_, ?_⟩
        · rw [hSprim_card, sigmaNat_prime_pow hp]; simp [Finset.sum_range_succ]; ring
        · intro g hg; rcases Finset.mem_image.mp hg with ⟨l, _, rfl⟩; exact hgOf_norm l
        · intro g1 h1 g2 h2 h
          rcases Finset.mem_image.mp h1 with ⟨l1, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨l2, _, rfl⟩
          rw [hgOf_inj l1 l2 h]
        · intro x hx
          refine hcover_prim x hx ?_
          rintro ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩, ⟨d', hd⟩⟩
          have h4 := four_norm x; have hnc := normNat_cast x
          rw [ha, hb, hc, hd] at h4
          have hsq : p ^ 2 ∣ p ^ 1 := by
            have hz : ((p : ℤ) ^ 2) ∣ 4 * (norm x) := by
              rw [h4]; exact ⟨a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2, by ring⟩
            rw [← hnc, hx] at hz
            have hz' : p ^ 2 ∣ 4 * p ^ 1 := by exact_mod_cast hz
            have hcop : Nat.Coprime (p ^ 2) 4 := Nat.Coprime.pow_left 2 (by
              have := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ 2 from fun h =>
                hodd (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le))
              exact this.pow_right 2)
            exact hcop.dvd_of_dvd_mul_left hz'
          have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hsq
          omega
      | succ e'' =>
        obtain ⟨S0, hS0_card, hS0_norm, hS0_uniq, hS0_cov⟩ := ih e'' (by omega)
        let Sdiv : Finset Hurw := S0.image (fun g => ofInt (p : ℤ) * g)
        have hdisj : Disjoint Sprim Sdiv := by
          rw [Finset.disjoint_left]; intro g hg1 hg2
          rcases Finset.mem_image.mp hg2 with ⟨g0, _, rfl⟩
          exact hSprim_prim _ hg1 ((hurw_dvd_ofInt_iff (hp.odd_of_ne_two hodd) _).mp ⟨g0, rfl⟩)
        have hmul_inj : Function.Injective (fun g : Hurw => ofInt (p : ℤ) * g) := fun g1 g2 h =>
          hurw_mul_left_cancel (fun hz => by
            have ha : (2 : ℤ) * (p : ℤ) = 0 := congrArg Hurw.a hz
            exact hp.ne_zero (by exact_mod_cast (by omega : (p : ℤ) = 0))) h
        refine ⟨Sprim ∪ Sdiv, ?_, ?_, ?_, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj, hSprim_card, Finset.card_image_of_injective _ hmul_inj,
            hS0_card, sigmaNat_prime_pow hp, sigmaNat_prime_pow hp]
          have : e = e'' + 2 := rfl
          rw [this, show e'' + 2 - 1 = e'' + 1 by omega,
            show e'' + 1 + 1 + 1 = e'' + 2 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, Finset.sum_range_succ]; ring
        · intro g hg
          rcases Finset.mem_union.mp hg with hg | hg
          · rcases Finset.mem_image.mp hg with ⟨l, _, rfl⟩; exact hgOf_norm l
          · rcases Finset.mem_image.mp hg with ⟨g0, hg0, rfl⟩
            zify; rw [normNat_cast, norm_mul, norm_ofInt, ← normNat_cast, hS0_norm g0 hg0]
            push_cast; ring
        · intro g1 h1 g2 h2 ⟨u, hnu, hu⟩
          rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
          · rcases Finset.mem_image.mp h1 with ⟨l1, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨l2, _, rfl⟩
            rw [hgOf_inj l1 l2 ⟨u, hnu, hu⟩]
          · exfalso; rcases Finset.mem_image.mp h2 with ⟨g0, _, rfl⟩
            apply hSprim_prim g1 h1
            rw [hu, ← mul_assoc, mul_ofInt]
            exact (hurw_dvd_ofInt_iff (hp.odd_of_ne_two hodd) _).mp ⟨u * g0, by rw [mul_assoc]⟩
          · exfalso; rcases Finset.mem_image.mp h1 with ⟨g0, _, rfl⟩
            apply hSprim_prim g2 h2
            have hinv : g2 = conj u * (ofInt (p : ℤ) * g0) := by
              rw [hu, ← mul_assoc, conj_mul, ← normNat_cast, hnu, Nat.cast_one, ofInt_one, one_mul]
            rw [hinv, ← mul_assoc, mul_ofInt]
            exact (hurw_dvd_ofInt_iff (hp.odd_of_ne_two hodd) _).mp ⟨conj u * g0, by rw [mul_assoc]⟩
          · rcases Finset.mem_image.mp h1 with ⟨g1', hg1', rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨g2', hg2', rfl⟩
            have heq' : g1' = u * g2' := hmul_inj (by dsimp only; rw [hu, ← mul_assoc, mul_ofInt, mul_assoc])
            rw [hS0_uniq g1' hg1' g2' hg2' ⟨u, hnu, heq'⟩]
        · intro x hx
          by_cases hd : (p : ℤ) ∣ x.a ∧ (p : ℤ) ∣ x.b ∧ (p : ℤ) ∣ x.c ∧ (p : ℤ) ∣ x.d
          · obtain ⟨x0', hx0'⟩ := (hurw_dvd_ofInt_iff (hp.odd_of_ne_two hodd) x).mpr hd
            have hnx0 : normNat x0' = p ^ e'' := by
              have h1 : normNat x = p ^ 2 * normNat x0' := by
                zify; rw [normNat_cast, hx0', norm_mul, norm_ofInt, ← normNat_cast]
              rw [hx, show e'' + 1 + 1 = e'' + 2 by omega, pow_add, mul_comm (p ^ e'')] at h1
              exact mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) h1.symm
            obtain ⟨g0, hg0, u, hnu, hu⟩ := hS0_cov x0' hnx0
            refine ⟨ofInt (p : ℤ) * g0, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg0), u, hnu, ?_⟩
            rw [hx0', hu, ← mul_assoc, ← mul_ofInt u (p : ℤ), mul_assoc]
          · obtain ⟨g, hg, u, hnu, hu⟩ := hcover_prim x hx hd
            exact ⟨g, Finset.mem_union_left _ hg, u, hnu, hu⟩

/-! ### Part 5: CRT multiplicativity, `hurwSphere` count, and Jacobi's four-square theorem -/

private lemma hurw_exists_right_div_prime_pow {p k n : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hpn : ¬ p ∣ n) (x : Hurw) (hx : normNat x = p ^ k * n) :
    ∃ g b : Hurw, normNat g = p ^ k ∧ x = b * g := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    cases k with
    | zero => exact ⟨1, x, by simp [show normNat (1 : Hurw) = 1 by decide], (mul_one x).symm⟩
    | succ k' =>
      let k := k' + 1
      have hk : 1 ≤ k := by omega
      by_cases hd : (p : ℤ) ∣ x.a ∧ (p : ℤ) ∣ x.b ∧ (p : ℤ) ∣ x.c ∧ (p : ℤ) ∣ x.d
      · obtain ⟨x0, hx0⟩ := (hurw_dvd_ofInt_iff (hp.odd_of_ne_two hodd) x).mpr hd
        have hnx : normNat x = p ^ 2 * normNat x0 := by
          zify; rw [normNat_cast, hx0, norm_mul, norm_ofInt, ← normNat_cast]
        have hk2 : 2 ≤ k := by
          have hdvd : p ^ 2 ∣ p ^ k * n := by rw [← hx, hnx]; exact dvd_mul_right _ _
          have hcop : Nat.Coprime (p ^ 2) n :=
            Nat.Coprime.pow_left 2 (hp.coprime_iff_not_dvd.mpr hpn)
          exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hcop.dvd_of_dvd_mul_right hdvd)
        have hnx0 : normNat x0 = p ^ (k - 2) * n := by
          have h1 : p ^ 2 * normNat x0 = p ^ 2 * (p ^ (k - 2) * n) := by
            rw [← hnx, hx, ← mul_assoc, ← pow_add, show 2 + (k - 2) = k by omega]
          exact mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) h1
        obtain ⟨g0, b, hg0, hb⟩ := ih (k - 2) (by omega) x0 hnx0
        refine ⟨ofInt (p : ℤ) * g0, b, ?_, ?_⟩
        · zify; rw [normNat_cast, norm_mul, norm_ofInt, ← normNat_cast, hg0]; push_cast
          rw [← pow_add, show 2 + (k - 2) = k by omega]
        · rw [hx0, hb, ← mul_assoc, ← mul_ofInt b (p : ℤ), mul_assoc]
      · obtain ⟨x0, y0, hxy0⟩ := exists_sq_add_sq_eq_neg_one_prime_pow hp hodd hk
        have hxy : ((p ^ k : ℕ) : ℤ) ∣ x0 ^ 2 + y0 ^ 2 + 1 := by exact_mod_cast hxy0
        let φ := hurwMatMap (p ^ k) ((hp.odd_of_ne_two hodd).pow) x0 y0 hxy
        have hprim := (hurwMatMap_prim_iff hp hodd hk x0 y0 hxy x).mpr hd
        have hdet : (φ x).det = 0 := by
          rw [hurwMatMap_det, ← normNat_cast, hx]; push_cast
          rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul]
        obtain ⟨l, hxin, _⟩ := prim_mat_in_lineIdeal hp hk (φ x) hdet hprim
        obtain ⟨g, hg_norm, hg_spec⟩ := hurw_line_ideal_gen hp hodd hk x0 y0 hxy l
        obtain ⟨b, hb⟩ := (hg_spec x).mp hxin
        exact ⟨g, b, hg_norm, hb⟩

private lemma hurwSphere_prime_pow_mul {p e n : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (_he : 1 ≤ e) (hpn : ¬ p ∣ n) :
    (hurwSphere (p ^ e * n)).card = sigmaNat (p ^ e) * (hurwSphere n).card := by
  obtain ⟨S, hS_card, hS_norm, hS_uniq, hS_cov⟩ := left_ideal_rep_prime_pow hp hodd (e := e)
  rw [← hS_card, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun (p : Hurw × (ℤ × ℤ × ℤ × ℤ)) (hp : p ∈ S ×ˢ hurwSphere n) =>
      fromHurw (toHurw p.2 n (Finset.mem_product.mp hp).2 * p.1)) ?_ ?_ ?_
  · rintro ⟨g, q⟩ hp_mem
    rcases Finset.mem_product.mp hp_mem with ⟨hg, hq⟩
    apply fromHurw_mem
    rw [normNat_mul, normNat_toHurw hq, hS_norm g hg, mul_comm]
  · rintro ⟨g1, q1⟩ h1 ⟨g2, q2⟩ h2 heq
    rcases Finset.mem_product.mp h1 with ⟨hg1, hq1⟩
    rcases Finset.mem_product.mp h2 with ⟨hg2, hq2⟩
    let b1 := toHurw q1 n hq1
    let b2 := toHurw q2 n hq2
    have hprod : b1 * g1 = b2 * g2 := by
      simp only [fromHurw, Prod.mk.injEq] at heq
      exact Hurw.ext heq.1 heq.2.1 heq.2.2.1 heq.2.2.2
    let x := b1 * g1
    let I : Hurw → Prop := fun z => ∃ r s : Hurw, z = r * x + s * ofInt ((p ^ e : ℕ) : ℤ)
    have hI0 : I 0 := ⟨0, 0, by simp⟩
    have hIsub : ∀ a c, I a → I c → I (a - c) := by
      rintro a c ⟨r1, s1, rfl⟩ ⟨r2, s2, rfl⟩
      exact ⟨r1 - r2, s1 - s2, by rw [sub_mul, sub_mul]; abel⟩
    have hIlmul : ∀ q a, I a → I (q * a) := by
      rintro q a ⟨r, s, rfl⟩
      exact ⟨q * r, q * s, by rw [mul_add, mul_assoc, mul_assoc]⟩
    have hIM : I (ofInt ((p ^ e : ℕ) : ℤ)) := ⟨0, 1, by simp⟩
    have hIx : I x := ⟨1, 0, by simp⟩
    have hne : ∃ z, I z ∧ z ≠ 0 :=
      ⟨ofInt ((p ^ e : ℕ) : ℤ), hIM, fun hz => by
        have ha : (2 : ℤ) * ((p ^ e : ℕ) : ℤ) = 0 := congrArg Hurw.a hz
        have hpe0 : ((p ^ e : ℕ) : ℤ) = 0 := by omega
        exact pow_ne_zero e hp.ne_zero (by exact_mod_cast hpe0)⟩
    obtain ⟨h, hhz, hgen⟩ := hurw_principal_left_ideal I hI0 hIsub hIlmul hne
    have hg_unit : ∀ (g b : Hurw), g ∈ S → x = b * g →
        ∃ q : Hurw, normNat q = 1 ∧ h = q * g := by
      intro g b hg hxbg
      obtain ⟨r, s, hrs⟩ := (hgen h).mpr ⟨1, (one_mul h).symm⟩
      have hM_eq : ofInt ((p ^ e : ℕ) : ℤ) = conj g * g := by
        rw [conj_mul, ← normNat_cast, hS_norm g hg]
      let q := r * b + s * conj g
      have hhq : h = q * g := by rw [hrs, hxbg, hM_eq, add_mul, mul_assoc, mul_assoc]
      obtain ⟨rx, hrx⟩ := (hgen x).mp hIx
      obtain ⟨rM, hrM⟩ := (hgen (ofInt ((p ^ e : ℕ) : ℤ))).mp hIM
      have hd1 : normNat h ∣ p ^ e * n := by
        refine ⟨normNat rx, ?_⟩
        have hxn : normNat x = p ^ e * n := by
          dsimp [x]; rw [normNat_mul, normNat_toHurw hq1, hS_norm g1 hg1, mul_comm]
        rw [← hxn, hrx, normNat_mul, mul_comm]
      have hd2 : normNat h ∣ (p ^ e) ^ 2 := by
        refine ⟨normNat rM, ?_⟩
        have := congrArg normNat hrM
        have hnM : normNat (ofInt ((p ^ e : ℕ) : ℤ)) = (p ^ e) ^ 2 := by
          zify; rw [normNat_cast, norm_ofInt]
        rw [hnM, normNat_mul] at this
        linarith [this]
      have hqnorm : normNat h = normNat q * p ^ e := by
        rw [hhq, normNat_mul, hS_norm g hg]
      have hdiv_pe : normNat h ∣ p ^ e := by
        have hg_eq : Nat.gcd (p ^ e * n) (p ^ e * p ^ e) = p ^ e := by
          rw [Nat.gcd_mul_left]
          have hcop : Nat.Coprime n (p ^ e) := (hp.coprime_iff_not_dvd.mpr hpn).symm.pow_right e
          rw [hcop.gcd_eq_one, mul_one]
        rw [← hg_eq]
        exact Nat.dvd_gcd hd1 (by rwa [sq] at hd2)
      have hq1_dvd : normNat q ∣ 1 := by
        rcases hdiv_pe with ⟨k, hk⟩
        have hmul1 : p ^ e * (normNat q * k) = p ^ e * 1 := by
          calc p ^ e * (normNat q * k) = (normNat q * p ^ e) * k := by ring
            _ = normNat h * k := by rw [← hqnorm]
            _ = p ^ e * 1 := by rw [← hk, mul_one]
        have : normNat q * k = 1 := mul_left_cancel₀ (pow_ne_zero e hp.ne_zero) hmul1
        exact ⟨k, this.symm⟩
      exact ⟨q, Nat.dvd_one.mp hq1_dvd, hhq⟩
    obtain ⟨u1, hu1, h1_eq⟩ := hg_unit g1 b1 hg1 rfl
    obtain ⟨u2, hu2, h2_eq⟩ := hg_unit g2 b2 hg2 hprod
    have hcu1 : normNat (conj u1) = 1 := by zify; rw [normNat_cast, norm_conj, ← normNat_cast, hu1, Nat.cast_one]
    have hg12 : g1 = (conj u1 * u2) * g2 := by
      calc g1 = ofInt (norm u1) * g1 := by rw [← normNat_cast, hu1, Nat.cast_one, ofInt_one, one_mul]
        _ = conj u1 * (u1 * g1) := by rw [← mul_assoc, conj_mul]
        _ = conj u1 * (u2 * g2) := by rw [← h1_eq, h2_eq]
        _ = (conj u1 * u2) * g2 := by rw [mul_assoc]
    have hg_eq : g1 = g2 := hS_uniq g1 hg1 g2 hg2 ⟨conj u1 * u2, by rw [normNat_mul, hcu1, hu2], hg12⟩
    subst hg_eq
    have hg1_ne : g1 ≠ 0 := fun hz => by
      have := hS_norm g1 hg1; rw [hz, normNat_eq_zero.mpr rfl] at this
      exact pow_ne_zero e hp.ne_zero this.symm
    have hb_eq : b1 = b2 := hurw_mul_right_cancel hg1_ne hprod
    have hq_eq : q1 = q2 := by
      rcases q1 with ⟨_, _, _, _⟩; rcases q2 with ⟨_, _, _, _⟩
      exact Prod.ext (congrArg Hurw.a hb_eq) (Prod.ext (congrArg Hurw.b hb_eq)
        (Prod.ext (congrArg Hurw.c hb_eq) (congrArg Hurw.d hb_eq)))
    exact Prod.ext rfl hq_eq
  · intro q hq
    let x := toHurw q (p ^ e * n) hq
    have hnx : normNat x = p ^ e * n := normNat_toHurw hq
    obtain ⟨g', b', hg'_norm, hb'⟩ := hurw_exists_right_div_prime_pow hp hodd hpn x hnx
    obtain ⟨g, hg, u, hu, hgu⟩ := hS_cov g' hg'_norm
    let b := b' * u
    have hnb : normNat b = n := by
      have h1 := congrArg normNat (show x = b * g by rw [hb', hgu, mul_assoc])
      rw [hnx, normNat_mul, hS_norm g hg, mul_comm (p ^ e)] at h1
      exact mul_right_cancel₀ (pow_ne_zero e hp.ne_zero) h1.symm
    refine ⟨(g, fromHurw b), Finset.mem_product.mpr ⟨hg, fromHurw_mem hnb⟩, ?_⟩
    have hto : toHurw (fromHurw b) n (fromHurw_mem hnb) = b := Hurw.ext rfl rfl rfl rfl
    rw [hto, ← (show x = b * g by rw [hb', hgu, mul_assoc])]
    rfl

private lemma hurwSphere_odd_card (n : ℕ) (hn : Odd n) :
    (hurwSphere n).card = 24 * sigmaNat n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn_pos : 0 < n := by rcases hn with ⟨k, rfl⟩; omega
    by_cases h1 : n = 1
    · subst h1; rw [hurwUnit_card]; decide
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      have hodd_p : p ≠ 2 := by
        intro h2; rw [h2] at hpdvd; rcases hn with ⟨k, rfl⟩; omega
      let e := n.factorization p
      have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp hn_pos.ne' hpdvd
      let m := n / p ^ e
      have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
      have hnm : n = p ^ e * m := (Nat.mul_div_cancel' hpe_dvd).symm
      have hm_odd : Odd m := by
        rcases hn with ⟨k, hk⟩
        by_contra hne
        rw [Nat.not_odd_iff_even] at hne
        rcases hne with ⟨j, hj⟩
        have h2n : 2 ∣ n := ⟨p ^ e * j, by rw [hnm, hj]; ring⟩
        rcases h2n with ⟨t, ht⟩; omega
      have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn_pos.ne'
      have hm_lt : m < n := by
        have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at hnm; omega
        nlinarith
      have hcop : Nat.Coprime (p ^ e) m := Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr hpm)
      rw [hnm, hurwSphere_prime_pow_mul hp hodd_p he hpm, ih m hm_lt hm_odd,
        sigmaNat_mul_coprime hcop]
      ring

private lemma r4_odd_eq {n : ℕ} (hn : Odd n) : r4 n = 8 * sigmaNat n := by
  have h1 := hurwSphere_odd_eq_three_r4 hn
  have h2 := hurwSphere_odd_card n hn
  omega

private lemma factor_two_pow_odd {n : ℕ} (hn : 1 ≤ n) :
    ∃ l m : ℕ, Odd m ∧ n = 2 ^ l * m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : Even n
    · rcases he with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := by omega
      obtain ⟨l, m, hm, hkm⟩ := ih k (by omega) hk1
      exact ⟨l + 1, m, hm, by rw [hkm]; ring⟩
    · exact ⟨0, n, Nat.not_even_iff_odd.mp he, by simp⟩

private lemma divisors_pow_two_mul_odd (l m : ℕ) (hm : Odd m) :
    (2 ^ l * m).divisors =
      ((Finset.range (l + 1)) ×ˢ m.divisors).image fun p => 2 ^ p.1 * p.2 := by
  have hcop : Nat.Coprime (2 ^ l) m := Nat.Coprime.pow_left l (Nat.coprime_two_left.mpr hm)
  ext d
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  have hm0 : m ≠ 0 := by rcases hm with ⟨k, rfl⟩; omega
  have hne : 2 ^ l * m ≠ 0 := mul_ne_zero (pow_ne_zero l (by decide)) hm0
  constructor
  · rintro ⟨hd, _⟩
    rw [show 2 ^ l * m = 2 ^ l * m from rfl] at hd
    have hd_mul : d ∈ (2 ^ l).divisors * m.divisors := by
      rw [← Nat.divisors_mul, Nat.mem_divisors]; exact ⟨hd, hne⟩
    rcases Finset.mem_mul.mp hd_mul with ⟨a, ha, b, hb, rfl⟩
    rw [Nat.mem_divisors] at ha hb
    obtain ⟨j, hj_le, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha.1
    exact ⟨(j, b), ⟨by omega, hb.1, hm0⟩, rfl⟩
  · rintro ⟨⟨j, b⟩, ⟨hj, hb, _⟩, rfl⟩
    refine ⟨mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) hb, hne⟩

private lemma sum_divisors_not_dvd_four (l m : ℕ) (hm : Odd m) :
    ∑ d ∈ (2 ^ l * m).divisors.filter (fun d => ¬ 4 ∣ d), d =
      (if l = 0 then 1 else 3) * sigmaNat m := by
  have hm_ndvd : ∀ b ∈ m.divisors, ¬ 2 ∣ b := by
    intro b hb h2
    have hdm : 2 ∣ m := dvd_trans h2 (Nat.mem_divisors.mp hb).1
    rcases hm with ⟨k, rfl⟩; omega
  have hinj : Set.InjOn (fun p : ℕ × ℕ => 2 ^ p.1 * p.2)
      ((Finset.range (l + 1) ×ˢ m.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨j1, b1⟩ h1 ⟨j2, b2⟩ h2 heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
    have h1n := hm_ndvd b1 h1.2; have h2n := hm_ndvd b2 h2.2
    have hj : j1 = j2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdvd : 2 ^ (j1 + 1) ∣ 2 ^ j1 * b1 := by
          rw [heq]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) b2
        rw [pow_succ] at hdvd
        exact h1n ((mul_dvd_mul_iff_left (pow_ne_zero j1 (by decide))).mp hdvd)
      · have hdvd : 2 ^ (j2 + 1) ∣ 2 ^ j2 * b2 := by
          rw [← heq]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) b1
        rw [pow_succ] at hdvd
        exact h2n ((mul_dvd_mul_iff_left (pow_ne_zero j2 (by decide))).mp hdvd)
    subst hj
    exact Prod.ext rfl (mul_left_cancel₀ (pow_ne_zero j1 (by decide)) heq)
  rw [divisors_pow_two_mul_odd l m hm, Finset.filter_image,
    Finset.sum_image (fun x hx y hy => hinj (Finset.mem_of_mem_filter x hx) (Finset.mem_of_mem_filter y hy))]
  have hfilt : (Finset.range (l + 1) ×ˢ m.divisors).filter (fun p => ¬ 4 ∣ 2 ^ p.1 * p.2) =
      (Finset.range (l + 1)).filter (fun j => j < 2) ×ˢ m.divisors := by
    ext ⟨j, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨hj, hb⟩, hnd⟩
      refine ⟨⟨hj, ?_⟩, hb⟩
      by_contra hge
      exact hnd (dvd_mul_of_dvd_left (by rw [show (4 : ℕ) = 2 ^ 2 by decide]; exact Nat.pow_dvd_pow 2 (by omega)) b)
    · rintro ⟨⟨hj, hj2⟩, hb⟩
      refine ⟨⟨hj, hb⟩, fun h4 => ?_⟩
      have hb_odd := hm_ndvd b hb
      interval_cases j
      · exact hb_odd (dvd_trans (by decide : 2 ∣ 4) (by simpa using h4))
      · have : 2 ∣ b := by
          have h4' : 2 * 2 ∣ 2 * b := by simpa [show (4 : ℕ) = 2 * 2 by decide] using h4
          exact (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp h4'
        exact hb_odd this
  rw [hfilt, Finset.sum_product]
  have hrow_sum : ∀ j ∈ (Finset.range (l + 1)).filter (fun j => j < 2),
      ∑ b ∈ m.divisors, (2 ^ j * b) = 2 ^ j * ∑ b ∈ m.divisors, b := fun j _ =>
    (Finset.mul_sum m.divisors (fun b => b) (2 ^ j)).symm
  rw [Finset.sum_congr rfl hrow_sum, ← Finset.sum_mul]
  change (∑ j ∈ (Finset.range (l + 1)).filter (fun j => j < 2), 2 ^ j) * sigmaNat m = _
  congr 1
  cases l with
  | zero => decide
  | succ l' =>
    have heq : (Finset.range (l' + 1 + 1)).filter (fun j => j < 2) = {0, 1} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [heq]; simp

private lemma r4_jacobi (n : ℕ) (hn : 1 ≤ n) :
    r4 n = 8 * ∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), d := by
  obtain ⟨l, m, hm, rfl⟩ := factor_two_pow_odd hn
  rw [sum_divisors_not_dvd_four l m hm]
  cases l with
  | zero => simp [r4_odd_eq hm]
  | succ l' =>
    rw [r4_pow_two_mul_odd (by omega) hm, r4_odd_eq hm]; simp; ring

/-! ### Part 6: Power series identities, Lagrange, and concrete values -/

private lemma r4_lagrange (n : ℕ) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  by_cases hn : n = 0
  · subst hn; exact ⟨0, 0, 0, 0, rfl⟩
  · have hpos : 0 < r4 n := by
      rw [r4_jacobi n (by omega)]
      have h1mem : 1 ∈ n.divisors.filter (fun d => ¬ 4 ∣ d) :=
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩, by decide⟩
      have hsum : 0 < ∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), d :=
        Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, h1mem, by decide⟩
      omega
    obtain ⟨⟨a, b, c, d⟩, hq⟩ := Finset.card_pos.mp hpos
    rw [mem_r4Set_iff] at hq
    refine ⟨a.natAbs, b.natAbs, c.natAbs, d.natAbs, ?_⟩
    zify
    simp only [sq_abs]
    exact hq

private lemma lambertTerm_eq (m : ℕ) (hm : 1 ≤ m) :
    (1 + (-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ m) ^ 2 * lambertTerm m = PowerSeries.X ^ m := by
  ext n
  let s : ℤ := (-1 : ℤ) ^ m
  let t : ℤ := (-1 : ℤ) ^ (m + 1)
  have ht2 : t * t = 1 := by
    dsimp [t]; rw [← pow_add, show m + 1 + (m + 1) = 2 * (m + 1) by omega, pow_mul]; norm_num
  have hs_eq : s = -t := by dsimp [s, t]; rw [pow_succ]; ring
  have hs2 : s * s = 1 := by rw [hs_eq]; linear_combination ht2
  have hexp : (1 + (-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ m) ^ 2 =
      1 + PowerSeries.C (2 * s) * PowerSeries.X ^ m + PowerSeries.X ^ (2 * m) := by
    have hC : (-1 : PowerSeries ℤ) ^ m = PowerSeries.C s := by
      dsimp [s]; rw [map_pow, map_neg, map_one]
    have hC2 : PowerSeries.C s * PowerSeries.C s = (1 : PowerSeries ℤ) := by
      rw [← map_mul, hs2, map_one]
    rw [hC, show (2 : ℕ) = 1 + 1 from rfl, pow_add, pow_one]
    calc (1 + PowerSeries.C s * PowerSeries.X ^ m) * (1 + PowerSeries.C s * PowerSeries.X ^ m)
        = 1 + (PowerSeries.C s + PowerSeries.C s) * PowerSeries.X ^ m +
            (PowerSeries.C s * PowerSeries.C s) * (PowerSeries.X ^ m * PowerSeries.X ^ m) := by ring
      _ = 1 + PowerSeries.C (2 * s) * PowerSeries.X ^ m + PowerSeries.X ^ (2 * m) := by
          rw [hC2, one_mul, ← pow_add, show m + m = 2 * m by omega,
            show PowerSeries.C s + PowerSeries.C s = PowerSeries.C (2 * s) by
              rw [map_mul, map_ofNat]; ring]
  rw [hexp, add_mul, add_mul, one_mul, map_add, map_add]
  have hcm : ∀ k : ℕ, PowerSeries.coeff n (PowerSeries.X ^ k * lambertTerm m) =
      if k ≤ n then PowerSeries.coeff (n - k) (lambertTerm m) else 0 := fun k => by
    rw [PowerSeries.coeff_X_pow_mul']
  rw [mul_assoc, PowerSeries.coeff_C_mul, hcm m, hcm (2 * m), PowerSeries.coeff_X_pow]
  have hc_lt : ∀ k : ℕ, PowerSeries.coeff k (lambertTerm m) =
      if m ∣ k ∧ 0 < k then t ^ (k / m - 1) * ((k / m : ℕ) : ℤ) else 0 := fun k => by
    simp only [lambertTerm, PowerSeries.coeff_mk, t, pow_mul, ← Int.natCast_ediv]
  rw [hc_lt n, hc_lt (n - m), hc_lt (n - 2 * m)]
  by_cases hdvd : m ∣ n
  · rcases hdvd with ⟨q, rfl⟩
    cases q with
    | zero => simp [show (0 : ℕ) ≠ m by omega]
    | succ q' =>
      cases q' with
      | zero =>
        simp only [zero_add, mul_one, dvd_refl, Nat.lt_of_lt_of_le (by decide : 0 < 1) hm,
          true_and, Nat.div_self hm, Nat.sub_self, pow_zero, le_refl,
          ↓reduceIte, lt_self_iff_false, and_false, mul_zero, add_zero, Nat.cast_one]
        have h2m : ¬ 2 * m ≤ m := by omega
        simp [h2m]
      | succ q'' =>
        cases q'' with
        | zero =>
          have hmle : m ≤ m * 2 := by omega
          have h2le : 2 * m ≤ m * 2 := by omega
          have hnm : m * 2 - m = m := by omega
          have hne : m * 2 ≠ m := by omega
          have hd2 : m * 2 / m = 2 := by rw [Nat.mul_div_cancel_left 2 hm]
          have hd1 : m / m = 1 := Nat.div_self hm
          simp only [show (0 : ℕ) + 1 + 1 = 2 by omega, dvd_refl,
            show 0 < m * 2 by omega, true_and, hd2, show 2 - 1 = 1 by omega, pow_one,
            hmle, h2le, hnm, ↓reduceIte, show 0 < m by omega, hd1, Nat.sub_self, pow_zero,
            one_mul, show m * 2 - 2 * m = 0 by omega, lt_self_iff_false, and_false,
            add_zero, hne, hs_eq]
          rw [if_pos ⟨dvd_mul_right m 2, trivial⟩]
          push_cast; ring
        | succ r =>
          have hq : r + 1 + 1 + 1 = r + 3 := by omega
          rw [hq]
          have hmle : m ≤ m * (r + 3) := by nlinarith
          have h2le : 2 * m ≤ m * (r + 3) := by nlinarith
          have hsub1 : m * (r + 3) - m = m * (r + 2) := by
            rw [show m * (r + 3) = m * (r + 2) + m by ring]; omega
          have hsub2 : m * (r + 3) - 2 * m = m * (r + 1) := by
            rw [show m * (r + 3) = m * (r + 1) + 2 * m by ring]; omega
          have hne : m * (r + 3) ≠ m := by nlinarith
          simp only [dvd_mul_right, show 0 < m * (r + 3) by nlinarith,
            show 0 < m * (r + 2) by nlinarith, show 0 < m * (r + 1) by nlinarith,
            hmle, h2le, hsub1, hsub2, true_and, ↓reduceIte, hne,
            Nat.mul_div_cancel_left _ hm,
            show r + 3 - 1 = r + 2 by omega,
            show r + 2 - 1 = r + 1 by omega,
            show r + 1 - 1 = r by omega, hs_eq]
          have hp1 : t ^ (r + 1) = t * t ^ r := by ring
          have hp2 : t ^ (r + 2) = t * t * t ^ r := by ring
          have ht_sq : t ^ 2 = 1 := by rw [sq, ht2]
          push_cast; rw [hp1, hp2]; ring_nf; rw [ht_sq]; ring
  · have hnd1 : m ≤ n → ¬ m ∣ n - m := fun hle h => hdvd (by
      have := Nat.dvd_add h (dvd_refl m); rwa [Nat.sub_add_cancel hle] at this)
    have hnd2 : 2 * m ≤ n → ¬ m ∣ n - 2 * m := fun hle h => hdvd (by
      have := Nat.dvd_add h (dvd_mul_left m 2); rwa [Nat.sub_add_cancel hle] at this)
    have hne : n ≠ m := fun h => hdvd (h ▸ dvd_refl m)
    rw [if_neg (fun h => hdvd h.1), if_neg hne]
    have ht1 : (if m ≤ n then if m ∣ n - m ∧ 0 < n - m then t ^ ((n - m) / m - 1) * (((n - m) / m : ℕ) : ℤ) else 0 else 0) = 0 := by
      split_ifs with h1 h2
      · exact absurd h2.1 (hnd1 h1)
      · rfl
      · rfl
    have ht2' : (if 2 * m ≤ n then if m ∣ n - 2 * m ∧ 0 < n - 2 * m then t ^ ((n - 2 * m) / m - 1) * (((n - 2 * m) / m : ℕ) : ℤ) else 0 else 0) = 0 := by
      split_ifs with h1 h2
      · exact absurd h2.1 (hnd2 h1)
      · rfl
      · rfl
    rw [ht1, ht2']; ring

private lemma theta3_coeff_eq_sum (n : ℕ) :
    PowerSeries.coeff n theta3 = ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), if k ^ 2 = (n : ℤ) then (1 : ℤ) else 0 := by
  simp only [theta3, PowerSeries.coeff_mk]
  cases n with
  | zero => simp
  | succ m =>
    have hne : m + 1 ≠ 0 := by omega
    rw [if_neg hne]
    let r := Nat.sqrt (m + 1)
    by_cases hsq : r * r = m + 1
    · rw [if_pos hsq]
      have hr_pos : 0 < r := by
        by_contra h0; push Not at h0; have : r = 0 := by omega
        rw [this] at hsq; omega
      have hset : (Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ)).filter (fun k : ℤ => k ^ 2 = ((m + 1 : ℕ) : ℤ)) =
          {(r : ℤ), -(r : ℤ)} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        have hsqz : (r : ℤ) ^ 2 = ((m + 1 : ℕ) : ℤ) := by
          rw [sq]; exact_mod_cast hsq
        constructor
        · rintro ⟨_, hk⟩
          have : (k - (r : ℤ)) * (k + (r : ℤ)) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        · rintro (rfl | rfl)
          · exact ⟨⟨by omega, by nlinarith⟩, hsqz⟩
          · exact ⟨⟨by nlinarith, by omega⟩, by linarith⟩
      rw [← Finset.sum_filter, hset, Finset.sum_pair (by omega : (r : ℤ) ≠ -(r : ℤ))]
      norm_num
    · rw [if_neg hsq]
      have hzero : ∀ k ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ),
          (if k ^ 2 = ((m + 1 : ℕ) : ℤ) then (1 : ℤ) else 0) = 0 := by
        intro k _; split_ifs with hk
        · exfalso; apply hsq
          have hna : k.natAbs * k.natAbs = m + 1 := by
            zify; rw [← sq, sq_abs, hk]; push_cast; rfl
          have hreq : Nat.sqrt (m + 1) = k.natAbs := by
            rw [← hna, Nat.sqrt_eq]
          rw [show r = Nat.sqrt (m + 1) from rfl, hreq, hna]
        · rfl
      rw [Finset.sum_eq_zero hzero]

private lemma mk_r4_eq_theta3_pow_four :
    PowerSeries.mk (fun n => (r4 n : ℤ)) = theta3 ^ 4 := by
  have hth2 : ∀ n : ℕ, PowerSeries.coeff n (theta3 ^ 2) =
      (((Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
        fun p => p.1 ^ 2 + p.2 ^ 2 = (n : ℤ)).card : ℤ) := by
    intro n
    rw [sq, PowerSeries.coeff_mul]
    simp_rw [theta3_coeff_eq_sum]
    have hterm : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        (∑ a ∈ Finset.Icc (-(x.1 : ℤ)) (x.1 : ℤ), if a ^ 2 = (x.1 : ℤ) then (1 : ℤ) else 0) *
        (∑ b ∈ Finset.Icc (-(x.2 : ℤ)) (x.2 : ℤ), if b ^ 2 = (x.2 : ℤ) then (1 : ℤ) else 0) =
        ∑ p ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
          (fun p => p.1 ^ 2 = (x.1 : ℤ) ∧ p.2 ^ 2 = (x.2 : ℤ)), (1 : ℤ) := by
      intro ⟨u, v⟩ huv
      have huv_eq : u + v = n := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      have hsub : ∀ p : ℤ × ℤ, p.1 ^ 2 = (u : ℤ) ∧ p.2 ^ 2 = (v : ℤ) →
          p ∈ Finset.Icc (-(u : ℤ)) (u : ℤ) ×ˢ Finset.Icc (-(v : ℤ)) (v : ℤ) ∧
          p ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        have hbd : ∀ (x : ℤ) (k : ℕ), x ^ 2 = (k : ℤ) → -(k : ℤ) ≤ x ∧ x ≤ (k : ℤ) := fun x k hx => by
          have : x ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith
          constructor <;> nlinarith
        have h1 := hbd a u ha; have h2 := hbd b v hb
        exact ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h1, Finset.mem_Icc.mpr h2⟩,
               Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
      simp_rw [show ∀ a b : ℤ,
          (if a ^ 2 = (u : ℤ) then (1 : ℤ) else 0) * (if b ^ 2 = (v : ℤ) then (1 : ℤ) else 0) =
            if a ^ 2 = (u : ℤ) ∧ b ^ 2 = (v : ℤ) then 1 else 0 from fun a b => by
        by_cases ha : a ^ 2 = (u : ℤ) <;> by_cases hb : b ^ 2 = (v : ℤ) <;> simp [ha, hb]]
      rw [← Finset.sum_filter]
      congr 1; ext p; simp only [Finset.mem_filter]
      exact ⟨fun ⟨_, hp⟩ => ⟨(hsub p hp).2, hp⟩, fun ⟨_, hp⟩ => ⟨(hsub p hp).1, hp⟩⟩
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_biUnion]
    · simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext ⟨a, b⟩
      simp only [Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter,
        Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨u, v⟩, huv, hm, ha, hb⟩
        exact ⟨hm, by omega⟩
      · rintro ⟨hm, hs⟩
        exact ⟨((a ^ 2).toNat, (b ^ 2).toNat), by
          have ha0 : 0 ≤ a ^ 2 := sq_nonneg a
          have hb0 : 0 ≤ b ^ 2 := sq_nonneg b
          zify; rw [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0]; exact hs,
          hm, (Int.toNat_of_nonneg (sq_nonneg a)).symm, (Int.toNat_of_nonneg (sq_nonneg b)).symm⟩
    · rintro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro p h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      exact hne (Prod.ext (by exact_mod_cast h1'.1.symm.trans h2'.1) (by exact_mod_cast h1'.2.symm.trans h2'.2))
  ext n
  rw [PowerSeries.coeff_mk, show theta3 ^ 4 = theta3 ^ 2 * theta3 ^ 2 by ring, PowerSeries.coeff_mul]
  simp_rw [hth2]
  have hsum : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      (((Finset.Icc (-(x.1 : ℤ)) (x.1 : ℤ) ×ˢ Finset.Icc (-(x.1 : ℤ)) (x.1 : ℤ)).filter
        fun p => p.1 ^ 2 + p.2 ^ 2 = (x.1 : ℤ)).card : ℤ) *
      (((Finset.Icc (-(x.2 : ℤ)) (x.2 : ℤ) ×ˢ Finset.Icc (-(x.2 : ℤ)) (x.2 : ℤ)).filter
        fun p => p.1 ^ 2 + p.2 ^ 2 = (x.2 : ℤ)).card : ℤ) = (r4 n : ℤ) := by
    norm_cast
    unfold r4
    let fiber := fun x : ℕ × ℕ => (r4Set n).filter fun q =>
      q.1 ^ 2 + q.2.1 ^ 2 = (x.1 : ℤ) ∧ q.2.2.1 ^ 2 + q.2.2.2 ^ 2 = (x.2 : ℤ)
    have hpart : (r4Set n).card = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, (fiber x).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext ⟨a, b, c, d⟩
        simp only [Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal, fiber, Finset.mem_filter]
        constructor
        · intro hq
          have hs := (mem_r4Set_iff n a b c d).mp hq
          exact ⟨((a ^ 2 + b ^ 2).toNat, (c ^ 2 + d ^ 2).toNat), by
            zify; rw [Int.toNat_of_nonneg (by nlinarith), Int.toNat_of_nonneg (by nlinarith)]; linarith,
            hq, (Int.toNat_of_nonneg (by nlinarith)).symm, (Int.toNat_of_nonneg (by nlinarith)).symm⟩
        · rintro ⟨_, _, hq, _⟩; exact hq
      · rintro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro q h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := (Finset.mem_filter.mp h2).2
        exact hne (Prod.ext (by exact_mod_cast h1'.1.symm.trans h2'.1) (by exact_mod_cast h1'.2.symm.trans h2'.2))
    rw [hpart]
    refine Finset.sum_congr rfl fun ⟨u, v⟩ huv => ?_
    have huv_eq : u + v = n := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    rw [← Finset.card_product]
    refine Finset.card_bij (fun p _ => (p.1.1, p.1.2, p.2.1, p.2.2)) ?_ ?_ ?_
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
      simp only [Finset.mem_product, Finset.mem_filter] at hp
      exact Finset.mem_filter.mpr ⟨(mem_r4Set_iff n a b c d).mpr (by omega), hp.1.2, hp.2.2⟩
    · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ h
      simp only [Prod.mk.injEq] at h; simp [h]
    · rintro ⟨a, b, c, d⟩ hq
      rcases Finset.mem_filter.mp hq with ⟨_, h1, h2⟩
      have hbd : ∀ (x : ℤ) (k : ℕ), x ^ 2 ≤ (k : ℤ) → -(k : ℤ) ≤ x ∧ x ≤ (k : ℤ) := fun x k hx => by
        have : x ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith
        constructor <;> nlinarith
      refine ⟨((a, b), (c, d)), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr (hbd a u (by nlinarith)), Finset.mem_Icc.mpr (hbd b u (by nlinarith))⟩, h1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr (hbd c v (by nlinarith)), Finset.mem_Icc.mpr (hbd d v (by nlinarith))⟩, h2⟩
  exact hsum.symm

private lemma lambertSum_coeff_eq (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n lambertSum =
      (∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), d : ℤ) := by
  simp only [lambertSum, PowerSeries.coeff_mk, lambertTerm]
  have hreidx : ∑ m ∈ n.divisors, (if m ∣ n ∧ 0 < n then (-1 : ℤ) ^ ((m + 1) * (n / m - 1)) * (n / m : ℤ) else 0) =
      ∑ d ∈ n.divisors, (-1 : ℤ) ^ ((n / d + 1) * (d - 1)) * (d : ℤ) := by
    refine Finset.sum_bij (fun m _ => n / m) ?_ ?_ ?_ ?_
    · intro m hm
      rcases Nat.mem_divisors.mp hm with ⟨hmd, hne⟩
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hmd, hne⟩
    · intro m1 h1 m2 h2 heq
      have hm1 := (Nat.mem_divisors.mp h1).1
      have hm2 := (Nat.mem_divisors.mp h2).1
      have hd1 : m1 * (n / m1) = n := Nat.mul_div_cancel' hm1
      have hd2 : m2 * (n / m2) = n := Nat.mul_div_cancel' hm2
      rw [heq] at hd1
      have hpos : 0 < n / m2 := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hd2; omega
      exact mul_right_cancel₀ hpos.ne' (hd1.trans hd2.symm)
    · intro d hd
      rcases Nat.mem_divisors.mp hd with ⟨hdd, hne⟩
      refine ⟨n / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdd, hne⟩, Nat.div_div_self hdd hne⟩
    · intro m hm
      rcases Nat.mem_divisors.mp hm with ⟨hmd, hne⟩
      rw [if_pos ⟨hmd, by omega⟩, Nat.div_div_self hmd hne, Int.natCast_ediv]
  rw [hreidx]
  obtain ⟨l, m, hm, rfl⟩ := factor_two_pow_odd hn
  have hm0 : m ≠ 0 := by rcases hm with ⟨k, rfl⟩; omega
  have hne : 2 ^ l * m ≠ 0 := mul_ne_zero (pow_ne_zero l (by decide)) hm0
  have hm_ndvd : ∀ b ∈ m.divisors, ¬ 2 ∣ b := fun b hb h2 => by
    have := dvd_trans h2 (Nat.mem_divisors.mp hb).1; rcases hm with ⟨k, rfl⟩; omega
  have hinj : Set.InjOn (fun p : ℕ × ℕ => 2 ^ p.1 * p.2)
      ((Finset.range (l + 1) ×ˢ m.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨j1, b1⟩ h1 ⟨j2, b2⟩ h2 heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at h1 h2
    have hj : j1 = j2 := by
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have hdvd : 2 ^ (j1 + 1) ∣ 2 ^ j1 * b1 := by
          rw [heq]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) b2
        rw [pow_succ] at hdvd
        exact hm_ndvd b1 h1.2 ((mul_dvd_mul_iff_left (pow_ne_zero j1 (by decide))).mp hdvd)
      · have hdvd : 2 ^ (j2 + 1) ∣ 2 ^ j2 * b2 := by
          rw [← heq]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) b1
        rw [pow_succ] at hdvd
        exact hm_ndvd b2 h2.2 ((mul_dvd_mul_iff_left (pow_ne_zero j2 (by decide))).mp hdvd)
    subst hj
    exact Prod.ext rfl (mul_left_cancel₀ (pow_ne_zero j1 (by decide)) heq)
  rw [← Nat.cast_sum, sum_divisors_not_dvd_four l m hm, divisors_pow_two_mul_odd l m hm,
    Finset.sum_image hinj, Finset.sum_product]
  dsimp only
  push_cast
  have hrow : ∀ j ∈ Finset.range (l + 1),
      ∑ b ∈ m.divisors, (-1 : ℤ) ^ ((2 ^ l * m / (2 ^ j * b) + 1) * (2 ^ j * b - 1)) * (2 ^ j * b : ℤ) =
      (if j = 0 ∨ j = l then (2 : ℤ) ^ j else -(2 : ℤ) ^ j) * (sigmaNat m : ℤ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hcoeff : ∀ b ∈ m.divisors,
        (-1 : ℤ) ^ ((2 ^ l * m / (2 ^ j * b) + 1) * (2 ^ j * b - 1)) =
          if j = 0 ∨ j = l then 1 else -1 := by
      intro b hb
      rcases Nat.mem_divisors.mp hb with ⟨hbd, _⟩
      have hb_odd : Odd b := Nat.not_even_iff_odd.mp fun he => hm_ndvd b hb (even_iff_two_dvd.mp he)
      have hmb_odd : Odd (m / b) := by
        have hmul := Nat.mul_div_cancel' hbd
        rcases hm with ⟨k, hk⟩
        by_contra hne'
        rw [Nat.not_odd_iff_even] at hne'
        rcases hne' with ⟨r, hr⟩
        rw [hr, hk] at hmul
        have : 2 ∣ 2 * k + 1 := ⟨b * r, by linarith⟩
        omega
      have hdiv : 2 ^ l * m / (2 ^ j * b) = 2 ^ (l - j) * (m / b) := by
        have hb0 : b ≠ 0 := fun h => by rw [h] at hbd; exact hm0 (zero_dvd_iff.mp hbd)
        have h2j0 : 2 ^ j ≠ 0 := pow_ne_zero j (by decide)
        rw [show 2 ^ l * m = (2 ^ j * b) * (2 ^ (l - j) * (m / b)) by
          calc 2 ^ l * m = (2 ^ j * 2 ^ (l - j)) * (b * (m / b)) := by
                rw [← pow_add, show j + (l - j) = l by omega, Nat.mul_div_cancel' hbd]
            _ = (2 ^ j * b) * (2 ^ (l - j) * (m / b)) := by ring,
          Nat.mul_div_cancel_left _ (mul_pos (Nat.pos_of_ne_zero h2j0) (Nat.pos_of_ne_zero hb0))]
      rw [hdiv]
      split_ifs with hor
      · rcases hor with rfl | rfl
        · simp only [pow_zero, one_mul]
          rcases hb_odd with ⟨r, hr⟩
          rw [hr, show 2 * r + 1 - 1 = 2 * r by omega, mul_comm _ (2 * r), pow_mul]; norm_num
        · rw [Nat.sub_self, pow_zero, one_mul]
          rcases hmb_odd with ⟨r, hr⟩
          rw [hr, show 2 * r + 1 + 1 = 2 * (r + 1) by omega, mul_assoc, pow_mul]; norm_num
      · push Not at hor
        have hj_pos : 1 ≤ j := by omega
        have hlj_pos : 1 ≤ l - j := by omega
        have h1_odd : Odd (2 ^ (l - j) * (m / b) + 1) := by
          obtain ⟨r, hr⟩ : 2 ∣ 2 ^ (l - j) * (m / b) := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
          exact ⟨r, by omega⟩
        have h2_odd : Odd (2 ^ j * b - 1) := by
          obtain ⟨r, hr⟩ : 2 ∣ 2 ^ j * b := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
          have hpos : 1 ≤ 2 ^ j * b := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero j (by decide))
            (by rcases hb_odd with ⟨t, ht⟩; omega))
          exact ⟨r - 1, by omega⟩
        exact (h1_odd.mul h2_odd).neg_one_pow
    rw [Finset.sum_congr rfl fun b hb => by rw [hcoeff b hb]]
    rw [show ∑ b ∈ m.divisors, (if j = 0 ∨ j = l then (1 : ℤ) else -1) * ((2 : ℤ) ^ j * (b : ℤ)) =
        (if j = 0 ∨ j = l then (2 : ℤ) ^ j else -(2 : ℤ) ^ j) * ∑ b ∈ m.divisors, (b : ℤ) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; split_ifs <;> ring]
    simp [sigmaNat]
  rw [Finset.sum_congr rfl hrow, ← Finset.sum_mul]
  congr 1
  cases l with
  | zero => simp
  | succ l' =>
    have hgeom : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), (if j = 0 ∨ j = k + 1 then (2 : ℤ) ^ j else -(2 : ℤ) ^ j) =
        3 - (2 : ℤ) ^ (k + 1) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have heq : ∑ j ∈ Finset.range (k + 1),
            (if j = 0 ∨ j = k + 1 + 1 then (2 : ℤ) ^ j else -(2 : ℤ) ^ j) =
            ∑ j ∈ Finset.range (k + 1),
            (if j = 0 ∨ j = k + 1 then (2 : ℤ) ^ j else -(2 : ℤ) ^ j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          have h1 : j ≠ k + 1 := by omega
          have h2 : j ≠ k + 1 + 1 := by omega
          simp [h1, h2]
        rw [heq, ih, if_neg (by omega)]; ring
    rw [Finset.sum_range_succ, hgeom l', if_pos (Or.inr rfl)]; simp

private lemma theta3_pow_four_eq_lambert : theta3 ^ 4 = 1 + 8 * lambertSum := by
  rw [← mk_r4_eq_theta3_pow_four]
  ext n
  cases n with
  | zero =>
    have hr0 : r4 0 = 1 := by
      unfold r4
      have : r4Set 0 = {(0, 0, 0, 0)} := by
        ext ⟨a, b, c, d⟩; rw [mem_r4Set_iff]
        simp only [Finset.mem_singleton, Prod.mk.injEq, Nat.cast_zero]
        constructor
        · intro h; exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
        · rintro ⟨rfl, rfl, rfl, rfl⟩; norm_num
      rw [this]; decide
    simp [PowerSeries.coeff_mk, lambertSum, hr0]
  | succ m =>
    rw [PowerSeries.coeff_mk, r4_jacobi (m + 1) (by omega), map_add,
      show PowerSeries.coeff (m + 1) (1 : PowerSeries ℤ) = 0 by simp [PowerSeries.coeff_one],
      zero_add, show (8 : PowerSeries ℤ) = PowerSeries.C 8 by rfl, PowerSeries.coeff_C_mul,
      lambertSum_coeff_eq (m + 1) (by omega)]
    push_cast; rfl

private lemma r4_pow2_25 (l : ℕ) (hl : 1 ≤ l) : r4 (2 ^ l * 25) = 744 := by
  rw [r4_pow_two_mul_odd hl (by decide : Odd 25), r4_odd_eq (by decide : Odd 25)]
  have hs : sigmaNat 25 = 31 := by decide
  rw [hs]

private lemma r4_100 : r4 100 = 744 := by
  rw [show (100 : ℕ) = 2 ^ 2 * 25 by decide]
  exact r4_pow2_25 2 (by decide)

private lemma eight_dvd_r4 (n : ℕ) (hn : 1 ≤ n) : 8 ∣ r4 n := by
  rw [r4_jacobi n hn]; exact dvd_mul_right _ _

private lemma not_r4_196884 : ¬ ∃ n : ℕ, 1 ≤ n ∧ r4 n = 196884 := by
  rintro ⟨n, hn, heq⟩
  have hd := eight_dvd_r4 n hn
  rw [heq] at hd
  exact (by decide : ¬ 8 ∣ 196884) hd

private lemma r4_pow2_1212642294 (l : ℕ) : r4 (2 ^ l * 1212642294) = 20245856256 := by
  have hp3 : Nat.Prime 3 := by norm_num
  have hp23 : Nat.Prime 23 := by norm_num
  have hp8 : Nat.Prime 8787263 := by norm_num
  have hm_eq : 1212642294 = 2 * (3 * (23 * 8787263)) := by norm_num
  have hm_odd : Odd (3 * (23 * 8787263)) := by
    exact (by decide : Odd 3).mul ((by decide : Odd 23).mul (by decide : Odd 8787263))
  rw [hm_eq, show 2 ^ l * (2 * (3 * (23 * 8787263))) = 2 ^ (l + 1) * (3 * (23 * 8787263)) by ring,
    r4_pow_two_mul_odd (by omega) hm_odd, r4_odd_eq hm_odd]
  have hs3 : sigmaNat 3 = 4 := by rw [show (3 : ℕ) = 3 ^ 1 by norm_num, sigmaNat_prime_pow hp3]; norm_num
  have hs23 : sigmaNat 23 = 24 := by rw [show (23 : ℕ) = 23 ^ 1 by norm_num, sigmaNat_prime_pow hp23]; norm_num
  have hs8 : sigmaNat 8787263 = 8787264 := by
    rw [show (8787263 : ℕ) = 8787263 ^ 1 by norm_num, sigmaNat_prime_pow hp8]; norm_num
  rw [sigmaNat_mul_coprime (by norm_num : Nat.Coprime 3 (23 * 8787263)),
    sigmaNat_mul_coprime (by norm_num : Nat.Coprime 23 8787263), hs3, hs23, hs8]

end OMA.P_mo_81667_c2

theorem OMA.solution : type_of% @OMA.S_mo_81667_c2.main :=
  ⟨OMA.P_mo_81667_c2.r4_lagrange,
   OMA.P_mo_81667_c2.mem_r4Set_iff,
   OMA.P_mo_81667_c2.r4_jacobi,
   OMA.P_mo_81667_c2.lambertTerm_eq,
   OMA.P_mo_81667_c2.mk_r4_eq_theta3_pow_four,
   OMA.P_mo_81667_c2.theta3_pow_four_eq_lambert,
   OMA.P_mo_81667_c2.r4_100,
   OMA.P_mo_81667_c2.r4_pow2_25,
   OMA.P_mo_81667_c2.eight_dvd_r4,
   OMA.P_mo_81667_c2.not_r4_196884,
   OMA.P_mo_81667_c2.r4_pow2_1212642294⟩
