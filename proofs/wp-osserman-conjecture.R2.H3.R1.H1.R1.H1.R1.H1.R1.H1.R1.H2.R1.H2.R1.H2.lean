import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @Qwert-ly

namespace ChiVanishing
open Matrix
open scoped BigOperators Matrix ComplexConjugate
noncomputable section

private abbrev N := Fin 10
private abbrev V := Fin 21
private abbrev F := Fin 5
private abbrev R := Matrix V V ℝ
private abbrev C := Matrix V V ℂ
private abbrev Y := N → ℝ

-- Joint projections indexed by the five membership bits.
private abbrev Bits := Bool × Bool × Bool × Bool × Bool
private def bit (b : Bits) : F → Bool :=
  ![b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2]
private def emptyB : Bits := (false,false,false,false,false)
private def fullB : Bits := (true,true,true,true,true)
private def wt (b : Bits) := ∑ i, (bit b i).toNat
private def Sel (X : C) (b : Bool) : C := if b then X else 1 - X
private def atom (P : F → C) (b : Bits) : C :=
  Sel (P 0) b.1 * (Sel (P 1) b.2.1 * (Sel (P 2) b.2.2.1 *
    (Sel (P 3) b.2.2.2.1 * Sel (P 4) b.2.2.2.2)))

private lemma splitSum {α : Type} [AddCommMonoid α] (f : Bits → α) :
    ∑ b, f b = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f (a,b,c,d,e) := by
  simp only [Bits, Fintype.sum_prod_type]

private lemma resolution (P : F → C) : ∑ b, atom P b = 1 := by
  rw [splitSum]
  have h (X : C) : ∑ b, Sel X b = 1 := by
    rw [Fintype.sum_bool]
    simp [Sel]
  simp only [atom, ← Finset.mul_sum, h, mul_one]

private lemma rankNat {X : C} (h : X * X = X) :
    ∃ n : ℕ, X.trace = n := by
  have hi : IsIdempotentElem X.toLin' := by
    change X.toLin' * X.toLin' = X.toLin'
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  exact ⟨Module.finrank ℂ (LinearMap.range X.toLin'),
    (Matrix.trace_toLin'_eq X).symm.trans (LinearMap.IsIdempotentElem.isProj_range X.toLin' hi).trace⟩

private lemma projZero {X : C} (h : X * X = X) (ht : X.trace = 0) : X = 0 := by
  have hi : IsIdempotentElem X.toLin' := by
    change X.toLin' * X.toLin' = X.toLin'
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, h]
  apply Matrix.toLin'.injective
  rw [map_zero]
  exact LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hi
    (by rw [Matrix.trace_toLin'_eq, ht])

private lemma cut {X D : C} (hx : X * X = X) (hd : D * D = D)
    (hl : X * D = D) (hr : D * X = D) :
    (X - D) * (X - D) = X - D := by
  rw [sub_mul, mul_sub, mul_sub, hx, hd, hl, hr, sub_self, sub_zero]

private lemma act {X U : C} {b : Bool} (h : X * U = if b then U else 0) :
    Sel X b * U = U := by
  cases b <;> simp_all [Sel, sub_mul]

private lemma fixAtom {P : F → C} {b : Bits} {U : C}
    (h : ∀ i, P i * U = if bit b i then U else 0) : atom P b * U = U := by
  have g0 : Sel (P 0) b.1 * U = U := act (h 0)
  have g1 : Sel (P 1) b.2.1 * U = U := act (h 1)
  have g2 : Sel (P 2) b.2.2.1 * U = U := act (h 2)
  have g3 : Sel (P 3) b.2.2.2.1 * U = U := act (h 3)
  have g4 : Sel (P 4) b.2.2.2.2 * U = U := act (h 4)
  simp only [atom, Matrix.mul_assoc, g4, g3, g2, g1, g0]

private lemma through {X D U : C} {b : Bool} (hc : X * D = D * X)
    (h : X * U = if b then U else 0) : X * (D * U) = if b then D * U else 0 := by
  rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, h]
  cases b <;> simp

private lemma atHead {X U : C} (b : Bool) (hp : X * X = X) :
    X * (Sel X b * U) = if b then Sel X b * U else 0 := by
  cases b <;> simp [Sel, ← Matrix.mul_assoc, mul_sub, hp]

private lemma joint {P : F → C} (hp : ∀ i, P i * P i = P i)
    (hc : ∀ i j, P i * P j = P j * P i) (b : Bits) (i : F) :
    P i * atom P b = (if bit b i then atom P b else 0) ∧
    atom P b * P i = (if bit b i then atom P b else 0) := by
  have c (j : F) (d : Bool) : Commute (P i) (Sel (P j) d) := by
    change P i * _ = _ * P i
    cases d <;> simp [Sel, mul_sub, sub_mul, hc i j]
  have ca : Commute (P i) (atom P b) :=
    (c 0 _).mul_right ((c 1 _).mul_right ((c 2 _).mul_right ((c 3 _).mul_right (c 4 _))))
  rw [← ca.eq, and_self]
  unfold atom
  fin_cases i
  · exact atHead _ (hp 0)
  · exact through (c 0 _).eq (atHead _ (hp 1))
  · exact through (c 0 _).eq (through (c 1 _).eq (atHead _ (hp 2)))
  · exact through (c 0 _).eq (through (c 1 _).eq (through (c 2 _).eq (atHead _ (hp 3))))
  · refine through (c 0 _).eq (through (c 1 _).eq (through (c 2 _).eq
      (through (c 3 _).eq ?_)))
    convert atHead (U := (1 : C)) b.2.2.2.2 (hp 4) using 1 <;> simp [bit]
    all_goals rfl

-- Multiplicities are invariant under complementing every bit except a selected one.
private abbrev Edge (a b : Bits) (i : F) : Prop :=
  bit a i = true ∧ bit b i = true ∧ ∀ j : F, j ≠ i → bit a j = !(bit b j)

private lemma flipTrace {P Z W : F → C}
    (hz : ∀ i, Z i * W i = P i) (hw : ∀ i, W i * Z i = (P i)ᵀ)
    (hs : ∀ i, (Z i)ᵀ = Z i) (hu : ∀ i, P i * Z i = Z i)
    (hm : ∀ i j, i ≠ j → P j * Z i = Z i * (1 - (P j)ᵀ))
    (hj : ∀ b i, P i * atom P b = (if bit b i then atom P b else 0) ∧
      atom P b * P i = (if bit b i then atom P b else 0))
    (a b : Bits) (i : F) (he : Edge a b i) :
    (atom P a).trace = (atom P b).trace := by
  have step (d f : Bits) (hed : Edge d f i) :
      atom P d * (Z i * (atom P f)ᵀ) = Z i * (atom P f)ᵀ := by
    apply fixAtom
    intro j
    by_cases h : j = i
    · subst j
      rw [← Matrix.mul_assoc, hu, if_pos hed.1]
    have t := congrArg Matrix.transpose (hj f j).2
    rw [transpose_mul] at t
    rw [← Matrix.mul_assoc, hm i j (Ne.symm h), Matrix.mul_assoc, sub_mul, one_mul,
      t, hed.2.2 j h]
    cases bit f j <;> simp
  have hb : Edge b a i := ⟨he.2.1, he.1, fun j h => by rw [he.2.2 j h]; simp⟩
  have t := congrArg Matrix.transpose (step b a hb)
  simp only [transpose_mul, transpose_transpose, hs, Matrix.mul_assoc] at t
  have eq : atom P a * Z i = Z i * (atom P b)ᵀ := t.symm.trans (step a b he)
  have l := (hj a i).2
  have r := (hj b i).2
  rw [if_pos he.1] at l
  rw [if_pos he.2.1] at r
  calc
    _ = (atom P a * (Z i * W i)).trace := by rw [hz, l]
    _ = ((P i)ᵀ * (atom P b)ᵀ).trace := by
      rw [← Matrix.mul_assoc, eq, trace_mul_comm, ← Matrix.mul_assoc, hw]
    _ = _ := by rw [← transpose_mul, r, trace_transpose]

private lemma countsArith (u v w me : ℕ)
    (h1 : me + 6*u + 15*v + 10*w = 21)
    (h2 : 2*u + 8*v + 6*w = 6)
    (h3 : u + 1 ≤ me) : u = 0 ∧ v = 0 := by
  have hv0 : v = 0 := by omega
  have hu3 : u ≤ 3 := by omega
  have hw1 : w ≤ 1 := by omega
  have h2' : u + 3*w = 3 := by omega
  interval_cases u <;> interval_cases w <;> simp_all

private lemma counts (m : Bits → ℕ)
    (h : ∀ a b i, Edge a b i → m a = m b)
    (ht : ∑ b, m b = 21) (hp : ∑ b, (if bit b 0 then m b else 0) = 6)
    (hd : m fullB + 1 ≤ m emptyB) :
    ∀ b, b ≠ emptyB → wt b ≠ 3 → m b = 0 := by
  have e1 := h (true,false,false,false,false) (true,true,true,true,true) 0 (by decide)
  have e2 := h (false,true,false,false,false) (true,true,true,true,true) 1 (by decide)
  have e4 := h (false,false,true,false,false) (true,true,true,true,true) 2 (by decide)
  have e8 := h (false,false,false,true,false) (true,true,true,true,true) 3 (by decide)
  have e16 := h (false,false,false,false,true) (true,true,true,true,true) 4 (by decide)
  have e29 := h (true,false,true,true,true) (true,true,false,false,false) 0 (by decide)
  have e30 := h (false,true,true,true,true) (true,true,false,false,false) 1 (by decide)
  have e25 := h (true,false,false,true,true) (true,true,true,false,false) 0 (by decide)
  have e26 := h (false,true,false,true,true) (true,true,true,false,false) 1 (by decide)
  have e28 := h (false,false,true,true,true) (true,true,true,false,false) 2 (by decide)
  have e6 := h (false,true,true,false,false) (true,false,true,true,true) 2 (by decide)
  have e10 := h (false,true,false,true,false) (true,false,true,true,true) 3 (by decide)
  have e18 := h (false,true,false,false,true) (true,false,true,true,true) 4 (by decide)
  have e5 := h (true,false,true,false,false) (false,true,true,true,true) 2 (by decide)
  have e9 := h (true,false,false,true,false) (false,true,true,true,true) 3 (by decide)
  have e17 := h (true,false,false,false,true) (false,true,true,true,true) 4 (by decide)
  have e14 := h (false,true,true,true,false) (true,false,false,true,true) 3 (by decide)
  have e22 := h (false,true,true,false,true) (true,false,false,true,true) 4 (by decide)
  have e13 := h (true,false,true,true,false) (false,true,false,true,true) 3 (by decide)
  have e21 := h (true,false,true,false,true) (false,true,false,true,true) 4 (by decide)
  have e11 := h (true,true,false,true,false) (false,false,true,true,true) 3 (by decide)
  have e19 := h (true,true,false,false,true) (false,false,true,true,true) 4 (by decide)
  have e27 := h (true,true,false,true,true) (false,true,true,false,false) 1 (by decide)
  have e23 := h (true,true,true,false,true) (false,true,false,true,false) 1 (by decide)
  have e15 := h (true,true,true,true,false) (false,true,false,false,true) 1 (by decide)
  have e12 := h (false,false,true,true,false) (true,true,false,true,true) 3 (by decide)
  have e20 := h (false,false,true,false,true) (true,true,false,true,true) 4 (by decide)
  have e24 := h (false,false,false,true,true) (true,true,true,false,true) 4 (by decide)
  let u := m fullB
  let v := m (true,true,false,false,false)
  let w := m (true,true,true,false,false)
  have num : m emptyB + 6*u + 15*v + 10*w = 21 := by
    rw [splitSum] at ht
    simp only [Fintype.sum_bool, e1, e2, e4, e8, e16, e29, e30, e25, e26, e28, e6, e10, e18, e5, e9, e17, e14, e22, e13, e21, e11, e19, e27, e23, e15, e12, e20, e24] at ht
    unfold emptyB u v w fullB
    clear e1 e2 e4 e8 e16 e29 e30 e25 e26 e28 e6 e10 e18 e5 e9 e17 e14 e22 e13 e21 e11 e19 e27 e23 e15 e12 e20 e24 h hd hp
    omega
  have num' : 2*u + 8*v + 6*w = 6 := by
    rw [splitSum] at hp
    simp only [Fintype.sum_bool, bit, Matrix.cons_val_zero, Bool.false_eq_true,
      ↓reduceIte, e1, e29, e30, e25, e26, e28, e6, e10, e18, e5, e9, e17, e13, e21, e11, e19, e27, e23, e15] at hp
    unfold u v w fullB
    clear e1 e2 e4 e8 e16 e29 e30 e25 e26 e28 e6 e10 e18 e5 e9 e17 e14 e22 e13 e21 e11 e19 e27 e23 e15 e12 e20 e24 h hd ht
    omega
  change u + 1 ≤ m emptyB at hd
  obtain ⟨hu0, hv0⟩ := countsArith u v w (m emptyB) num num' hd
  have hu : m (true,true,true,true,true) = 0 := by simpa [u, fullB] using hu0
  have hv : m (true,true,false,false,false) = 0 := by simpa [v] using hv0
  rintro ⟨a,b,c,d,e⟩ hb hw
  cases a <;> cases b <;> cases c <;> cases d <;> cases e
  all_goals first
    | exact (hb rfl).elim
    | exact (hw (by decide)).elim
    | simp only [e1, e2, e4, e8, e16, e29, e30, e6, e10, e18, e5, e9, e17, e27, e23, e15, e12, e20, e24, hu, hv]

private lemma orthAtom {P : F → C} (h0 : ∀ i, P i * (P i)ᵀ = 0 ∧ (P i)ᵀ * P i = 0)
    (hj : ∀ b i, P i * atom P b = (if bit b i then atom P b else 0) ∧
      atom P b * P i = (if bit b i then atom P b else 0))
    {a b : Bits} (h : ∃ i, bit a i = true ∧ bit b i = true) :
    atom P a * (atom P b)ᵀ = 0 ∧ (atom P b)ᵀ * atom P a = 0 := by
  obtain ⟨i,ha,hb⟩ := h
  have s := hj a i
  have t := hj b i
  simp only [if_pos ha, if_pos hb] at s t
  constructor
  · calc
      _ = atom P a * P i * (atom P b * P i)ᵀ := by rw [s.2, t.2]
      _ = 0 := by rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (P i), (h0 i).1,
                    zero_mul, mul_zero]
  · calc
      _ = (P i * atom P b)ᵀ * (P i * atom P a) := by rw [s.1, t.1]
      _ = 0 := by rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (P i)ᵀ,
                    (h0 i).2, zero_mul, mul_zero]

private lemma projSum_support (P Z W : F → C) (E : C)
    (hz : ∀ i, Z i * W i = P i) (hw : ∀ i, W i * Z i = (P i)ᵀ)
    (hs : ∀ i, (Z i)ᵀ = Z i) (hu : ∀ i, P i * Z i = Z i)
    (hm : ∀ i j, i ≠ j → P j * Z i = Z i * (1 - (P j)ᵀ))
    (hc : ∀ i j, P i * P j = P j * P i)
    (h0 : ∀ i, P i * (P i)ᵀ = 0 ∧ (P i)ᵀ * P i = 0)
    (ht : ∀ i, (P i).trace = 6) (he : E * E = E) (het : E.trace = 1)
    (hes : Eᵀ = E) (heP : ∀ i, P i * E = 0 ∧ E * P i = 0)
    (b : Bits) (hb : b ≠ emptyB) (hn : atom P b ≠ 0) : wt b = 3 := by
  have hp (i : F) : P i * P i = P i := by
    calc
      _ = P i * Z i * W i := by rw [Matrix.mul_assoc, hz]
      _ = _ := by rw [hu, hz]
  have hj := joint hp hc
  have idm (b : Bits) : atom P b * atom P b = atom P b := fixAtom fun i => (hj b i).1
  have hm_ex : ∃ m : Bits → ℕ, ∀ b, (atom P b).trace = m b :=
    ⟨fun b => Classical.choose (rankNat (idm b)),
      fun b => Classical.choose_spec (rankNat (idm b))⟩
  obtain ⟨m, hm'⟩ := hm_ex
  let D := atom P emptyB
  let B := atom P fullB
  have bem : ∀ i, bit emptyB i = false := by decide
  have bfl : ∀ i, bit fullB i = true := by decide
  have fixD (X : C) (hx : ∀ i, X * P i = 0) : X * D = X := by
    have H (i : F) : X * Sel (P i) false = X := by simp [Sel, mul_sub, hx]
    simp only [D, atom, emptyB, ← Matrix.mul_assoc, H]
  have dE : D * E = E := fixAtom fun i => by
    rw [(heP i).1, bem i]; rfl
  have Ed : E * D = E := by
    exact fixD E fun i => (heP i).2
  have bE : B * E = 0 ∧ E * B = 0 := by
    constructor
    · simp [B, atom, fullB, Sel, Matrix.mul_assoc, fun i => (heP i).1]
    · simp [B, atom, fullB, Sel, ← Matrix.mul_assoc, fun i => (heP i).2]
  have db : D * Bᵀ = Bᵀ ∧ Bᵀ * D = Bᵀ := by
    have t (i : F) : P i * Bᵀ = 0 ∧ Bᵀ * P i = 0 := by
      have u := hj fullB i
      simp only [if_pos (bfl i)] at u
      constructor
      · calc
          _ = P i * (B * P i)ᵀ := by rw [show B * P i = B from u.2]
          _ = 0 := by rw [transpose_mul, ← Matrix.mul_assoc, (h0 i).1, zero_mul]
      · calc
          _ = (P i * B)ᵀ * P i := by rw [show P i * B = B from u.1]
          _ = 0 := by rw [transpose_mul, Matrix.mul_assoc, (h0 i).2, mul_zero]
    constructor
    · exact fixAtom fun i => by
        rw [(t i).1, bem i]; rfl
    · exact fixD Bᵀ fun i => (t i).2
  have hd : m fullB + 1 ≤ m emptyB := by
    have bt : Bᵀ * Bᵀ = Bᵀ := by rw [← transpose_mul, show B * B = B from idm _]
    have be : Bᵀ * E = 0 := by
      simpa only [transpose_mul, hes, transpose_zero] using congrArg Matrix.transpose bE.2
    have eb : E * Bᵀ = 0 := by
      simpa only [transpose_mul, hes, transpose_zero] using congrArg Matrix.transpose bE.1
    obtain ⟨n, hn⟩ := rankNat (cut (cut (idm emptyB) bt db.1 db.2) he
      (by rw [sub_mul, be, sub_zero]; exact dE) (by rw [mul_sub, eb, sub_zero]; exact Ed))
    unfold B at hn
    rw [trace_sub, trace_sub, trace_transpose, het, hm', hm'] at hn
    have eq : (m emptyB : ℂ) = ↑n + 1 + ↑(m fullB) := by linear_combination hn
    have eq' : m emptyB = n + 1 + m fullB := by exact_mod_cast eq
    omega
  have hcount (X : C) (g : Bits → ℕ) (n : ℕ) (hx : X.trace = n)
      (hg : ∀ b, (X * atom P b).trace = g b) : ∑ b, g b = n := by
    have eq : (↑(∑ b, g b) : ℂ) = ↑n := by
      rw [Nat.cast_sum, ← hx]
      simp_rw [← hg]
      rw [← trace_sum, ← Finset.mul_sum, resolution, mul_one]
    exact_mod_cast eq
  have z := counts m (fun a b i h => by
    have eq := flipTrace hz hw hs hu hm hj a b i h
    rw [hm', hm'] at eq
    exact_mod_cast eq)
    (hcount 1 m 21 (by norm_num [trace_one, V]) (by intro b; rw [one_mul, hm']))
    (hcount (P 0) (fun b => if bit b 0 then m b else 0) 6 (by simpa using ht 0) (by
      intro b
      rw [(hj b 0).1]
      cases bit b 0 <;> simp [hm'])) hd
  have support (b : Bits) (hb : b ≠ emptyB) (hn : atom P b ≠ 0) : wt b = 3 := by
    by_contra h
    exact hn (projZero (idm b) (by rw [hm', z b hb h, Nat.cast_zero]))
  exact support b hb hn

private lemma projSum (P Z W : F → C) (E : C)
    (hz : ∀ i, Z i * W i = P i) (hw : ∀ i, W i * Z i = (P i)ᵀ)
    (hs : ∀ i, (Z i)ᵀ = Z i) (hu : ∀ i, P i * Z i = Z i)
    (hm : ∀ i j, i ≠ j → P j * Z i = Z i * (1 - (P j)ᵀ))
    (hc : ∀ i j, P i * P j = P j * P i)
    (h0 : ∀ i, P i * (P i)ᵀ = 0 ∧ (P i)ᵀ * P i = 0)
    (ht : ∀ i, (P i).trace = 6) (he : E * E = E) (het : E.trace = 1)
    (hes : Eᵀ = E) (heP : ∀ i, P i * E = 0 ∧ E * P i = 0) :
    (∑ i, (P i + (P i)ᵀ)) = (3 : ℂ) • (1 - E) := by
  have hp (i : F) : P i * P i = P i := by
    calc
      _ = P i * Z i * W i := by rw [Matrix.mul_assoc, hz]
      _ = _ := by rw [hu, hz]
  have hj := joint hp hc
  have idm (b : Bits) : atom P b * atom P b = atom P b := fixAtom fun i => (hj b i).1
  let D := atom P emptyB
  have bem : ∀ i, bit emptyB i = false := by decide
  have fixD (X : C) (hx : ∀ i, X * P i = 0) : X * D = X := by
    have H (i : F) : X * Sel (P i) false = X := by simp [Sel, mul_sub, hx]
    simp only [D, atom, emptyB, ← Matrix.mul_assoc, H]
  have dE : D * E = E := fixAtom fun i => by
    rw [(heP i).1, bem i]; rfl
  have Ed : E * D = E := by
    exact fixD E fun i => (heP i).2
  let U := 1 - D
  have uu : U * U = U := cut (one_mul _) (idm emptyB) (one_mul _) (mul_one _)
  have expand : U = ∑ b ∈ Finset.univ.erase emptyB, atom P b := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), resolution]
  have overlap (a b : Bits) (ha : wt a = 3) (hb : wt b = 3) :
      ∃ i, bit a i = true ∧ bit b i = true := by
    by_contra h
    have hh : wt a + wt b ≤ ∑ _i : F, (1 : ℕ) := by
      unfold wt
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hh : ¬(bit a i = true ∧ bit b i = true) := fun p => h ⟨i,p⟩
      revert hh
      cases bit a i <;> cases bit b i <;> decide
    rw [ha, hb] at hh
    norm_num [F] at hh
  have support (b : Bits) (hb : b ≠ emptyB) (hn : atom P b ≠ 0) : wt b = 3 :=
    projSum_support P Z W E hz hw hs hu hm hc h0 ht he het hes heP b hb hn
  have ou : U * Uᵀ = 0 ∧ Uᵀ * U = 0 := by
    rw [expand, transpose_sum]
    constructor <;> rw [Finset.sum_mul] <;> refine Finset.sum_eq_zero fun a ha => ?_ <;>
      rw [Finset.mul_sum] <;> refine Finset.sum_eq_zero fun b hb => ?_ <;>
      by_cases xa : atom P a = 0
    all_goals try solve | simp [xa]
    all_goals
      by_cases xb : atom P b = 0
      · simp [xb]
      have wa := support a (Finset.mem_erase.mp ha).1 xa
      have wb := support b (Finset.mem_erase.mp hb).1 xb
      first | exact (orthAtom h0 hj (overlap a b wa wb)).1
            | exact (orthAtom h0 hj (overlap b a wb wa)).2
  have total : ∑ i, P i = (3 : ℂ) • U := by
    have r : (∑ i, P i) * D = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ => (hj emptyB i).1.trans (by
        rw [bem i]; rfl)
    calc
      _ = (∑ i, P i) * U := by rw [show U = 1 - D from rfl, mul_sub, mul_one, r, sub_zero]
      _ = _ := by
        rw [expand, Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        by_cases h : atom P b = 0
        · simp [h]
        have w := support b (Finset.mem_erase.mp hb).1 h
        have w' : (∑ i, ((bit b i).toNat : ℂ)) = 3 := by unfold wt at w; exact_mod_cast w
        rw [← w', Finset.sum_smul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(hj b i).1]
        cases bit b i <;> simp
  have trU : U.trace = 10 := by
    have t := congrArg Matrix.trace total
    rw [trace_sum, trace_smul, smul_eq_mul] at t
    have htF : ∑ i : F, (P i).trace = 30 := by
      simp [ht, F]
      norm_num
    rw [htF] at t
    linear_combination -t / 3
  have ue : U * E = 0 := by simp [U, sub_mul, dE]
  have eu : E * U = 0 := by simp [U, mul_sub, Ed]
  have te : Uᵀ * E = 0 := by simpa [hes] using congrArg Matrix.transpose eu
  have et : E * Uᵀ = 0 := by simpa [hes] using congrArg Matrix.transpose ue
  have u2 : Uᵀ * Uᵀ = Uᵀ := by rw [← transpose_mul, uu]
  have p2 : (U + Uᵀ) * (U + Uᵀ) = U + Uᵀ := by
    rw [add_mul, mul_add, mul_add, uu, u2, ou.1, ou.2, add_zero, zero_add]
  have eq := projZero (cut (cut (one_mul _) he (one_mul _) (mul_one _)) p2
    (by rw [sub_mul, one_mul, mul_add, eu, et, add_zero, sub_zero])
    (by rw [mul_sub, mul_one, add_mul, ue, te, add_zero, sub_zero]))
    (by
      rw [trace_sub, trace_sub, trace_add, trace_transpose, trace_one, het, trU]
      norm_num [V])
  rw [Finset.sum_add_distrib, ← transpose_sum, total, transpose_smul, ← smul_add,
    ← sub_eq_zero.mp eq]

-- A real orthonormal frame arranged in pairs for J.
private lemma frame (J : Matrix N N ℝ) (ht : Jᵀ = -J) (_hj : J * J = -1)
    (n : ℕ) (hn : n ≤ 5) :
    ∃ u : Fin n → Y, (∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0) ∧
      ∀ i j, u i ⬝ᵥ (J *ᵥ u j) = 0 := by
  have neg (x y : Y) : x ⬝ᵥ (J *ᵥ y) = -(y ⬝ᵥ (J *ᵥ x)) := by
    have h := Matrix.dotProduct_transpose_mulVec J x y
    rw [ht, neg_mulVec, dotProduct_neg] at h
    linarith
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨u,hu,hv⟩ := ih (by omega)
    let L : Matrix (Fin n × Bool) N ℝ := Matrix.of fun p =>
      if p.2 then J *ᵥ u p.1 else u p.1
    have hker : LinearMap.ker L.toLin' ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by simp [N]; omega)
    obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    change L *ᵥ x = 0 at hx
    have pos : 0 < x ⬝ᵥ x := by
      exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
        (Ne.symm (mt dotProduct_self_eq_zero.mp hne))
    let a := (Real.sqrt (x ⬝ᵥ x))⁻¹
    let w := a • x
    have hw : w ⬝ᵥ w = 1 := by
      rw [show w = a • x from rfl, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      unfold a
      have hpos := Real.sqrt_pos_of_pos pos
      field_simp; nlinarith [Real.sq_sqrt pos.le]
    have ort (i : Fin n) : u i ⬝ᵥ w = 0 := by
      have h : u i ⬝ᵥ x = 0 := congrFun hx (i,false)
      simp [w, dotProduct_smul, h]
    have ort' (i : Fin n) : w ⬝ᵥ (J *ᵥ u i) = 0 := by
      have h : (J *ᵥ u i) ⬝ᵥ x = 0 := congrFun hx (i,true)
      rw [dotProduct_comm]
      simp [w, dotProduct_smul, h]
    refine ⟨Fin.cons w u, ?_, ?_⟩
    · have hsz : ∀ {m : ℕ} (i : Fin m), (0 : Fin (m+1)) ≠ i.succ :=
        fun i h => Fin.succ_ne_zero i h.symm
      intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp [hw, hu, ort, dotProduct_comm w, hsz]
    · intro i j
      have H : w ⬝ᵥ (J *ᵥ w) = 0 := by linarith [neg w w]
      have H' (i : Fin n) : u i ⬝ᵥ (J *ᵥ w) = 0 := by rw [neg, ort', neg_zero]
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [H, H', hv, ort']

private def M (A : N → R) (y : Y) := ∑ i, y i • A i

private lemma M_add (A : N → R) (y z : Y) : M A (y + z) = M A y + M A z := by
  simp [M, add_smul, Finset.sum_add_distrib]

private lemma M_sub (A : N → R) (y z : Y) : M A (y - z) = M A y - M A z := by
  simp [M, sub_smul, Finset.sum_sub_distrib]

private lemma isoJ (J : Matrix N N ℝ) (ht : Jᵀ = -J) (hj : J * J = -1)
    (y z : Y) : (J *ᵥ y) ⬝ᵥ (J *ᵥ z) = y ⬝ᵥ z := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ht, neg_mul, hj, neg_neg,
    one_mulVec]

private lemma frameSum (A : N → R) (J : Matrix N N ℝ)
    (ht : Jᵀ = -J) (hj : J * J = -1) (u : F → Y)
    (hu : ∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0)
    (hv : ∀ i j, u i ⬝ᵥ (J *ᵥ u j) = 0) :
    (∑ i, (M A (u i) * M A (u i) + M A (J *ᵥ u i) * M A (J *ᵥ u i))) =
      ∑ s, A s * A s := by
  let w : F × Bool → Y := fun p => if p.2 then J *ᵥ u p.1 else u p.1
  let L : Matrix (F × Bool) N ℝ := Matrix.of w
  have hL : L * Lᵀ = 1 := by
    apply Matrix.ext
    rintro ⟨i,a⟩ ⟨j,b⟩
    rw [Matrix.one_apply]
    change w (i,a) ⬝ᵥ w (j,b) = _
    have h : (J *ᵥ u i) ⬝ᵥ u j = 0 := by rw [dotProduct_comm, hv]
    cases a <;> cases b <;> simp [w, hu, hv, h, isoJ J ht hj]
  have hL' : Lᵀ * L = 1 := by
    have hi : IsIdempotentElem (1 - Lᵀ * L).toLin' := by
      have sq : Lᵀ * L * (Lᵀ * L) = Lᵀ * L := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc L, hL, Matrix.one_mul]
      change (1 - Lᵀ * L).toLin' * (1 - Lᵀ * L).toLin' = _
      rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, sub_mul, one_mul, mul_sub, mul_one, sq, sub_self, sub_zero]
    have hz := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hi (by
      rw [Matrix.trace_toLin'_eq, trace_sub, trace_mul_comm, hL]
      norm_num [trace_one, N, F])
    exact (sub_eq_zero.mp (Matrix.toLin'.injective (hz.trans (map_zero _).symm))).symm
  have ort (s t : N) : ∑ i, w i s * w i t = if s = t then 1 else 0 :=
    (congrFun (congrFun hL' s) t).trans (by rw [Matrix.one_apply])
  calc
    _ = ∑ i, M A (w i) * M A (w i) := by
      rw [Fintype.sum_prod_type]
      simp [w, add_comm]
    _ = _ := by
      simp only [M, Finset.sum_mul]
      simp only [Finset.mul_sum]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ort]
      simp [ite_smul]

private def liftR : R →+* C := Complex.ofRealHom.mapMatrix

private lemma liftScale (r : ℝ) (X : R) : liftR (r • X) = (r : ℂ) • liftR X := by
  apply Matrix.ext
  intro i j
  change ((r * X i j : ℝ) : ℂ) = (r : ℂ) * (X i j : ℂ)
  exact Complex.ofReal_mul _ _

private lemma liftT (X : R) : (liftR X)ᵀ = liftR Xᵀ := rfl

private lemma liftTrace (X : R) : (liftR X).trace = (X.trace : ℂ) := by
  change (∑ i, (X i i : ℂ)) = ((∑ i, X i i : ℝ) : ℂ)
  rw [Complex.ofReal_sum]

private def pairZ (t : ℂ) (X Y : C) := (1/2 : ℂ) • (X + t • Y)

private lemma squareZ {t : ℂ} (ht : t * t = -1) {X Y : C}
    (h : X * Y + Y * X = 0) (h' : X * X = Y * Y) :
    pairZ t X Y * pairZ t X Y = 0 := by
  have hh : Y * X = -(X * Y) := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  unfold pairZ
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_smul, hh, h',
    smul_neg, neg_smul, smul_add, ht]
  module

private lemma pairSum {t : ℂ} (ht : t * t = -1) {X Y : C} (h' : X * X = Y * Y) :
    pairZ t X Y * pairZ (-t) X Y + pairZ (-t) X Y * pairZ t X Y = X * X := by
  unfold pairZ
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_smul, h',
    smul_neg, neg_smul, smul_add, neg_mul, mul_neg]
  rw [ht]
  module

private def Z (A : N → R) (J : Matrix N N ℝ) (t : ℂ) (y : Y) :=
  pairZ t (liftR (M A y)) (liftR (M A (J *ᵥ y)))

private lemma Zcube (A : N → R) (J : Matrix N N ℝ)
    (ht : Jᵀ = -J) (hj : J * J = -1)
    (h3 : ∀ y, M A y * M A y * M A y = (y ⬝ᵥ y) • M A y)
    (ha : ∀ y, M A y * M A (J *ᵥ y) + M A (J *ᵥ y) * M A y = 0)
    (hs : ∀ y, M A y * M A y = M A (J *ᵥ y) * M A (J *ᵥ y))
    (t : ℂ) (h : t * t = -1) (y : Y) :
    Z A J t y * Z A J (-t) y * Z A J t y = ((y ⬝ᵥ y : ℝ) : ℂ) • Z A J t y := by
  have hh := congrArg liftR (ha y)
  have hh' := congrArg liftR (hs y)
  simp only [map_add, map_mul, map_zero] at hh hh'
  have sq : Z A J t y * Z A J t y = 0 := squareZ h hh hh'
  have ps : Z A J t y * Z A J (-t) y + Z A J (-t) y * Z A J t y =
      liftR (M A y) * liftR (M A y) := pairSum h hh'
  rw [eq_sub_of_add_eq ps, sub_mul, Matrix.mul_assoc (Z A J (-t) y), sq, mul_zero, sub_zero]
  unfold Z pairZ
  rw [mul_smul_comm, mul_add, mul_smul_comm, ← map_mul, ← map_mul, h3, hs, ← map_mul,
      h3, isoJ J ht hj, liftScale, liftScale]
  module

private lemma polarAux (X Y U V : C)
    (hp : (X + U) * (Y + V) * (X + U) = (2 : ℂ) • (X + U))
    (hn : (X - U) * (Y - V) * (X - U) = (2 : ℂ) • (X - U))
    (hu : U * V * U = U) :
    X * Y * U + U * Y * X + X * V * X = U := by
  simp only [add_mul, mul_add, sub_mul, mul_sub] at hp hn
  linear_combination (norm := module) (1/2 : ℂ) • hp - (1/2 : ℂ) • hn - hu

private lemma polar (A : N → R) (J : Matrix N N ℝ)
    (ht : Jᵀ = -J) (hj : J * J = -1)
    (t : ℂ) (h : t * t = -1)
    (cube : ∀ y, Z A J t y * Z A J (-t) y * Z A J t y =
      ((y ⬝ᵥ y : ℝ) : ℂ) • Z A J t y)
    (x y : Y) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (hxy : x ⬝ᵥ y = 0) (hxj : x ⬝ᵥ (J *ᵥ y) = 0) :
    Z A J t x * Z A J (-t) x * Z A J t y =
      Z A J t y * (1 - Z A J (-t) x * Z A J t x) := by
  have add (r : ℂ) (z : Y) : Z A J r (x + z) = Z A J r x + Z A J r z := by
    simp only [Z, mulVec_add, M_add, map_add, pairZ]; module
  have sub (r : ℂ) (z : Y) : Z A J r (x - z) = Z A J r x - Z A J r z := by
    simp only [Z, mulVec_sub, M_sub, map_sub, pairZ]; module
  have lin (z : Y) (hz : z ⬝ᵥ z = 1) (ho : x ⬝ᵥ z = 0) :=
    polarAux (Z A J t x) (Z A J (-t) x) (Z A J t z) (Z A J (-t) z)
      (by simpa only [add, dotProduct_add, add_dotProduct, hx, hz, ho,
            dotProduct_comm z x, add_zero, zero_add, Complex.ofReal_add,
            Complex.ofReal_one, Complex.ofReal_ofNat, one_add_one_eq_two] using cube (x + z))
      (by simpa only [sub, dotProduct_sub, sub_dotProduct, hx, hz, ho,
            dotProduct_comm z x, sub_zero, zero_sub, sub_neg_eq_add, Complex.ofReal_add,
            Complex.ofReal_one, Complex.ofReal_ofNat, one_add_one_eq_two] using cube (x - z))
      (by simpa only [hz, Complex.ofReal_one, one_smul] using cube z)
  have rot (r : ℂ) (hr : r * r = -1) : Z A J r (J *ᵥ y) = (-r) • Z A J r y := by
    have m : M A (-y) = -M A y := by simp [M, Finset.sum_neg_distrib]
    unfold Z pairZ
    rw [mulVec_mulVec, hj, neg_mulVec, one_mulVec, m, map_neg, smul_comm (-r),
      smul_add (-r), smul_smul, neg_mul, hr]
    module
  have l := lin y hy hxy
  have r := lin _ ((isoJ J ht hj y y).trans hy) hxj
  rw [rot t h, rot (-t) (by rw [neg_mul_neg, h]), neg_neg] at r
  simp only [smul_mul_assoc, mul_smul_comm, neg_smul, ← smul_neg, ← smul_add] at r
  have tn : t ≠ 0 := by intro e; simp [e] at h
  have rr := (smul_right_injective _ tn) r
  have rr' : -(Z A J t x * Z A J (-t) x * Z A J t y) -
      (Z A J t y * Z A J (-t) x * Z A J t x) +
      Z A J t x * Z A J (-t) y * Z A J t x = -Z A J t y := by
    rw [← rr]
    noncomm_ring
  rw [mul_sub, mul_one, ← Matrix.mul_assoc]
  linear_combination (norm := module) (1/2 : ℂ) • l - (1/2 : ℂ) • rr'

private lemma six (A : N → R) (e : V → ℝ) (J : Matrix N N ℝ)
    (haT : ∀ s, (A s)ᵀ = A s) (he : e ⬝ᵥ e = 1) (hae : ∀ s, A s *ᵥ e = 0)
    (ht : Jᵀ = -J) (hj : J * J = -1)
    (h3 : ∀ y, M A y * M A y * M A y = (y ⬝ᵥ y) • M A y)
    (htr : ∀ y, (M A y * M A y).trace = 12 * (y ⬝ᵥ y))
    (ha : ∀ y, M A y * M A (J *ᵥ y) + M A (J *ᵥ y) * M A y = 0)
    (hs : ∀ y, M A y * M A y = M A (J *ᵥ y) * M A (J *ᵥ y)) :
    ∑ i, A i * A i = (6 : ℝ) • (1 - vecMulVec e e) := by
  obtain ⟨u, hu, hv⟩ := frame J ht hj 5 le_rfl
  let z := fun i => Z A J Complex.I (u i)
  let w := fun i => Z A J (-Complex.I) (u i)
  let p := fun i => z i * w i
  let E := liftR (vecMulVec e e)
  have h1 (i : F) : u i ⬝ᵥ u i = 1 := by simp [hu]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hn : -Complex.I * -Complex.I = -1 := by rw [neg_mul_neg, hI]
  have sym (y : Y) : (M A y)ᵀ = M A y := by simp [M, transpose_sum, haT]
  have symz (r : ℂ) (y : Y) : (Z A J r y)ᵀ = Z A J r y := by
    simp only [Z, pairZ, transpose_smul, transpose_add, liftT, sym]
  have pt (i : F) : (p i)ᵀ = w i * z i := by unfold p w z; rw [transpose_mul, symz, symz]
  have ps (i : F) : p i + (p i)ᵀ = liftR (M A (u i) * M A (u i)) := by
    rw [pt, map_mul]
    exact pairSum (X := liftR (M A (u i))) (Y := liftR (M A (J *ᵥ u i))) hI
      (by rw [← map_mul, ← map_mul, hs])
  have nil (r : ℂ) (hr : r * r = -1) (y : Y) : Z A J r y * Z A J r y = 0 := by
    unfold Z
    apply squareZ hr
    · rw [← map_mul, ← map_mul, ← map_add, ha, map_zero]
    · rw [← map_mul, ← map_mul, hs]
  have zero (i : F) : p i * (p i)ᵀ = 0 ∧ (p i)ᵀ * p i = 0 := by
    have a : z i * z i = 0 := nil _ hI _
    have b : w i * w i = 0 := nil _ hn _
    rw [pt]
    unfold p
    constructor
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (w i), b, zero_mul, mul_zero]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (z i), a, zero_mul, mul_zero]
  have cub := Zcube A J ht hj h3 ha hs
  have pu (i : F) : p i * z i = z i := by
    simpa only [h1, Complex.ofReal_one, one_smul] using cub _ hI (u i)
  have pm (i j : F) (h : i ≠ j) : p j * z i = z i * (1 - (p j)ᵀ) := by
    rw [pt]
    exact polar A J ht hj _ hI (cub _ hI) _ _ (h1 j) (h1 i)
      (by rw [hu, if_neg (Ne.symm h)]) (hv j i)
  have pc (i j : F) : p i * p j = p j * p i := by
    by_cases eq : j = i
    · subst j; rfl
    have l : (p i)ᵀ * w j = w j * (1 - p i) := by
      rw [pt]
      have h := polar A J ht hj _ hn (cub _ hn) _ _ (h1 i) (h1 j)
        (by rw [hu, if_neg (Ne.symm eq)]) (hv i j)
      rw [neg_neg] at h
      exact h
    change p i * (z j * w j) = (z j * w j) * p i
    have hpm : p i * z j = z j * (1 - (p i)ᵀ) := pm j i eq
    calc
      p i * (z j * w j) = (p i * z j) * w j := by rw [← Matrix.mul_assoc]
      _ = (z j * (1 - (p i)ᵀ)) * w j := by rw [hpm]
      _ = z j * ((1 - (p i)ᵀ) * w j) := by rw [Matrix.mul_assoc]
      _ = z j * (w j - (p i)ᵀ * w j) := by rw [sub_mul, one_mul]
      _ = z j * (w j - w j * (1 - p i)) := by rw [l]
      _ = z j * w j - z j * (w j * (1 - p i)) := by rw [mul_sub]
      _ = z j * w j - z j * (w j * 1 - w j * p i) := by rw [mul_sub]
      _ = z j * w j - (z j * w j - z j * (w j * p i)) := by rw [mul_one, mul_sub]
      _ = z j * (w j * p i) := by abel
      _ = (z j * w j) * p i := by rw [← Matrix.mul_assoc]
  have ptr (i : F) : (p i).trace = 6 := by
    have h := congrArg Matrix.trace (ps i)
    rw [trace_add, trace_transpose, liftTrace, htr, h1, mul_one] at h
    rw [Complex.ofReal_ofNat] at h
    linear_combination h / 2
  have eT : Eᵀ = E := by unfold E; rw [liftT, transpose_vecMulVec]
  have ep (y : Y) : liftR (M A y) * E = 0 := by
    have h : M A y * vecMulVec e e = 0 := by
      unfold M
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ => by
        rw [smul_mul_assoc, mul_vecMulVec, hae, zero_vecMulVec, smul_zero]
    unfold E
    rw [← map_mul, h, map_zero]
  have ez (r : ℂ) (y : Y) : Z A J r y * E = 0 := by
    simp only [Z, pairZ, smul_mul_assoc, add_mul, ep, smul_zero, add_zero]
  have pe (i : F) : p i * E = 0 ∧ E * p i = 0 := by
    have h : E * z i = 0 := by
      simpa only [transpose_mul, eT, symz, transpose_zero] using
        congrArg Matrix.transpose (ez Complex.I (u i))
    constructor
    · rw [show p i = z i * w i from rfl, Matrix.mul_assoc, show w i * E = 0 from ez _ _, mul_zero]
    · rw [show p i = z i * w i from rfl, ← Matrix.mul_assoc, h, zero_mul]
  have res := projSum p z w E (fun _ => rfl) (fun i => (pt i).symm)
    (fun i => symz _ _) pu pm pc zero ptr
    (by unfold E; rw [← map_mul, vecMulVec_mul_vecMulVec, he, one_smul])
    (by unfold E; rw [liftTrace, trace_vecMulVec, he, Complex.ofReal_one]) eT pe
  simp_rw [ps] at res
  have h : liftR (∑ i, A i * A i) = liftR ((6 : ℝ) • (1 - vecMulVec e e)) := by
    rw [← frameSum A J ht hj u hu hv, map_sum, liftScale, map_sub, map_one]
    have same (i : F) : M A (J *ᵥ u i) * M A (J *ᵥ u i) = M A (u i) * M A (u i) := (hs _).symm
    simp_rw [same, map_add]
    rw [Finset.sum_add_distrib, res]
    rw [Complex.ofReal_ofNat]
    change (3 : ℂ) • (1 - E) + (3 : ℂ) • (1 - E) = (6 : ℂ) • (1 - E)
    module
  apply Matrix.ext
  intro i j
  exact Complex.ofReal_injective (congrFun (congrFun h i) j)

-- The cyclic symmetrization of the ideal coefficients has zero norm.
private def raw (A : N → R) (v : N → V → ℝ) (i j k : V) :=
  ∑ s, v s i * A s j k

private def cyc (H : V → V → V → ℝ) (i j k : V) := H i j k + H j k i + H k i j

private lemma gram (A : N → R) (ha : ∀ s, (A s)ᵀ = A s)
    (htr : ∀ y, (M A y * M A y).trace = 12 * (y ⬝ᵥ y)) (s t : N) :
    ∑ j, ∑ k, A s j k * A t j k = if s = t then 12 else 0 := by
  have pol (x y : Y) : (M A x * M A y).trace = 12 * (x ⬝ᵥ y) := by
    have h := htr (x+y)
    rw [M_add, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add,
      htr, htr, trace_mul_comm (M A y) (M A x), add_dotProduct, dotProduct_add,
      dotProduct_add, dotProduct_comm y x] at h
    linarith
  let d (i : N) : Y := Pi.single i 1
  have md (i : N) : M A (d i) = A i := by
    simp [M, d, Pi.single_apply, ite_smul]
  have hd : d s ⬝ᵥ d t = if s = t then 1 else 0 := by
    simp [d, dotProduct, Pi.single_apply, eq_comm]
  have p := pol (d s) (d t)
  rw [md, md, hd] at p
  have sym (j k : V) : A t k j = A t j k := congrFun (congrFun (ha t) j) k
  calc
    _ = (A s * A t).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [sym j k]
    _ = _ := by rw [p]; split <;> norm_num

private lemma contract (A : N → R) (v : N → V → ℝ) (e : V → ℝ)
    (ha : ∀ s, (A s)ᵀ = A s)
    (htr : ∀ y, (M A y * M A y).trace = 12 * (y ⬝ᵥ y))
    (hs : ∑ i, A i * A i = (6 : ℝ) • (1 - vecMulVec e e))
    (he : ∀ s, v s ⬝ᵥ e = 0)
    (hv : ∀ s t, A s *ᵥ v t + A t *ᵥ v s = 0) (i : V) (t : N) :
    ∑ j, ∑ k, cyc (raw A v) i j k * A t j k = 0 := by
  have sym (s : N) (j k : V) : A s k j = A s j k :=
    congrFun (congrFun (ha s) j) k
  have fst : ∑ j, ∑ k, raw A v i j k * A t j k = 12 * v t i := by
    simp only [raw, Finset.sum_mul]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, gram A ha htr]
    simp [mul_ite, mul_comm]
  have mid : ∑ j, ∑ k, raw A v j k i * A t j k =
      ∑ j, ∑ k, raw A v k i j * A t j k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [sym t j k]
    unfold raw
    simp only [fun s => sym s i j]
  have last : ∑ j, ∑ k, raw A v k i j * A t j k = -(6 * v t i) := by
    have sum : ∑ s, ((A s * A s) *ᵥ v t) i = 6 * v t i := by
      have hh : ((∑ s, A s * A s) *ᵥ v t) i = 6 * v t i := by
        rw [hs, smul_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec,
          dotProduct_comm, he, MulOpposite.op_zero, zero_smul, sub_zero, Pi.smul_apply, smul_eq_mul]
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul] at hh ⊢
      rw [Finset.sum_comm] at hh
      exact hh
    simp only [raw, Finset.sum_mul]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm, ← sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have eq : A t *ᵥ v s = -(A s *ᵥ v t) := eq_neg_of_add_eq_zero_left (hv t s)
    calc
      _ = (A s *ᵥ (A t *ᵥ v s)) i := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [eq, mulVec_neg, mulVec_mulVec, Pi.neg_apply]
  simp only [cyc, add_mul, Finset.sum_add_distrib]
  rw [fst, mid, last]
  ring

private lemma cycSum (H D : V → V → V → ℝ) (h : ∀ i j k, D i j k = D j k i) :
    ∑ i, ∑ j, ∑ k, cyc H i j k * D i j k =
      3 * ∑ i, ∑ j, ∑ k, H i j k * D i j k := by
  have rot (G : V → V → V → ℝ) :
      ∑ i, ∑ j, ∑ k, G j k i * D i j k = ∑ i, ∑ j, ∑ k, G i j k * D i j k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [h k i j]
  simp only [cyc, add_mul, Finset.sum_add_distrib]
  rw [rot H, rot (fun i j k => H j k i), rot H]
  ring

private lemma vanish (A : N → R) (v : N → V → ℝ) (x : V → ℝ)
    (hc : ∀ i t, ∑ j, ∑ k, cyc (raw A v) i j k * A t j k = 0) :
    ∑ s, (∑ i, v s i * x i) * (∑ i, ∑ j, A s i j * x i * x j) = 0 := by
  let D := cyc (raw A v)
  have hs (i j k : V) : D i j k = D j k i := by unfold D cyc; ring
  have norm : ∑ i, ∑ j, ∑ k, D i j k * D i j k = 0 := by
    rw [show (∑ i, ∑ j, ∑ k, D i j k * D i j k) = _ from cycSum (raw A v) D hs]
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [raw, Finset.sum_mul]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    have h : ∑ j, ∑ k, A s j k * D i j k = 0 := by
      simp only [fun j k => mul_comm (A s j k) (D i j k)]
      exact hc i s
    rw [h, mul_zero]
  have dz (i j k : V) : D i j k = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
        mul_self_nonneg (D i j k))).mp norm i (Finset.mem_univ _)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      Finset.sum_nonneg fun k _ => mul_self_nonneg (D i j k))).mp hi j (Finset.mem_univ _)
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      mul_self_nonneg (D i j k))).mp hj k (Finset.mem_univ _)
    exact mul_self_eq_zero.mp hk
  have ev := cycSum (raw A v) (fun i j k => x i * x j * x k) (by intros; ring)
  change (∑ i, ∑ j, ∑ k, D i j k * (x i * x j * x k)) = _ at ev
  simp only [dz, zero_mul, Finset.sum_const_zero] at ev
  have ev' := (mul_eq_zero.mp ev.symm).resolve_left (by norm_num)
  refine Eq.trans ?_ ev'
  simp only [raw, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => by ring

end
end ChiVanishing

open ChiVanishing in
theorem OMA.solution :
    OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2]
  intro A Q v e J hAT _ _ h3 _ htr _ _ _ _ _ he hae ht hj hve hq hv ha hs _ _ a x hx
  rw [hq a x hx]
  have h := six A e J hAT he hae ht hj h3 htr ha hs
  exact vanish A (v a) x (contract A (v a) e hAT htr h (hve a) (hv a))
