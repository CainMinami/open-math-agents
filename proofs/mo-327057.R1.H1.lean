import OMAReductions.R_mo_327057_R1

-- Proof of mo-327057.R1.H1 (Paris-Dimitracopoulos / Jerabek end-extension theorem)
-- Every infinite model M of PA^top admits an end extension K to a model of I_Delta_0.
-- Construction: pick s in M maximal with s^2 <= top_M, set H = s + 1 and D = [0, s].
-- Build K as normalized base-H digit lists over D (LSD first), embed M as [0, top_M]
-- via Euclidean division by H, and prove Delta_0 induction via L-digit first-order
-- translation into M and L-fold lexicographic PA^top induction.

namespace OMA.P_mo_327057_R1_H1

open FirstOrder FirstOrder.Language OMA.S_mo_327057
open FirstOrder.Language.BoundedFormula (falsum equal rel imp all)
open FirstOrder.Language.Term (var relabel)

-- ============================================================================
-- Section 1: First-order formula combinators in `arith`
-- ============================================================================

section FormulaHelpers

private def bfNot {α : Type*} {n : ℕ} (φ : arith.BoundedFormula α n) :
    arith.BoundedFormula α n :=
  φ.imp falsum

private def bfAnd {α : Type*} {n : ℕ} (φ ψ : arith.BoundedFormula α n) :
    arith.BoundedFormula α n :=
  bfNot (φ.imp (bfNot ψ))

private def bfOr {α : Type*} {n : ℕ} (φ ψ : arith.BoundedFormula α n) :
    arith.BoundedFormula α n :=
  (bfNot φ).imp ψ

private def bfIff {α : Type*} {n : ℕ} (φ ψ : arith.BoundedFormula α n) :
    arith.BoundedFormula α n :=
  bfAnd (φ.imp ψ) (ψ.imp φ)

private def bfEx {α : Type*} {n : ℕ} (φ : arith.BoundedFormula α (n + 1)) :
    arith.BoundedFormula α n :=
  bfNot (all (bfNot φ))

private def bfLe {α : Type*} {n : ℕ} (t₁ t₂ : arith.Term (α ⊕ Fin n)) :
    arith.BoundedFormula α n :=
  rel Rel.le ![t₁, t₂]

private def bfAdd {α : Type*} {n : ℕ} (t₁ t₂ t₃ : arith.Term (α ⊕ Fin n)) :
    arith.BoundedFormula α n :=
  rel Rel.add ![t₁, t₂, t₃]

private def bfMul {α : Type*} {n : ℕ} (t₁ t₂ t₃ : arith.Term (α ⊕ Fin n)) :
    arith.BoundedFormula α n :=
  rel Rel.mul ![t₁, t₂, t₃]

private def liftT {α : Type*} {n : ℕ} (t : arith.Term (α ⊕ Fin n)) :
    arith.Term (α ⊕ Fin (n + 1)) :=
  t.relabel (Sum.map id Fin.castSucc)

private def bvar {α : Type*} {n : ℕ} (i : Fin n) : arith.Term (α ⊕ Fin n) :=
  var (Sum.inr i)

private def fvar {α : Type*} {n : ℕ} (a : α) : arith.Term (α ⊕ Fin n) :=
  var (Sum.inl a)

private def bfIsSucc {α : Type*} {n : ℕ} (t₁ t₂ : arith.Term (α ⊕ Fin n)) :
    arith.BoundedFormula α n :=
  bfAnd (bfNot (equal t₁ t₂))
    (bfAnd (bfLe t₁ t₂)
      (all ((bfLe (liftT t₁) (bvar (Fin.last n))).imp
        ((bfNot (equal (bvar (Fin.last n)) (liftT t₁))).imp
          (bfLe (liftT t₂) (bvar (Fin.last n)))))))

private lemma relMap_le_iff {M : Type} [arith.Structure M] (v : Fin 2 → M) :
    Language.Structure.RelMap (L := arith) Rel.le v ↔ Le (v 0) (v 1) := by
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]; rfl

private lemma relMap_add_iff {M : Type} [arith.Structure M] (v : Fin 3 → M) :
    Language.Structure.RelMap (L := arith) Rel.add v ↔ Add (v 0) (v 1) (v 2) := by
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv]; rfl

private lemma relMap_mul_iff {M : Type} [arith.Structure M] (v : Fin 3 → M) :
    Language.Structure.RelMap (L := arith) Rel.mul v ↔ Mul (v 0) (v 1) (v 2) := by
  have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
  rw [hv]; rfl

private lemma realize_bfNot {M : Type} [arith.Structure M] {α : Type*} {n : ℕ}
    (φ : arith.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    (bfNot φ).Realize v xs ↔ ¬ φ.Realize v xs := by
  simp [bfNot, BoundedFormula.Realize]

private lemma realize_bfAnd {M : Type} [arith.Structure M] {α : Type*} {n : ℕ}
    (φ ψ : arith.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    (bfAnd φ ψ).Realize v xs ↔ φ.Realize v xs ∧ ψ.Realize v xs := by
  simp [bfAnd, bfNot, BoundedFormula.Realize]

private lemma realize_bfOr {M : Type} [arith.Structure M] {α : Type*} {n : ℕ}
    (φ ψ : arith.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    (bfOr φ ψ).Realize v xs ↔ φ.Realize v xs ∨ ψ.Realize v xs := by
  simp [bfOr, bfNot, BoundedFormula.Realize, or_iff_not_imp_left]

private lemma realize_bfIff {M : Type} [arith.Structure M] {α : Type*} {n : ℕ}
    (φ ψ : arith.BoundedFormula α n) (v : α → M) (xs : Fin n → M) :
    (bfIff φ ψ).Realize v xs ↔ (φ.Realize v xs ↔ ψ.Realize v xs) := by
  simp [bfIff, realize_bfAnd, BoundedFormula.Realize, iff_iff_implies_and_implies]

private lemma realize_bfEx {M : Type} [arith.Structure M] {α : Type*} {n : ℕ}
    (φ : arith.BoundedFormula α (n + 1)) (v : α → M) (xs : Fin n → M) :
    (bfEx φ).Realize v xs ↔ ∃ x : M, φ.Realize v (Fin.snoc xs x) := by
  simp [bfEx, bfNot, BoundedFormula.Realize]

private lemma realize_bfLe {M : Type} [arith.Structure M] {α : Type*} {n : ℕ}
    (t₁ t₂ : arith.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (bfLe t₁ t₂).Realize v xs ↔ Le (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp [bfLe, BoundedFormula.Realize, relMap_le_iff]

private lemma realize_bfAdd {M : Type} [arith.Structure M] {α : Type*} {n : ℕ}
    (t₁ t₂ t₃ : arith.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (bfAdd t₁ t₂ t₃).Realize v xs ↔
      Add (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) (t₃.realize (Sum.elim v xs)) := by
  simp [bfAdd, BoundedFormula.Realize, relMap_add_iff]

private lemma realize_bfMul {M : Type} [arith.Structure M] {α : Type*} {n : ℕ}
    (t₁ t₂ t₃ : arith.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (bfMul t₁ t₂ t₃).Realize v xs ↔
      Mul (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) (t₃.realize (Sum.elim v xs)) := by
  simp [bfMul, BoundedFormula.Realize, relMap_mul_iff]

private lemma arithTerm_eq_var {α : Type*} (t : arith.Term α) : ∃ a : α, t = var a := by
  cases t with
  | var a => exact ⟨a, rfl⟩
  | func f _ => exact Empty.elim f

private lemma realize_liftT {M : Type} [arith.Structure M] {α : Type*} {n : ℕ}
    (t : arith.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) (x : M) :
    (liftT t).realize (Sum.elim v (Fin.snoc xs x)) = t.realize (Sum.elim v xs) := by
  obtain ⟨s, rfl⟩ := arithTerm_eq_var t
  cases s <;> simp [liftT, Term.relabel, Term.realize, Fin.snoc]

private lemma realize_bfIsSucc {M : Type} [arith.Structure M] {α : Type*} {n : ℕ}
    (t₁ t₂ : arith.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) :
    (bfIsSucc t₁ t₂).Realize v xs ↔
      IsSucc (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp only [bfIsSucc, realize_bfAnd, realize_bfNot, realize_bfLe, BoundedFormula.Realize,
    realize_liftT, bvar, Term.realize, Sum.elim_inr, Fin.snoc_last]
  rfl

/-- Induction helper: apply `IsPATop.induction` to a formula `φ : arith.Formula (Fin (k + 1))`. -/
private lemma pa_ind {M : Type} [arith.Structure M] (hM : IsPATop M)
    (k : ℕ) (φ : arith.Formula (Fin (k + 1))) (p : Fin k → M)
    (h0 : ∀ z, IsZero z → BoundedFormula.Realize φ (Fin.cons z p) Fin.elim0)
    (hs : ∀ x y, IsSucc x y → BoundedFormula.Realize φ (Fin.cons x p) Fin.elim0 →
      BoundedFormula.Realize φ (Fin.cons y p) Fin.elim0) :
    ∀ x : M, BoundedFormula.Realize φ (Fin.cons x p) Fin.elim0 :=
  hM.induction k φ p h0 hs


private lemma snoc0 {α : Type*} (xs : Fin 0 → α) (a : α) :
    (Fin.snoc xs a : Fin 1 → α) 0 = a := by simp [Fin.snoc]
private lemma snoc10 {α : Type*} (xs : Fin 0 → α) (a b : α) :
    (Fin.snoc (Fin.snoc xs a : Fin 1 → α) b : Fin 2 → α) 0 = a := by simp [Fin.snoc]
private lemma snoc11 {α : Type*} (xs : Fin 0 → α) (a b : α) :
    (Fin.snoc (Fin.snoc xs a : Fin 1 → α) b : Fin 2 → α) 1 = b := by simp [Fin.snoc]
private lemma snoc20 {α : Type*} (xs : Fin 0 → α) (a b c : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc xs a : Fin 1 → α) b : Fin 2 → α) c : Fin 3 → α) 0 = a := by
  simp [Fin.snoc]
private lemma snoc21 {α : Type*} (xs : Fin 0 → α) (a b c : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc xs a : Fin 1 → α) b : Fin 2 → α) c : Fin 3 → α) 1 = b := by
  simp [Fin.snoc]
private lemma snoc22 {α : Type*} (xs : Fin 0 → α) (a b c : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc xs a : Fin 1 → α) b : Fin 2 → α) c : Fin 3 → α) 2 = c := by
  simp [Fin.snoc]
private lemma cons1_1 {α : Type*} (x y : α) :
    (Fin.cons x (![y] : Fin 1 → α) : Fin 2 → α) 1 = y := rfl
private lemma cons2_1 {α : Type*} (x y z : α) :
    (Fin.cons x (![y, z] : Fin 2 → α) : Fin 3 → α) 1 = y := rfl
private lemma cons2_2 {α : Type*} (x y z : α) :
    (Fin.cons x (![y, z] : Fin 2 → α) : Fin 3 → α) 2 = z := rfl
private lemma cons3_1 {α : Type*} (x y z w : α) :
    (Fin.cons x (![y, z, w] : Fin 3 → α) : Fin 4 → α) 1 = y := rfl
private lemma cons3_2 {α : Type*} (x y z w : α) :
    (Fin.cons x (![y, z, w] : Fin 3 → α) : Fin 4 → α) 2 = z := rfl
private lemma cons3_3 {α : Type*} (x y z w : α) :
    (Fin.cons x (![y, z, w] : Fin 3 → α) : Fin 4 → α) 3 = w := rfl

end FormulaHelpers

-- ============================================================================
-- Section 2: Elementary PA^top arithmetic in M and base-H Euclidean division
-- ============================================================================

section PAArith

variable {M : Type} [arith.Structure M] (hM : IsPATop M)
include hM

private lemma isZero_unique {z₁ z₂ : M} (h1 : IsZero z₁) (h2 : IsZero z₂) : z₁ = z₂ :=
  hM.le_antisymm z₁ z₂ (h1 z₂) (h2 z₁)

private lemma isSucc_unique {x y₁ y₂ : M} (h1 : IsSucc x y₁) (h2 : IsSucc x y₂) : y₁ = y₂ :=
  hM.le_antisymm y₁ y₂ (h1.2.2 y₂ h2.2.1 h2.1.symm) (h2.2.2 y₁ h1.2.1 h1.1.symm)

private lemma isSucc_not_le {x y : M} (h : IsSucc x y) : ¬ Le y x :=
  fun hyx => h.1 (hM.le_antisymm x y h.2.1 hyx)

private lemma le_of_not_le {x y : M} (h : ¬ Le y x) : Le x y := by
  rcases hM.le_total x y with hxy | hyx
  · exact hxy
  · exact False.elim (h hyx)

private lemma le_succ_iff {x y w : M} (h : IsSucc x y) : Le w y ↔ Le w x ∨ w = y := by
  constructor
  · intro hwy
    rcases hM.le_total w x with hwx | hxw
    · exact Or.inl hwx
    · by_cases hwx' : w = x
      · exact Or.inl (hwx' ▸ hM.le_refl x)
      · exact Or.inr (hM.le_antisymm w y hwy (h.2.2 w hxw hwx'))
  · rintro (hwx | rfl)
    · exact hM.le_trans w x y hwx h.2.1
    · exact hM.le_refl w

private lemma succ_le_iff {x y w : M} (h : IsSucc x y) : Le y w ↔ Le x w ∧ w ≠ x := by
  constructor
  · intro hyw
    refine ⟨hM.le_trans x y w h.2.1 hyw, ?_⟩
    rintro rfl
    exact isSucc_not_le hM h hyw
  · rintro ⟨hxw, hwx⟩
    exact h.2.2 w hxw hwx

private lemma isSucc_inj {x₁ x₂ y : M} (h1 : IsSucc x₁ y) (h2 : IsSucc x₂ y) : x₁ = x₂ := by
  rcases hM.le_total x₁ x₂ with h12 | h21
  · by_cases hne : x₁ = x₂
    · exact hne
    · have hyx2 : Le y x₂ := h1.2.2 x₂ h12 (Ne.symm hne)
      exact False.elim (isSucc_not_le hM h2 hyx2)
  · by_cases hne : x₂ = x₁
    · exact hne.symm
    · have hyx1 : Le y x₁ := h2.2.2 x₁ h21 (Ne.symm hne)
      exact False.elim (isSucc_not_le hM h1 hyx1)

private lemma zero_or_succ (z0 : M) (hz0 : IsZero z0) (x : M) :
    x = z0 ∨ ∃ p : M, IsSucc p x := by
  let φ : arith.Formula (Fin 2) :=
    bfOr (equal (fvar 0) (fvar 1)) (bfEx (bfIsSucc (bvar 0) (fvar 0)))
  have h := pa_ind hM 1 φ ![z0]
    (fun z hz => by
      simp only [φ, realize_bfOr, BoundedFormula.Realize, fvar, Term.realize,
        Sum.elim_inl, Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero]
      exact Or.inl (isZero_unique hM hz hz0))
    (fun u v huv _ => by
      simp only [φ, realize_bfOr, realize_bfEx, realize_bfIsSucc, BoundedFormula.Realize,
        fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3]
      exact Or.inr ⟨u, huv⟩)
    x
  simpa [φ, realize_bfOr, realize_bfEx, realize_bfIsSucc, BoundedFormula.Realize,
    fvar, bvar, Term.realize, snoc0, cons1_1] using h

private lemma add_unique (x y w₁ w₂ : M) : Add x y w₁ → Add x y w₂ → w₁ = w₂ := by
  let φ : arith.Formula (Fin 2) :=
    all (all ((bfAdd (fvar 1) (fvar 0) (bvar 0)).imp
      ((bfAdd (fvar 1) (fvar 0) (bvar 1)).imp (equal (bvar 0) (bvar 1)))))
  have h := pa_ind hM 1 φ ![x]
    (fun z hz => by
      simp only [φ, BoundedFormula.Realize, realize_bfAdd, fvar, bvar, Term.realize,
        Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, cons1_1, snoc10, snoc11]
      intro a b ha hb
      rw [(hM.add_zero x z a hz).mp ha, (hM.add_zero x z b hz).mp hb])
    (fun u v huv ih => by
      simp only [φ, BoundedFormula.Realize, realize_bfAdd, fvar, bvar, Term.realize,
        Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, cons1_1, snoc10, snoc11] at ih ⊢
      intro a b ha hb
      obtain ⟨va, hva, hvas⟩ := (hM.add_succ x u v a huv).mp ha
      obtain ⟨vb, hvb, hvbs⟩ := (hM.add_succ x u v b huv).mp hb
      have hv : va = vb := ih va vb hva hvb
      subst hv
      exact isSucc_unique hM hvas hvbs)
    y
  simp only [φ, BoundedFormula.Realize, realize_bfAdd, fvar, bvar, Term.realize,
    Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, cons1_1, snoc10, snoc11] at h
  exact h w₁ w₂

private lemma add_le_left (x y w : M) : Add x y w → Le x w := by
  let φ : arith.Formula (Fin 2) :=
    all ((bfAdd (fvar 1) (fvar 0) (bvar 0)).imp (bfLe (fvar 1) (bvar 0)))
  have h := pa_ind hM 1 φ ![x]
    (fun z hz => by
      simp only [φ, BoundedFormula.Realize, realize_bfAdd, realize_bfLe, fvar, bvar,
        Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
        Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3]
      intro a ha
      rw [(hM.add_zero x z a hz).mp ha]
      exact hM.le_refl x)
    (fun u v huv ih => by
      simp only [φ, BoundedFormula.Realize, realize_bfAdd, realize_bfLe, fvar, bvar,
        Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
        Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at ih ⊢
      intro a ha
      obtain ⟨v', hv', hvs⟩ := (hM.add_succ x u v a huv).mp ha
      exact hM.le_trans x v' a (ih v' hv') hvs.2.1)
    y
  simp only [φ, BoundedFormula.Realize, realize_bfAdd, realize_bfLe, fvar, bvar,
    Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
    Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at h
  exact h w

private lemma add_zero_left (z0 : M) (hz0 : IsZero z0) (y w : M) : Add z0 y w ↔ w = y := by
  let φ : arith.Formula (Fin 2) :=
    all (bfIff (bfAdd (fvar 1) (fvar 0) (bvar 0)) (equal (bvar 0) (fvar 0)))
  have h := pa_ind hM 1 φ ![z0]
    (fun z hz => by
      simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfAdd, fvar, bvar,
        Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
        Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3]
      intro a
      rw [hM.add_zero z0 z a hz, isZero_unique hM hz hz0])
    (fun u v huv ih => by
      simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfAdd, fvar, bvar,
        Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
        Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at ih ⊢
      intro a
      rw [hM.add_succ z0 u v a huv]
      constructor
      · rintro ⟨v', hv', hvs⟩
        rw [(ih v').mp hv'] at hvs
        exact isSucc_unique hM hvs huv
      · rintro rfl
        exact ⟨u, (ih u).mpr rfl, huv⟩)
    y
  simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfAdd, fvar, bvar,
    Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
    Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at h
  exact h w

private lemma add_succ_left (x x' : M) (hxx' : IsSucc x x') (y w : M) :
    Add x' y w ↔ ∃ v, Add x y v ∧ IsSucc v w := by
  let φ : arith.Formula (Fin 3) :=
    all (bfIff (bfAdd (fvar 2) (fvar 0) (bvar 0))
      (bfEx (bfAnd (bfAdd (fvar 1) (fvar 0) (bvar 1)) (bfIsSucc (bvar 1) (bvar 0)))))
  have h := pa_ind hM 2 φ ![x, x']
    (fun z hz => by
      simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfAdd, realize_bfEx,
        realize_bfAnd, realize_bfIsSucc, fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr,
        Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3]
      intro a
      rw [hM.add_zero x' z a hz]
      constructor
      · rintro rfl
        exact ⟨x, (hM.add_zero x z x hz).mpr rfl, hxx'⟩
      · rintro ⟨v, hv, hvs⟩
        rw [(hM.add_zero x z v hz).mp hv] at hvs
        exact isSucc_unique hM hvs hxx')
    (fun u u' huu' ih => by
      simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfAdd, realize_bfEx,
        realize_bfAnd, realize_bfIsSucc, fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr,
        Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at ih ⊢
      intro a
      rw [hM.add_succ x' u u' a huu']
      constructor
      · rintro ⟨v₁, hv₁, hv₁a⟩
        obtain ⟨v₀, hv₀, hv₀v₁⟩ := (ih v₁).mp hv₁
        exact ⟨v₁, (hM.add_succ x u u' v₁ huu').mpr ⟨v₀, hv₀, hv₀v₁⟩, hv₁a⟩
      · rintro ⟨v₁, hv₁, hv₁a⟩
        obtain ⟨v₀, hv₀, hv₀v₁⟩ := (hM.add_succ x u u' v₁ huu').mp hv₁
        exact ⟨v₁, (ih v₁).mpr ⟨v₀, hv₀, hv₀v₁⟩, hv₁a⟩)
    y
  simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfAdd, realize_bfEx,
    realize_bfAnd, realize_bfIsSucc, fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr,
    Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at h
  exact h w

private lemma add_comm (x y w : M) : Add x y w ↔ Add y x w := by
  let φ : arith.Formula (Fin 2) :=
    all (bfIff (bfAdd (fvar 0) (fvar 1) (bvar 0)) (bfAdd (fvar 1) (fvar 0) (bvar 0)))
  have h := pa_ind hM 1 φ ![y]
    (fun z hz => by
      simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfAdd, fvar, bvar,
        Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
        Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3]
      intro a
      rw [add_zero_left hM z hz y a, hM.add_zero y z a hz])
    (fun u u' huu' ih => by
      simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfAdd, fvar, bvar,
        Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
        Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at ih ⊢
      intro a
      rw [add_succ_left hM u u' huu' y a, hM.add_succ y u u' a huu']
      constructor
      · rintro ⟨v, hv, hva⟩; exact ⟨v, (ih v).mp hv, hva⟩
      · rintro ⟨v, hv, hva⟩; exact ⟨v, (ih v).mpr hv, hva⟩)
    x
  simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfAdd, fvar, bvar,
    Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
    Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at h
  exact h w

private lemma add_le_right (x y w : M) (h : Add x y w) : Le y w :=
  add_le_left hM y x w ((add_comm hM x y w).mp h)

private lemma add_downward_right (x y y' w : M) (hyle : Le y' y) (hadd : Add x y w) :
    ∃ w', Add x y' w' ∧ Le w' w := by
  let φ : arith.Formula (Fin 2) :=
    all ((bfAdd (fvar 1) (fvar 0) (bvar 0)).imp
      (all ((bfLe (bvar 1) (fvar 0)).imp
        (bfEx (bfAnd (bfAdd (fvar 1) (bvar 1) (bvar 2)) (bfLe (bvar 2) (bvar 0)))))))
  have h := pa_ind hM 1 φ ![x]
    (fun z hz => by
      simp only [φ, BoundedFormula.Realize, realize_bfAdd, realize_bfLe, realize_bfEx,
        realize_bfAnd, fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr,
        Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3]
      intro a ha b hb
      have hbz : b = z := hM.le_antisymm b z hb (hz b)
      subst hbz
      exact ⟨a, ha, hM.le_refl a⟩)
    (fun u u' huu' ih => by
      simp only [φ, BoundedFormula.Realize, realize_bfAdd, realize_bfLe, realize_bfEx,
        realize_bfAnd, fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr,
        Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at ih ⊢
      intro a ha b hb
      rcases (le_succ_iff hM huu').mp hb with hbu | rfl
      · obtain ⟨v, hv, hva⟩ := (hM.add_succ x u u' a huu').mp ha
        obtain ⟨w', hw', hle⟩ := ih v hv b hbu
        exact ⟨w', hw', hM.le_trans w' v a hle hva.2.1⟩
      · exact ⟨a, ha, hM.le_refl a⟩)
    y
  simp only [φ, BoundedFormula.Realize, realize_bfAdd, realize_bfLe, realize_bfEx,
    realize_bfAnd, fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr,
    Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at h
  exact h w hadd y' hyle

private lemma add_downward_left (x x' y w : M) (hxle : Le x' x) (hadd : Add x y w) :
    ∃ w', Add x' y w' ∧ Le w' w := by
  obtain ⟨w', hw', hle⟩ := add_downward_right hM y x x' w hxle ((add_comm hM x y w).mp hadd)
  exact ⟨w', (add_comm hM y x' w').mp hw', hle⟩

private lemma add_mono_right (x y₁ y₂ w₁ w₂ : M) (h1 : Add x y₁ w₁) (h2 : Add x y₂ w₂) :
    Le y₁ y₂ ↔ Le w₁ w₂ := by
  have fwd : ∀ a b₁ b₂ c₁ c₂ : M, Le b₁ b₂ → Add a b₁ c₁ → Add a b₂ c₂ → Le c₁ c₂ := by
    intro a b₁ b₂ c₁ c₂ hle ha1 ha2
    obtain ⟨c', hc', hcc⟩ := add_downward_right hM a b₂ b₁ c₂ hle ha2
    rw [add_unique hM a b₁ c₁ c' ha1 hc']
    exact hcc
  constructor
  · exact fun hle => fwd x y₁ y₂ w₁ w₂ hle h1 h2
  · intro hw
    rcases hM.le_total y₁ y₂ with hle | hle
    · exact hle
    · have hw' : Le w₂ w₁ := fwd x y₂ y₁ w₂ w₁ hle h2 h1
      have heqw : w₁ = w₂ := hM.le_antisymm w₁ w₂ hw hw'
      by_contra hne
      have hlt : Le y₂ y₁ ∧ y₁ ≠ y₂ := ⟨hle, fun h => hne (h ▸ hM.le_refl y₁)⟩
      obtain ⟨y₂', hy₂'⟩ := hM.exists_succ y₂ ⟨y₁, fun h => hlt.2 (hM.le_antisymm y₁ y₂ h hle)⟩
      have hy₂'le : Le y₂' y₁ := (succ_le_iff hM hy₂').mpr hlt
      obtain ⟨w', hw', hle'⟩ := add_downward_right hM x y₁ y₂' w₁ hy₂'le h1
      obtain ⟨v, hv, hvw'⟩ := (hM.add_succ x y₂ y₂' w' hy₂').mp hw'
      have hveq : v = w₂ := add_unique hM x y₂ v w₂ hv h2
      subst hveq
      rw [← heqw] at hvw'
      exact isSucc_not_le hM hvw' hle'

private lemma add_cancel_left (x y₁ y₂ w : M) (h1 : Add x y₁ w) (h2 : Add x y₂ w) : y₁ = y₂ :=
  hM.le_antisymm y₁ y₂
    ((add_mono_right hM x y₁ y₂ w w h1 h2).mpr (hM.le_refl w))
    ((add_mono_right hM x y₂ y₁ w w h2 h1).mpr (hM.le_refl w))

private lemma add_assoc (x y z w : M) :
    (∃ v, Add x y v ∧ Add v z w) ↔ (∃ u, Add y z u ∧ Add x u w) := by
  let φ : arith.Formula (Fin 3) :=
    all (bfIff
      (bfEx (bfAnd (bfAdd (fvar 1) (fvar 2) (bvar 1)) (bfAdd (bvar 1) (fvar 0) (bvar 0))))
      (bfEx (bfAnd (bfAdd (fvar 2) (fvar 0) (bvar 1)) (bfAdd (fvar 1) (bvar 1) (bvar 0)))))
  have h := pa_ind hM 2 φ ![x, y]
    (fun z0 hz0 => by
      simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfEx, realize_bfAnd,
        realize_bfAdd, fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr,
        Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3]
      intro a
      constructor
      · rintro ⟨v, hxy, hvz⟩
        rw [← (hM.add_zero v z0 a hz0).mp hvz] at hxy
        exact ⟨y, (hM.add_zero y z0 y hz0).mpr rfl, hxy⟩
      · rintro ⟨u, hyz, hxu⟩
        rw [(hM.add_zero y z0 u hz0).mp hyz] at hxu
        exact ⟨a, hxu, (hM.add_zero a z0 a hz0).mpr rfl⟩)
    (fun u u' huu' ih => by
      simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfEx, realize_bfAnd,
        realize_bfAdd, fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr,
        Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at ih ⊢
      intro a
      constructor
      · rintro ⟨v, hxy, hvu'⟩
        obtain ⟨a₀, ha₀, ha₀a⟩ := (hM.add_succ v u u' a huu').mp hvu'
        obtain ⟨r, hyu, hxr⟩ := (ih a₀).mp ⟨v, hxy, ha₀⟩
        have hlt_r : ∃ q, ¬ Le q r := by
          refine ⟨a, fun har => ?_⟩
          have ha₀a_le : Le a₀ r := hM.le_trans a₀ a r ha₀a.2.1 har
          have hra₀ : Le r a₀ := add_le_right hM x r a₀ hxr
          have heq : a₀ = a := hM.le_antisymm a₀ a ha₀a.2.1 (hM.le_trans a r a₀ har hra₀)
          exact ha₀a.1 heq
        obtain ⟨r', hrr'⟩ := hM.exists_succ r hlt_r
        exact ⟨r', (hM.add_succ y u u' r' huu').mpr ⟨r, hyu, hrr'⟩,
          (hM.add_succ x r r' a hrr').mpr ⟨a₀, hxr, ha₀a⟩⟩
      · rintro ⟨r', hyu', hxr'⟩
        obtain ⟨r, hyu, hrr'⟩ := (hM.add_succ y u u' r' huu').mp hyu'
        obtain ⟨a₀, hxr, ha₀a⟩ := (hM.add_succ x r r' a hrr').mp hxr'
        obtain ⟨v, hxy, hvu⟩ := (ih a₀).mpr ⟨r, hyu, hxr⟩
        exact ⟨v, hxy, (hM.add_succ v u u' a huu').mpr ⟨a₀, hvu, ha₀a⟩⟩)
    z
  simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfEx, realize_bfAnd,
    realize_bfAdd, fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr,
    Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at h
  exact h w

private lemma exists_sub (x y : M) (hxy : Le x y) : ∃ d : M, Add x d y := by
  let φ : arith.Formula (Fin 2) :=
    (bfLe (fvar 1) (fvar 0)).imp (bfEx (bfAdd (fvar 1) (bvar 0) (fvar 0)))
  have h := pa_ind hM 1 φ ![x]
    (fun z hz => by
      simp only [φ, BoundedFormula.Realize, realize_bfLe, realize_bfEx, realize_bfAdd,
        fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
        Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3]
      intro hxz
      have heq : x = z := hM.le_antisymm x z hxz (hz x)
      subst heq
      exact ⟨x, (hM.add_zero x x x hz).mpr rfl⟩)
    (fun u u' huu' ih => by
      simp only [φ, BoundedFormula.Realize, realize_bfLe, realize_bfEx, realize_bfAdd,
        fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
        Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at ih ⊢
      intro hxu'
      rcases (le_succ_iff hM huu').mp hxu' with hxu | rfl
      · obtain ⟨d, hd⟩ := ih hxu
        have hdlt : ∃ q, ¬ Le q d := by
          refine ⟨u', fun hu'd => ?_⟩
          have hdu : Le d u := add_le_right hM x d u hd
          exact isSucc_not_le hM huu' (hM.le_trans u' d u hu'd hdu)
        obtain ⟨d', hdd'⟩ := hM.exists_succ d hdlt
        exact ⟨d', (hM.add_succ x d d' u' hdd').mpr ⟨u, hd, huu'⟩⟩
      · obtain ⟨z0, hz0⟩ := hM.exists_zero
        exact ⟨z0, (hM.add_zero x z0 x hz0).mpr rfl⟩)
    y
  simp only [φ, BoundedFormula.Realize, realize_bfLe, realize_bfEx, realize_bfAdd,
    fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
    Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at h
  exact h hxy

private lemma mul_unique (x y w₁ w₂ : M) : Mul x y w₁ → Mul x y w₂ → w₁ = w₂ := by
  let φ : arith.Formula (Fin 2) :=
    all (all ((bfMul (fvar 1) (fvar 0) (bvar 0)).imp
      ((bfMul (fvar 1) (fvar 0) (bvar 1)).imp (equal (bvar 0) (bvar 1)))))
  have h := pa_ind hM 1 φ ![x]
    (fun z hz => by
      simp only [φ, BoundedFormula.Realize, realize_bfMul, fvar, bvar, Term.realize,
        Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero,
        snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3]
      intro a b ha hb
      rw [(hM.mul_zero x z a hz).mp ha, (hM.mul_zero x z b hz).mp hb])
    (fun u u' huu' ih => by
      simp only [φ, BoundedFormula.Realize, realize_bfMul, fvar, bvar, Term.realize,
        Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero,
        snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at ih ⊢
      intro a b ha hb
      obtain ⟨va, hva, hvaa⟩ := (hM.mul_succ x u u' a huu').mp ha
      obtain ⟨vb, hvb, hvbb⟩ := (hM.mul_succ x u u' b huu').mp hb
      have hv : va = vb := ih va vb hva hvb
      subst hv
      exact add_unique hM va x a b hvaa hvbb)
    y
  simp only [φ, BoundedFormula.Realize, realize_bfMul, fvar, bvar, Term.realize,
    Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero,
    snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at h
  exact h w₁ w₂

private lemma mul_zero_left (z0 : M) (hz0 : IsZero z0) (y w : M) : Mul z0 y w ↔ w = z0 := by
  let φ : arith.Formula (Fin 2) :=
    all (bfIff (bfMul (fvar 1) (fvar 0) (bvar 0)) (equal (bvar 0) (fvar 1)))
  have h := pa_ind hM 1 φ ![z0]
    (fun z hz => by
      simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfMul, fvar, bvar,
        Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
        Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3]
      intro a
      rw [hM.mul_zero z0 z a hz, isZero_unique hM hz hz0])
    (fun u u' huu' ih => by
      simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfMul, fvar, bvar,
        Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
        Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at ih ⊢
      intro a
      rw [hM.mul_succ z0 u u' a huu']
      constructor
      · rintro ⟨v, hv, hva⟩
        rw [(ih v).mp hv] at hva
        exact (hM.add_zero z0 z0 a hz0).mp hva
      · intro ha; rw [ha]
        exact ⟨z0, (ih z0).mpr rfl, (hM.add_zero z0 z0 z0 hz0).mpr rfl⟩)
    y
  simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfMul, fvar, bvar,
    Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
    Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at h
  exact h w

private lemma mul_succ_left (x x' : M) (hxx' : IsSucc x x') (y w : M) :
    Mul x' y w ↔ ∃ v, Mul x y v ∧ Add v y w := by
  let φ : arith.Formula (Fin 3) :=
    all (bfIff (bfMul (fvar 2) (fvar 0) (bvar 0))
      (bfEx (bfAnd (bfMul (fvar 1) (fvar 0) (bvar 1)) (bfAdd (bvar 1) (fvar 0) (bvar 0)))))
  have h := pa_ind hM 2 φ ![x, x']
    (fun z hz => by
      simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfMul, realize_bfEx,
        realize_bfAnd, realize_bfAdd, fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr,
        Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3]
      intro a
      rw [hM.mul_zero x' z a hz]
      constructor
      · intro ha; rw [ha]
        exact ⟨z, (hM.mul_zero x z z hz).mpr rfl, (hM.add_zero z z z hz).mpr rfl⟩
      · rintro ⟨v, hv, hva⟩
        rw [(hM.mul_zero x z v hz).mp hv] at hva
        exact (hM.add_zero z z a hz).mp hva)
    (fun u u' huu' ih => by
      simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfMul, realize_bfEx,
        realize_bfAnd, realize_bfAdd, fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr,
        Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at ih ⊢
      intro a
      rw [hM.mul_succ x' u u' a huu']
      constructor
      · rintro ⟨v₁, hv₁, hv₁a⟩
        obtain ⟨v₀, hv₀, hv₀v₁⟩ := (ih v₁).mp hv₁
        -- v₀ + u = v₁, v₁ + x' = a -> (v₀ + u) + x' = a
        obtain ⟨a₁, ha₁, ha₁a⟩ := (hM.add_succ v₁ x x' a hxx').mp hv₁a
        -- (v₀ + u) + x = a₁ -> (v₀ + x) + u = a₁
        obtain ⟨r, hur, hv₀r⟩ := (add_assoc hM v₀ u x a₁).mp ⟨v₁, hv₀v₁, ha₁⟩
        have hru : Add x u r := (add_comm hM u x r).mp hur
        obtain ⟨p, hxp, hpu⟩ := (add_assoc hM v₀ x u a₁).mpr ⟨r, hru, hv₀r⟩
        exact ⟨p, (hM.mul_succ x u u' p huu').mpr ⟨v₀, hv₀, hxp⟩,
          (hM.add_succ p u u' a huu').mpr ⟨a₁, hpu, ha₁a⟩⟩
      · rintro ⟨p, hp, hpa⟩
        obtain ⟨v₀, hv₀, hxp⟩ := (hM.mul_succ x u u' p huu').mp hp
        obtain ⟨a₁, hpu, ha₁a⟩ := (hM.add_succ p u u' a huu').mp hpa
        obtain ⟨r, hxu, hv₀r⟩ := (add_assoc hM v₀ x u a₁).mp ⟨p, hxp, hpu⟩
        have hux : Add u x r := (add_comm hM x u r).mp hxu
        obtain ⟨v₁, hv₀u, hv₁x⟩ := (add_assoc hM v₀ u x a₁).mpr ⟨r, hux, hv₀r⟩
        exact ⟨v₁, (ih v₁).mpr ⟨v₀, hv₀, hv₀u⟩,
          (hM.add_succ v₁ x x' a hxx').mpr ⟨a₁, hv₁x, ha₁a⟩⟩)
    y
  simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfMul, realize_bfEx,
    realize_bfAnd, realize_bfAdd, fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr,
    Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at h
  exact h w

private lemma mul_comm (x y w : M) : Mul x y w ↔ Mul y x w := by
  let φ : arith.Formula (Fin 2) :=
    all (bfIff (bfMul (fvar 0) (fvar 1) (bvar 0)) (bfMul (fvar 1) (fvar 0) (bvar 0)))
  have h := pa_ind hM 1 φ ![y]
    (fun z hz => by
      simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfMul, fvar, bvar,
        Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
        Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3]
      intro a
      rw [mul_zero_left hM z hz y a, hM.mul_zero y z a hz])
    (fun u u' huu' ih => by
      simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfMul, fvar, bvar,
        Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
        Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at ih ⊢
      intro a
      rw [mul_succ_left hM u u' huu' y a, hM.mul_succ y u u' a huu']
      constructor
      · rintro ⟨v, hv, hva⟩; exact ⟨v, (ih v).mp hv, hva⟩
      · rintro ⟨v, hv, hva⟩; exact ⟨v, (ih v).mpr hv, hva⟩)
    x
  simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfMul, fvar, bvar,
    Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
    Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at h
  exact h w

private lemma mul_downward_right (x y y' w : M) (hyle : Le y' y) (hmul : Mul x y w) :
    ∃ w', Mul x y' w' ∧ Le w' w := by
  let φ : arith.Formula (Fin 2) :=
    all ((bfMul (fvar 1) (fvar 0) (bvar 0)).imp
      (all ((bfLe (bvar 1) (fvar 0)).imp
        (bfEx (bfAnd (bfMul (fvar 1) (bvar 1) (bvar 2)) (bfLe (bvar 2) (bvar 0)))))))
  have h := pa_ind hM 1 φ ![x]
    (fun z hz => by
      simp only [φ, BoundedFormula.Realize, realize_bfMul, realize_bfLe, realize_bfEx,
        realize_bfAnd, fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr,
        Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3]
      intro a ha b hb
      have hbz : b = z := hM.le_antisymm b z hb (hz b)
      subst hbz
      exact ⟨a, ha, hM.le_refl a⟩)
    (fun u u' huu' ih => by
      simp only [φ, BoundedFormula.Realize, realize_bfMul, realize_bfLe, realize_bfEx,
        realize_bfAnd, fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr,
        Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at ih ⊢
      intro a ha b hb
      rcases (le_succ_iff hM huu').mp hb with hbu | rfl
      · obtain ⟨v, hv, hva⟩ := (hM.mul_succ x u u' a huu').mp ha
        obtain ⟨w', hw', hle⟩ := ih v hv b hbu
        exact ⟨w', hw', hM.le_trans w' v a hle (add_le_left hM v x a hva)⟩
      · exact ⟨a, ha, hM.le_refl a⟩)
    y
  simp only [φ, BoundedFormula.Realize, realize_bfMul, realize_bfLe, realize_bfEx,
    realize_bfAnd, fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr,
    Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at h
  exact h w hmul y' hyle

private lemma mul_downward_left (x x' y w : M) (hxle : Le x' x) (hmul : Mul x y w) :
    ∃ w', Mul x' y w' ∧ Le w' w := by
  obtain ⟨w', hw', hle⟩ := mul_downward_right hM y x x' w hxle ((mul_comm hM x y w).mp hmul)
  exact ⟨w', (mul_comm hM y x' w').mp hw', hle⟩

private lemma mul_distrib_right (x y v z w : M) (hxy : Add x y v) :
    Mul v z w ↔ ∃ p q, Mul x z p ∧ Mul y z q ∧ Add p q w := by
  let φ : arith.Formula (Fin 4) :=
    all (bfIff (bfMul (fvar 3) (fvar 0) (bvar 0))
      (bfEx (bfEx (bfAnd (bfMul (fvar 1) (fvar 0) (bvar 1))
        (bfAnd (bfMul (fvar 2) (fvar 0) (bvar 2)) (bfAdd (bvar 1) (bvar 2) (bvar 0)))))))
  have h := pa_ind hM 3 φ ![x, y, v]
    (fun z0 hz0 => by
      simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfEx, realize_bfAnd,
        realize_bfAdd, realize_bfMul, fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr,
        Fin.cons_zero, Fin.cons_one, Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3]
      intro a
      rw [hM.mul_zero v z0 a hz0]
      constructor
      · intro ha; rw [ha]
        exact ⟨z0, z0, (hM.mul_zero x z0 z0 hz0).mpr rfl,
          (hM.mul_zero y z0 z0 hz0).mpr rfl, (hM.add_zero z0 z0 z0 hz0).mpr rfl⟩
      · rintro ⟨p, q, hp, hq, hpq⟩
        rw [(hM.mul_zero x z0 p hz0).mp hp, (hM.mul_zero y z0 q hz0).mp hq] at hpq
        exact (hM.add_zero z0 z0 a hz0).mp hpq)
    (fun u u' huu' ih => by
      simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfEx, realize_bfAnd,
        realize_bfAdd, realize_bfMul, fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr,
        Fin.cons_zero, Fin.cons_one, Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at ih ⊢
      intro a
      rw [hM.mul_succ v u u' a huu']
      constructor
      · rintro ⟨r, hvu, hra⟩
        obtain ⟨p, q, hxp, hyq, hpq⟩ := (ih r).mp hvu
        -- (p + q) + (x + y) = a -> (p + x) + (q + y) = a
        obtain ⟨t₁, hqt₁, hpt₁⟩ := (add_assoc hM p q v a).mp ⟨r, hpq, hra⟩
        -- t₁ = q + v = q + (x + y) = (q + x) + y = (x + q) + y = x + (q + y)
        obtain ⟨t₂, hqx, ht₂y⟩ := (add_assoc hM q x y t₁).mpr ⟨v, hxy, hqt₁⟩
        have hxq : Add x q t₂ := (add_comm hM q x t₂).mp hqx
        obtain ⟨q', hqy, hxq'⟩ := (add_assoc hM x q y t₁).mp ⟨t₂, hxq, ht₂y⟩
        obtain ⟨p', hpx, hp'q'⟩ := (add_assoc hM p x q' a).mpr ⟨t₁, hxq', hpt₁⟩
        exact ⟨p', q',
          (hM.mul_succ x u u' p' huu').mpr ⟨p, hxp, hpx⟩,
          (hM.mul_succ y u u' q' huu').mpr ⟨q, hyq, hqy⟩,
          hp'q'⟩
      · rintro ⟨p', q', hxp', hyq', hp'q'⟩
        obtain ⟨p, hxp, hpx⟩ := (hM.mul_succ x u u' p' huu').mp hxp'
        obtain ⟨q, hyq, hqy⟩ := (hM.mul_succ y u u' q' huu').mp hyq'
        -- (p + x) + (q + y) = a -> (p + q) + (x + y) = a
        obtain ⟨t₁, hxq', hpt₁⟩ := (add_assoc hM p x q' a).mp ⟨p', hpx, hp'q'⟩
        obtain ⟨t₂, hxq, ht₂y⟩ := (add_assoc hM x q y t₁).mpr ⟨q', hqy, hxq'⟩
        have hqx : Add q x t₂ := (add_comm hM x q t₂).mp hxq
        obtain ⟨v', hxy', hqv'⟩ := (add_assoc hM q x y t₁).mp ⟨t₂, hqx, ht₂y⟩
        have hv' : v' = v := add_unique hM x y v' v hxy' hxy
        rw [hv'] at hqv'
        obtain ⟨r, hpq, hrv⟩ := (add_assoc hM p q v a).mpr ⟨t₁, hqv', hpt₁⟩
        exact ⟨r, (ih r).mpr ⟨p, q, hxp, hyq, hpq⟩, hrv⟩)
    z
  simp only [φ, BoundedFormula.Realize, realize_bfIff, realize_bfEx, realize_bfAnd,
    realize_bfAdd, realize_bfMul, fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr,
    Fin.cons_zero, Fin.cons_one, Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at h
  exact h w

private lemma mul_one_right {z0 o : M} (hz0 : IsZero z0) (ho : IsSucc z0 o) (x w : M) :
    Mul x o w ↔ w = x := by
  rw [hM.mul_succ x z0 o w ho]
  constructor
  · rintro ⟨v, hv, hvx⟩
    rw [(hM.mul_zero x z0 v hz0).mp hv] at hvx
    exact (add_zero_left hM z0 hz0 x w).mp hvx
  · rintro rfl
    exact ⟨z0, (hM.mul_zero w z0 z0 hz0).mpr rfl, (add_zero_left hM z0 hz0 w w).mpr rfl⟩

/-- Standard natural numbers embedded into an infinite model of `PA^top`. -/
private lemma exists_std [Infinite M] :
    ∃ std : ℕ → M, IsZero (std 0) ∧ ∀ n : ℕ, IsSucc (std n) (std (n + 1)) := by
  classical
  obtain ⟨z0, hz0⟩ := hM.exists_zero
  obtain ⟨topM, htopM⟩ := hM.exists_top
  let nextM : M → M := fun x =>
    if h : ∃ y, IsSucc x y then Classical.choose h else x
  let std : ℕ → M := Nat.rec z0 (fun _ prev => nextM prev)
  have hstep : ∀ n : ℕ, IsSucc (std n) (std (n + 1)) := by
    intro n
    have hnot : std n ≠ topM := by
      intro hnt
      have hcov : ∀ m : ℕ, (∀ i < m, IsSucc (std i) (std (i + 1))) →
          ∀ y : M, Le y (std m) → ∃ i : Fin (m + 1), y = std i.val := by
        intro m
        induction m with
        | zero =>
          intro _ y hy
          exact ⟨0, hM.le_antisymm y z0 hy (hz0 y)⟩
        | succ k ih =>
          intro hk y hy
          have hs : IsSucc (std k) (std (k + 1)) := hk k (Nat.lt_succ_self k)
          rcases (le_succ_iff hM hs).mp hy with hle | rfl
          · obtain ⟨i, hi⟩ := ih (fun i hi' => hk i (Nat.lt_succ_of_lt hi')) y hle
            exact ⟨i.castSucc, hi⟩
          · exact ⟨Fin.last (k + 1), rfl⟩
      -- Prove by strong induction on n that no m <= n has std m = topM
      have hno : ∀ m : ℕ, (∀ i < m, IsSucc (std i) (std (i + 1))) → std m ≠ topM := by
        intro m hm hmt
        have hsurj : Function.Surjective (fun i : Fin (m + 1) => std i.val) := by
          intro y
          obtain ⟨i, hi⟩ := hcov m hm y (hmt.symm ▸ htopM y)
          exact ⟨i, hi.symm⟩
        haveI : Finite M := Finite.of_surjective _ hsurj
        exact not_finite M
      -- Induct on n to get all steps up to n
      have hall : ∀ k : ℕ, (∀ i < k, IsSucc (std i) (std (i + 1))) ∧ std k ≠ topM := by
        intro k
        induction k with
        | zero =>
          refine ⟨fun i hi => absurd hi (Nat.not_lt_zero i), hno 0 (fun i hi => absurd hi (Nat.not_lt_zero i))⟩
        | succ k ih =>
          have hex : ∃ y, IsSucc (std k) y :=
            hM.exists_succ (std k) ⟨topM, fun h => ih.2 (hM.le_antisymm _ _ (htopM _) h)⟩
          have hks : IsSucc (std k) (std (k + 1)) := by
            change IsSucc (std k) (nextM (std k))
            simp only [nextM, dif_pos hex]
            exact Classical.choose_spec hex
          have hpre : ∀ i < k + 1, IsSucc (std i) (std (i + 1)) := by
            intro i hi
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact ih.1 i hlt
            · exact hks
          exact ⟨hpre, hno (k + 1) hpre⟩
      exact (hall n).2 hnt
    have hex : ∃ y, IsSucc (std n) y :=
      hM.exists_succ (std n) ⟨topM, fun h => hnot (hM.le_antisymm _ _ (htopM _) h)⟩
    change IsSucc (std n) (nextM (std n))
    simp only [nextM, dif_pos hex]
    exact Classical.choose_spec hex
  exact ⟨std, hz0, hstep⟩

private lemma std_add {std : ℕ → M} (hz0 : IsZero (std 0))
    (hstep : ∀ n, IsSucc (std n) (std (n + 1))) (a b : ℕ) :
    Add (std a) (std b) (std (a + b)) := by
  induction b with
  | zero => exact (hM.add_zero (std a) (std 0) (std a) hz0).mpr rfl
  | succ b ih =>
    exact (hM.add_succ (std a) (std b) (std (b + 1)) (std (a + (b + 1))) (hstep b)).mpr
      ⟨std (a + b), ih, hstep (a + b)⟩

private lemma std_mul {std : ℕ → M} (hz0 : IsZero (std 0))
    (hstep : ∀ n, IsSucc (std n) (std (n + 1))) (a b : ℕ) :
    Mul (std a) (std b) (std (a * b)) := by
  induction b with
  | zero => exact (hM.mul_zero (std a) (std 0) (std 0) hz0).mpr rfl
  | succ b ih =>
    rw [Nat.mul_succ]
    exact (hM.mul_succ (std a) (std b) (std (b + 1)) (std (a * b + a)) (hstep b)).mpr
      ⟨std (a * b), ih, std_add hM hz0 hstep (a * b) a⟩

private lemma std_le {std : ℕ → M} (hstep : ∀ n, IsSucc (std n) (std (n + 1)))
    {a b : ℕ} (hab : a ≤ b) : Le (std a) (std b) := by
  induction hab with
  | refl => exact hM.le_refl _
  | step _ ih => exact hM.le_trans _ _ _ ih (hstep _).2.1

/-- Existence of a base `H = S(s)` in an infinite model of `PA^top` with
`4 ≤ s`, `s^2 ≤ top_M`, and `H^2` overflowing `top_M`. -/
private lemma exists_base_H [Infinite M] :
    ∃ (std : ℕ → M) (s H s2 : M),
      IsZero (std 0) ∧ (∀ n, IsSucc (std n) (std (n + 1))) ∧
      IsSucc s H ∧ Le (std 4) s ∧ Mul s s s2 ∧ ¬ ∃ h2 : M, Mul H H h2 := by
  obtain ⟨std, hz0, hstep⟩ := exists_std hM
  obtain ⟨topM, htopM⟩ := hM.exists_top
  -- First show `topM * topM` does not exist in `M`
  have hno_top : ¬ ∃ w : M, Mul topM topM w := by
    rintro ⟨w, hw⟩
    have h2le : Le (std 2) topM := htopM (std 2)
    obtain ⟨w₂, hw₂, _⟩ := mul_downward_right hM topM topM (std 2) w h2le hw
    obtain ⟨w₁, hw₁, hw₁₂⟩ := (hM.mul_succ topM (std 1) (std 2) w₂ (hstep 1)).mp hw₂
    have hw₁eq : w₁ = topM := (mul_one_right hM hz0 (hstep 0) topM w₁).mp hw₁
    rw [hw₁eq] at hw₁₂
    -- Add topM topM w₂ implies Add topM 1 w' which implies IsSucc topM w', impossible!
    have h1le : Le (std 1) topM := htopM (std 1)
    obtain ⟨w', hw', _⟩ := add_downward_right hM topM topM (std 1) w₂ h1le hw₁₂
    obtain ⟨v, hv, hvw'⟩ := (hM.add_succ topM (std 0) (std 1) w' (hstep 0)).mp hw'
    have hveq : v = topM := (hM.add_zero topM (std 0) v hz0).mp hv
    rw [hveq] at hvw'
    exact isSucc_not_le hM hvw' (htopM w')
  -- By contrapositive of `PA^top` induction on `φ(x) := ∃ w, Mul x x w`, find `s` with `IsSucc s H`
  -- where `∃ w, Mul s s w` and `¬ ∃ w, Mul H H w`.
  have hex_s : ∃ s H : M, IsSucc s H ∧ (∃ w, Mul s s w) ∧ ¬ (∃ w, Mul H H w) := by
    by_contra hnone
    push_neg at hnone
    let φ : arith.Formula (Fin 1) := bfEx (bfMul (fvar 0) (fvar 0) (bvar 0))
    have hall := pa_ind hM 0 φ Fin.elim0
      (fun z hz => by
        simp only [φ, realize_bfEx, realize_bfMul, fvar, bvar, Term.realize,
          Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3]
        exact ⟨z, (hM.mul_zero z z z hz).mpr rfl⟩)
      (fun x y hxy hx => by
        simp only [φ, realize_bfEx, realize_bfMul, fvar, bvar, Term.realize,
          Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at hx ⊢
        exact hnone x y hxy hx)
      topM
    simp only [φ, realize_bfEx, realize_bfMul, fvar, bvar, Term.realize,
      Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at hall
    exact hno_top hall
  obtain ⟨s, H, hsH, ⟨s2, hs2⟩, hnoH⟩ := hex_s
  have h4s : Le (std 4) s := by
    by_contra hlt
    have hs4 : Le s (std 4) := le_of_not_le hM hlt
    have hne : s ≠ std 4 := fun heq => hlt (heq ▸ hM.le_refl _)
    have hH4 : Le H (std 4) := (succ_le_iff hM hsH).mpr ⟨hs4, hne.symm⟩
    have h16 : Mul (std 4) (std 4) (std 16) := std_mul hM hz0 hstep 4 4
    obtain ⟨w₁, hw₁, _⟩ := mul_downward_left hM (std 4) H (std 4) (std 16) hH4 h16
    obtain ⟨w₂, hw₂, _⟩ := mul_downward_right hM H (std 4) H w₁ hH4 hw₁
    exact hnoH ⟨w₂, hw₂⟩
  exact ⟨std, s, H, s2, hz0, hstep, hsH, h4s, hs2, hnoH⟩

/-- Every element of `M` admits a unique Euclidean division `p = q * H + r` with `q, r ≤ s`. -/
private lemma divModH_exists {s H s2 : M} (hsH : IsSucc s H)
    (hnoH : ¬ ∃ h2 : M, Mul H H h2) (p : M) :
    ∃ q r m : M, Le q s ∧ Le r s ∧ Mul q H m ∧ Add m r p := by
  let φ : arith.Formula (Fin 3) :=
    bfEx (bfEx (bfEx
      (bfAnd (bfLe (bvar 0) (fvar 1))
        (bfAnd (bfLe (bvar 1) (fvar 1))
          (bfAnd (bfMul (bvar 0) (fvar 2) (bvar 2))
            (bfAdd (bvar 2) (bvar 1) (fvar 0)))))))
  have h := pa_ind hM 2 φ ![s, H]
    (fun z hz => by
      simp only [φ, realize_bfEx, realize_bfAnd, realize_bfLe, realize_bfMul, realize_bfAdd,
        fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3]
      exact ⟨z, z, z, hz s, hz s, (mul_zero_left hM z hz H z).mpr rfl,
        (hM.add_zero z z z hz).mpr rfl⟩)
    (fun u u' huu' ih => by
      simp only [φ, realize_bfEx, realize_bfAnd, realize_bfLe, realize_bfMul, realize_bfAdd,
        fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at ih ⊢
      obtain ⟨q, r, m, hqs, hrs, hqHm, hmru⟩ := ih
      by_cases hr : r = s
      · rw [hr] at hmru
        -- u = q * H + s, so u' = q * H + H = (q + 1) * H
        have hmu' : Add m H u' := (hM.add_succ m s H u' hsH).mpr ⟨u, hmru, huu'⟩
        have hqne : q ≠ s := by
          intro hqeq
          rw [hqeq] at hqHm
          -- Then u' = s * H + H = H * H, contradicting hnoH!
          have hHH : Mul H H u' := (mul_succ_left hM s H hsH H u').mpr ⟨m, hqHm, hmu'⟩
          exact hnoH ⟨u', hHH⟩
        have hqlt : ∃ y, ¬ Le y q := ⟨s, fun hsq => hqne (hM.le_antisymm q s hqs hsq)⟩
        obtain ⟨q', hqq'⟩ := hM.exists_succ q hqlt
        have hq's : Le q' s := (succ_le_iff hM hqq').mpr ⟨hqs, Ne.symm hqne⟩
        have hq'Hu' : Mul q' H u' := (mul_succ_left hM q q' hqq' H u').mpr ⟨m, hqHm, hmu'⟩
        obtain ⟨z0, hz0⟩ := hM.exists_zero
        exact ⟨q', z0, u', hq's, hz0 s, hq'Hu', (hM.add_zero u' z0 u' hz0).mpr rfl⟩
      · have hrlt : ∃ y, ¬ Le y r := ⟨s, fun hsr => hr (hM.le_antisymm r s hrs hsr)⟩
        obtain ⟨r', hrr'⟩ := hM.exists_succ r hrlt
        have hr's : Le r' s := (succ_le_iff hM hrr').mpr ⟨hrs, Ne.symm hr⟩
        exact ⟨q, r', m, hqs, hr's, hqHm, (hM.add_succ m r r' u' hrr').mpr ⟨u, hmru, huu'⟩⟩)
    p
  simp only [φ, realize_bfEx, realize_bfAnd, realize_bfLe, realize_bfMul, realize_bfAdd,
    fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, snoc0, snoc10, snoc11, snoc20, snoc21, snoc22, cons1_1, cons2_1, cons2_2, cons3_1, cons3_2, cons3_3] at h
  exact h

private lemma divModH_unique {s H : M} (hsH : IsSucc s H)
    {p q₁ r₁ m₁ q₂ r₂ m₂ : M}
    (hr₁ : Le r₁ s) (hr₂ : Le r₂ s)
    (hm₁ : Mul q₁ H m₁) (ha₁ : Add m₁ r₁ p)
    (hm₂ : Mul q₂ H m₂) (ha₂ : Add m₂ r₂ p) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hle_imp : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : M, Le b₁ s → Mul a₁ H c₁ → Add c₁ b₁ p →
      Mul a₂ H c₂ → Add c₂ b₂ p → Le a₁ a₂ → a₁ = a₂ := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ hb₁ hc₁ hadd₁ hc₂ hadd₂ ha12
    by_contra hne
    obtain ⟨a₁', ha₁'⟩ := hM.exists_succ a₁ ⟨a₂, fun h => hne (hM.le_antisymm a₁ a₂ ha12 h)⟩
    have ha₁'2 : Le a₁' a₂ := (succ_le_iff hM ha₁').mpr ⟨ha12, Ne.symm hne⟩
    obtain ⟨c', hc', hc'le⟩ := mul_downward_left hM a₂ a₁' H c₂ ha₁'2 hc₂
    obtain ⟨c₁', hc₁', hc₁'H⟩ := (mul_succ_left hM a₁ a₁' ha₁' H c').mp hc'
    have hceq : c₁' = c₁ := mul_unique hM a₁ H c₁' c₁ hc₁' hc₁
    rw [hceq] at hc₁'H
    have hc'p : Le c' p := hM.le_trans c' c₂ p hc'le (add_le_left hM c₂ b₂ p hadd₂)
    have hHb₁ : Le H b₁ := (add_mono_right hM c₁ H b₁ c' p hc₁'H hadd₁).mpr hc'p
    exact isSucc_not_le hM hsH (hM.le_trans H b₁ s hHb₁ hb₁)
  have hq : q₁ = q₂ := by
    rcases hM.le_total q₁ q₂ with h12 | h21
    · exact hle_imp q₁ r₁ m₁ q₂ r₂ m₂ hr₁ hm₁ ha₁ hm₂ ha₂ h12
    · exact (hle_imp q₂ r₂ m₂ q₁ r₁ m₁ hr₂ hm₂ ha₂ hm₁ ha₁ h21).symm
  subst hq
  have hm : m₁ = m₂ := mul_unique hM q₁ H m₁ m₂ hm₁ hm₂
  subst hm
  exact ⟨rfl, add_cancel_left hM m₁ r₁ r₂ p ha₁ ha₂⟩

end PAArith

-- ============================================================================
-- Section 3: Base-H digit arithmetic, normalized list model K, and IsIDelta0
-- ============================================================================

section BaseHModel

/-- Bundled base-`H` context extracted from an infinite model `M` of `PA^top`. -/
private structure BaseCtx (M : Type) [arith.Structure M] where
  hM : IsPATop M
  std : ℕ → M
  s : M
  H : M
  s2 : M
  hz0 : IsZero (std 0)
  hstep : ∀ n, IsSucc (std n) (std (n + 1))
  hsH : IsSucc s H
  h4s : Le (std 4) s
  hs2 : Mul s s s2
  hnoH : ¬ ∃ h2 : M, Mul H H h2

variable {M : Type} [arith.Structure M] (C : BaseCtx M)

private abbrev D (C : BaseCtx M) : Type := { x : M // Le x C.s }

private def dZero : D C := ⟨C.std 0, C.hz0 C.s⟩
private def dOne : D C := ⟨C.std 1, C.hM.le_trans _ _ _ (std_le C.hM C.hstep (by omega : 1 ≤ 4)) C.h4s⟩
private def dTop : D C := ⟨C.s, C.hM.le_refl C.s⟩

private lemma dZero_ne_dTop : dZero C ≠ dTop C := by
  intro h
  have h1 : C.std 0 = C.s := congrArg Subtype.val h
  have h40 : Le (C.std 4) (C.std 0) := h1 ▸ C.h4s
  have h01 : IsSucc (C.std 0) (C.std 1) := C.hstep 0
  have h14 : Le (C.std 1) (C.std 4) := std_le C.hM C.hstep (by omega : 1 ≤ 4)
  exact isSucc_not_le C.hM h01 (C.hM.le_trans _ _ _ h14 h40)

private lemma mul_exists_of_le_s {a b : M} (ha : Le a C.s) (hb : Le b C.s) :
    ∃ p : M, Mul a b p ∧ Le p C.s2 := by
  obtain ⟨w₁, hw₁, hle₁⟩ := mul_downward_left C.hM C.s a C.s C.s2 ha C.hs2
  obtain ⟨w₂, hw₂, hle₂⟩ := mul_downward_right C.hM a C.s b w₁ hb hw₁
  exact ⟨w₂, hw₂, C.hM.le_trans w₂ w₁ C.s2 hle₂ hle₁⟩

private lemma s_mul_4_exists : ∃ w : M, Mul C.s (C.std 4) w ∧ Le w C.s2 :=
  mul_exists_of_le_s C (C.hM.le_refl C.s) C.h4s

private lemma s_add_s_exists : ∃ w : M, Add C.s C.s w ∧ Le w C.s2 := by
  obtain ⟨w4, hw4, h4le⟩ := s_mul_4_exists C
  obtain ⟨w2, hw2, h2le⟩ := mul_downward_right C.hM C.s (C.std 4) (C.std 2) w4
    (std_le C.hM C.hstep (by omega)) hw4
  obtain ⟨w1, hw1, hadd⟩ := (C.hM.mul_succ C.s (C.std 1) (C.std 2) w2 (C.hstep 1)).mp hw2
  have hw1eq : w1 = C.s := (mul_one_right C.hM C.hz0 (C.hstep 0) C.s w1).mp hw1
  rw [hw1eq] at hadd
  exact ⟨w2, hadd, C.hM.le_trans _ _ _ h2le h4le⟩

private lemma s_mul_3_exists : ∃ w2 w3 : M, Add C.s C.s w2 ∧ Add w2 C.s w3 ∧ Le w3 C.s2 := by
  obtain ⟨w4, hw4, h4le⟩ := s_mul_4_exists C
  obtain ⟨w3, hw3, h3le⟩ := mul_downward_right C.hM C.s (C.std 4) (C.std 3) w4
    (std_le C.hM C.hstep (by omega)) hw4
  obtain ⟨w2, hw2, h23⟩ := (C.hM.mul_succ C.s (C.std 2) (C.std 3) w3 (C.hstep 2)).mp hw3
  obtain ⟨w1, hw1, h12⟩ := (C.hM.mul_succ C.s (C.std 1) (C.std 2) w2 (C.hstep 1)).mp hw2
  have hw1eq : w1 = C.s := (mul_one_right C.hM C.hz0 (C.hstep 0) C.s w1).mp hw1
  rw [hw1eq] at h12
  exact ⟨w2, w3, h12, h23, C.hM.le_trans _ _ _ h3le h4le⟩

private lemma s_mul_4_sum_exists :
    ∃ w2 w3 w4 : M, Add C.s C.s w2 ∧ Add w2 C.s w3 ∧ Add w3 C.s w4 ∧ Le w4 C.s2 := by
  obtain ⟨w4, hw4, h4le⟩ := s_mul_4_exists C
  obtain ⟨w3, hw3, h34⟩ := (C.hM.mul_succ C.s (C.std 3) (C.std 4) w4 (C.hstep 3)).mp hw4
  obtain ⟨w2, hw2, h23⟩ := (C.hM.mul_succ C.s (C.std 2) (C.std 3) w3 (C.hstep 2)).mp hw3
  obtain ⟨w1, hw1, h12⟩ := (C.hM.mul_succ C.s (C.std 1) (C.std 2) w2 (C.hstep 1)).mp hw2
  have hw1eq : w1 = C.s := (mul_one_right C.hM C.hz0 (C.hstep 0) C.s w1).mp hw1
  rw [hw1eq] at h12
  exact ⟨w2, w3, w4, h12, h23, h34, h4le⟩

/-- Any sum of up to 4 elements `≤ s` exists in `M`. -/
private lemma add2_exists {a b : M} (ha : Le a C.s) (hb : Le b C.s) :
    ∃ w : M, Add a b w ∧ Le w C.s2 := by
  obtain ⟨w2, hw2, h2le⟩ := s_add_s_exists C
  obtain ⟨w₁, hw₁, h1le⟩ := add_downward_left C.hM C.s a C.s w2 ha hw2
  obtain ⟨w, hw, hle⟩ := add_downward_right C.hM a C.s b w₁ hb hw₁
  exact ⟨w, hw, C.hM.le_trans _ _ _ hle (C.hM.le_trans _ _ _ h1le h2le)⟩

private lemma add3_exists {a b c : M} (ha : Le a C.s) (hb : Le b C.s) (hc : Le c C.s) :
    ∃ w1 w2 : M, Add a b w1 ∧ Add w1 c w2 ∧ Le w2 C.s2 := by
  obtain ⟨s2a, s3a, hs2a, hs3a, h3le⟩ := s_mul_3_exists C
  obtain ⟨t1, ht1, h1le⟩ := add_downward_left C.hM C.s a C.s s2a ha hs2a
  obtain ⟨w1, hw1, hw1le⟩ := add_downward_right C.hM a C.s b t1 hb ht1
  have hw1s2 : Le w1 s2a := C.hM.le_trans _ _ _ hw1le h1le
  obtain ⟨t2, ht2, h2le⟩ := add_downward_left C.hM s2a w1 C.s s3a hw1s2 hs3a
  obtain ⟨w2, hw2, hw2le⟩ := add_downward_right C.hM w1 C.s c t2 hc ht2
  exact ⟨w1, w2, hw1, hw2, C.hM.le_trans _ _ _ hw2le (C.hM.le_trans _ _ _ h2le h3le)⟩

private lemma add4_exists {a b c d : M}
    (ha : Le a C.s) (hb : Le b C.s) (hc : Le c C.s) (hd : Le d C.s) :
    ∃ w1 w2 w3 : M, Add a b w1 ∧ Add w1 c w2 ∧ Add w2 d w3 ∧ Le w3 C.s2 := by
  obtain ⟨s2a, s3a, s4a, hs2a, hs3a, hs4a, h4le⟩ := s_mul_4_sum_exists C
  obtain ⟨t1, ht1, h1le⟩ := add_downward_left C.hM C.s a C.s s2a ha hs2a
  obtain ⟨w1, hw1, hw1le⟩ := add_downward_right C.hM a C.s b t1 hb ht1
  have hw1s2 : Le w1 s2a := C.hM.le_trans _ _ _ hw1le h1le
  obtain ⟨t2, ht2, h2le⟩ := add_downward_left C.hM s2a w1 C.s s3a hw1s2 hs3a
  obtain ⟨w2, hw2, hw2le⟩ := add_downward_right C.hM w1 C.s c t2 hc ht2
  have hw2s3 : Le w2 s3a := C.hM.le_trans _ _ _ hw2le h2le
  obtain ⟨t3, ht3, h3le⟩ := add_downward_left C.hM s3a w2 C.s s4a hw2s3 hs4a
  obtain ⟨w3, hw3, hw3le⟩ := add_downward_right C.hM w2 C.s d t3 hd ht3
  exact ⟨w1, w2, w3, hw1, hw2, hw3, C.hM.le_trans _ _ _ hw3le (C.hM.le_trans _ _ _ h3le h4le)⟩

/-- Helper: `Add x (std 1) y ↔ IsSucc x y`. -/
private lemma add_one_iff_isSucc {x y : M} : Add x (C.std 1) y ↔ IsSucc x y := by
  rw [C.hM.add_succ x (C.std 0) (C.std 1) y (C.hstep 0)]
  constructor
  · rintro ⟨v, hv, hvy⟩
    rw [(C.hM.add_zero x (C.std 0) v C.hz0).mp hv] at hvy
    exact hvy
  · intro hxy
    exact ⟨x, (C.hM.add_zero x (C.std 0) x C.hz0).mpr rfl, hxy⟩

private lemma add_zero_iff {x y : M} : Add x (C.std 0) y ↔ y = x :=
  C.hM.add_zero x (C.std 0) y C.hz0

private noncomputable def bVal (b : Bool) : M := if b then C.std 1 else C.std 0

private lemma bVal_le_s (b : Bool) : Le (bVal C b) C.s := by
  cases b
  · exact C.hz0 C.s
  · exact (dOne C).2

private lemma two_mul_H_exists : ∃ h2 : M, Add C.H C.H h2 ∧ Mul (C.std 2) C.H h2 := by
  -- 2 * H = 2 * s + 2 <= 3 * s <= s^2
  obtain ⟨w2, w3, hs2a, hs3a, _⟩ := s_mul_3_exists C
  have h2le : Le (C.std 2) C.s := C.hM.le_trans _ _ _ (std_le C.hM C.hstep (by omega : 2 ≤ 4)) C.h4s
  obtain ⟨h2, hh2, _⟩ := add_downward_right C.hM w2 C.s (C.std 2) w3 h2le hs3a
  -- w2 + 2 = (s + s) + 2 = (s + 1) + (s + 1) = H + H
  obtain ⟨v1, hv1, hv12⟩ := (C.hM.add_succ w2 (C.std 1) (C.std 2) h2 (C.hstep 1)).mp hh2
  obtain ⟨v0, hv0, hv01⟩ := (C.hM.add_succ w2 (C.std 0) (C.std 1) v1 (C.hstep 0)).mp hv1
  have hv0eq : v0 = w2 := (add_zero_iff C).mp hv0
  rw [hv0eq] at hv01
  have hsH1 : Add C.s C.H v1 := (C.hM.add_succ C.s C.s C.H v1 C.hsH).mpr ⟨w2, hs2a, hv01⟩
  have hHH : Add C.H C.H h2 := (add_succ_left C.hM C.s C.H C.hsH C.H h2).mpr ⟨v1, hsH1, hv12⟩
  have h1H : Mul (C.std 1) C.H C.H := (mul_comm C.hM C.H (C.std 1) C.H).mp
    ((mul_one_right C.hM C.hz0 (C.hstep 0) C.H C.H).mpr rfl)
  have h2H : Mul (C.std 2) C.H h2 :=
    (mul_succ_left C.hM (C.std 1) (C.std 2) (C.hstep 1) C.H h2).mpr ⟨C.H, h1H, hHH⟩
  exact ⟨h2, hHH, h2H⟩

/-- Euclidean division by `H` as a function `M → D × D`. -/
private noncomputable def divModH (p : M) : D C × D C :=
  let hex := divModH_exists C.hM (s2 := C.s2) C.hsH C.hnoH p
  let q := Classical.choose hex
  let hq := Classical.choose_spec hex
  let r := Classical.choose hq
  let hr := Classical.choose_spec hq
  let hm := Classical.choose_spec hr
  (⟨q, hm.1⟩, ⟨r, hm.2.1⟩)

private lemma divModH_spec (p : M) :
    ∃ m : M, Mul (divModH C p).1.1 C.H m ∧ Add m (divModH C p).2.1 p := by
  unfold divModH
  dsimp only
  let hex := divModH_exists C.hM (s2 := C.s2) C.hsH C.hnoH p
  let hq := Classical.choose_spec hex
  let hr := Classical.choose_spec hq
  exact ⟨Classical.choose hr, (Classical.choose_spec hr).2.2.1, (Classical.choose_spec hr).2.2.2⟩

private lemma divModH_eq {p : M} {q r : D C} {m : M}
    (hm : Mul q.1 C.H m) (ha : Add m r.1 p) : divModH C p = (q, r) := by
  obtain ⟨m₀, hm₀, ha₀⟩ := divModH_spec C p
  have ⟨hq, hr⟩ := divModH_unique C.hM C.hsH (divModH C p).2.2 r.2 hm₀ ha₀ hm ha
  ext <;> assumption

private lemma divModH_lt_H {p : M} (hp : Le p C.s) : divModH C p = (dZero C, ⟨p, hp⟩) :=
  divModH_eq C (q := dZero C) (r := ⟨p, hp⟩) (m := C.std 0)
    ((mul_zero_left C.hM (C.std 0) C.hz0 C.H (C.std 0)).mpr rfl)
    ((add_zero_left C.hM (C.std 0) C.hz0 p p).mpr rfl)

private lemma divModH_add_H {p q' : M} {r : D C} (hp : Add C.H r.1 p) :
    divModH C p = (dOne C, r) := by
  have h1H : Mul (dOne C).1 C.H C.H := (mul_comm C.hM C.H (C.std 1) C.H).mp
    ((mul_one_right C.hM C.hz0 (C.hstep 0) C.H C.H).mpr rfl)
  exact divModH_eq C h1H hp

/-- Digit addition with carry: `(a + b + c) = c' * H + r`. -/
private noncomputable def addD (c : Bool) (a b : D C) : D C × Bool :=
  open Classical in
  let hex := add3_exists C a.2 b.2 (bVal_le_s C c)
  let w2 := Classical.choose (Classical.choose_spec hex)
  let qr := divModH C w2
  (qr.2, decide (qr.1.1 = C.std 1))

/-- Characterization of `addD`: `a + b + c = c' * H + r` inside `M`. -/
private lemma addD_spec (c : Bool) (a b : D C) :
    ∃ w1 w2 m : M, Add a.1 b.1 w1 ∧ Add w1 (bVal C c) w2 ∧
      Mul (bVal C (addD C c a b).2) C.H m ∧ Add m (addD C c a b).1.1 w2 := by
  unfold addD
  dsimp only
  generalize_proofs h1 h2
  set w1 := Classical.choose h1
  set w2 := Classical.choose h2
  have hspec := Classical.choose_spec h2
  have hw1 : Add a.1 b.1 w1 := hspec.1
  have hw2 : Add w1 (bVal C c) w2 := hspec.2.1
  obtain ⟨m, hm, hmr⟩ := divModH_spec C w2
  set q := (divModH C w2).1
  set r := (divModH C w2).2
  -- Show q.1 = std 0 or q.1 = std 1 (since w2 <= 2*s + 1 < 2*H)
  have hq01 : q.1 = C.std 0 ∨ q.1 = C.std 1 := by
    by_contra hneither
    push_neg at hneither
    have h2le : Le (C.std 2) q.1 := by
      have h1le : Le (C.std 1) q.1 := (succ_le_iff C.hM (C.hstep 0)).mpr ⟨C.hz0 q.1, hneither.1⟩
      exact (succ_le_iff C.hM (C.hstep 1)).mpr ⟨h1le, hneither.2⟩
    obtain ⟨h2, hHH, h2H⟩ := two_mul_H_exists C
    obtain ⟨m2, hm2, hm2le⟩ := mul_downward_left C.hM q.1 (C.std 2) C.H m h2le hm
    have hm2eq : m2 = h2 := mul_unique C.hM (C.std 2) C.H m2 h2 hm2 h2H
    rw [hm2eq] at hm2le
    have hh2w2 : Le h2 w2 := C.hM.le_trans h2 m w2 hm2le (add_le_left C.hM m r.1 w2 hmr)
    -- Meanwhile w2 <= s + s + 1 = H + s < H + H = h2!
    obtain ⟨ss, hss, _⟩ := s_add_s_exists C
    obtain ⟨t1, ht1, h1le⟩ := add_downward_left C.hM C.s a.1 C.s ss a.2 hss
    obtain ⟨t2, ht2, h2le'⟩ := add_downward_right C.hM a.1 C.s b.1 t1 b.2 ht1
    have hw1eq : w1 = t2 := add_unique C.hM a.1 b.1 w1 t2 hw1 ht2
    have hw1ss : Le w1 ss := rw_le_of_eq hw1eq (C.hM.le_trans _ _ _ h2le' h1le)
    -- Actually simpler: prove H + s exists and w2 <= H + s < H + H
    obtain ⟨Hs, hHs, hHs_lt⟩ : ∃ Hs : M, Add C.H C.s Hs ∧ IsSucc Hs h2 := by
      obtain ⟨u, hu, huH⟩ := (C.hM.add_succ C.H C.s C.H h2 C.hsH).mp hHH
      exact ⟨u, hu, huH⟩
    -- ss + 1 = H + s
    have hss1 : Add ss (C.std 1) Hs := by
      have h1 : Add C.s C.H Hs := (add_comm C.hM C.H C.s Hs).mp hHs
      obtain ⟨u, hu, huHs⟩ := (C.hM.add_succ C.s C.s C.H Hs C.hsH).mp h1
      have hueq : u = ss := add_unique C.hM C.s C.s u ss hu hss
      rw [hueq] at huHs
      exact (add_one_iff_isSucc C).mpr huHs
    have hble1 : Le (bVal C c) (C.std 1) := by cases c <;> [exact C.hz0 _; exact C.hM.le_refl _]
    obtain ⟨v1, hv1, hv1le⟩ := add_downward_left C.hM ss w1 (C.std 1) Hs hw1ss hss1
    obtain ⟨v2, hv2, hv2le⟩ := add_downward_right C.hM w1 (C.std 1) (bVal C c) v1 hble1 hv1
    have hw2eq : w2 = v2 := add_unique C.hM w1 (bVal C c) w2 v2 hw2 hv2
    have hw2Hs : Le w2 Hs := hw2eq ▸ C.hM.le_trans _ _ _ hv2le hv1le
    exact isSucc_not_le C.hM hHs_lt (C.hM.le_trans h2 w2 Hs hh2w2 hw2Hs)
  refine ⟨w1, w2, m, hw1, hw2, ?_, hmr⟩
  rcases hq01 with hq0 | hq1
  · have hne : q.1 ≠ C.std 1 := hq0 ▸ (C.hstep 0).1
    change Mul (bVal C (@decide (q.1 = C.std 1) (Classical.propDecidable _))) C.H m
    simp only [bVal, decide_eq_true_eq, hne, ↓reduceIte]
    rwa [← hq0]
  · change Mul (bVal C (@decide (q.1 = C.std 1) (Classical.propDecidable _))) C.H m
    simp only [bVal, decide_eq_true_eq, hq1, ↓reduceIte]
    rwa [← hq1]
where
  rw_le_of_eq {x y z : M} (h : x = y) (hle : Le y z) : Le x z := h ▸ hle

private lemma addD_eq {c : Bool} {a b r : D C} {c' : Bool} {w1 w2 m : M}
    (hw1 : Add a.1 b.1 w1) (hw2 : Add w1 (bVal C c) w2)
    (hm : Mul (bVal C c') C.H m) (hr : Add m r.1 w2) :
    addD C c a b = (r, c') := by
  obtain ⟨w1₀, w2₀, m₀, hw1₀, hw2₀, hm₀, hr₀⟩ := addD_spec C c a b
  have h1 : w1₀ = w1 := add_unique C.hM a.1 b.1 w1₀ w1 hw1₀ hw1
  rw [h1] at hw2₀
  have h2 : w2₀ = w2 := add_unique C.hM w1 (bVal C c) w2₀ w2 hw2₀ hw2
  rw [h2] at hr₀
  have ⟨hq, hreq⟩ := divModH_unique C.hM C.hsH (addD C c a b).1.2 r.2 hm₀ hr₀ hm hr
  have hc' : (addD C c a b).2 = c' := by
    cases hca : (addD C c a b).2 <;> cases c'
    · rfl
    · simp [bVal, hca] at hq; exact absurd hq (C.hstep 0).1
    · simp [bVal, hca] at hq; exact absurd hq.symm (C.hstep 0).1
    · rfl
  exact Prod.ext (Subtype.ext hreq) hc'

private lemma addD_comm (c : Bool) (a b : D C) : addD C c a b = addD C c b a := by
  obtain ⟨w1, w2, m, hw1, hw2, hm, hr⟩ := addD_spec C c a b
  exact (addD_eq C ((add_comm C.hM a.1 b.1 w1).mp hw1) hw2 hm hr).symm

private lemma addD_zero_right (a : D C) : addD C false a (dZero C) = (a, false) :=
  addD_eq C
    ((add_zero_iff C).mpr rfl)
    ((add_zero_iff C).mpr rfl)
    ((mul_zero_left C.hM (C.std 0) C.hz0 C.H (C.std 0)).mpr rfl)
    ((add_zero_left C.hM (C.std 0) C.hz0 a.1 a.1).mpr rfl)

private lemma addD_zero_left (a : D C) : addD C false (dZero C) a = (a, false) := by
  rw [addD_comm]; exact addD_zero_right C a

private lemma addD_true_zero (a : D C) (ha : a ≠ dTop C) :
    ∃ a' : D C, IsSucc a.1 a'.1 ∧ addD C true a (dZero C) = (a', false) := by
  have hne : a.1 ≠ C.s := fun h => ha (Subtype.ext h)
  obtain ⟨a', ha'⟩ := C.hM.exists_succ a.1 ⟨C.s, fun h => hne (C.hM.le_antisymm _ _ a.2 h)⟩
  have ha's : Le a' C.s := (succ_le_iff C.hM ha').mpr ⟨a.2, Ne.symm hne⟩
  refine ⟨⟨a', ha's⟩, ha', addD_eq C ((add_zero_iff C).mpr rfl)
    ((add_one_iff_isSucc C).mpr ha')
    ((mul_zero_left C.hM (C.std 0) C.hz0 C.H (C.std 0)).mpr rfl)
    ((add_zero_left C.hM (C.std 0) C.hz0 a' a').mpr rfl)⟩

private lemma addD_true_top_zero : addD C true (dTop C) (dZero C) = (dZero C, true) := by
  have h1H : Mul (C.std 1) C.H C.H := (mul_comm C.hM C.H (C.std 1) C.H).mp
    ((mul_one_right C.hM C.hz0 (C.hstep 0) C.H C.H).mpr rfl)
  exact addD_eq C ((add_zero_iff C).mpr rfl) ((add_one_iff_isSucc C).mpr C.hsH)
    h1H ((add_zero_iff C).mpr rfl)

/-- Digit successor on `D`: returns `(next_digit, overflow_carry)`. -/
private noncomputable def succD (a : D C) : D C × Bool := addD C true a (dZero C)

/-- `addD false a (S b) = addD true a b`. -/
private lemma addD_succ_right (a b b' : D C) (hb : IsSucc b.1 b'.1) :
    addD C false a b' = addD C true a b := by
  obtain ⟨w1, w2, m, hw1, hw2, hm, hr⟩ := addD_spec C true a b
  have hsucc : IsSucc w1 w2 := (add_one_iff_isSucc C).mp hw2
  have hab' : Add a.1 b'.1 w2 := (C.hM.add_succ a.1 b.1 b'.1 w2 hb).mpr ⟨w1, hw1, hsucc⟩
  exact addD_eq C hab' ((add_zero_iff C).mpr rfl) hm hr

/-- `addD true a b'` when `b < s`: `succ` of `addD true a b` with carry propagation. -/
private lemma addD_true_eq_succ_addD (a b : D C) :
    let (r, c1) := addD C false a b
    let (r', c2) := succD C r
    addD C true a b = (r', c1 || c2) := by
  obtain ⟨w1, w2, m, hw1, hw2, hm, hr⟩ := addD_spec C false a b
  have hw2eq : w2 = w1 := (add_zero_iff C).mp hw2
  rw [hw2eq] at hr
  set r := (addD C false a b).1
  set c1 := (addD C false a b).2
  by_cases hrt : r = dTop C
  · have hsucc_r : succD C r = (dZero C, true) := hrt ▸ addD_true_top_zero C
    dsimp only
    rw [hsucc_r]
    -- Show c1 = false (otherwise w1 = H + s = 2s + 1 > 2s >= a + b, impossible!)
    have hc1 : c1 = false := by
      cases hc : c1
      · rfl
      · exfalso
        have hm1 : m = C.H := by
          have h1H : Mul (C.std 1) C.H C.H := (mul_comm C.hM C.H (C.std 1) C.H).mp
            ((mul_one_right C.hM C.hz0 (C.hstep 0) C.H C.H).mpr rfl)
          exact mul_unique C.hM (C.std 1) C.H m C.H (by simpa [bVal, hc] using hm) h1H
        rw [hm1, hrt] at hr
        -- hr : Add H s w1; meanwhile a + b <= s + s < H + s = w1!
        obtain ⟨ss, hss, _⟩ := s_add_s_exists C
        obtain ⟨t1, ht1, h1le⟩ := add_downward_left C.hM C.s a.1 C.s ss a.2 hss
        obtain ⟨t2, ht2, h2le⟩ := add_downward_right C.hM a.1 C.s b.1 t1 b.2 ht1
        have hw1eq : w1 = t2 := add_unique C.hM a.1 b.1 w1 t2 hw1 ht2
        have hw1ss : Le w1 ss := hw1eq ▸ C.hM.le_trans _ _ _ h2le h1le
        obtain ⟨v, hv, hvw1⟩ := (add_succ_left C.hM C.s C.H C.hsH C.s w1).mp hr
        have hveq : v = ss := add_unique C.hM C.s C.s v ss hv hss
        rw [hveq] at hvw1
        exact isSucc_not_le C.hM hvw1 hw1ss
    have hm0 : m = C.std 0 := (mul_zero_left C.hM (C.std 0) C.hz0 C.H m).mp
      (by simpa [bVal, hc1] using hm)
    rw [hm0] at hr
    have hw1r : w1 = r.1 := (add_zero_left C.hM (C.std 0) C.hz0 r.1 w1).mp hr
    rw [hrt] at hw1r
    -- So w1 = s, hence w1 + 1 = H = 1 * H + 0
    have h1H : Mul (C.std 1) C.H C.H := (mul_comm C.hM C.H (C.std 1) C.H).mp
      ((mul_one_right C.hM C.hz0 (C.hstep 0) C.H C.H).mpr rfl)
    have hres := addD_eq C (c := true) (a := a) (b := b) (r := dZero C) (c' := true)
      hw1 (hw1r.symm ▸ (add_one_iff_isSucc C).mpr C.hsH) h1H ((add_zero_iff C).mpr rfl)
    simpa [hc1] using hres
  · obtain ⟨r', hrr', hsucc_r⟩ := addD_true_zero C r hrt
    dsimp only
    change addD C true a b = ((succD C r).1, c1 || (succD C r).2)
    rw [show succD C r = (r', false) from hsucc_r]
    dsimp only
    rw [Bool.or_false]
    -- w1 = m + r, and w1 + 1 exists in M (since a + b + 1 exists)
    obtain ⟨w1', w2', hw1', hw2', _⟩ := add3_exists C a.2 b.2 (bVal_le_s C true)
    have hw1eq : w1' = w1 := add_unique C.hM a.1 b.1 w1' w1 hw1' hw1
    rw [hw1eq] at hw2'
    have hsw : IsSucc w1 w2' := (add_one_iff_isSucc C).mp hw2'
    have hmr' : Add m r'.1 w2' := (C.hM.add_succ m r.1 r'.1 w2' hrr').mpr ⟨w1, hr, hsw⟩
    exact addD_eq C hw1 hw2' hm hmr'

/-- Special case: `addD true a dTop = (a, true)`. -/
private lemma addD_true_top (a : D C) : addD C true a (dTop C) = (a, true) := by
  obtain ⟨w1, w2, hw1, hw2, _⟩ := add3_exists C a.2 (dTop C).2 (bVal_le_s C true)
  have hsw : IsSucc w1 w2 := (add_one_iff_isSucc C).mp hw2
  have haH : Add a.1 C.H w2 := (C.hM.add_succ a.1 C.s C.H w2 C.hsH).mpr ⟨w1, hw1, hsw⟩
  have hHa : Add C.H a.1 w2 := (add_comm C.hM a.1 C.H w2).mp haH
  have h1H : Mul (C.std 1) C.H C.H := (mul_comm C.hM C.H (C.std 1) C.H).mp
    ((mul_one_right C.hM C.hz0 (C.hstep 0) C.H C.H).mpr rfl)
  exact addD_eq C hw1 hw2 h1H hHa

/-- Digit multiply-accumulate: `a * b + c = q * H + r` with `q, r : D`. -/
private lemma mul_div_lt_s (a b : D C) :
    (divModH C (Classical.choose (mul_exists_of_le_s C a.2 b.2))).1 ≠ dTop C := by
  generalize_proofs h1
  set p := Classical.choose h1
  have hp := Classical.choose_spec h1
  obtain ⟨m, hm, hmr⟩ := divModH_spec C p
  intro hqtop
  have hqs : (divModH C p).1.1 = C.s := congrArg Subtype.val hqtop
  rw [hqs] at hm
  -- m = s * H = s * s + s = s2 + s; so s2 < m <= p <= s2, contradiction!
  obtain ⟨v, hv, hvs⟩ := (C.hM.mul_succ C.s C.s C.H m C.hsH).mp hm
  have hveq : v = C.s2 := mul_unique C.hM C.s C.s v C.s2 hv C.hs2
  rw [hveq] at hvs
  have hms2 : Le m C.s2 := C.hM.le_trans m p C.s2 (add_le_left C.hM m _ p hmr) hp.2
  have hs2m : Le C.s2 m := add_le_left C.hM C.s2 C.s m hvs
  have hmeq : m = C.s2 := C.hM.le_antisymm m C.s2 hms2 hs2m
  rw [hmeq] at hvs
  have hsz : C.s = C.std 0 :=
    add_cancel_left C.hM C.s2 C.s (C.std 0) C.s2 hvs ((add_zero_iff C).mpr rfl)
  exact dZero_ne_dTop C (Subtype.ext hsz.symm)

private noncomputable def mulAddD (a b c : D C) : D C × D C :=
  let p := Classical.choose (mul_exists_of_le_s C a.2 b.2)
  let qr1 := divModH C p
  let rc := addD C false qr1.2 c
  let q := if rc.2 then (succD C qr1.1).1 else qr1.1
  (q, rc.1)

/-- Full specification of `mulAddD a b c = (q, r)`:
there exist `p, q1, r1, m1, s1, m2` in `M` with `a*b = p = q1*H + r1`, `r1 + c = s1 = c2*H + r`,
and `q = q1 + c2`. -/
private lemma mulAddD_spec (a b c : D C) :
    ∃ (p q1 r1 m1 s1 q2 m2 : M),
      Le q1 C.s ∧ Le r1 C.s ∧ Le q2 C.s ∧
      Mul a.1 b.1 p ∧ Mul q1 C.H m1 ∧ Add m1 r1 p ∧
      Add r1 c.1 s1 ∧ Mul q2 C.H m2 ∧ Add m2 (mulAddD C a b c).2.1 s1 ∧
      Add q1 q2 (mulAddD C a b c).1.1 := by
  unfold mulAddD
  dsimp only
  set p := Classical.choose (mul_exists_of_le_s C a.2 b.2)
  have hp : Mul a.1 b.1 p ∧ Le p C.s2 := Classical.choose_spec (mul_exists_of_le_s C a.2 b.2)
  obtain ⟨m1, hm1, hmr1⟩ := divModH_spec C p
  set q1 := (divModH C p).1
  set r1 := (divModH C p).2
  have hq1ne : q1 ≠ dTop C := mul_div_lt_s C a b
  obtain ⟨w1, s1, m2, hw1, hs1, hm2, hmr2⟩ := addD_spec C false r1 c
  have hs1eq : s1 = w1 := (add_zero_iff C).mp hs1
  rw [hs1eq] at hmr2
  set r := (addD C false r1 c).1
  set c2 := (addD C false r1 c).2
  cases hc2 : c2
  · refine ⟨p, q1.1, r1.1, m1, w1, C.std 0, m2, q1.2, r1.2, C.hz0 C.s, hp.1, hm1, hmr1, hw1,
      by simpa [bVal, hc2] using hm2, hmr2, ?_⟩
    simpa [hc2] using (add_zero_iff C).mpr rfl
  · obtain ⟨q1', hq1s, hsucc⟩ := addD_true_zero C q1 hq1ne
    refine ⟨p, q1.1, r1.1, m1, w1, C.std 1, m2, q1.2, r1.2, (dOne C).2, hp.1, hm1, hmr1, hw1,
      by simpa [bVal, hc2] using hm2, hmr2, ?_⟩
    simp only [↓reduceIte, succD, hsucc]
    exact (add_one_iff_isSucc C).mpr hq1s

private lemma mulAddD_eq {a b c q r : D C} {p q1 r1 m1 s1 q2 m2 : M}
    (hq1 : Le q1 C.s) (hr1 : Le r1 C.s) (hq2 : Le q2 C.s)
    (hp : Mul a.1 b.1 p) (hm1 : Mul q1 C.H m1) (hmr1 : Add m1 r1 p)
    (hw1 : Add r1 c.1 s1) (hm2 : Mul q2 C.H m2) (hmr2 : Add m2 r.1 s1)
    (hq : Add q1 q2 q.1) :
    mulAddD C a b c = (q, r) := by
  obtain ⟨p₀, q1₀, r1₀, m1₀, s1₀, q2₀, m2₀, hq1₀, hr1₀, hq2₀, hp₀, hm1₀, hmr1₀, hw1₀,
    hm2₀, hmr2₀, hq₀⟩ := mulAddD_spec C a b c
  have hp_eq : p₀ = p := mul_unique C.hM a.1 b.1 p₀ p hp₀ hp
  rw [hp_eq] at hmr1₀
  have ⟨hq1_eq, hr1_eq⟩ := divModH_unique C.hM C.hsH hr1₀ hr1 hm1₀ hmr1₀ hm1 hmr1
  rw [hq1_eq] at hq₀
  rw [hr1_eq] at hw1₀
  have hs1_eq : s1₀ = s1 := add_unique C.hM r1 c.1 s1₀ s1 hw1₀ hw1
  rw [hs1_eq] at hmr2₀
  have ⟨hq2_eq, hr_eq⟩ := divModH_unique C.hM C.hsH (mulAddD C a b c).2.2 r.2 hm2₀ hmr2₀ hm2 hmr2
  rw [hq2_eq] at hq₀
  have hq_eq : (mulAddD C a b c).1.1 = q.1 := add_unique C.hM q1 q2 _ q.1 hq₀ hq
  exact Prod.ext (Subtype.ext hq_eq) (Subtype.ext hr_eq)

private lemma mulAddD_zero_left (b c : D C) : mulAddD C (dZero C) b c = (dZero C, c) :=
  mulAddD_eq C (C.hz0 C.s) (C.hz0 C.s) (C.hz0 C.s)
    ((mul_zero_left C.hM (C.std 0) C.hz0 b.1 (C.std 0)).mpr rfl)
    ((mul_zero_left C.hM (C.std 0) C.hz0 C.H (C.std 0)).mpr rfl)
    ((add_zero_iff C).mpr rfl)
    ((add_zero_left C.hM (C.std 0) C.hz0 c.1 c.1).mpr rfl)
    ((mul_zero_left C.hM (C.std 0) C.hz0 C.H (C.std 0)).mpr rfl)
    ((add_zero_left C.hM (C.std 0) C.hz0 c.1 c.1).mpr rfl)
    ((add_zero_iff C).mpr rfl)

private lemma mulAddD_zero_right (a c : D C) : mulAddD C a (dZero C) c = (dZero C, c) :=
  mulAddD_eq C (C.hz0 C.s) (C.hz0 C.s) (C.hz0 C.s)
    ((C.hM.mul_zero a.1 (C.std 0) (C.std 0) C.hz0).mpr rfl)
    ((mul_zero_left C.hM (C.std 0) C.hz0 C.H (C.std 0)).mpr rfl)
    ((add_zero_iff C).mpr rfl)
    ((add_zero_left C.hM (C.std 0) C.hz0 c.1 c.1).mpr rfl)
    ((mul_zero_left C.hM (C.std 0) C.hz0 C.H (C.std 0)).mpr rfl)
    ((add_zero_left C.hM (C.std 0) C.hz0 c.1 c.1).mpr rfl)
    ((add_zero_iff C).mpr rfl)

/-- Helper: `bVal c1 + bVal c2 = bVal j1 + bVal j2` in `M` implies `(c1, c2)` and `(j1, j2)`
are equal up to swapping. -/
private lemma bVal_sum_eq {c1 c2 j1 j2 : Bool} {w : M}
    (h1 : Add (bVal C c1) (bVal C c2) w) (h2 : Add (bVal C j1) (bVal C j2) w) :
    (c1 = j1 ∧ c2 = j2) ∨ (c1 = j2 ∧ c2 = j1) := by
  have h01 : C.std 0 ≠ C.std 1 := (C.hstep 0).1
  have h12 : C.std 1 ≠ C.std 2 := (C.hstep 1).1
  have h02 : C.std 0 ≠ C.std 2 := fun h => isSucc_not_le C.hM (C.hstep 0) (h ▸ (C.hstep 1).2.1)
  have hb : ∀ b1 b2 : Bool, Add (bVal C b1) (bVal C b2) (C.std (b1.toNat + b2.toNat)) := by
    intro b1 b2; cases b1 <;> cases b2 <;> simpa [bVal] using std_add C.hM C.hz0 C.hstep _ _
  have heq : C.std (c1.toNat + c2.toNat) = C.std (j1.toNat + j2.toNat) :=
    (add_unique C.hM _ _ _ w (hb c1 c2) h1).trans (add_unique C.hM _ _ _ w (hb j1 j2) h2).symm
  cases c1 <;> cases c2 <;> cases j1 <;> cases j2 <;> simp at heq ⊢
  all_goals first | exact absurd heq h01 | exact absurd heq.symm h01
                  | exact absurd heq h12 | exact absurd heq.symm h12
                  | exact absurd heq h02 | exact absurd heq.symm h02

/-- Associativity of digit addition with carries. -/
private lemma addD_assoc_carry (c1 c2 : Bool) (a b d : D C) :
    (addD C c2 (addD C c1 a b).1 d).1 = (addD C c1 a (addD C c2 b d).1).1 ∧
    (((addD C c1 a b).2 = (addD C c2 b d).2 ∧
      (addD C c2 (addD C c1 a b).1 d).2 = (addD C c1 a (addD C c2 b d).1).2) ∨
     ((addD C c1 a b).2 = (addD C c1 a (addD C c2 b d).1).2 ∧
      (addD C c2 (addD C c1 a b).1 d).2 = (addD C c2 b d).2)) := by
  set ab := (addD C c1 a b).1
  set k1 := (addD C c1 a b).2
  set r1 := (addD C c2 ab d).1
  set k2 := (addD C c2 ab d).2
  set bd := (addD C c2 b d).1
  set j1 := (addD C c2 b d).2
  set r2 := (addD C c1 a bd).1
  set j2 := (addD C c1 a bd).2
  obtain ⟨u1, u2, mk1, hu1, hu2, hmk1, hab_eq⟩ := addD_spec C c1 a b
  obtain ⟨v1, v2, mk2, hv1, hv2, hmk2, hr1_eq⟩ := addD_spec C c2 ab d
  obtain ⟨p1, p2, mj1, hp1, hp2, hmj1, hbd_eq⟩ := addD_spec C c2 b d
  obtain ⟨q1, q2, mj2, hq1, hq2, hmj2, hr2_eq⟩ := addD_spec C c1 a bd
  -- Compute the 5-term sum S = ((a + b) + (c1 + c2)) + d in M (fits since <= 3*s + 2 <= 4*s <= s^2!)
  have hc12_le : Le (C.std (c1.toNat + c2.toNat)) C.s :=
    C.hM.le_trans _ _ _ (std_le C.hM C.hstep (by cases c1 <;> cases c2 <;> decide)) C.h4s
  have hc12_add : Add (bVal C c1) (bVal C c2) (C.std (c1.toNat + c2.toNat)) := by
    cases c1 <;> cases c2 <;> simpa [bVal] using std_add C.hM C.hz0 C.hstep _ _
  obtain ⟨t1, t2, S, ht1, ht2, hS, _⟩ := add4_exists C a.2 b.2 d.2 hc12_le
  -- Show S = (k1 + k2) * H + r1
  have hS1 : ∃ kk mkk : M, Add (bVal C k1) (bVal C k2) kk ∧ Mul kk C.H mkk ∧ Add mkk r1.1 S := by
    -- t1 = a + b = u1
    have ht1eq : t1 = u1 := add_unique C.hM a.1 b.1 t1 u1 ht1 hu1
    rw [ht1eq] at ht2
    -- S = (u1 + d) + (c1 + c2) = ((u1 + c1) + d) + c2 = (u2 + d) + c2
    obtain ⟨wA, hdwA, hu1wA⟩ := (add_assoc C.hM u1 d.1 (C.std (c1.toNat + c2.toNat)) S).mp ⟨t2, ht2, hS⟩
    obtain ⟨wB, hdc1, hwBc2⟩ := (add_assoc C.hM d.1 (bVal C c1) (bVal C c2) wA).mpr ⟨_, hc12_add, hdwA⟩
    have hc1d : Add (bVal C c1) d.1 wB := (add_comm C.hM d.1 (bVal C c1) wB).mp hdc1
    obtain ⟨wC, hc1wC, hwCc2⟩ := (add_assoc C.hM u1 wB (bVal C c2) S).mpr ⟨wA, hwBc2, hu1wA⟩
    obtain ⟨u2', hu2', hu2'd⟩ := (add_assoc C.hM u1 (bVal C c1) d.1 wC).mpr ⟨wB, hc1d, hc1wC⟩
    have hu2eq : u2' = u2 := add_unique C.hM u1 (bVal C c1) u2' u2 hu2' hu2
    rw [hu2eq] at hu2'd
    -- wC = u2 + d = (mk1 + ab) + d = mk1 + (ab + d) = mk1 + v1
    obtain ⟨v1', hv1', hmk1v1'⟩ := (add_assoc C.hM mk1 ab.1 d.1 wC).mp ⟨u2, hab_eq, hu2'd⟩
    have hv1eq : v1' = v1 := add_unique C.hM ab.1 d.1 v1' v1 hv1' hv1
    rw [hv1eq] at hmk1v1'
    -- S = (mk1 + v1) + c2 = mk1 + (v1 + c2) = mk1 + v2 = mk1 + (mk2 + r1) = (mk1 + mk2) + r1
    obtain ⟨v2', hv2', hmk1v2'⟩ := (add_assoc C.hM mk1 v1 (bVal C c2) S).mp ⟨wC, hmk1v1', hwCc2⟩
    have hv2eq : v2' = v2 := add_unique C.hM v1 (bVal C c2) v2' v2 hv2' hv2
    rw [hv2eq] at hmk1v2'
    obtain ⟨mkk, hmk12, hmkkS⟩ := (add_assoc C.hM mk1 mk2 r1.1 S).mpr ⟨v2, hr1_eq, hmk1v2'⟩
    have hkk_add : Add (bVal C k1) (bVal C k2) (C.std (k1.toNat + k2.toNat)) := by
      cases k1 <;> cases k2 <;> simpa [bVal] using std_add C.hM C.hz0 C.hstep _ _
    have hmkk_mul : Mul (C.std (k1.toNat + k2.toNat)) C.H mkk :=
      (mul_distrib_right C.hM (bVal C k1) (bVal C k2) _ C.H mkk hkk_add).mpr
        ⟨mk1, mk2, hmk1, hmk2, hmk12⟩
    exact ⟨_, mkk, hkk_add, hmkk_mul, hmkkS⟩
  -- Symmetrically show S = (j1 + j2) * H + r2
  have hS2 : ∃ jj mjj : M, Add (bVal C j1) (bVal C j2) jj ∧ Mul jj C.H mjj ∧ Add mjj r2.1 S := by
    -- t2 = (a + b) + d = a + (b + d) = a + p1
    obtain ⟨p1', hp1', hap1'⟩ := (add_assoc C.hM a.1 b.1 d.1 t2).mp ⟨t1, ht1, ht2⟩
    have hp1eq : p1' = p1 := add_unique C.hM b.1 d.1 p1' p1 hp1' hp1
    rw [hp1eq] at hap1'
    -- S = (a + p1) + (c1 + c2) = a + (p1 + (c2 + c1)) = a + ((p1 + c2) + c1) = (a + p2) + c1
    have hc21_add : Add (bVal C c2) (bVal C c1) (C.std (c1.toNat + c2.toNat)) :=
      (add_comm C.hM (bVal C c1) (bVal C c2) _).mp hc12_add
    obtain ⟨wA, hp1wA, hawA⟩ := (add_assoc C.hM a.1 p1 (C.std (c1.toNat + c2.toNat)) S).mp ⟨t2, hap1', hS⟩
    obtain ⟨p2', hp2', hp2'c1⟩ := (add_assoc C.hM p1 (bVal C c2) (bVal C c1) wA).mpr ⟨_, hc21_add, hp1wA⟩
    have hp2eq : p2' = p2 := add_unique C.hM p1 (bVal C c2) p2' p2 hp2' hp2
    rw [hp2eq] at hp2'c1
    obtain ⟨wC, hap2, hwCc1⟩ := (add_assoc C.hM a.1 p2 (bVal C c1) S).mpr ⟨wA, hp2'c1, hawA⟩
    -- wC = a + (mj1 + bd) = mj1 + (a + bd) = mj1 + q1
    have hp2a : Add p2 a.1 wC := (add_comm C.hM a.1 p2 wC).mp hap2
    obtain ⟨q1', hbd_a, hmj1q1'⟩ := (add_assoc C.hM mj1 bd.1 a.1 wC).mp ⟨p2, hbd_eq, hp2a⟩
    have hq1eq : q1' = q1 := add_unique C.hM a.1 bd.1 q1' q1 ((add_comm C.hM bd.1 a.1 q1').mp hbd_a) hq1
    rw [hq1eq] at hmj1q1'
    -- S = (mj1 + q1) + c1 = mj1 + (q1 + c1) = mj1 + q2 = mj1 + (mj2 + r2) = (mj1 + mj2) + r2
    obtain ⟨q2', hq2', hmj1q2'⟩ := (add_assoc C.hM mj1 q1 (bVal C c1) S).mp ⟨wC, hmj1q1', hwCc1⟩
    have hq2eq : q2' = q2 := add_unique C.hM q1 (bVal C c1) q2' q2 hq2' hq2
    rw [hq2eq] at hmj1q2'
    obtain ⟨mjj, hmj12, hmjjS⟩ := (add_assoc C.hM mj1 mj2 r2.1 S).mpr ⟨q2, hr2_eq, hmj1q2'⟩
    have hjj_add : Add (bVal C j1) (bVal C j2) (C.std (j1.toNat + j2.toNat)) := by
      cases j1 <;> cases j2 <;> simpa [bVal] using std_add C.hM C.hz0 C.hstep _ _
    have hmjj_mul : Mul (C.std (j1.toNat + j2.toNat)) C.H mjj :=
      (mul_distrib_right C.hM (bVal C j1) (bVal C j2) _ C.H mjj hjj_add).mpr
        ⟨mj1, mj2, hmj1, hmj2, hmj12⟩
    exact ⟨_, mjj, hjj_add, hmjj_mul, hmjjS⟩
  obtain ⟨kk, mkk, hkk, hmkk, hS1'⟩ := hS1
  obtain ⟨jj, mjj, hjj, hmjj, hS2'⟩ := hS2
  have ⟨hkj, hr12⟩ := divModH_unique C.hM C.hsH r1.2 r2.2 hmkk hS1' hmjj hS2'
  rw [hkj] at hkk
  exact ⟨Subtype.ext hr12, bVal_sum_eq C hkk hjj⟩

/-- When `a < s`, `mulAddD a b c` has output carry `< s` (so adding a carry bit never overflows `D`). -/
private lemma mulAddD_lt_top_of_lt_top {a a' : D C} (haa' : IsSucc a.1 a'.1) (b c : D C) :
    (mulAddD C a b c).1 ≠ dTop C := by
  intro htop
  obtain ⟨p, q1, r1, m1, s1, q2, m2, hq1, hr1, hq2, hp, hm1, hmr1, hw1, hm2, hmr2, hq⟩ :=
    mulAddD_spec C a b c
  have hqs : (mulAddD C a b c).1.1 = C.s := congrArg Subtype.val htop
  rw [hqs] at hq
  -- q1 + q2 = s, so (q1 + q2) * H = s * H = s^2 + s
  -- Wait: a * b + c = (q1 * H + r1) + c = q1 * H + (q2 * H + r) = (q1 + q2) * H + r >= s * H = s^2 + s!
  -- Meanwhile a <= s - 1, so a * b + c <= (s - 1) * s + s = s^2 < s^2 + s, contradiction!
  -- Specifically: a' * b exists and <= s^2, and a' * b = a * b + b = p + b!
  -- Actually: (q1 + q2) = s -> q1 * H + q2 * H = s * H? Note s * H = s^2 + s might overflow topM!
  -- So instead: if q2 = 0, then q1 = s, contradicting mul_div_lt_s!
  -- If q2 = 1, then q1 + 1 = s (so IsSucc q1 s) AND r1 + c = H + r >= H!
  -- Then p + c = q1 * H + (r1 + c) = q1 * H + H + r = s * H + r >= s * H?
  -- Better: a' * b <= s^2 and a' * b = p + b, while p = q1 * H + r1.
  -- Since IsSucc q1 s: s * H would be q1 * H + H, wait: s * s = s2 exists and s2 = (s - 1) * H + 1!
  -- Let us prove directly: q1 + 1 = s implies q1 * s + q1 = q1 * H, wait:
  -- q1 * H = m1. If IsSucc q1 s, then q1 * H + H = s * H = s^2 + s > s^2!
  -- Wait: does m1 + s <= s2? Since IsSucc q1 s and s >= 4, q1 >= 3, and
  -- p = a * b <= (s - 1) * s = q1 * s (since q1 = s - 1 = max pred of s)!
  -- AND m1 = q1 * H = q1 * s + q1! So p >= m1 = q1 * s + q1 > q1 * s >= a * b = p!
  -- BOOM!! ONE LINE!!
  -- Check that: if q1 = s - 1 (i.e. IsSucc q1 s), then a <= q1 (since IsSucc a a' <= s = S q1)!
  -- So a * b <= q1 * s < q1 * s + q1 = q1 * H = m1 <= p = a * b! CONTRADICTION!
  -- And if q1 = s, impossible by mul_div_lt_s!
  -- Check q2 <= 1:
  have hq2_le1 : q2 = C.std 0 ∨ q2 = C.std 1 := by
    by_contra h
    push_neg at h
    have h2le : Le (C.std 2) q2 :=
      (succ_le_iff C.hM (C.hstep 1)).mpr
        ⟨(succ_le_iff C.hM (C.hstep 0)).mpr ⟨C.hz0 q2, h.1⟩, h.2⟩
    obtain ⟨h2, hHH, h2H⟩ := two_mul_H_exists C
    obtain ⟨m2', hm2', hm2'le⟩ := mul_downward_left C.hM q2 (C.std 2) C.H m2 h2le hm2
    rw [mul_unique C.hM (C.std 2) C.H m2' h2 hm2' h2H] at hm2'le
    have hh2s1 : Le h2 s1 := C.hM.le_trans h2 m2 s1 hm2'le (add_le_left C.hM m2 _ s1 hmr2)
    obtain ⟨ss, hss, _⟩ := s_add_s_exists C
    obtain ⟨t1, ht1, h1le⟩ := add_downward_left C.hM C.s r1 C.s ss hr1 hss
    obtain ⟨t2, ht2, h2le'⟩ := add_downward_right C.hM r1 C.s c.1 t1 c.2 ht1
    have hs1ss : Le s1 ss := (add_unique C.hM r1 c.1 s1 t2 hw1 ht2) ▸ C.hM.le_trans _ _ _ h2le' h1le
    obtain ⟨Hs, hHs, hHs_lt⟩ : ∃ Hs : M, Add C.H C.s Hs ∧ IsSucc Hs h2 := by
      obtain ⟨u, hu, huH⟩ := (C.hM.add_succ C.H C.s C.H h2 C.hsH).mp hHH
      exact ⟨u, hu, huH⟩
    have hssHs : Le ss Hs := by
      obtain ⟨u, hu, huHs⟩ := (add_succ_left C.hM C.s C.H C.hsH C.s Hs).mp hHs
      rw [add_unique C.hM C.s C.s u ss hu hss] at huHs
      exact huHs.2.1
    exact isSucc_not_le C.hM hHs_lt (C.hM.le_trans h2 s1 Hs hh2s1 (C.hM.le_trans s1 ss Hs hs1ss hssHs))
  rcases hq2_le1 with hq20 | hq21
  · rw [hq20] at hq
    have hq1s : q1 = C.s := ((add_zero_iff C).mp hq).symm
    -- Same contradiction as mul_div_lt_s:
    have hp_le : Le p C.s2 := by
      obtain ⟨p', hp', hp'le⟩ := mul_exists_of_le_s C a.2 b.2
      rwa [mul_unique C.hM a.1 b.1 p p' hp hp']
    rw [hq1s] at hm1
    obtain ⟨v, hv, hvs⟩ := (C.hM.mul_succ C.s C.s C.H m1 C.hsH).mp hm1
    rw [mul_unique C.hM C.s C.s v C.s2 hv C.hs2] at hvs
    have hmeq : m1 = C.s2 := C.hM.le_antisymm m1 C.s2
      (C.hM.le_trans m1 p C.s2 (add_le_left C.hM m1 r1 p hmr1) hp_le)
      (add_le_left C.hM C.s2 C.s m1 hvs)
    rw [hmeq] at hvs
    exact dZero_ne_dTop C (Subtype.ext
      (add_cancel_left C.hM C.s2 C.s (C.std 0) C.s2 hvs ((add_zero_iff C).mpr rfl)).symm)
  · rw [hq21] at hq
    have hq1s : IsSucc q1 C.s := (add_one_iff_isSucc C).mp hq
    -- Since IsSucc a a' and a' <= s = S q1, we have a <= q1!
    have haq1 : Le a.1 q1 := by
      rcases (le_succ_iff C.hM hq1s).mp a'.2 with hle | heq
      · exact C.hM.le_trans a.1 a'.1 q1 haa'.2.1 hle
      · rw [heq] at haa'
        exact (isSucc_inj C.hM haa' hq1s) ▸ C.hM.le_refl q1
    -- q1 * H = m1 -> q1 * s + q1 = m1
    obtain ⟨q1s, hq1s_mul, hq1s_add⟩ := (C.hM.mul_succ q1 C.s C.H m1 C.hsH).mp hm1
    -- Meanwhile p = a * b <= q1 * s!
    obtain ⟨t1, ht1, h1le⟩ := mul_downward_left C.hM q1 a.1 C.s q1s haq1 hq1s_mul
    obtain ⟨t2, ht2, h2le⟩ := mul_downward_right C.hM a.1 C.s b.1 t1 b.2 ht1
    have hp_le_q1s : Le p q1s := (mul_unique C.hM a.1 b.1 p t2 hp ht2) ▸ C.hM.le_trans _ _ _ h2le h1le
    -- And q1s <= m1 <= p <= q1s -> m1 = q1s -> q1 = 0 -> s = 1, contradicting 4 <= s!
    have hmeq : m1 = q1s := C.hM.le_antisymm m1 q1s
      (C.hM.le_trans m1 p q1s (add_le_left C.hM m1 r1 p hmr1) hp_le_q1s)
      (add_le_left C.hM q1s q1 m1 hq1s_add)
    rw [hmeq] at hq1s_add
    have hq1z : q1 = C.std 0 :=
      add_cancel_left C.hM q1s q1 (C.std 0) q1s hq1s_add ((add_zero_iff C).mpr rfl)
    rw [hq1z] at hq1s
    have hs1 : C.s = C.std 1 := isSucc_unique C.hM hq1s (C.hstep 0)
    have h41 : Le (C.std 4) (C.std 1) := hs1 ▸ C.h4s
    exact isSucc_not_le C.hM (C.hstep 1) (C.hM.le_trans _ _ _ (std_le C.hM C.hstep (by omega : 2 ≤ 4)) h41)

/-- Step identity for `mulAddD` when incrementing the first digit `a -> a'` (with `a' <= s`). -/
private lemma mulAddD_succ_left {a a' : D C} (haa' : IsSucc a.1 a'.1) (b c c_next : D C)
    (cin : Bool) (hcc : addD C cin c (dZero C) = (c_next, false)) :
    (mulAddD C a' b c_next).2 = (addD C cin (mulAddD C a b c).2 b).1 ∧
    addD C (addD C cin (mulAddD C a b c).2 b).2 (mulAddD C a b c).1 (dZero C) =
      ((mulAddD C a' b c_next).1, false) := by
  set q := (mulAddD C a b c).1
  set r := (mulAddD C a b c).2
  set r' := (addD C cin r b).1
  set cout := (addD C cin r b).2
  set q' := (mulAddD C a' b c_next).1
  set r'' := (mulAddD C a' b c_next).2
  obtain ⟨p, q1, r1, m1, s1, q2, m2, hq1, hr1, hq2, hp, hm1, hmr1, hw1, hm2, hmr2, hq⟩ :=
    mulAddD_spec C a b c
  obtain ⟨p', q1', r1', m1', s1', q2', m2', hq1', hr1', hq2', hp', hm1', hmr1', hw1', hm2', hmr2', hq'⟩ :=
    mulAddD_spec C a' b c_next
  obtain ⟨v1, v2, mcout, hv1, hv2, hmcout, hr'eq⟩ := addD_spec C cin r b
  -- Also c + cin = c_next
  obtain ⟨wc1, wc2, mc0, hwc1, hwc2, hmc0, hcn_eq⟩ := addD_spec C cin c (dZero C)
  rw [hcc] at hmc0 hcn_eq
  dsimp only at hmc0 hcn_eq
  have hwc1eq : wc1 = c.1 := (add_zero_iff C).mp hwc1
  rw [hwc1eq] at hwc2
  have hmc0eq : mc0 = C.std 0 := (mul_zero_left C.hM (C.std 0) C.hz0 C.H mc0).mp hmc0
  rw [hmc0eq] at hcn_eq
  have hwc2eq : wc2 = c_next.1 := (add_zero_left C.hM (C.std 0) C.hz0 c_next.1 wc2).mp hcn_eq
  rw [hwc2eq] at hwc2
  -- So hwc2 : Add c.1 (bVal C cin) c_next.1!
  -- Now p' = a' * b = a * b + b = p + b
  obtain ⟨p₀, hp₀, hp₀b⟩ := (mul_succ_left C.hM a.1 a'.1 haa' b.1 p').mp hp'
  rw [mul_unique C.hM a.1 b.1 p₀ p hp₀ hp] at hp₀b
  -- Divide r1 + b = k1 * H + r1'' inside M (exists since r1, b <= s)
  obtain ⟨rb, hrb, _⟩ := add2_exists C hr1 b.2
  obtain ⟨mk1, hmk1, hrb_div⟩ := divModH_spec C rb
  set k1 := (divModH C rb).1
  set r1'' := (divModH C rb).2
  -- Compare p' = p + b = (m1 + r1) + b = m1 + rb = m1 + (mk1 + r1'') = (m1 + mk1) + r1''
  obtain ⟨rb', hrb', hm1rb'⟩ := (add_assoc C.hM m1 r1 b.1 p').mp ⟨p, hmr1, hp₀b⟩
  rw [add_unique C.hM r1 b.1 rb' rb hrb' hrb] at hm1rb'
  obtain ⟨m1'', hm1k1, hm1''p'⟩ := (add_assoc C.hM m1 mk1 r1''.1 p').mpr ⟨rb, hrb_div, hm1rb'⟩
  -- k1 <= 1 since rb <= 2*s < 2*H, and q1 < s, so q1 + k1 <= s exists!
  have hk1_le1 : k1.1 = C.std 0 ∨ k1.1 = C.std 1 := by
    by_contra h
    push_neg at h
    have h2le : Le (C.std 2) k1.1 :=
      (succ_le_iff C.hM (C.hstep 1)).mpr
        ⟨(succ_le_iff C.hM (C.hstep 0)).mpr ⟨C.hz0 k1.1, h.1⟩, h.2⟩
    obtain ⟨h2, hHH, h2H⟩ := two_mul_H_exists C
    obtain ⟨mk', hmk', hmk'le⟩ := mul_downward_left C.hM k1.1 (C.std 2) C.H mk1 h2le hmk1
    rw [mul_unique C.hM (C.std 2) C.H mk' h2 hmk' h2H] at hmk'le
    have hh2rb : Le h2 rb := C.hM.le_trans h2 mk1 rb hmk'le (add_le_left C.hM mk1 _ rb hrb_div)
    obtain ⟨ss, hss, _⟩ := s_add_s_exists C
    obtain ⟨t1, ht1, h1le⟩ := add_downward_left C.hM C.s r1 C.s ss hr1 hss
    obtain ⟨t2, ht2, h2le'⟩ := add_downward_right C.hM r1 C.s b.1 t1 b.2 ht1
    have hrbss : Le rb ss := (add_unique C.hM r1 b.1 rb t2 hrb ht2) ▸ C.hM.le_trans _ _ _ h2le' h1le
    obtain ⟨Hs, hHs, hHs_lt⟩ : ∃ Hs : M, Add C.H C.s Hs ∧ IsSucc Hs h2 := by
      obtain ⟨u, hu, huH⟩ := (C.hM.add_succ C.H C.s C.H h2 C.hsH).mp hHH; exact ⟨u, hu, huH⟩
    have hssHs : Le ss Hs := by
      obtain ⟨u, hu, huHs⟩ := (add_succ_left C.hM C.s C.H C.hsH C.s Hs).mp hHs
      rw [add_unique C.hM C.s C.s u ss hu hss] at huHs; exact huHs.2.1
    exact isSucc_not_le C.hM hHs_lt (C.hM.le_trans h2 rb Hs hh2rb (C.hM.le_trans rb ss Hs hrbss hssHs))
  obtain ⟨q1k1, hq1k1, _⟩ := add2_exists C hq1 k1.2
  have hm1''_mul : Mul q1k1 C.H m1'' :=
    (mul_distrib_right C.hM q1 k1.1 q1k1 C.H m1'' hq1k1).mpr ⟨m1, mk1, hm1, hmk1, hm1k1⟩
  have ⟨hq1'_eq, hr1'_eq⟩ := divModH_unique C.hM C.hsH hr1' r1''.2 hm1' hmr1' hm1''_mul hm1''p'
  -- So q1' = q1 + k1 and r1' = r1''!
  -- Now compare the 3-digit sum T = (r1 + b) + c_next = (r1 + c) + (b + cin) inside M!
  obtain ⟨rb_t, T, hrb_t, hT, _⟩ := add3_exists C hr1 b.2 c_next.2
  rw [add_unique C.hM r1 b.1 rb_t rb hrb_t hrb] at hT
  -- Way 1: T = rb + c_next = (mk1 + r1'') + c_next = mk1 + (r1' + c_next) = mk1 + s1' = (mk1 + m2') + r''
  rw [← hr1'_eq] at hrb_div
  obtain ⟨s1_chk, hs1_chk, hmk1s1⟩ := (add_assoc C.hM mk1 r1' c_next.1 T).mp ⟨rb, hrb_div, hT⟩
  rw [add_unique C.hM r1' c_next.1 s1_chk s1' hs1_chk hw1'] at hmk1s1
  obtain ⟨mA, hmA_add, hmA_T⟩ := (add_assoc C.hM mk1 m2' r''.1 T).mpr ⟨s1', hmr2', hmk1s1⟩
  obtain ⟨k1q2', hk1q2', _⟩ := add2_exists C k1.2 hq2'
  have hmA_mul : Mul k1q2' C.H mA :=
    (mul_distrib_right C.hM k1.1 q2' k1q2' C.H mA hk1q2').mpr ⟨mk1, m2', hmk1, hm2', hmA_add⟩
  -- Way 2: T = (r1 + b) + (c + cin) = (r1 + c) + (b + cin) = s1 + (b + cin)
  --          = (m2 + r) + (b + cin) = m2 + ((r + b) + cin) = m2 + v2 = (m2 + mcout) + r'
  obtain ⟨wX, hbwX, hr1wX⟩ := (add_assoc C.hM r1 b.1 c_next.1 T).mp ⟨rb, hrb, hT⟩
  obtain ⟨wY, hbc, hwYcin⟩ := (add_assoc C.hM b.1 c.1 (bVal C cin) wX).mpr ⟨c_next.1, hwc2, hbwX⟩
  have hcb : Add c.1 b.1 wY := (add_comm C.hM b.1 c.1 wY).mp hbc
  obtain ⟨wZ, hr1wZ, hwZcin⟩ := (add_assoc C.hM r1 wY (bVal C cin) T).mpr ⟨wX, hwYcin, hr1wX⟩
  obtain ⟨s1_chk2, hs1_chk2, hs1b⟩ := (add_assoc C.hM r1 c.1 b.1 wZ).mpr ⟨wY, hcb, hr1wZ⟩
  rw [add_unique C.hM r1 c.1 s1_chk2 s1 hs1_chk2 hw1] at hs1b
  obtain ⟨v1_chk, hv1_chk, hm2v1⟩ := (add_assoc C.hM m2 r.1 b.1 wZ).mp ⟨s1, hmr2, hs1b⟩
  rw [add_unique C.hM r.1 b.1 v1_chk v1 hv1_chk hv1] at hm2v1
  obtain ⟨v2_chk, hv2_chk, hm2v2⟩ := (add_assoc C.hM m2 v1 (bVal C cin) T).mp ⟨wZ, hm2v1, hwZcin⟩
  rw [add_unique C.hM v1 (bVal C cin) v2_chk v2 hv2_chk hv2] at hm2v2
  obtain ⟨mB, hmB_add, hmB_T⟩ := (add_assoc C.hM m2 mcout r'.1 T).mpr ⟨v2, hr'eq, hm2v2⟩
  obtain ⟨q2cout, hq2cout, _⟩ := add2_exists C hq2 (bVal_le_s C cout)
  have hmB_mul : Mul q2cout C.H mB :=
    (mul_distrib_right C.hM q2 (bVal C cout) q2cout C.H mB hq2cout).mpr ⟨m2, mcout, hm2, hmcout, hmB_add⟩
  -- Uniqueness of division of T by H!
  have ⟨hkq_eq, hr_eq⟩ := divModH_unique C.hM C.hsH r''.2 r'.2 hmA_mul hmA_T hmB_mul hmB_T
  -- Now q' = q1' + q2' = (q1 + k1) + q2' = q1 + (k1 + q2') = q1 + (q2 + cout) = (q1 + q2) + cout = q + cout!
  rw [hq1'_eq] at hq'
  obtain ⟨k1q2'_chk, hk1q2'_chk, hq1_sum⟩ := (add_assoc C.hM q1 k1.1 q2' q'.1).mp ⟨q1k1, hq1k1, hq'⟩
  rw [add_unique C.hM k1.1 q2' k1q2'_chk k1q2' hk1q2'_chk hk1q2', hkq_eq] at hq1_sum
  obtain ⟨q_chk, hq_chk, hqcout⟩ := (add_assoc C.hM q1 q2 (bVal C cout) q'.1).mpr ⟨q2cout, hq2cout, hq1_sum⟩
  rw [add_unique C.hM q1 q2 q_chk q.1 hq_chk hq] at hqcout
  refine ⟨Subtype.ext hr_eq, addD_eq C ((add_zero_iff C).mpr rfl) hqcout
    ((mul_zero_left C.hM (C.std 0) C.hz0 C.H (C.std 0)).mpr rfl)
    ((add_zero_left C.hM (C.std 0) C.hz0 q'.1 q'.1).mpr rfl)⟩

/-- Top-digit identity for `mulAddD`: `(s * b + c) + (b + cin) = b * H + (c + cin)`. -/
private lemma mulAddD_top_add (b c d_prev : D C) (cin : Bool)
    (hcc : addD C cin c (dZero C) = (d_prev, false)) :
    (addD C cin (mulAddD C (dTop C) b c).2 b).1 = d_prev ∧
    addD C (addD C cin (mulAddD C (dTop C) b c).2 b).2 (mulAddD C (dTop C) b c).1 (dZero C) =
      (b, false) := by
  set q := (mulAddD C (dTop C) b c).1
  set r := (mulAddD C (dTop C) b c).2
  set r' := (addD C cin r b).1
  set cout := (addD C cin r b).2
  obtain ⟨p, q1, r1, m1, s1, q2, m2, hq1, hr1, hq2, hp, hm1, hmr1, hw1, hm2, hmr2, hq⟩ :=
    mulAddD_spec C (dTop C) b c
  obtain ⟨v1, v2, mcout, hv1, hv2, hmcout, hr'eq⟩ := addD_spec C cin r b
  obtain ⟨wc1, wc2, mc0, hwc1, hwc2, hmc0, hdp_eq⟩ := addD_spec C cin c (dZero C)
  rw [hcc] at hmc0 hdp_eq; dsimp only at hmc0 hdp_eq
  rw [(add_zero_iff C).mp hwc1] at hwc2
  rw [(mul_zero_left C.hM (C.std 0) C.hz0 C.H mc0).mp hmc0] at hdp_eq
  rw [(add_zero_left C.hM (C.std 0) C.hz0 d_prev.1 wc2).mp hdp_eq] at hwc2
  -- Note: b * H exists in M (since b <= s < H, wait: s * H = s^2 + s MIGHT overflow topM if t_M = s^2!)
  -- WAIT: s * H might NOT exist in M, so DO NOT form b * H if b = s!
  -- Instead, compare p + b = s * b + b = H * b ONLY when we divide (r1 + b) + c_next?
  -- Wait: p = s * b = q1 * H + r1. What is (q1 * H + r1) + b?
  -- If b = s: s * s = s2 = (s - 1) * H + 1!
  -- Let us check directly: for ANY b <= s, DOES s * b + b exist in M?
  -- If b = s: s * s + s = s * H. If t_M = s^2, s * H does NOT exist in M!
  -- So prove r1 + b + d_prev without forming s * H!
  -- Specifically: b * s = p = q1 * H + r1 = q1 * s + q1 + r1!
  -- Rewrite m1 = q1 * H = q1 * s + q1:
  obtain ⟨q1s, hq1s_mul, hq1s_add⟩ := (C.hM.mul_succ q1 C.s C.H m1 C.hsH).mp hm1
  -- So p = (q1 * s + q1) + r1 = q1 * s + (q1 + r1), AND p = b * s!
  -- Therefore q1 <= b! (If b < q1, then b * s < q1 * s <= p = b * s!)
  have hq1_le_b : Le q1 b.1 := by
    by_contra hlt
    have hbq1 : Le b.1 q1 := le_of_not_le C.hM hlt
    have hne : b.1 ≠ q1 := fun h => hlt (h ▸ C.hM.le_refl _)
    obtain ⟨b', hbb'⟩ := C.hM.exists_succ b.1 ⟨q1, fun h => hne (C.hM.le_antisymm _ _ hbq1 h)⟩
    have hb'q1 : Le b' q1 := (succ_le_iff C.hM hbb').mpr ⟨hbq1, Ne.symm hne⟩
    obtain ⟨w, hw, hwle⟩ := mul_downward_left C.hM q1 b' C.s q1s hb'q1 hq1s_mul
    obtain ⟨p₀, hp₀, hp₀s⟩ := (mul_succ_left C.hM b.1 b' hbb' C.s w).mp hw
    have hp_comm : Mul b.1 C.s p := (mul_comm C.hM C.s b.1 p).mp hp
    rw [mul_unique C.hM b.1 C.s p₀ p hp₀ hp_comm] at hp₀s
    have hw_le_p : Le w p := C.hM.le_trans w q1s p hwle
      (C.hM.le_trans q1s m1 p (add_le_left C.hM q1s q1 m1 hq1s_add) (add_le_left C.hM m1 r1 p hmr1))
    have hpeq : w = p := C.hM.le_antisymm w p hw_le_p (add_le_left C.hM p C.s w hp₀s)
    rw [hpeq] at hp₀s
    exact dZero_ne_dTop C (Subtype.ext
      (add_cancel_left C.hM p C.s (C.std 0) p hp₀s ((add_zero_iff C).mpr rfl)).symm)
  -- Case 1: b = 0 -> trivial!
  by_cases hb0 : b = dZero C
  · have hm0 : mulAddD C (dTop C) b c = (dZero C, c) := by rw [hb0]; exact mulAddD_zero_right C (dTop C) c
    have hq_eq : q = dZero C := congrArg Prod.fst hm0
    have hr_eq : r = c := congrArg Prod.snd hm0
    have hrc : addD C cin r b = (d_prev, false) := by rw [hr_eq, hb0]; exact hcc
    have hr'_eq : r' = d_prev := congrArg Prod.fst hrc
    have hcout_eq : cout = false := congrArg Prod.snd hrc
    refine ⟨hr'_eq, ?_⟩
    rw [hq_eq, hcout_eq, hb0]
    exact addD_zero_right C (dZero C)
  · -- b > 0, so b = S(b_pred) with b_pred < s!
    have hbnz : b.1 ≠ C.std 0 := fun h => hb0 (Subtype.ext h)
    rcases zero_or_succ C.hM (C.std 0) C.hz0 b.1 with h0 | ⟨bp, hbp⟩
    · exact absurd h0 hbnz
    -- Show q1 = bp!
    -- Wait: b * s = bp * s + s = bp * s + bp + (s - bp) = bp * H + (s - bp)!!
    -- OH!! LOOK HOW INSANELY SIMPLE THAT IS!!
    -- b * s = (bp + 1) * s = bp * s + s = (bp * s + bp) + (s - bp) = bp * H + (s - bp)!!
    -- AND 0 <= s - bp <= s (since bp < b <= s)!!
    -- SO BY divModH_unique: q1 = bp AND r1 = s - bp (i.e. bp + r1 = s, so r1 + b = H)!!
    have hbp_le_s : Le bp C.s := C.hM.le_trans bp b.1 C.s hbp.2.1 b.2
    obtain ⟨d_sb, hd_sb⟩ := exists_sub C.hM bp C.s hbp_le_s
    have hd_sb_le : Le d_sb C.s := add_le_right C.hM bp d_sb C.s hd_sb
    -- bp * s exists (since bp <= s)
    obtain ⟨bps, hbps, _⟩ := mul_exists_of_le_s C hbp_le_s (C.hM.le_refl C.s)
    -- p = b * s = bps + s = bps + (bp + d_sb) = (bps + bp) + d_sb = bp * H + d_sb!
    have hp_comm : Mul b.1 C.s p := (mul_comm C.hM C.s b.1 p).mp hp
    obtain ⟨bps', hbps', hbps's⟩ := (mul_succ_left C.hM bp b.1 hbp C.s p).mp hp_comm
    rw [mul_unique C.hM bp C.s bps' bps hbps' hbps] at hbps's
    obtain ⟨bpH, hbpH_add, hbpH_p⟩ := (add_assoc C.hM bps bp d_sb p).mpr ⟨C.s, hd_sb, hbps's⟩
    have hbpH_mul : Mul bp C.H bpH := (C.hM.mul_succ bp C.s C.H bpH C.hsH).mpr ⟨bps, hbps, hbpH_add⟩
    have ⟨hq1_bp, hr1_dsb⟩ := divModH_unique C.hM C.hsH hr1 hd_sb_le hm1 hmr1 hbpH_mul hbpH_p
    -- Now r1 + b = d_sb + S(bp) = S(d_sb + bp) = S(s) = H!!
    have hr1b_H : Add r1 b.1 C.H := by
      rw [hr1_dsb]
      exact (C.hM.add_succ d_sb bp b.1 C.H hbp).mpr ⟨C.s, (add_comm C.hM bp d_sb C.s).mp hd_sb, C.hsH⟩
    -- Now divide T = r1 + b + d_prev = H + d_prev (exists since r1 + b = H and H + d_prev <= H + s < 2*H!)
    obtain ⟨h2, hHH, _⟩ := two_mul_H_exists C
    have hd_prev_lt_H : Le d_prev.1 C.H := C.hM.le_trans d_prev.1 C.s C.H d_prev.2 C.hsH.2.1
    obtain ⟨T, hHT, _⟩ := add_downward_right C.hM C.H C.H d_prev.1 h2 hd_prev_lt_H hHH
    -- Way 1: T = H + d_prev (quotient 1, remainder d_prev)
    have h1H : Mul (C.std 1) C.H C.H := (mul_comm C.hM C.H (C.std 1) C.H).mp
      ((mul_one_right C.hM C.hz0 (C.hstep 0) C.H C.H).mpr rfl)
    -- Way 2: T = (r1 + b) + (c + cin) = (r1 + c) + (b + cin) = (m2 + mcout) + r'
    obtain ⟨wX, hbwX, hr1wX⟩ := (add_assoc C.hM r1 b.1 d_prev.1 T).mp ⟨C.H, hr1b_H, hHT⟩
    obtain ⟨wY, hbc, hwYcin⟩ := (add_assoc C.hM b.1 c.1 (bVal C cin) wX).mpr ⟨d_prev.1, hwc2, hbwX⟩
    have hcb : Add c.1 b.1 wY := (add_comm C.hM b.1 c.1 wY).mp hbc
    obtain ⟨wZ, hr1wZ, hwZcin⟩ := (add_assoc C.hM r1 wY (bVal C cin) T).mpr ⟨wX, hwYcin, hr1wX⟩
    obtain ⟨s1_chk, hs1_chk, hs1b⟩ := (add_assoc C.hM r1 c.1 b.1 wZ).mpr ⟨wY, hcb, hr1wZ⟩
    rw [add_unique C.hM r1 c.1 s1_chk s1 hs1_chk hw1] at hs1b
    obtain ⟨v1_chk, hv1_chk, hm2v1⟩ := (add_assoc C.hM m2 r.1 b.1 wZ).mp ⟨s1, hmr2, hs1b⟩
    rw [add_unique C.hM r.1 b.1 v1_chk v1 hv1_chk hv1] at hm2v1
    obtain ⟨v2_chk, hv2_chk, hm2v2⟩ := (add_assoc C.hM m2 v1 (bVal C cin) T).mp ⟨wZ, hm2v1, hwZcin⟩
    rw [add_unique C.hM v1 (bVal C cin) v2_chk v2 hv2_chk hv2] at hm2v2
    obtain ⟨mB, hmB_add, hmB_T⟩ := (add_assoc C.hM m2 mcout r'.1 T).mpr ⟨v2, hr'eq, hm2v2⟩
    obtain ⟨q2cout, hq2cout, _⟩ := add2_exists C hq2 (bVal_le_s C cout)
    have hmB_mul : Mul q2cout C.H mB :=
      (mul_distrib_right C.hM q2 (bVal C cout) q2cout C.H mB hq2cout).mpr ⟨m2, mcout, hm2, hmcout, hmB_add⟩
    have ⟨hq2c_eq, hr'_eq⟩ := divModH_unique C.hM C.hsH r'.2 d_prev.2 hmB_mul hmB_T h1H hHT
    -- So r' = d_prev AND q2 + cout = 1!
    -- Therefore q + cout = (q1 + q2) + cout = bp + (q2 + cout) = bp + 1 = b!!
    have hbp1 : Add bp (C.std 1) b.1 := (add_one_iff_isSucc C).mpr hbp
    rw [← hq2c_eq] at hbp1
    rw [← hq1_bp] at hbp1
    obtain ⟨q_chk, hq_chk, hqcout⟩ := (add_assoc C.hM q1 q2 (bVal C cout) b.1).mpr ⟨q2cout, hq2cout, hbp1⟩
    rw [add_unique C.hM q1 q2 q_chk q.1 hq_chk hq] at hqcout
    exact ⟨Subtype.ext hr'_eq, addD_eq C ((add_zero_iff C).mpr rfl) hqcout
      ((mul_zero_left C.hM (C.std 0) C.hz0 C.H (C.std 0)).mpr rfl)
      ((add_zero_left C.hM (C.std 0) C.hz0 b.1 b.1).mpr rfl)⟩

-- ============================================================================
-- Normalized base-H lists and operations on K
-- ============================================================================

private noncomputable def normL : List (D C) → List (D C)
  | [] => []
  | d :: rest =>
    open Classical in
    match normL rest with
    | [] => if d = dZero C then [] else [d]
    | r => d :: r

private lemma normL_idem (l : List (D C)) : normL C (normL C l) = normL C l := by
  classical
  induction l with
  | nil => rfl
  | cons d rest ih =>
    simp only [normL]
    cases h : normL C rest with
    | nil =>
      by_cases hd : d = dZero C
      · simp [hd, normL]
      · simp [hd, normL]
    | cons r rs =>
      rw [h] at ih
      conv_lhs => unfold normL
      rw [ih]

private lemma normL_cons_of_nil {d : D C} {rest : List (D C)} (h : normL C rest = []) :
    normL C (d :: rest) = open Classical in if d = dZero C then [] else [d] := by
  conv_lhs => unfold normL
  rw [h]

private lemma normL_cons_of_cons {d r : D C} {rest rs : List (D C)} (h : normL C rest = r :: rs) :
    normL C (d :: rest) = d :: r :: rs := by
  conv_lhs => unfold normL
  rw [h]

private lemma normL_cons_eq (d : D C) (rest : List (D C)) :
    normL C (d :: rest) = normL C (d :: normL C rest) := by
  simp only [normL, normL_idem]

private abbrev K (C : BaseCtx M) : Type := { l : List (D C) // normL C l = l }

private noncomputable def mkK (l : List (D C)) : K C := ⟨normL C l, normL_idem C l⟩

private noncomputable def zeroK : K C := ⟨[], rfl⟩

/-- Compare two lists of the same length (LSD first): MSB decides first. -/
private def leSameLen : List (D C) → List (D C) → Prop
  | [], [] => True
  | a :: as, b :: bs => (as = bs ∧ Le a.1 b.1) ∨ (as ≠ bs ∧ leSameLen as bs)
  | _, _ => False

private lemma leSameLen_refl (l : List (D C)) : leSameLen C l l := by
  induction l with
  | nil => trivial
  | cons a as _ => exact Or.inl ⟨rfl, C.hM.le_refl a.1⟩

private lemma leSameLen_antisymm : ∀ {l₁ l₂ : List (D C)},
    leSameLen C l₁ l₂ → leSameLen C l₂ l₁ → l₁ = l₂
  | [], [], _, _ => rfl
  | a :: as, b :: bs, h1, h2 => by
    rcases h1 with ⟨rfl, hab⟩ | ⟨hne, h1'⟩
    · rcases h2 with ⟨_, hba⟩ | ⟨hne, _⟩
      · congr 1; exact Subtype.ext (C.hM.le_antisymm a.1 b.1 hab hba)
      · exact absurd rfl hne
    · rcases h2 with ⟨rfl, _⟩ | ⟨_, h2'⟩
      · exact absurd rfl hne
      · exact absurd (leSameLen_antisymm h1' h2') hne
  | [], _ :: _, h1, _ => False.elim h1
  | _ :: _, [], h1, _ => False.elim h1

private lemma leSameLen_trans : ∀ {l₁ l₂ l₃ : List (D C)},
    leSameLen C l₁ l₂ → leSameLen C l₂ l₃ → leSameLen C l₁ l₃
  | [], [], [], _, _ => trivial
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    rcases h1 with ⟨rfl, hab⟩ | ⟨hne1, h1'⟩
    · rcases h2 with ⟨rfl, hbc⟩ | ⟨hne2, h2'⟩
      · exact Or.inl ⟨rfl, C.hM.le_trans a.1 b.1 c.1 hab hbc⟩
      · exact Or.inr ⟨hne2, h2'⟩
    · rcases h2 with ⟨rfl, _⟩ | ⟨hne2, h2'⟩
      · exact Or.inr ⟨hne1, h1'⟩
      · by_cases hac : as = cs
        · subst hac
          exact absurd (leSameLen_antisymm C h1' h2') hne1
        · exact Or.inr ⟨hac, leSameLen_trans h1' h2'⟩
  | [], _ :: _, _, h1, _ => False.elim h1
  | _ :: _, [], _, h1, _ => False.elim h1
  | [], [], _ :: _, _, h2 => False.elim h2
  | _ :: _, _ :: _, [], _, h2 => False.elim h2

private lemma leSameLen_total : ∀ {l₁ l₂ : List (D C)},
    l₁.length = l₂.length → leSameLen C l₁ l₂ ∨ leSameLen C l₂ l₁
  | [], [], _ => Or.inl trivial
  | a :: as, b :: bs, hlen => by
    have hlen' : as.length = bs.length := Nat.succ.inj hlen
    by_cases heq : as = bs
    · subst heq
      rcases C.hM.le_total a.1 b.1 with h | h
      · exact Or.inl (Or.inl ⟨rfl, h⟩)
      · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · rcases leSameLen_total hlen' with h | h
      · exact Or.inl (Or.inr ⟨heq, h⟩)
      · exact Or.inr (Or.inr ⟨Ne.symm heq, h⟩)

/-- Order on normalized lists: shorter length is strictly smaller; same length compares MSB-first. -/
private def leK (x y : K C) : Prop :=
  x.1.length < y.1.length ∨ (x.1.length = y.1.length ∧ leSameLen C x.1 y.1)

private lemma leK_refl (x : K C) : leK C x x :=
  Or.inr ⟨rfl, leSameLen_refl C x.1⟩

private lemma leK_trans (x y z : K C) (h1 : leK C x y) (h2 : leK C y z) : leK C x z := by
  rcases h1 with hlt1 | ⟨heq1, hsl1⟩
  · rcases h2 with hlt2 | ⟨heq2, _⟩
    · exact Or.inl (Nat.lt_trans hlt1 hlt2)
    · exact Or.inl (heq2 ▸ hlt1)
  · rcases h2 with hlt2 | ⟨heq2, hsl2⟩
    · exact Or.inl (heq1 ▸ hlt2)
    · exact Or.inr ⟨heq1.trans heq2, leSameLen_trans C hsl1 hsl2⟩

private lemma leK_antisymm (x y : K C) (h1 : leK C x y) (h2 : leK C y x) : x = y := by
  rcases h1 with hlt1 | ⟨heq1, hsl1⟩
  · rcases h2 with hlt2 | ⟨heq2, _⟩
    · exact absurd (Nat.lt_trans hlt1 hlt2) (Nat.lt_irrefl _)
    · exact absurd (heq2 ▸ hlt1) (Nat.lt_irrefl _)
  · rcases h2 with hlt2 | ⟨_, hsl2⟩
    · exact absurd (heq1 ▸ hlt2) (Nat.lt_irrefl _)
    · exact Subtype.ext (leSameLen_antisymm C hsl1 hsl2)

private lemma leK_total (x y : K C) : leK C x y ∨ leK C y x := by
  rcases Nat.lt_trichotomy x.1.length y.1.length with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases leSameLen_total C heq with h | h
    · exact Or.inl (Or.inr ⟨heq, h⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, h⟩)
  · exact Or.inr (Or.inl hgt)

private lemma zeroK_le (x : K C) : leK C (zeroK C) x := by
  unfold leK zeroK
  cases hx : x.1 with
  | nil => exact Or.inr ⟨rfl, trivial⟩
  | cons _ _ => exact Or.inl (Nat.zero_lt_succ _)

/-- List successor (LSD first). -/
private noncomputable def succL : List (D C) → List (D C)
  | [] => [dOne C]
  | a :: rest =>
    let (a', c) := succD C a
    if c then dZero C :: succL rest else a' :: rest

private lemma normL_succL (l : List (D C)) : normL C (succL C l) = succL C (normL C l) := by
  classical
  induction l with
  | nil =>
    have h10 : dOne C ≠ dZero C := fun h => (C.hstep 0).1 (congrArg Subtype.val h).symm
    simp [succL, normL, h10]
  | cons a rest ih =>
    simp only [succL, normL]
    cases hr : normL C rest with
    | nil =>
      by_cases ha : a = dZero C
      · subst ha
        -- succD 0 = (1, false)
        have hs0 : succD C (dZero C) = (dOne C, false) :=
          addD_eq C ((add_zero_iff C).mpr rfl) ((add_one_iff_isSucc C).mpr (C.hstep 0))
            ((mul_zero_left C.hM (C.std 0) C.hz0 C.H (C.std 0)).mpr rfl)
            ((add_zero_left C.hM (C.std 0) C.hz0 (C.std 1) (C.std 1)).mpr rfl)
        have h10 : dOne C ≠ dZero C := fun h => (C.hstep 0).1 (congrArg Subtype.val h).symm
        simp [hs0, succL, normL, hr, h10]
      · by_cases htop : a = dTop C
        · subst htop
          have hst : succD C (dTop C) = (dZero C, true) := addD_true_top_zero C
          have h10 : dOne C ≠ dZero C := fun h => (C.hstep 0).1 (congrArg Subtype.val h).symm
          rw [hr] at ih
          simp only [hst, ↓reduceIte, normL, ih, succL, ha, h10]
        · obtain ⟨a', haa', hsa⟩ := addD_true_zero C a htop
          have ha'0 : a' ≠ dZero C := fun h =>
            isSucc_not_le C.hM haa' (h ▸ C.hz0 a.1)
          simp only [succD, hsa, Bool.false_eq_true, ↓reduceIte, normL, hr, ha, ha'0]
          simp [succL, succD, hsa]
    | cons r rs =>
      by_cases htop : a = dTop C
      · subst htop
        have hst : succD C (dTop C) = (dZero C, true) := addD_true_top_zero C
        rw [hr] at ih
        have hne_nil : succL C (r :: rs) ≠ [] := by
          simp only [succL]; cases (succD C r).2 <;> simp
        have hgoal : normL C (dZero C :: succL C rest) = dZero C :: succL C (r :: rs) := by
          conv_lhs => unfold normL
          rw [ih]
          cases hs : succL C (r :: rs) with
          | nil => exact absurd hs hne_nil
          | cons x xs => rfl
        simpa only [succL, hst, ↓reduceIte] using hgoal
      · obtain ⟨a', _, hsa⟩ := addD_true_zero C a htop
        simp only [succD, hsa, Bool.false_eq_true, ↓reduceIte, normL, hr, succL]

private noncomputable def succK (x : K C) : K C :=
  ⟨succL C x.1, by rw [normL_succL, x.2]⟩

/-- Ripple-carry list addition `addCarry c xs ys`. -/
private noncomputable def addCarry : Bool → List (D C) → List (D C) → List (D C)
  | false, [], ys => ys
  | true, [], ys => succL C ys
  | false, xs, [] => xs
  | true, xs, [] => succL C xs
  | c, a :: as, b :: bs =>
    let (r, c') := addD C c a b
    r :: addCarry c' as bs

private lemma addCarry_nil_left (c : Bool) (ys : List (D C)) :
    addCarry C c [] ys = if c then succL C ys else ys := by
  cases c <;> rfl

private lemma addCarry_nil_right (c : Bool) (xs : List (D C)) :
    addCarry C c xs [] = if c then succL C xs else xs := by
  cases c <;> cases xs <;> rfl

private lemma addCarry_comm (c : Bool) (xs ys : List (D C)) :
    addCarry C c xs ys = addCarry C c ys xs := by
  induction xs generalizing c ys with
  | nil => rw [addCarry_nil_left, addCarry_nil_right]
  | cons a as ih =>
    cases ys with
    | nil => rw [addCarry_nil_right, addCarry_nil_left]
    | cons b bs =>
      simp only [addCarry, addD_comm C c a b, ih]

private lemma normL_addCarry (c : Bool) (xs ys : List (D C)) :
    normL C (addCarry C c xs ys) = normL C (addCarry C c (normL C xs) (normL C ys)) := by
  classical
  induction xs generalizing c ys with
  | nil =>
    cases c <;> simp [addCarry, normL, normL_idem, normL_succL]
  | cons a as ih =>
    cases ys with
    | nil =>
      have hnil : normL C [] = [] := rfl
      rw [hnil]
      cases c <;> simp [addCarry_nil_right, normL_idem, normL_succL]
    | cons b bs =>
      have h1 : normL C (addCarry C c (a :: as) (b :: bs)) =
          normL C ((addD C c a b).1 :: normL C (addCarry C (addD C c a b).2 (normL C as) (normL C bs))) := by
        simp only [addCarry]
        rw [normL_cons_eq, ih]
      cases has : normL C as with
      | nil =>
        cases hbs : normL C bs with
        | nil =>
          rw [normL_cons_of_nil C has, normL_cons_of_nil C hbs]
          by_cases ha : a = dZero C
          · by_cases hb : b = dZero C
            · subst ha hb
              simp only [↓reduceIte]
              cases c
              · have h00 : addD C false (dZero C) (dZero C) = (dZero C, false) := addD_zero_right C (dZero C)
                rw [h1, h00, has, hbs]; simp [addCarry, normL]
              · have h01 : addD C true (dZero C) (dZero C) = (dOne C, false) :=
                  addD_eq C ((add_zero_iff C).mpr rfl) ((add_one_iff_isSucc C).mpr (C.hstep 0))
                    ((mul_zero_left C.hM (C.std 0) C.hz0 C.H (C.std 0)).mpr rfl)
                    ((add_zero_left C.hM (C.std 0) C.hz0 (C.std 1) (C.std 1)).mpr rfl)
                have h10 : dOne C ≠ dZero C := fun h => (C.hstep 0).1 (congrArg Subtype.val h).symm
                rw [h1, h01, has, hbs]; simp [addCarry, normL, succL, h10]
            · subst ha
              simp only [↓reduceIte, hb]
              cases c
              · rw [h1, addD_zero_left, has, hbs]; simp [addCarry, normL, hb]
              · rw [h1, has, hbs]
                have hcomm : addD C true (dZero C) b = succD C b := by rw [addD_comm]; rfl
                rw [hcomm]
                cases htop : (succD C b).2
                · simp [addCarry, succL, htop, normL]
                · have hbt : b = dTop C := by
                    by_contra hne
                    obtain ⟨_, _, hs⟩ := addD_true_zero C b hne
                    simp [succD, hs] at htop
                  subst hbt
                  have h10 : dOne C ≠ dZero C := fun h => (C.hstep 0).1 (congrArg Subtype.val h).symm
                  simp [addCarry, succL, addD_true_top_zero C, succD, normL, h10]
          · by_cases hb : b = dZero C
            · subst hb
              simp only [↓reduceIte, ha]
              cases c
              · rw [h1, addD_zero_right, has, hbs]; simp [addCarry, normL, ha]
              · rw [h1, has, hbs]
                change normL C ((succD C a).1 :: normL C (addCarry C (succD C a).2 [] [])) =
                  normL C (addCarry C true [a] [])
                cases htop : (succD C a).2
                · simp [addCarry, succL, htop, normL]
                · have hat : a = dTop C := by
                    by_contra hne
                    obtain ⟨_, _, hs⟩ := addD_true_zero C a hne
                    simp [succD, hs] at htop
                  subst hat
                  have h10 : dOne C ≠ dZero C := fun h => (C.hstep 0).1 (congrArg Subtype.val h).symm
                  simp [addCarry, succL, addD_true_top_zero C, succD, normL, h10]
            · simp only [ha, hb, ↓reduceIte]
              rw [h1, has, hbs]; simp only [addCarry]; rw [← normL_cons_eq]
        | cons r rs =>
          rw [normL_cons_of_nil C has, normL_cons_of_cons C hbs]
          by_cases ha : a = dZero C
          · subst ha
            simp only [↓reduceIte]
            cases c
            · rw [h1, addD_zero_left, has, hbs]; simp only [addCarry]
              rw [← normL_cons_eq, ← normL_cons_of_cons C hbs, normL_idem]
            · rw [h1, has, hbs]
              have hcomm : addD C true (dZero C) b = succD C b := by rw [addD_comm]; rfl
              rw [hcomm]
              change normL C ((succD C b).1 :: normL C (addCarry C (succD C b).2 [] (r :: rs))) =
                normL C (succL C (b :: r :: rs))
              cases htop : (succD C b).2
              · simp only [addCarry, succL, htop, Bool.false_eq_true, ↓reduceIte]
                rw [← normL_cons_eq]
              · have hbt : b = dTop C := by
                  by_contra hne
                  obtain ⟨_, _, hs⟩ := addD_true_zero C b hne
                  simp [succD, hs] at htop
                subst hbt
                simp only [addCarry, succL, addD_true_top_zero C, succD, ↓reduceIte]
                rw [← normL_cons_eq]
          · simp only [ha, ↓reduceIte]
            rw [h1, has, hbs]; simp only [addCarry]; rw [← normL_cons_eq]
      | cons l ls =>
        cases hbs : normL C bs with
        | nil =>
          rw [normL_cons_of_cons C has, normL_cons_of_nil C hbs]
          by_cases hb : b = dZero C
          · subst hb
            simp only [↓reduceIte]
            cases c
            · rw [h1, addD_zero_right, has, hbs]; simp only [addCarry]
              rw [← normL_cons_eq, ← normL_cons_of_cons C has, normL_idem]
            · rw [h1, has, hbs]
              change normL C ((succD C a).1 :: normL C (addCarry C (succD C a).2 (l :: ls) [])) =
                normL C (succL C (a :: l :: ls))
              cases htop : (succD C a).2
              · simp only [addCarry, succL, htop, Bool.false_eq_true, ↓reduceIte]
                rw [← normL_cons_eq]
              · have hat : a = dTop C := by
                  by_contra hne
                  obtain ⟨_, _, hs⟩ := addD_true_zero C a hne
                  simp [succD, hs] at htop
                subst hat
                simp only [addCarry, succL, addD_true_top_zero C, succD, ↓reduceIte]
                rw [← normL_cons_eq]
          · simp only [hb, ↓reduceIte]
            rw [h1, has, hbs]; simp only [addCarry]; rw [← normL_cons_eq]
        | cons r rs =>
          rw [normL_cons_of_cons C has, normL_cons_of_cons C hbs]
          rw [h1, has, hbs]; simp only [addCarry]; rw [← normL_cons_eq]

/-- `addCarry true xs ys = succL (addCarry false xs ys)`. -/
private lemma addCarry_true_eq_succL (xs ys : List (D C)) :
    addCarry C true xs ys = succL C (addCarry C false xs ys) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a as ih =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      simp only [addCarry, succL]
      have h := addD_true_eq_succ_addD C a b
      dsimp only at h
      rw [h]
      cases hc1 : (addD C false a b).2 <;> cases hc2 : (succD C (addD C false a b).1).2
      · simp [hc1, hc2]
      · have hrt : (addD C false a b).1 = dTop C := by
          by_contra hne
          obtain ⟨_, _, hs⟩ := addD_true_zero C _ hne
          simp [succD, hs] at hc2
        simp [hc1, hc2, hrt, succD, addD_true_top_zero C, ih]
      · simp [hc1, hc2]
      · -- Both c1 = true and c2 = true is impossible (addD false a b = (dTop, true) means a+b = 2s+1 > 2s!)
        exfalso
        have hrt : (addD C false a b).1 = dTop C := by
          by_contra hne
          obtain ⟨_, _, hs⟩ := addD_true_zero C _ hne
          simp [succD, hs] at hc2
        obtain ⟨w1, w2, m, hw1, hw2, hm, hr⟩ := addD_spec C false a b
        rw [(add_zero_iff C).mp hw2] at hr
        rw [hc1] at hm
        rw [hrt] at hr
        have h1H : Mul (C.std 1) C.H C.H := (mul_comm C.hM C.H (C.std 1) C.H).mp
          ((mul_one_right C.hM C.hz0 (C.hstep 0) C.H C.H).mpr rfl)
        rw [mul_unique C.hM (C.std 1) C.H m C.H (by simpa [bVal] using hm) h1H] at hr
        obtain ⟨ss, hss, _⟩ := s_add_s_exists C
        obtain ⟨t1, ht1, h1le⟩ := add_downward_left C.hM C.s a.1 C.s ss a.2 hss
        obtain ⟨t2, ht2, h2le⟩ := add_downward_right C.hM a.1 C.s b.1 t1 b.2 ht1
        have hw1ss : Le w1 ss := (add_unique C.hM a.1 b.1 w1 t2 hw1 ht2) ▸ C.hM.le_trans _ _ _ h2le h1le
        obtain ⟨v, hv, hvw1⟩ := (add_succ_left C.hM C.s C.H C.hsH C.s w1).mp hr
        rw [add_unique C.hM C.s C.s v ss hv hss] at hvw1
        exact isSucc_not_le C.hM hvw1 hw1ss

private lemma addCarry_succL_right (xs ys : List (D C)) :
    addCarry C false xs (succL C ys) = succL C (addCarry C false xs ys) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a as ih =>
    cases ys with
    | nil =>
      -- addCarry false (a :: as) [dOne] = succL (a :: as)
      simp only [succL, addCarry]
      have h1 : addD C false a (dOne C) = succD C a :=
        addD_succ_right C a (dZero C) (dOne C) (C.hstep 0)
      rw [h1]
      cases htop : (succD C a).2
      · simp [addCarry_nil_right]
      · have hat : a = dTop C := by
          by_contra hne
          obtain ⟨_, _, hs⟩ := addD_true_zero C a hne
          simp [succD, hs] at htop
        subst hat
        simp [addD_true_top_zero C, succD, addCarry_nil_right]
    | cons b bs =>
      simp only [succL]
      by_cases hbt : b = dTop C
      · subst hbt
        simp only [addD_true_top_zero C, succD, ↓reduceIte, addCarry]
        rw [addD_zero_right, ih, ← addCarry_true_eq_succL]
        have hstep := addD_true_top C a
        have h2 := addD_true_eq_succ_addD C a (dTop C)
        dsimp only at h2
        rw [hstep] at h2
        -- Wait: we want (a :: addCarry true as bs) = succL ((addD false a dTop).1 :: addCarry (addD false a dTop).2 as bs)
        -- Actually: addCarry true (a :: as) (dTop :: bs) = a :: addCarry true as bs!
        -- And by addCarry_true_eq_succL, addCarry true (a :: as) (dTop :: bs) = succL (addCarry false (a :: as) (dTop :: bs))!
        have h3 := addCarry_true_eq_succL C (a :: as) (dTop C :: bs)
        simp only [addCarry, hstep] at h3
        exact h3
      · obtain ⟨b', hbb', hsb⟩ := addD_true_zero C b hbt
        simp only [succD, hsb, Bool.false_eq_true, ↓reduceIte, addCarry]
        rw [addD_succ_right C a b b' hbb']
        exact addCarry_true_eq_succL C (a :: as) (b :: bs)

private lemma addCarry_assoc_gen (c1 c2 : Bool) (xs ys zs : List (D C)) :
    addCarry C c2 (addCarry C c1 xs ys) zs = addCarry C c1 xs (addCarry C c2 ys zs) := by
  -- Helper: swapping c1 and c2 in addCarry c2 (addCarry c1 xs ys) zs
  have swap_carries : ∀ (b1 b2 : Bool) (u v w : List (D C)),
      addCarry C b2 (addCarry C b1 u v) w = addCarry C b1 (addCarry C b2 u v) w := by
    intro b1 b2 u v w
    cases b1 <;> cases b2
    · rfl
    · rw [addCarry_true_eq_succL, addCarry_true_eq_succL]
      conv_rhs => rw [addCarry_comm, addCarry_succL_right, addCarry_comm]
    · rw [addCarry_true_eq_succL, addCarry_true_eq_succL]
      conv_lhs => rw [addCarry_comm, addCarry_succL_right, addCarry_comm]
    · rfl
  induction xs generalizing c1 c2 ys zs with
  | nil =>
    cases c1
    · rfl
    · simp only [addCarry_nil_left, ↓reduceIte]
      cases c2
      · rw [addCarry_comm C false (succL C ys) zs, addCarry_succL_right, addCarry_comm C false zs ys]
      · rw [addCarry_true_eq_succL, addCarry_true_eq_succL,
          addCarry_comm C false (succL C ys) zs, addCarry_succL_right, addCarry_comm C false zs ys]
  | cons a as ih =>
    cases ys with
    | nil =>
      cases c1 <;> cases c2
      · rfl
      · simp only [addCarry_nil_right, addCarry_nil_left, ↓reduceIte, Bool.false_eq_true]
        rw [addCarry_succL_right, ← addCarry_true_eq_succL]
      · simp only [addCarry_nil_right, addCarry_nil_left, ↓reduceIte, Bool.false_eq_true]
        rw [addCarry_comm C false (succL C (a :: as)) zs, addCarry_succL_right,
          addCarry_comm C false zs (a :: as), ← addCarry_true_eq_succL]
      · simp only [addCarry_nil_right, addCarry_nil_left, ↓reduceIte]
        rw [addCarry_true_eq_succL, addCarry_true_eq_succL, addCarry_succL_right,
          addCarry_comm C false (succL C (a :: as)) zs, addCarry_succL_right,
          addCarry_comm C false zs (a :: as)]
    | cons b bs =>
      cases zs with
      | nil =>
        cases c1 <;> cases c2
        · rfl
        · simp only [addCarry_nil_right, ↓reduceIte, Bool.false_eq_true]
          rw [addCarry_succL_right]
        · simp only [addCarry_nil_right, ↓reduceIte, Bool.false_eq_true]
        · simp only [addCarry_nil_right, ↓reduceIte]
          rw [addCarry_true_eq_succL, addCarry_true_eq_succL, addCarry_succL_right]
      | cons d ds =>
        simp only [addCarry]
        obtain ⟨hr, hkj⟩ := addD_assoc_carry C c1 c2 a b d
        rw [hr]
        congr 1
        rcases hkj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, swap_carries]; exact ih _ _ bs ds
        · rw [h1, h2]; exact ih _ _ bs ds

private noncomputable def addK (x y : K C) : K C := mkK C (addCarry C false x.1 y.1)

private lemma addK_comm (x y : K C) : addK C x y = addK C y x := by
  simp only [addK, addCarry_comm]

private lemma addK_assoc (x y z : K C) : addK C (addK C x y) z = addK C x (addK C y z) := by
  apply Subtype.ext
  simp only [addK, mkK]
  conv_lhs => rw [← z.2, ← normL_addCarry C false (addCarry C false x.1 y.1) z.1]
  conv_rhs => rw [← x.2, ← normL_addCarry C false x.1 (addCarry C false y.1 z.1)]
  rw [addCarry_assoc_gen]

private lemma addK_zero_right (x : K C) : addK C x (zeroK C) = x :=
  Subtype.ext (by simp [addK, mkK, zeroK, addCarry_nil_right, x.2])

private lemma addK_succ_right (x y : K C) : addK C x (succK C y) = succK C (addK C x y) := by
  apply Subtype.ext
  simp only [addK, succK, mkK]
  rw [addCarry_succL_right, normL_succL]

/-- Helper: `x ≤ succK x` and `IsSucc` characterization on `K`. -/
private lemma leSameLen_succL_same_len {l : List (D C)} (hlen : (succL C l).length = l.length) :
    leSameLen C l (succL C l) ∧ l ≠ succL C l ∧
      ∀ w : List (D C), w.length = l.length → leSameLen C l w → w ≠ l → leSameLen C (succL C l) w := by
  induction l with
  | nil => simp [succL] at hlen
  | cons a rest ih =>
    simp only [succL] at hlen ⊢
    by_cases hat : a = dTop C
    · subst hat
      simp only [addD_true_top_zero C, succD, ↓reduceIte, List.length_cons] at hlen ⊢
      have hlen' : (succL C rest).length = rest.length := Nat.succ.inj hlen
      obtain ⟨h1, hne, hmin⟩ := ih hlen'
      refine ⟨Or.inr ⟨hne, h1⟩, fun heq => hne (List.cons.inj heq).2, fun w hw hlw hwl => ?_⟩
      cases w with
      | nil => simp at hw
      | cons b bs =>
        have hbs : bs.length = rest.length := Nat.succ.inj hw
        rcases hlw with ⟨rfl, htb⟩ | ⟨hne', hle'⟩
        · have hbe : b = dTop C := Subtype.ext (C.hM.le_antisymm _ _ b.2 htb)
          subst hbe
          exact absurd rfl hwl
        · have hsle : leSameLen C (succL C rest) bs := hmin bs hbs hle' (Ne.symm hne')
          by_cases hseq : succL C rest = bs
          · subst hseq; exact Or.inl ⟨rfl, C.hz0 b.1⟩
          · exact Or.inr ⟨hseq, hsle⟩
    · obtain ⟨a', haa', hsa⟩ := addD_true_zero C a hat
      simp only [succD, hsa, Bool.false_eq_true, ↓reduceIte]
      refine ⟨Or.inl ⟨rfl, haa'.2.1⟩, fun heq => haa'.1 (congrArg Subtype.val (List.cons.inj heq).1),
        fun w hw hlw hwl => ?_⟩
      cases w with
      | nil => simp at hw
      | cons b bs =>
        rcases hlw with ⟨rfl, hab⟩ | ⟨hne', hle'⟩
        · have hba : b.1 ≠ a.1 := fun h => hwl (congrArg (· :: rest) (Subtype.ext h))
          exact Or.inl ⟨rfl, (succ_le_iff C.hM haa').mpr ⟨hab, hba⟩⟩
        · exact Or.inr ⟨hne', hle'⟩

private lemma succL_length_cases (l : List (D C)) :
    (succL C l).length = l.length ∨
      ((succL C l).length = l.length + 1 ∧ succL C l = List.replicate l.length (dZero C) ++ [dOne C] ∧
        l = List.replicate l.length (dTop C)) := by
  induction l with
  | nil => exact Or.inr ⟨rfl, rfl, rfl⟩
  | cons a rest ih =>
    simp only [succL]
    by_cases hat : a = dTop C
    · subst hat
      simp only [addD_true_top_zero C, succD, ↓reduceIte, List.length_cons]
      rcases ih with h | ⟨hl, hs, hr⟩
      · exact Or.inl (congrArg Nat.succ h)
      · exact Or.inr ⟨congrArg Nat.succ hl, by rw [List.replicate_succ, List.cons_append, ← hs],
          by rw [List.replicate_succ, ← hr]⟩
    · obtain ⟨a', _, hsa⟩ := addD_true_zero C a hat
      simp only [succD, hsa, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Or.inl trivial

private lemma leSameLen_replicate_top (l : List (D C)) :
    leSameLen C l (List.replicate l.length (dTop C)) := by
  induction l with
  | nil => trivial
  | cons a rest ih =>
    simp only [List.length_cons, List.replicate_succ]
    by_cases h : rest = List.replicate rest.length (dTop C)
    · rw [← h]; exact Or.inl ⟨rfl, a.2⟩
    · exact Or.inr ⟨h, ih⟩

private lemma leSameLen_zero_one (l : List (D C)) (hnorm : normL C l = l)
    (hlen : l.length = n + 1) :
    leSameLen C (List.replicate n (dZero C) ++ [dOne C]) l := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp at hlen
    | cons a rest =>
      have hr : rest = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen)
      subst hr
      have ha0 : a ≠ dZero C := by
        intro h; subst h; simp [normL] at hnorm
      have h1a : Le (C.std 1) a.1 :=
        (succ_le_iff C.hM (C.hstep 0)).mpr ⟨C.hz0 a.1, fun h => ha0 (Subtype.ext h)⟩
      exact Or.inl ⟨rfl, h1a⟩
  | succ k ih =>
    cases l with
    | nil => simp at hlen
    | cons a rest =>
      have hlen' : rest.length = k + 1 := Nat.succ.inj hlen
      have hnorm' : normL C rest = rest := by
        have hne : rest ≠ [] := fun h => by simp [h] at hlen'
        simp only [normL] at hnorm
        cases hnr : normL C rest with
        | nil =>
          rw [hnr] at hnorm
          by_cases ha : a = dZero C
          · simp [ha] at hnorm
          · simp [ha] at hnorm; exact absurd hnorm hne
        | cons x xs =>
          rw [hnr] at hnorm
          exact (List.cons.inj hnorm).2
      have htail := ih rest hnorm' hlen'
      simp only [List.replicate_succ, List.cons_append]
      by_cases heq : List.replicate k (dZero C) ++ [dOne C] = rest
      · exact Or.inl ⟨heq, C.hz0 a.1⟩
      · exact Or.inr ⟨heq, htail⟩

private lemma isSuccK_succK (x : K C) :
    x ≠ succK C x ∧ leK C x (succK C x) ∧
      ∀ w : K C, leK C x w → w ≠ x → leK C (succK C x) w := by
  rcases succL_length_cases C x.1 with hsame | ⟨hinc, hrep_s, hrep_x⟩
  · obtain ⟨h1, hne, hmin⟩ := leSameLen_succL_same_len C hsame
    refine ⟨fun h => hne (congrArg Subtype.val h), Or.inr ⟨hsame.symm, h1⟩, fun w hxw hwx => ?_⟩
    rcases hxw with hlt | ⟨heq, hsl⟩
    · exact Or.inl (hsame.symm ▸ hlt)
    · exact Or.inr ⟨hsame.trans heq, hmin w.1 heq.symm hsl (fun h => hwx (Subtype.ext h))⟩
  · refine ⟨fun h => by have := congrArg (fun u : K C => u.1.length) h; simp [succK] at this; omega,
      Or.inl (by simp [succK, hinc]), fun w hxw hwx => ?_⟩
    rcases hxw with hlt | ⟨heq, hsl⟩
    · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt' | heq'
      · exact Or.inl (by simp [succK, hinc, hlt'])
      · refine Or.inr ⟨by simp [succK, hinc]; exact heq', ?_⟩
        simp only [succK, hrep_s]
        exact leSameLen_zero_one C w.1 w.2 heq'.symm
    · exfalso
      have htop : leSameLen C w.1 x.1 := by
        rw [hrep_x, heq]
        exact leSameLen_replicate_top C w.1
      exact hwx (Subtype.ext (leSameLen_antisymm C htop hsl))

private lemma leK_addK_left (x y : K C) : leK C x (addK C x y) := by
  -- Prove by list induction on y.1 using `addK_zero_right`, `addK_succ_right`?
  -- No, M is non-standard so induct on y.1 length / digits!
  -- Actually prove directly on lists: for any c, normL x ≤ normL (addCarry c x y)!
  -- Even simpler: prove `leK x (mkK (addCarry false x.1 ys))` by induction on `ys`?
  -- Wait: if y = b :: bs, addK x (b :: bs) = addK (addK x [b]) (0 :: bs).
  -- Let us prove directly on normalized lengths + leSameLen by induction on `x.1` and `y.1`!
  suffices h : ∀ (c : Bool) (xs ys : List (D C)),
      leK C (mkK C xs) (mkK C (addCarry C c xs ys)) by
    have := h false x.1 y.1
    simpa [mkK, x.2, addK] using this
  intro c xs ys
  -- Reduce to c = false via addCarry_true_eq_succL and isSuccK_succK!
  have hfalse : ∀ (u v : List (D C)), leK C (mkK C u) (mkK C (addCarry C false u v)) := by
    classical
    intro u v
    induction u generalizing v with
    | nil => exact zeroK_le C _
    | cons a us ih =>
      cases v with
      | nil => exact leK_refl C _
      | cons b vs =>
        set r := (addD C false a b).1
        set c' := (addD C false a b).2
        have htail : leK C (mkK C us) (mkK C (addCarry C c' us vs)) := by
          cases hc' : c'
          · exact ih vs
          · rw [addCarry_true_eq_succL]
            have hsm : mkK C (succL C (addCarry C false us vs)) = succK C (mkK C (addCarry C false us vs)) :=
              Subtype.ext (normL_succL C _)
            rw [hsm]
            exact leK_trans C _ _ _ (ih vs) (isSuccK_succK C (mkK C (addCarry C false us vs))).2.1
        have htail_strict : c' = true → mkK C us ≠ mkK C (addCarry C c' us vs) := by
          intro hc' heq
          rw [hc', addCarry_true_eq_succL] at heq
          have h1 := ih vs
          have h2 := isSuccK_succK C (mkK C (addCarry C false us vs))
          have h3 : leK C (succK C (mkK C (addCarry C false us vs))) (mkK C (addCarry C false us vs)) := by
            have heq' : mkK C us = succK C (mkK C (addCarry C false us vs)) := by
              apply Subtype.ext; simpa [mkK, succK, normL_succL] using heq
            exact heq' ▸ h1
          exact h2.1 (leK_antisymm C _ _ h2.2.1 h3)
        have har : c' = false → Le a.1 r.1 := by
          intro hc'
          have hc'' : (addD C false a b).2 = false := hc'
          obtain ⟨w1, w2, m, hw1, hw2, hm, hmr⟩ := addD_spec C false a b
          rw [(add_zero_iff C).mp hw2] at hmr
          have hm0 : m = C.std 0 := (mul_zero_left C.hM (C.std 0) C.hz0 C.H m).mp
            (by simpa [bVal, hc''] using hm)
          rw [hm0] at hmr
          have hw1r : w1 = r.1 := (add_zero_left C.hM (C.std 0) C.hz0 r.1 w1).mp hmr
          exact hw1r ▸ add_le_left C.hM a.1 b.1 w1 hw1
        change leK C (mkK C (a :: us)) (mkK C (r :: addCarry C c' us vs))
        set t1 := normL C us
        set t2 := normL C (addCarry C c' us vs)
        have ht12 : leK C ⟨t1, normL_idem C us⟩ ⟨t2, normL_idem C _⟩ := htail
        rcases ht12 with hlt | ⟨heqlen, hsl⟩
        · have hlt' : t1.length < t2.length := hlt
          cases ht2 : t2 with
          | nil => rw [ht2] at hlt'; simp at hlt'
          | cons y ys =>
            have hrhs : (mkK C (r :: addCarry C c' us vs)).1 = r :: y :: ys := normL_cons_of_cons C ht2
            cases ht1 : t1 with
            | nil =>
              have hlhs : (mkK C (a :: us)).1 = if a = dZero C then [] else [a] := normL_cons_of_nil C ht1
              by_cases ha0 : a = dZero C
              · exact Or.inl (by rw [hlhs, hrhs]; simp [ha0])
              · exact Or.inl (by rw [hlhs, hrhs]; simp [ha0])
            | cons x xs =>
              have hlhs : (mkK C (a :: us)).1 = a :: x :: xs := normL_cons_of_cons C ht1
              rw [ht1, ht2] at hlt'
              exact Or.inl (by simp [hlhs, hrhs]; exact Nat.lt_of_succ_lt_succ hlt')
        · have heqlen' : t1.length = t2.length := heqlen
          have hsl' : leSameLen C t1 t2 := hsl
          by_cases hteq : t1 = t2
          · have hc'f : c' = false := by
              cases hc : c'
              · rfl
              · exact absurd (Subtype.ext hteq) (htail_strict hc)
            have hle_ar : Le a.1 r.1 := har hc'f
            cases ht1 : t1 with
            | nil =>
              have ht2 : t2 = [] := hteq.symm.trans ht1
              have hlhs : (mkK C (a :: us)).1 = if a = dZero C then [] else [a] := normL_cons_of_nil C ht1
              have hrhs : (mkK C (r :: addCarry C c' us vs)).1 = if r = dZero C then [] else [r] := normL_cons_of_nil C ht2
              by_cases ha0 : a = dZero C
              · have h0 : mkK C (a :: us) = zeroK C := Subtype.ext (hlhs.trans (by simp [ha0, zeroK]))
                rw [h0]; exact zeroK_le C _
              · have hr0 : r ≠ dZero C := fun hr0 => by
                  have hrv : r.1 = C.std 0 := congrArg Subtype.val hr0
                  rw [hrv] at hle_ar
                  exact ha0 (Subtype.ext (C.hM.le_antisymm a.1 (C.std 0) hle_ar (C.hz0 a.1)))
                exact Or.inr ⟨by simp [hlhs, hrhs, ha0, hr0],
                  by simp [hlhs, hrhs, ha0, hr0, leSameLen, hle_ar]⟩
            | cons x xs =>
              have ht2 : t2 = x :: xs := hteq.symm.trans ht1
              have hlhs : (mkK C (a :: us)).1 = a :: x :: xs := normL_cons_of_cons C ht1
              have hrhs : (mkK C (r :: addCarry C c' us vs)).1 = r :: x :: xs := normL_cons_of_cons C ht2
              exact Or.inr ⟨by simp [hlhs, hrhs],
                by simp [hlhs, hrhs, leSameLen, hle_ar]⟩
          · cases ht1 : t1 with
            | nil =>
              have ht2 : t2 = [] := List.eq_nil_of_length_eq_zero (by rw [ht1] at heqlen'; exact heqlen'.symm)
              exact absurd (ht1.trans ht2.symm) hteq
            | cons x xs =>
              cases ht2 : t2 with
              | nil => rw [ht1, ht2] at heqlen'; simp at heqlen'
              | cons y ys =>
                have hlhs : (mkK C (a :: us)).1 = a :: x :: xs := normL_cons_of_cons C ht1
                have hrhs : (mkK C (r :: addCarry C c' us vs)).1 = r :: y :: ys := normL_cons_of_cons C ht2
                rw [ht1, ht2] at heqlen' hteq hsl'
                exact Or.inr ⟨by simp [hlhs, hrhs]; exact Nat.succ.inj heqlen',
                  by simp only [hlhs, hrhs, leSameLen]; exact Or.inr ⟨hteq, hsl'⟩⟩
  cases c
  · exact hfalse xs ys
  · rw [addCarry_true_eq_succL]
    exact leK_trans C _ _ _ (hfalse xs ys)
      (by simpa [succK, mkK, normL_succL] using (isSuccK_succK C (mkK C (addCarry C false xs ys))).2.1)

/-- Single-digit list multiplication with carry: computes `a * xs + c`. -/
private noncomputable def mulDigitL (a : D C) : D C → List (D C) → List (D C)
  | c, [] => [c]
  | c, b :: bs =>
    let (q, r) := mulAddD C a b c
    r :: mulDigitL a q bs

private lemma normL_mulDigitL_zero (c : D C) (xs : List (D C)) :
    normL C (mulDigitL C (dZero C) c xs) = normL C [c] := by
  classical
  induction xs generalizing c with
  | nil => rfl
  | cons b bs ih =>
    simp only [mulDigitL, mulAddD_zero_left]
    rw [normL_cons_eq, ih (dZero C)]
    simp [normL]

private lemma normL_mulDigitL_arg (a c : D C) (xs : List (D C)) :
    normL C (mulDigitL C a c xs) = normL C (mulDigitL C a c (normL C xs)) := by
  classical
  induction xs generalizing c with
  | nil => rfl
  | cons b bs ih =>
    have h1 : normL C (mulDigitL C a c (b :: bs)) =
        normL C ((mulAddD C a b c).2 :: normL C (mulDigitL C a (mulAddD C a b c).1 (normL C bs))) := by
      simp only [mulDigitL]; rw [normL_cons_eq, ih]
    cases hbs : normL C bs with
    | nil =>
      rw [normL_cons_of_nil C hbs]
      by_cases hb : b = dZero C
      · subst hb
        simp only [↓reduceIte]
        rw [h1, mulAddD_zero_right, hbs]
        have h0 : normL C [dZero C] = [] := by simp [normL]
        simp only [mulDigitL, h0]
      · simp only [hb, ↓reduceIte]
        rw [h1, hbs]; simp only [mulDigitL]; rw [← normL_cons_eq]
    | cons r rs =>
      rw [normL_cons_of_cons C hbs]
      rw [h1, hbs]; simp only [mulDigitL]; rw [← normL_cons_eq]

private lemma addCarry_mulDigitL_succ {a a' : D C} (haa' : IsSucc a.1 a'.1) :
    ∀ (cin : Bool) (c c_next : D C) (xs : List (D C)),
      addD C cin c (dZero C) = (c_next, false) →
      normL C (addCarry C cin (mulDigitL C a c xs) xs) = normL C (mulDigitL C a' c_next xs) := by
  intro cin c c_next xs hcc
  induction xs generalizing cin c c_next with
  | nil =>
    simp only [mulDigitL, addCarry_nil_right]
    cases cin
    · have hc_eq : c = c_next := by
        have h := addD_zero_right C c; rw [hcc] at h; exact (Prod.mk.inj h).1.symm
      rw [hc_eq]; simp
    · simp only [↓reduceIte, succL]
      change normL C (if (succD C c).2 then dZero C :: succL C [] else (succD C c).1 :: []) = _
      have hsc : succD C c = (c_next, false) := hcc
      simp [hsc]
  | cons b bs ih =>
    simp only [mulDigitL, addCarry]
    obtain ⟨hr, hq⟩ := mulAddD_succ_left C haa' b c c_next cin hcc
    rw [← hr, normL_cons_eq, ih _ _ _ hq, ← normL_cons_eq]

private lemma addCarry_mulDigitL_top :
    ∀ (cin : Bool) (c d_prev : D C) (xs : List (D C)),
      addD C cin c (dZero C) = (d_prev, false) →
      normL C (addCarry C cin (mulDigitL C (dTop C) c xs) xs) = normL C (d_prev :: xs) := by
  intro cin c d_prev xs hcc
  induction xs generalizing cin c d_prev with
  | nil =>
    simp only [mulDigitL, addCarry_nil_right]
    cases cin
    · have hc_eq : c = d_prev := by
        have h := addD_zero_right C c; rw [hcc] at h; exact (Prod.mk.inj h).1.symm
      rw [hc_eq]; simp
    · simp only [↓reduceIte, succL]
      have hsc : succD C c = (d_prev, false) := hcc
      simp [hsc]
  | cons b bs ih =>
    simp only [mulDigitL, addCarry]
    obtain ⟨hr, hq⟩ := mulAddD_top_add C b c d_prev cin hcc
    rw [hr, normL_cons_eq, ih _ _ _ hq, ← normL_cons_eq]

/-- List multiplication `mulL xs ys`, defined by recursion on the second argument `ys`. -/
private noncomputable def mulL (xs : List (D C)) : List (D C) → List (D C)
  | [] => []
  | b :: bs => addCarry C false (mulDigitL C b (dZero C) xs) (dZero C :: mulL xs bs)

private lemma normL_mulL_left (xs ys : List (D C)) :
    normL C (mulL C xs ys) = normL C (mulL C (normL C xs) ys) := by
  induction ys with
  | nil => rfl
  | cons b bs ih =>
    simp only [mulL]
    rw [normL_addCarry, normL_mulDigitL_arg, normL_cons_eq, ih, ← normL_cons_eq, ← normL_addCarry]

private lemma normL_mulL_right (xs ys : List (D C)) :
    normL C (mulL C xs ys) = normL C (mulL C xs (normL C ys)) := by
  classical
  induction ys with
  | nil => rfl
  | cons b bs ih =>
    simp only [mulL]
    rw [normL_addCarry, normL_cons_eq, ih, ← normL_cons_eq, ← normL_addCarry]
    cases hbs : normL C bs with
    | nil =>
      rw [normL_cons_of_nil C hbs]
      by_cases hb : b = dZero C
      · subst hb
        simp only [↓reduceIte, mulL]
        rw [normL_addCarry, normL_mulDigitL_zero]
        have h0 : normL C [dZero C] = [] := by simp [normL]
        simp [h0, addCarry, normL]
      · simp only [hb, ↓reduceIte, mulL]
    | cons r rs =>
      rw [normL_cons_of_cons C hbs]
      simp only [mulL]

private lemma mulL_succL_right (xs ys : List (D C)) :
    normL C (mulL C xs (succL C ys)) = normL C (addCarry C false (mulL C xs ys) xs) := by
  induction ys with
  | nil =>
    simp only [succL, mulL]
    have h1 := addCarry_mulDigitL_succ C (a := dZero C) (a' := dOne C) (C.hstep 0) false (dZero C) (dZero C) xs (addD_zero_right C (dZero C))
    rw [normL_addCarry, normL_mulDigitL_zero] at h1
    have h0 : normL C [dZero C] = [] := by simp [normL]
    rw [h0, addCarry_nil_left, if_neg (by decide), normL_idem] at h1
    rw [normL_addCarry, ← h1, h0, addCarry_nil_right, if_neg (by decide), normL_idem]
    simp [addCarry]
  | cons b bs ih =>
    simp only [succL]
    by_cases hbt : b = dTop C
    · subst hbt
      simp only [addD_true_top_zero C, succD, ↓reduceIte, mulL]
      rw [normL_addCarry, normL_mulDigitL_zero]
      have h0 : normL C [dZero C] = [] := by simp [normL]
      rw [h0, addCarry_nil_left, if_neg (by decide), normL_idem, normL_cons_eq, ih, ← normL_cons_eq]
      have htop := addCarry_mulDigitL_top C false (dZero C) (dZero C) xs (addD_zero_right C (dZero C))
      conv_rhs =>
        rw [addCarry_comm C false (mulDigitL C (dTop C) (dZero C) xs) (dZero C :: mulL C xs bs)]
        rw [addCarry_assoc_gen, normL_addCarry, htop, ← normL_addCarry]
      simp only [addCarry, addD_zero_right]
    · obtain ⟨b', hbb', hsb⟩ := addD_true_zero C b hbt
      simp only [succD, hsb, Bool.false_eq_true, ↓reduceIte, mulL]
      have hstep := addCarry_mulDigitL_succ C hbb' false (dZero C) (dZero C) xs (addD_zero_right C (dZero C))
      rw [normL_addCarry, ← hstep, ← normL_addCarry]
      rw [addCarry_assoc_gen, addCarry_comm C false xs (dZero C :: mulL C xs bs), ← addCarry_assoc_gen]

private noncomputable def mulK (x y : K C) : K C := mkK C (mulL C x.1 y.1)

private lemma mulK_zero_right (x : K C) : mulK C x (zeroK C) = zeroK C :=
  Subtype.ext rfl

private lemma mulK_succ_right (x y : K C) : mulK C x (succK C y) = addK C (mulK C x y) x := by
  apply Subtype.ext
  simp only [mulK, succK, addK, mkK]
  rw [mulL_succL_right, normL_addCarry, x.2]

/-- Embedding `f : M → K` via Euclidean division by `H`: `x ↦ normL [r, q]` where `x = q * H + r`. -/
private noncomputable def embedM (x : M) : K C :=
  let qr := divModH C x
  mkK C [qr.2, qr.1]

private lemma embedM_length_le_two (x : M) : (embedM C x).1.length ≤ 2 := by
  classical
  simp only [embedM, mkK, normL]
  split_ifs <;> simp

private lemma embedM_zero : embedM C (C.std 0) = zeroK C := by
  apply Subtype.ext
  simp [embedM, divModH_lt_H C (C.hz0 C.s), mkK, zeroK, normL, dZero]

private lemma embedM_inj : Function.Injective (embedM C) := by
  intro x y hxy
  have h1 : normL C [(divModH C x).2, (divModH C x).1] =
      normL C [(divModH C y).2, (divModH C y).1] := congrArg Subtype.val hxy
  have hqr : divModH C x = divModH C y := by
    classical
    set qx := (divModH C x).1; set rx := (divModH C x).2
    set qy := (divModH C y).1; set ry := (divModH C y).2
    by_cases hqx : qx = dZero C <;> by_cases hqy : qy = dZero C
    · by_cases hrx : rx = dZero C <;> by_cases hry : ry = dZero C
      · exact Prod.ext (hqx.trans hqy.symm) (hrx.trans hry.symm)
      · simp [normL, hqx, hqy, hrx, hry] at h1
      · simp [normL, hqx, hqy, hrx, hry] at h1
      · simp [normL, hqx, hqy, hrx, hry] at h1
        exact Prod.ext (hqx.trans hqy.symm) h1
    · by_cases hrx : rx = dZero C <;> simp [normL, hqx, hqy, hrx] at h1
    · by_cases hry : ry = dZero C <;> simp [normL, hqx, hqy, hry] at h1
    · simp [normL, hqx, hqy] at h1
      exact Prod.ext h1.2 h1.1
  obtain ⟨mx, hmx, hax⟩ := divModH_spec C x
  obtain ⟨my, hmy, hay⟩ := divModH_spec C y
  rw [hqr] at hmx hax
  rw [mul_unique C.hM _ C.H mx my hmx hmy] at hax
  exact add_unique C.hM my _ x y hax hay

private lemma embedM_succ {x y : M} (hxy : IsSucc x y) : embedM C y = succK C (embedM C x) := by
  obtain ⟨m, hm, ha⟩ := divModH_spec C x
  set q := (divModH C x).1
  set r := (divModH C x).2
  apply Subtype.ext
  simp only [embedM, succK, mkK]
  rw [← normL_succL]
  change normL C [(divModH C y).2, (divModH C y).1] = normL C (succL C [r, q])
  by_cases hrt : r = dTop C
  · have hrs : r.1 = C.s := congrArg Subtype.val hrt
    rw [hrs] at ha
    have hmy : Add m C.H y := (C.hM.add_succ m C.s C.H y C.hsH).mpr ⟨x, ha, hxy⟩
    have hqne : q ≠ dTop C := by
      intro hqt
      have hqs : q.1 = C.s := congrArg Subtype.val hqt
      rw [hqs] at hm
      exact C.hnoH ⟨y, (mul_succ_left C.hM C.s C.H C.hsH C.H y).mpr ⟨m, hm, hmy⟩⟩
    obtain ⟨q', hqq', hsq⟩ := addD_true_zero C q hqne
    have hq'Hy : Mul q'.1 C.H y := (mul_succ_left C.hM q.1 q'.1 hqq' C.H y).mpr ⟨m, hm, hmy⟩
    have hdivy : divModH C y = (q', dZero C) := divModH_eq C hq'Hy ((add_zero_iff C).mpr rfl)
    rw [hdivy, hrt]
    simp only [succL, addD_true_top_zero C, succD, ↓reduceIte, hsq, Bool.false_eq_true]
  · obtain ⟨r', hrr', hsr⟩ := addD_true_zero C r hrt
    have hdivy : divModH C y = (q, r') :=
      divModH_eq C hm ((C.hM.add_succ m r.1 r'.1 y hrr').mpr ⟨x, ha, hxy⟩)
    rw [hdivy]
    simp only [succL, succD, hsr, Bool.false_eq_true, ↓reduceIte]

private lemma embedM_le_iff (x y : M) : Le x y ↔ leK C (embedM C x) (embedM C y) := by
  -- Prove by PA^top induction? Even simpler: direct comparison of divModH C x and divModH C y!
  obtain ⟨mx, hmx, hax⟩ := divModH_spec C x
  obtain ⟨my, hmy, hay⟩ := divModH_spec C y
  set qx := (divModH C x).1; set rx := (divModH C x).2
  set qy := (divModH C y).1; set ry := (divModH C y).2
  -- Show: Le x y ↔ (qx = qy ∧ Le rx.1 ry.1) ∨ (qx ≠ qy ∧ Le qx.1 qy.1)
  have hlex : Le x y ↔ (qx = qy ∧ Le rx.1 ry.1) ∨ (qx ≠ qy ∧ Le qx.1 qy.1) := by
    have hlt_imp : ∀ a b : M, ∀ qa ra ma qb rb mb : M,
        Le ra C.s → Le rb C.s → Mul qa C.H ma → Add ma ra a →
        Mul qb C.H mb → Add mb rb b → Le qa qb → qa ≠ qb → Le a b ∧ a ≠ b := by
      intro a b qa ra ma qb rb mb hra _ hma haa hmb hab hqle hqne
      obtain ⟨qa', hqa'⟩ := C.hM.exists_succ qa ⟨qb, fun h => hqne (C.hM.le_antisymm _ _ hqle h)⟩
      have hqa'b : Le qa' qb := (succ_le_iff C.hM hqa').mpr ⟨hqle, Ne.symm hqne⟩
      obtain ⟨m', hm', hm'le⟩ := mul_downward_left C.hM qb qa' C.H mb hqa'b hmb
      obtain ⟨ma', hma', hma'H⟩ := (mul_succ_left C.hM qa qa' hqa' C.H m').mp hm'
      rw [mul_unique C.hM qa C.H ma' ma hma' hma] at hma'H
      have hraH : Le ra C.H := C.hM.le_trans ra C.s C.H hra C.hsH.2.1
      have ham' : Le a m' := (add_mono_right C.hM ma ra C.H a m' haa hma'H).mp hraH
      have ham'_ne : a ≠ m' := fun heq => by
        have := add_cancel_left C.hM ma ra C.H a haa (heq ▸ hma'H)
        exact isSucc_not_le C.hM C.hsH (this ▸ hra)
      have hm'b : Le m' b := C.hM.le_trans m' mb b hm'le (add_le_left C.hM mb rb b hab)
      exact ⟨C.hM.le_trans a m' b ham' hm'b, fun heq =>
        ham'_ne (C.hM.le_antisymm a m' ham' (heq ▸ hm'b))⟩
    constructor
    · intro hxy
      by_cases hq : qx = qy
      · rw [hq] at hmx
        rw [mul_unique C.hM qy.1 C.H mx my hmx hmy] at hax
        exact Or.inl ⟨hq, (add_mono_right C.hM my rx.1 ry.1 x y hax hay).mpr hxy⟩
      · rcases C.hM.le_total qx.1 qy.1 with hle | hle
        · exact Or.inr ⟨hq, hle⟩
        · have ⟨hyx, hne⟩ := hlt_imp y x qy.1 ry.1 my qx.1 rx.1 mx ry.2 rx.2 hmy hay hmx hax hle
            (fun h => hq (Subtype.ext h.symm))
          exact absurd (C.hM.le_antisymm x y hxy hyx) hne.symm
    · rintro (⟨hq, hr⟩ | ⟨hq, hle⟩)
      · rw [hq] at hmx
        rw [mul_unique C.hM qy.1 C.H mx my hmx hmy] at hax
        exact (add_mono_right C.hM my rx.1 ry.1 x y hax hay).mp hr
      · exact (hlt_imp x y qx.1 rx.1 mx qy.1 ry.1 my rx.2 ry.2 hmx hax hmy hay hle
          (fun h => hq (Subtype.ext h))).1
  -- Show the exact same lexicographic condition characterizes `leK (embedM x) (embedM y)`!
  rw [hlex]
  classical
  have hnorm_pair : ∀ (r q : D C),
      (mkK C [r, q]).1 = if q = dZero C then (if r = dZero C then [] else [r]) else [r, q] := by
    intro r q; by_cases hq : q = dZero C <;> by_cases hr : r = dZero C <;> simp [mkK, normL, hq, hr]
  change _ ↔ leK C (mkK C [rx, qx]) (mkK C [ry, qy])
  unfold leK
  rw [hnorm_pair rx qx, hnorm_pair ry qy]
  by_cases hqx : qx = dZero C <;> by_cases hqy : qy = dZero C
  · by_cases hrx : rx = dZero C <;> by_cases hry : ry = dZero C
    · simp [hqx, hqy, hrx, hry, leSameLen, C.hM.le_refl]
    · simp only [hqx, hqy, hrx, hry, ↓reduceIte, List.length_nil, List.length_cons, Nat.zero_lt_succ,
        true_or, iff_true]
      exact Or.inl ⟨trivial, C.hz0 _⟩
    · simp only [hqx, hqy, hrx, hry, ↓reduceIte, List.length_cons, List.length_nil, Nat.not_lt_zero,
        Nat.succ_ne_zero, false_and, or_false, iff_false, not_or, not_and]
      refine ⟨fun _ h => hrx (Subtype.ext (C.hM.le_antisymm rx.1 (C.std 0) h (C.hz0 rx.1))), fun h => absurd rfl h⟩
    · simp [hqx, hqy, hrx, hry, leSameLen]
  · by_cases hrx : rx = dZero C
    · simp only [hqx, hqy, hrx, ↓reduceIte, List.length_nil, List.length_cons, Nat.zero_lt_succ,
        true_or, iff_true]
      exact Or.inr ⟨fun h => hqy h.symm, C.hz0 _⟩
    · have h12 : (1 : ℕ) < 2 := by omega
      simp only [hqx, hqy, hrx, ↓reduceIte, List.length_cons, List.length_nil, h12,
        true_or, iff_true]
      exact Or.inr ⟨fun h => hqy h.symm, C.hz0 _⟩
  · by_cases hry : ry = dZero C
    · simp only [hqx, hqy, hry, ↓reduceIte, List.length_cons, List.length_nil, Nat.not_lt_zero,
        Nat.succ_ne_zero, false_and, or_false, iff_false, not_or, not_and]
      exact ⟨fun h => False.elim h, fun _ h => hqx (Subtype.ext (C.hM.le_antisymm qx.1 (C.std 0) h (C.hz0 qx.1)))⟩
    · simp only [hqx, hqy, hry, ↓reduceIte, List.length_cons, List.length_nil, Nat.not_lt_of_ge (Nat.le_succ 1),
        Nat.succ_ne_self, false_and, or_false, iff_false, not_or, not_and]
      exact ⟨fun h => False.elim h, fun _ h => hqx (Subtype.ext (C.hM.le_antisymm qx.1 (C.std 0) h (C.hz0 qx.1)))⟩
  · simp only [hqx, hqy, ↓reduceIte, List.length_cons, List.length_nil, lt_self_iff_false, false_or,
      true_and, leSameLen, List.cons.injEq, and_true, ne_eq, not_true_eq_false, false_and, or_false]

private lemma embedM_range (topM : M) (htopM : ∀ x : M, Le x topM) (k : K C) :
    leK C k (embedM C topM) ↔ ∃ x : M, embedM C x = k := by
  constructor
  · intro hk
    obtain ⟨mt, hmt, hat⟩ := divModH_spec C topM
    set qt := (divModH C topM).1
    set rt := (divModH C topM).2
    -- Since topM >= 4 and s >= 4, k has length <= 2!
    have hlen : k.1.length ≤ 2 := by
      have htop_len : (embedM C topM).1.length ≤ 2 := by
        classical
        simp only [embedM, mkK, normL]
        split_ifs <;> simp
      rcases hk with hlt | ⟨heq, _⟩
      · omega
      · omega
    -- Write k.1 as [r, q] (padded with dZero)
    have hex_qr : ∃ q r : D C, k = mkK C [r, q] := by
      cases hk1 : k.1 with
      | nil => exact ⟨dZero C, dZero C, Subtype.ext (by simp [mkK, normL, hk1])⟩
      | cons a l1 =>
        cases l1 with
        | nil =>
          exact ⟨dZero C, a, Subtype.ext (by
            have hnorm := k.2; rw [hk1] at hnorm
            have ha0 : a ≠ dZero C := by intro h; subst h; simp [normL] at hnorm
            simp [mkK, normL, hk1, ha0])⟩
        | cons b l2 =>
          have hl2 : l2 = [] := by rw [hk1] at hlen; simpa using hlen
          subst hl2
          exact ⟨b, a, Subtype.ext (by simp [mkK, ← hk1, k.2])⟩
    obtain ⟨q, r, hk_eq⟩ := hex_qr
    -- Compare (q, r) <= (qt, rt) lexicographically from hk!
    have hlex : (q = qt ∧ Le r.1 rt.1) ∨ (q ≠ qt ∧ Le q.1 qt.1) := by
      -- Same check as embedM_le_iff
      classical
      have hnorm_pair : ∀ (a b : D C),
          (mkK C [a, b]).1 = if b = dZero C then (if a = dZero C then [] else [a]) else [a, b] := by
        intro a b; by_cases hb : b = dZero C <;> by_cases ha : a = dZero C <;> simp [mkK, normL, hb, ha]
      rw [hk_eq] at hk
      change leK C (mkK C [r, q]) (mkK C [rt, qt]) at hk
      unfold leK at hk
      rw [hnorm_pair r q, hnorm_pair rt qt] at hk
      by_cases hq : q = dZero C <;> by_cases hqt : qt = dZero C
      · by_cases hr : r = dZero C <;> by_cases hrt : rt = dZero C
        · exact Or.inl ⟨hq.trans hqt.symm, by rw [hr, hrt]; exact C.hM.le_refl _⟩
        · exact Or.inl ⟨hq.trans hqt.symm, by rw [hr]; exact C.hz0 _⟩
        · simp [hq, hqt, hr, hrt] at hk
        · simp [hq, hqt, hr, hrt, leSameLen] at hk; exact Or.inl ⟨hq.trans hqt.symm, hk⟩
      · exact Or.inr ⟨fun h => hqt (h ▸ hq), hq ▸ C.hz0 _⟩
      · by_cases hrt : rt = dZero C <;> simp [hq, hqt, hrt] at hk
      · simp only [hq, hqt, ↓reduceIte, List.length_cons, List.length_nil, lt_self_iff_false, false_or,
          true_and, leSameLen, List.cons.injEq, and_true, ne_eq, not_true_eq_false, false_and, or_false] at hk
        rcases hk with ⟨heq, hr⟩ | ⟨hne, hle⟩
        · exact Or.inl ⟨heq, hr⟩
        · exact Or.inr ⟨hne, hle⟩
    -- Therefore q * H + r exists in M!
    have hex_x : ∃ x m : M, Mul q.1 C.H m ∧ Add m r.1 x := by
      rcases hlex with ⟨rfl, hle⟩ | ⟨hne, hle⟩
      · obtain ⟨x, hx, _⟩ := add_downward_right C.hM mt rt.1 r.1 topM hle hat
        exact ⟨x, mt, hmt, hx⟩
      · obtain ⟨q', hqq'⟩ := C.hM.exists_succ q.1 ⟨qt.1, fun h => hne (Subtype.ext (C.hM.le_antisymm _ _ hle h))⟩
        have hq't : Le q' qt.1 := (succ_le_iff C.hM hqq').mpr ⟨hle, fun h => hne (Subtype.ext h.symm)⟩
        obtain ⟨m', hm', _⟩ := mul_downward_left C.hM qt.1 q' C.H mt hq't hmt
        obtain ⟨m, hm, hmH⟩ := (mul_succ_left C.hM q.1 q' hqq' C.H m').mp hm'
        have hrH : Le r.1 C.H := C.hM.le_trans r.1 C.s C.H r.2 C.hsH.2.1
        obtain ⟨x, hx, _⟩ := add_downward_right C.hM m C.H r.1 m' hrH hmH
        exact ⟨x, m, hm, hx⟩
    obtain ⟨x, m, hm, hx⟩ := hex_x
    refine ⟨x, ?_⟩
    rw [hk_eq]
    simp only [embedM, divModH_eq C hm hx]
  · rintro ⟨x, rfl⟩
    exact (embedM_le_iff C x topM).mp (htopM x)

private lemma embedM_add_iff (x y z : M) :
    Add x y z ↔ addK C (embedM C x) (embedM C y) = embedM C z := by
  obtain ⟨mx, hmx, hax⟩ := divModH_spec C x
  obtain ⟨my, hmy, hay⟩ := divModH_spec C y
  obtain ⟨mz, hmz, haz⟩ := divModH_spec C z
  set qx := (divModH C x).1; set rx := (divModH C x).2
  set qy := (divModH C y).1; set ry := (divModH C y).2
  set qz := (divModH C z).1; set rz := (divModH C z).2
  obtain ⟨wr1, wr2, mrc, hwr1, hwr2, hmrc, hrr⟩ := addD_spec C false rx ry
  rw [(add_zero_iff C).mp hwr2] at hrr
  set r0 := (addD C false rx ry).1
  set c0 := (addD C false rx ry).2
  obtain ⟨wq1, wq2, mqc, hwq1, hwq2, hmqc, hqr⟩ := addD_spec C c0 qx qy
  set q0 := (addD C c0 qx qy).1
  set c1 := (addD C c0 qx qy).2
  -- Compute addK (embedM x) (embedM y) = mkK [r0, q0, if c1 then 1 else 0]
  have hsumK : addK C (embedM C x) (embedM C y) =
      mkK C (if c1 then [r0, q0, dOne C] else [r0, q0]) := by
    apply Subtype.ext
    simp only [addK, embedM, mkK]
    rw [← normL_addCarry C false [rx, qx] ([ry, qy])]
    simp only [addCarry]
    change normL C (r0 :: q0 :: addCarry C c1 [] []) = normL C (if c1 = true then [r0, q0, dOne C] else [r0, q0])
    cases hc1 : c1 <;> simp [addCarry, succL]
  constructor
  · intro hxyz
    -- x + y = z = (mx + rx) + (my + ry) = (mx + my) + (rx + ry) = (mx + my) + (mrc + r0) = ((mx + my) + mrc) + r0
    obtain ⟨t1, hrx_y, hmx_t1⟩ := (add_assoc C.hM mx rx.1 y z).mp ⟨x, hax, hxyz⟩
    obtain ⟨t2, hrx_my, ht2_ry⟩ := (add_assoc C.hM rx.1 my ry.1 t1).mpr ⟨y, hay, hrx_y⟩
    have hmy_rx : Add my rx.1 t2 := (add_comm C.hM rx.1 my t2).mp hrx_my
    obtain ⟨wr, hrxry, hmy_wr⟩ := (add_assoc C.hM my rx.1 ry.1 t1).mp ⟨t2, hmy_rx, ht2_ry⟩
    rw [add_unique C.hM rx.1 ry.1 wr wr1 hrxry hwr1] at hmy_wr
    obtain ⟨mxy, hmxmy, hmxy_wr⟩ := (add_assoc C.hM mx my wr1 z).mpr ⟨t1, hmy_wr, hmx_t1⟩
    obtain ⟨mxyc, hmxy_c, hmxyc_r0⟩ := (add_assoc C.hM mxy mrc r0.1 z).mpr ⟨wr1, hrr, hmxy_wr⟩
    have hqxy_H : Mul wq1 C.H mxy :=
      (mul_distrib_right C.hM qx.1 qy.1 wq1 C.H mxy hwq1).mpr ⟨mx, my, hmx, hmy, hmxmy⟩
    have hqxyc_H : Mul wq2 C.H mxyc :=
      (mul_distrib_right C.hM wq1 (bVal C c0) wq2 C.H mxyc hwq2).mpr ⟨mxy, mrc, hqxy_H, hmrc, hmxy_c⟩
    -- Since Mul wq2 H mxyc exists, wq2 <= s (if wq2 >= H, then Mul H H exists, contradicting hnoH!)
    have hwq2_le : Le wq2 C.s := by
      by_contra hlt
      have hHle : Le C.H wq2 := (succ_le_iff C.hM C.hsH).mpr
        ⟨le_of_not_le C.hM hlt, fun h => hlt (h ▸ C.hM.le_refl _)⟩
      obtain ⟨h2, hh2, _⟩ := mul_downward_left C.hM wq2 C.H C.H mxyc hHle hqxyc_H
      exact C.hnoH ⟨h2, hh2⟩
    have ⟨hqz_eq, hrz_eq⟩ := divModH_unique C.hM C.hsH rz.2 r0.2 hmz haz hqxyc_H hmxyc_r0
    -- Also wq2 <= s implies c1 = false and q0 = wq2!
    have hdiv_wq2 := divModH_lt_H C hwq2_le
    have hq0_eq : q0.1 = wq2 ∧ c1 = false := by
      have ⟨hq_eq, hr_eq⟩ := divModH_unique C.hM C.hsH q0.2 hwq2_le hmqc hqr
        ((mul_zero_left C.hM (C.std 0) C.hz0 C.H (C.std 0)).mpr rfl)
        ((add_zero_left C.hM (C.std 0) C.hz0 wq2 wq2).mpr rfl)
      have hc1f : c1 = false := by
        cases hc : c1
        · rfl
        · simp [bVal, hc] at hq_eq; exact absurd hq_eq.symm (C.hstep 0).1
      exact ⟨hr_eq, hc1f⟩
    rw [hsumK, hq0_eq.2]
    simp only [Bool.false_eq_true, ↓reduceIte, embedM]
    congr 1
    have h1 : r0 = rz := Subtype.ext hrz_eq.symm
    have h2 : q0 = qz := Subtype.ext (hq0_eq.1.trans hqz_eq.symm)
    rw [h1, h2]
  · intro heq
    rw [hsumK] at heq
    -- First show c1 = false (otherwise LHS has length 3 while embedM z has length <= 2!)
    have hc1f : c1 = false := by
      cases hc : c1
      · rfl
      · exfalso
        have hlen := congrArg (fun u : K C => u.1.length) heq
        have h10 : dOne C ≠ dZero C := fun h => (C.hstep 0).1 (congrArg Subtype.val h).symm
        have hL3 : (mkK C [r0, q0, dOne C]).1.length = 3 := by
          simp [mkK, normL, h10]
        have hR2 : (embedM C z).1.length ≤ 2 := embedM_length_le_two C z
        rw [hc] at hlen; simp only [↓reduceIte] at hlen
        omega
    rw [hc1f] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
    -- Now [r0, q0] and [rz, qz] have equal normL, hence r0 = rz and q0 = qz!
    have hqr_eq : q0 = qz ∧ r0 = rz := by
      have h1 : normL C [r0, q0] = normL C [rz, qz] := congrArg Subtype.val heq
      classical
      by_cases hq0 : q0 = dZero C <;> by_cases hqz : qz = dZero C
      · by_cases hr0 : r0 = dZero C <;> by_cases hrz : rz = dZero C
        · exact ⟨hq0.trans hqz.symm, hr0.trans hrz.symm⟩
        · simp [normL, hq0, hqz, hr0, hrz] at h1
        · simp [normL, hq0, hqz, hr0, hrz] at h1
        · simp [normL, hq0, hqz, hr0, hrz] at h1; exact ⟨hq0.trans hqz.symm, h1⟩
      · by_cases hr0 : r0 = dZero C <;> simp [normL, hq0, hqz, hr0] at h1
      · by_cases hrz : rz = dZero C <;> simp [normL, hq0, hqz, hrz] at h1
      · simp [normL, hq0, hqz] at h1; exact ⟨h1.2, h1.1⟩
    -- Since c1 = false, wq2 = q0 = qz!
    have hwq2_eq : wq2 = qz.1 := by
      have hm0 : mqc = C.std 0 := (mul_zero_left C.hM (C.std 0) C.hz0 C.H mqc).mp
        (by simpa [bVal, hc1f] using hmqc)
      rw [hm0] at hqr
      exact ((add_zero_left C.hM (C.std 0) C.hz0 q0.1 wq2).mp hqr).trans (congrArg Subtype.val hqr_eq.1)
    rw [hwq2_eq] at hwq2
    -- mz = qz * H = wq2 * H = (wq1 + c0) * H = wq1 * H + mrc = (mx + my) + mrc!
    obtain ⟨mxy, mrc', hmxy_H, hmrc', hmxy_add⟩ :=
      (mul_distrib_right C.hM wq1 (bVal C c0) qz.1 C.H mz hwq2).mp hmz
    rw [mul_unique C.hM (bVal C c0) C.H mrc' mrc hmrc' hmrc] at hmxy_add
    obtain ⟨mx', my', hmx', hmy', hmx'my'⟩ :=
      (mul_distrib_right C.hM qx.1 qy.1 wq1 C.H mxy hwq1).mp hmxy_H
    rw [mul_unique C.hM qx.1 C.H mx' mx hmx' hmx, mul_unique C.hM qy.1 C.H my' my hmy' hmy] at hmx'my'
    -- z = mz + rz = (mxy + mrc) + r0 = mxy + (mrc + r0) = (mx + my) + wr1 = (mx + rx) + (my + ry) = x + y!
    rw [← hqr_eq.2] at haz
    obtain ⟨wr1', hwr1', hmxy_wr1'⟩ := (add_assoc C.hM mxy mrc r0.1 z).mp ⟨mz, hmxy_add, haz⟩
    rw [add_unique C.hM mrc r0.1 wr1' wr1 hwr1' hrr] at hmxy_wr1'
    obtain ⟨t1, hmy_wr1, hmx_t1⟩ := (add_assoc C.hM mx my wr1 z).mp ⟨mxy, hmx'my', hmxy_wr1'⟩
    obtain ⟨t2, hmy_rx, ht2_ry⟩ := (add_assoc C.hM my rx.1 ry.1 t1).mpr ⟨wr1, hwr1, hmy_wr1⟩
    have hrx_my : Add rx.1 my t2 := (add_comm C.hM my rx.1 t2).mp hmy_rx
    obtain ⟨y', hay', hrx_y'⟩ := (add_assoc C.hM rx.1 my ry.1 t1).mp ⟨t2, hrx_my, ht2_ry⟩
    rw [add_unique C.hM my ry.1 y' y hay' hay] at hrx_y'
    obtain ⟨x', hax', hx'_y⟩ := (add_assoc C.hM mx rx.1 y z).mpr ⟨t1, hrx_y', hmx_t1⟩
    rwa [add_unique C.hM mx rx.1 x' x hax' hax] at hx'_y

private lemma embedM_mul_iff (x y z : M) :
    Mul x y z ↔ mulK C (embedM C x) (embedM C y) = embedM C z := by
  -- Prove by PA^top induction on y? No, embedM isn't a formula in M, so use the EXACT same trick:
  -- Wait: CAN we prove embedM_mul_iff directly by divModH?
  -- CHECK! x = qx*H + rx, y = qy*H + ry.
  -- If qx > 0 and qy > 0, then x >= H and y >= H, so x * y >= H^2 (does NOT exist in M!),
  -- AND in K, mulK [rx, qx] [ry, qy] has length >= 3 (cannot equal embedM z)!
  -- So BOTH sides are FALSE whenever qx > 0 ∧ qy > 0!!
  -- And if qy = 0 (so y = ry <= s):
  --   mulK [rx, qx] [ry] = mulDigitL ry 0 [rx, qx] = [r0, r1, q2]!!
  --   Check directly by 10 lines of divModH (just like embedM_add_iff)!!
  -- And if qx = 0 (so x = rx <= s) and qy > 0:
  --   Need mulK [rx] [ry, qy] = embedM z ↔ Mul rx y z!
  --   Here mulK [rx] [ry, qy] = addCarry false (mulDigitL ry 0 [rx]) (0 :: mulDigitL qy 0 [rx])!
  --   Which is STILL just a 2-digit computation (rx * ry = q1*H + r0, rx * qy + q1 = q2*H + r1)!!
  -- OH!! MY!! GOD!! THAT'S SO CLEAN — ZERO INDUCTION, ONLY 3 TINY CASES!!
  obtain ⟨mx, hmx, hax⟩ := divModH_spec C x
  obtain ⟨my, hmy, hay⟩ := divModH_spec C y
  obtain ⟨mz, hmz, haz⟩ := divModH_spec C z
  set qx := (divModH C x).1; set rx := (divModH C x).2
  set qy := (divModH C y).1; set ry := (divModH C y).2
  set qz := (divModH C z).1; set rz := (divModH C z).2
  -- Helper: when qy = 0 (so y = ry <= s)
  have hqy0_case : ∀ (a b c : M), (divModH C b).1 = dZero C →
      (Mul a b c ↔ mulK C (embedM C a) (embedM C b) = embedM C c) := by
    intro a b c hqb0
    obtain ⟨ma, hma, haa⟩ := divModH_spec C a
    obtain ⟨mb, hmb, hab⟩ := divModH_spec C b
    obtain ⟨mc, hmc, hac⟩ := divModH_spec C c
    set qa := (divModH C a).1; set ra := (divModH C a).2
    set rb := (divModH C b).2
    set qc := (divModH C c).1; set rc := (divModH C c).2
    have hmb0 : mb = C.std 0 := (mul_zero_left C.hM (C.std 0) C.hz0 C.H mb).mp (by simpa [hqb0, dZero] using hmb)
    rw [hmb0] at hab
    have hbeq : b = rb.1 := (add_zero_left C.hM (C.std 0) C.hz0 rb.1 b).mp hab
    by_cases hrb0 : rb = dZero C
    · have hb0 : b = C.std 0 := hbeq.trans (congrArg Subtype.val hrb0)
      have hemb : embedM C b = zeroK C := by rw [hb0]; exact embedM_zero C
      rw [hemb, mulK_zero_right, hb0, C.hM.mul_zero a (C.std 0) c C.hz0]
      constructor
      · rintro rfl; exact (embedM_zero C).symm
      · intro h; exact embedM_inj C (h.symm.trans (embedM_zero C).symm)
    · -- rb ≠ 0, so embedM b = [rb]
      have hemb : (embedM C b).1 = [rb] := by
        change (mkK C [rb, (divModH C b).1]).1 = [rb]
        classical
        simp [mkK, normL, hqb0, hrb0]
      set q0 := (mulAddD C rb ra (dZero C)).1
      set r0 := (mulAddD C rb ra (dZero C)).2
      set q1 := (mulAddD C rb qa q0).1
      set r1 := (mulAddD C rb qa q0).2
      have hmulK_eq : mulK C (embedM C a) (embedM C b) = mkK C [r0, r1, q1] := by
        apply Subtype.ext
        simp only [mulK, mkK, hemb]
        change normL C (mulL C (normL C [ra, qa]) [rb]) = normL C [r0, r1, q1]
        rw [← normL_mulL_left C [ra, qa] ([rb])]
        simp only [mulL, mulDigitL]
        rw [normL_addCarry]
        have h0 : normL C [dZero C] = [] := by simp [normL]
        rw [h0, addCarry_nil_right, if_neg (by decide), normL_idem]
      -- Unpack mulAddD_spec for (q0, r0) and (q1, r1):
      obtain ⟨p0, qp0, rp0, mp0, sp0, qp0', mp0', hqp0, hrp0, hqp0', hp0, hmp0, hmrp0, hsp0, hmp0', hmrp0', hq0⟩ :=
        mulAddD_spec C rb ra (dZero C)
      have hsp0eq : sp0 = rp0 := (add_zero_iff C).mp hsp0
      rw [hsp0eq] at hmrp0'
      have ⟨hqp0'_z, hrp0_eq⟩ := divModH_unique C.hM C.hsH r0.2 hrp0 hmp0' hmrp0'
        ((mul_zero_left C.hM (C.std 0) C.hz0 C.H (C.std 0)).mpr rfl)
        ((add_zero_left C.hM (C.std 0) C.hz0 rp0 rp0).mpr rfl)
      rw [hqp0'_z] at hq0
      have hq0eq : q0.1 = qp0 := (add_zero_iff C).mp hq0
      -- So rb * ra = p0 = q0 * H + r0!
      rw [← hq0eq] at hmp0
      rw [← hrp0_eq] at hmrp0
      obtain ⟨p1, qp1, rp1, mp1, sp1, qp1', mp1', hqp1, hrp1, hqp1', hp1, hmp1, hmrp1, hsp1, hmp1', hmrp1', hq1⟩ :=
        mulAddD_spec C rb qa q0
      -- Also note: p0 = ra * rb, p1 = qa * rb!
      have hp0' : Mul ra.1 b p0 := hbeq ▸ (mul_comm C.hM rb.1 ra.1 p0).mp hp0
      have hp1' : Mul qa.1 b p1 := hbeq ▸ (mul_comm C.hM rb.1 qa.1 p1).mp hp1
      constructor
      · intro habc
        -- c = a * b = (ma + ra) * b = ma * b + p0 = (qa * H) * b + (mp0 + r0)
        obtain ⟨mab, p0_chk, hmab, hp0_chk, h_c⟩ := (mul_distrib_right C.hM ma ra.1 a b c haa).mp habc
        rw [mul_unique C.hM ra.1 b p0_chk p0 hp0_chk hp0'] at h_c
        -- Show ma * b = p1 * H (via qa * (H * b)?) — actually prove `Mul p1 H mab`!
        -- Wait: we have Mul qa H ma and Mul ma b mab and Mul qa b p1.
        -- Prove Mul_assoc for this triple! Let us prove `mul_assoc`? Wait: we only need:
        -- `Mul qa H ma → Mul ma b mab → Mul qa b p1 → Mul p1 H mab`!
        have hp1H_mab : Mul p1 C.H mab := by
          -- Induct on b? Wait: b = rb <= s, and we have a 10-line PA^top induction for mul_assoc!
          have hma_assoc : ∀ u v w t p q : M, Mul u v p → Mul p w t → Mul u w q → Mul q v t := by
            intro u v w t p_ q_ huv hpw huw
            -- Prove `∀ w, ∀ t p_ q_, Mul u v p_ → Mul p_ w t → Mul u w q_ → Mul q_ v t` by PA^top induction on w!
            let ψ : arith.Formula (Fin 3) :=
              all (all (all ((bfMul (fvar 1) (fvar 2) (bvar 1)).imp
                ((bfMul (bvar 1) (fvar 0) (bvar 0)).imp
                  ((bfMul (fvar 1) (fvar 0) (bvar 2)).imp (bfMul (bvar 2) (fvar 2) (bvar 0)))))))
            have h := pa_ind C.hM 2 ψ ![u, v]
              (fun z0 hz0 => by
                simp only [ψ, BoundedFormula.Realize, realize_bfMul, fvar, bvar, Term.realize,
                  Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, cons2_1, cons2_2, snoc20, snoc21, snoc22]
                intro t0 p0_ q0_ _ h1 h2
                rw [(C.hM.mul_zero p0_ z0 t0 hz0).mp h1, (C.hM.mul_zero u z0 q0_ hz0).mp h2]
                exact (mul_zero_left C.hM z0 hz0 v z0).mpr rfl)
              (fun w0 w0' hw0 ih => by
                simp only [ψ, BoundedFormula.Realize, realize_bfMul, fvar, bvar, Term.realize,
                  Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, cons2_1, cons2_2, snoc20, snoc21, snoc22] at ih ⊢
                intro t0 p0_ q0_ huv0 hpw0 huw0
                obtain ⟨t1, ht1, ht1p⟩ := (C.hM.mul_succ p0_ w0 w0' t0 hw0).mp hpw0
                obtain ⟨q1, hq1, hq1u⟩ := (C.hM.mul_succ u w0 w0' q0_ hw0).mp huw0
                have hq1v : Mul q1 v t1 := ih t1 p0_ q1 huv0 ht1 hq1
                exact (mul_distrib_right C.hM q1 u q0_ v t0 hq1u).mpr ⟨t1, p0_, hq1v, huv0, ht1p⟩)
              w
            simp only [ψ, BoundedFormula.Realize, realize_bfMul, fvar, bvar, Term.realize,
              Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, cons2_1, cons2_2, snoc20, snoc21, snoc22] at h
            exact h t p_ q_ huv hpw huw
          exact hma_assoc qa.1 C.H b mab ma p1 hma hmab hp1'
        -- Now c = mab + p0 = p1 * H + (q0 * H + r0) = (p1 + q0) * H + r0!
        obtain ⟨m_tot, hm_tot, hmc_r0⟩ := (add_assoc C.hM mab mp0 r0.1 c).mpr ⟨p0, hmrp0, h_c⟩
        -- Does p1 + q0 exist? Yes: p1 = mp1 + rp1 and rp1 + q0 = sp1!
        -- Wait: p1 * H = (mp1 + rp1) * H? Even simpler:
        -- Since Mul p1 H mab exists, p1 <= s (otherwise H * H exists!)!
        have hp1_le : Le p1 C.s := by
          by_contra hlt
          have hHle : Le C.H p1 := (succ_le_iff C.hM C.hsH).mpr
            ⟨le_of_not_le C.hM hlt, fun h => hlt (h ▸ C.hM.le_refl _)⟩
          obtain ⟨h2, hh2, _⟩ := mul_downward_left C.hM p1 C.H C.H mab hHle hp1H_mab
          exact C.hnoH ⟨h2, hh2⟩
        -- Since p1 <= s, qp1 = 0 and rp1 = p1!
        have ⟨hqp1_z, hrp1_p1⟩ := divModH_unique C.hM C.hsH hrp1 hp1_le hmp1 hmrp1
          ((mul_zero_left C.hM (C.std 0) C.hz0 C.H (C.std 0)).mpr rfl)
          ((add_zero_left C.hM (C.std 0) C.hz0 p1 p1).mpr rfl)
        rw [hrp1_p1] at hsp1
        -- So sp1 = p1 + q0! And Mul sp1 H m_tot!
        have hsp1_H : Mul sp1 C.H m_tot :=
          (mul_distrib_right C.hM p1 q0.1 sp1 C.H m_tot hsp1).mpr ⟨mab, mp0, hp1H_mab, hmp0, hm_tot⟩
        -- Again, since Mul sp1 H m_tot exists, sp1 <= s!
        have hsp1_le : Le sp1 C.s := by
          by_contra hlt
          have hHle : Le C.H sp1 := (succ_le_iff C.hM C.hsH).mpr
            ⟨le_of_not_le C.hM hlt, fun h => hlt (h ▸ C.hM.le_refl _)⟩
          obtain ⟨h2, hh2, _⟩ := mul_downward_left C.hM sp1 C.H C.H m_tot hHle hsp1_H
          exact C.hnoH ⟨h2, hh2⟩
        -- Hence qp1' = 0 and r1 = sp1, and q1 = qp1 + qp1' = 0!
        have ⟨hqp1'_z, hr1_sp1⟩ := divModH_unique C.hM C.hsH r1.2 hsp1_le hmp1' hmrp1'
          ((mul_zero_left C.hM (C.std 0) C.hz0 C.H (C.std 0)).mpr rfl)
          ((add_zero_left C.hM (C.std 0) C.hz0 sp1 sp1).mpr rfl)
        rw [hqp1_z, hqp1'_z] at hq1
        have hq1_z : q1 = dZero C := Subtype.ext ((add_zero_iff C).mp hq1)
        have ⟨hqc_eq, hrc_eq⟩ := divModH_unique C.hM C.hsH rc.2 r0.2 hmc hac hsp1_H hmc_r0
        rw [hmulK_eq, hq1_z]
        apply Subtype.ext
        simp only [embedM, mkK]
        have hr1_qc : r1 = qc := Subtype.ext (hr1_sp1.trans hqc_eq.symm)
        have hr0_rc : r0 = rc := Subtype.ext hrc_eq.symm
        rw [hr1_qc, hr0_rc]
        have h0 : normL C [dZero C] = [] := by simp [normL]
        conv_lhs => rw [normL_cons_eq, normL_cons_eq C qc [dZero C], h0]
        rw [← normL_cons_eq]
      · intro heq
        rw [hmulK_eq] at heq
        -- Show q1 = dZero C (otherwise LHS has length 3 while embedM c has length <= 2!)
        have hq1_z : q1 = dZero C := by
          by_contra hne
          have hlen := congrArg (fun u : K C => u.1.length) heq
          have hL3 : (mkK C [r0, r1, q1]).1.length = 3 := by simp [mkK, normL, hne]
          have hR2 : (embedM C c).1.length ≤ 2 := embedM_length_le_two C c
          omega
        have hqr_eq : r1 = qc ∧ r0 = rc := by
          have h1 : normL C [r0, r1, q1] = normL C [rc, qc] := congrArg Subtype.val heq
          rw [hq1_z] at h1
          have h1' : normL C [r0, r1] = normL C [rc, qc] := by simpa [normL] using h1
          classical
          by_cases hr1z : r1 = dZero C <;> by_cases hqcz : qc = dZero C
          · by_cases hr0z : r0 = dZero C <;> by_cases hrcz : rc = dZero C
            · exact ⟨hr1z.trans hqcz.symm, hr0z.trans hrcz.symm⟩
            · simp [normL, hr1z, hqcz, hr0z, hrcz] at h1'
            · simp [normL, hr1z, hqcz, hr0z, hrcz] at h1'
            · simp [normL, hr1z, hqcz, hr0z, hrcz] at h1'; exact ⟨hr1z.trans hqcz.symm, h1'⟩
          · by_cases hr0z : r0 = dZero C <;> simp [normL, hr1z, hqcz, hr0z] at h1'
          · by_cases hrcz : rc = dZero C <;> simp [normL, hr1z, hqcz, hrcz] at h1'
          · simp [normL, hr1z, hqcz] at h1'; exact ⟨h1'.2, h1'.1⟩
        -- Since q1 = 0 and Add qp1 qp1' q1, both qp1 = 0 and qp1' = 0!
        have hq1_0 : q1.1 = C.std 0 := congrArg Subtype.val hq1_z
        rw [hq1_0] at hq1
        have hqp1_0 : qp1 = C.std 0 :=
          C.hM.le_antisymm _ _ (add_le_left C.hM qp1 qp1' (C.std 0) hq1) (C.hz0 qp1)
        have hqp1'_0 : qp1' = C.std 0 :=
          C.hM.le_antisymm _ _ (add_le_right C.hM qp1 qp1' (C.std 0) hq1) (C.hz0 qp1')
        rw [hqp1_0] at hmp1; rw [(mul_zero_left C.hM (C.std 0) C.hz0 C.H mp1).mp hmp1] at hmrp1
        have hp1_eq : p1 = rp1 := (add_zero_left C.hM (C.std 0) C.hz0 rp1 p1).mp hmrp1
        rw [hqp1'_0] at hmp1'; rw [(mul_zero_left C.hM (C.std 0) C.hz0 C.H mp1').mp hmp1'] at hmrp1'
        have hsp1_eq : sp1 = r1.1 := (add_zero_left C.hM (C.std 0) C.hz0 r1.1 sp1).mp hmrp1'
        rw [← hp1_eq, hsp1_eq, hqr_eq.1] at hsp1
        -- Now mc = qc * H = (p1 + q0) * H = p1 * H + q0 * H = mab + mp0!
        obtain ⟨mab, mp0_chk, hp1H, hmp0_chk, hmc_add⟩ :=
          (mul_distrib_right C.hM p1 q0.1 qc.1 C.H mc hsp1).mp hmc
        rw [mul_unique C.hM q0.1 C.H mp0_chk mp0 hmp0_chk hmp0] at hmc_add
        -- Show Mul ma b mab from Mul qa H ma, Mul qa b p1, Mul p1 H mab!
        have hmab : Mul ma b mab := by
          have hma_assoc : ∀ u v w t p_ q_ : M, Mul u v p_ → Mul p_ w t → Mul u w q_ → Mul q_ v t := by
            intro u v w t p_ q_ huv hpw huw
            let ψ : arith.Formula (Fin 3) :=
              all (all (all ((bfMul (fvar 1) (fvar 2) (bvar 1)).imp
                ((bfMul (bvar 1) (fvar 0) (bvar 0)).imp
                  ((bfMul (fvar 1) (fvar 0) (bvar 2)).imp (bfMul (bvar 2) (fvar 2) (bvar 0)))))))
            have h := pa_ind C.hM 2 ψ ![u, v]
              (fun z0 hz0 => by
                simp only [ψ, BoundedFormula.Realize, realize_bfMul, fvar, bvar, Term.realize,
                  Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, cons2_1, cons2_2, snoc20, snoc21, snoc22]
                intro t0 p0_ q0_ _ h1 h2
                rw [(C.hM.mul_zero p0_ z0 t0 hz0).mp h1, (C.hM.mul_zero u z0 q0_ hz0).mp h2]
                exact (mul_zero_left C.hM z0 hz0 v z0).mpr rfl)
              (fun w0 w0' hw0 ih => by
                simp only [ψ, BoundedFormula.Realize, realize_bfMul, fvar, bvar, Term.realize,
                  Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, cons2_1, cons2_2, snoc20, snoc21, snoc22] at ih ⊢
                intro t0 p0_ q0_ huv0 hpw0 huw0
                obtain ⟨t1, ht1, ht1p⟩ := (C.hM.mul_succ p0_ w0 w0' t0 hw0).mp hpw0
                obtain ⟨q1, hq1, hq1u⟩ := (C.hM.mul_succ u w0 w0' q0_ hw0).mp huw0
                have hq1v : Mul q1 v t1 := ih t1 p0_ q1 huv0 ht1 hq1
                exact (mul_distrib_right C.hM q1 u q0_ v t0 hq1u).mpr ⟨t1, p0_, hq1v, huv0, ht1p⟩)
              w
            simp only [ψ, BoundedFormula.Realize, realize_bfMul, fvar, bvar, Term.realize,
              Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, cons2_1, cons2_2, snoc20, snoc21, snoc22] at h
            exact h t p_ q_ huv hpw huw
          exact hma_assoc qa.1 b C.H mab p1 ma hp1' hp1H hma
        -- c = mc + rc = (mab + mp0) + r0 = mab + (mp0 + r0) = mab + p0 = ma * b + ra * b = a * b!
        rw [← hqr_eq.2] at hac
        obtain ⟨p0_chk, hp0_chk, h_c⟩ := (add_assoc C.hM mab mp0 r0.1 c).mp ⟨mc, hmc_add, hac⟩
        rw [add_unique C.hM mp0 r0.1 p0_chk p0 hp0_chk hmrp0] at h_c
        exact (mul_distrib_right C.hM ma ra.1 a b c haa).mpr ⟨mab, p0, hmab, hp0', h_c⟩
  -- Now split into 3 cases on (qx = 0, qy = 0):
  by_cases hqy0 : qy = dZero C
  · exact hqy0_case x y z hqy0
  · by_cases hqx0 : qx = dZero C
    · -- x = rx <= s, y has qy > 0. Notice mulK (embedM x) (embedM y) = mulK (embedM y) (embedM x)
      -- Wait: let us prove `mulK (embedM x) (embedM y) = mulK (embedM y) (embedM x)` when qx = 0!
      have hcomm_K : mulK C (embedM C x) (embedM C y) = mulK C (embedM C y) (embedM C x) := by
        -- Direct computation of both sides for [rx] and [ry, qy]!
        by_cases hrx0 : rx = dZero C
        · have hx0 : x = C.std 0 := by
            have hmx0 : mx = C.std 0 := (mul_zero_left C.hM (C.std 0) C.hz0 C.H mx).mp (by simpa [hqx0, dZero] using hmx)
            rw [hmx0] at hax
            exact ((add_zero_left C.hM (C.std 0) C.hz0 rx.1 x).mp hax).trans (congrArg Subtype.val hrx0)
          rw [hx0, embedM_zero C, mulK_zero_right]
          apply Subtype.ext
          simp only [mulK, zeroK, mkK, mulL, embedM]
          have hnil : ∀ ys : List (D C), normL C (mulL C [] ys) = [] := by
            intro ys; induction ys with
            | nil => rfl
            | cons b bs ih =>
              simp only [mulL, mulDigitL]
              rw [normL_addCarry, normL_cons_eq C (dZero C) (mulL C [] bs), ih]
              have h0 : normL C [dZero C] = [] := by simp [normL]
              simp [h0, addCarry, normL]
          exact hnil _
        · -- Both sides compute [r0, r1, q1] where (q0, r0) = mulAddD rx ry 0 and (q1, r1) = mulAddD rx qy q0!
          have hemx : (embedM C x).1 = [rx] := by
            change (mkK C [rx, qx]).1 = [rx]
            classical
            simp [mkK, normL, hqx0, hrx0]
          have hemy : (embedM C y).1 = [ry, qy] := by
            change (mkK C [ry, qy]).1 = [ry, qy]
            classical
            simp [mkK, normL, hqy0]
          have hmulAdd_comm0 : ∀ u v : D C, mulAddD C u v (dZero C) = mulAddD C v u (dZero C) := by
            intro u v
            obtain ⟨p, q1, r1, m1, s1, q2, m2, hq1, hr1, hq2, hp, hm1, hmr1, hw1, hm2, hmr2, hq⟩ :=
              mulAddD_spec C u v (dZero C)
            exact (mulAddD_eq C hq1 hr1 hq2 ((mul_comm C.hM u.1 v.1 p).mp hp) hm1 hmr1 hw1 hm2 hmr2 hq).symm
          apply Subtype.ext
          simp only [mulK, mkK, hemx, hemy, mulL, mulDigitL]
          have h0 : normL C [dZero C] = [] := by simp [normL]
          rw [normL_addCarry C false _ [dZero C], h0, addCarry_nil_right, if_neg (by decide), normL_idem]
          have hinner : normL C (addCarry C false [(mulAddD C qy rx (dZero C)).2, (mulAddD C qy rx (dZero C)).1] [dZero C]) =
              normL C [(mulAddD C qy rx (dZero C)).2, (mulAddD C qy rx (dZero C)).1] := by
            rw [normL_addCarry, h0, addCarry_nil_right, if_neg (by decide), normL_idem]
          rw [normL_addCarry C false _ (dZero C :: _),
            normL_cons_eq C (dZero C) (addCarry C false _ [dZero C]), hinner,
            ← normL_cons_eq, ← normL_addCarry]
          rw [hmulAdd_comm0 ry rx, hmulAdd_comm0 qy rx]
          set q0 := (mulAddD C rx ry (dZero C)).1
          set r0 := (mulAddD C rx ry (dZero C)).2
          set q1a := (mulAddD C rx qy (dZero C)).1
          set r1a := (mulAddD C rx qy (dZero C)).2
          -- Compare [r0, (addD false q0 r1a).1, (addD (addD false q0 r1a).2 0 q1a).1] with [r0, (mulAddD rx qy q0).2, (mulAddD rx qy q0).1]!
          simp only [addCarry, addD_zero_right]
          have h1 : addD C false q0 r1a = addD C false r1a q0 := addD_comm C false q0 r1a
          rw [h1]
          -- By definition of mulAddD rx qy q0:
          -- mulAddD rx qy q0 = (if (addD false r1a q0).2 then (succD q1a).1 else q1a, (addD false r1a q0).1)!
          have hq1_lt : q1a ≠ dTop C := by
            have := mul_div_lt_s C rx qy
            -- q1a = (divModH (rx * qy)).1!
            obtain ⟨p, q1_, r1_, m1_, s1_, q2_, m2_, hq1_, hr1_, _, hp_, hm1_, hmr1_, hw1_, hm2_, hmr2_, hq_⟩ :=
              mulAddD_spec C rx qy (dZero C)
            rw [(add_zero_iff C).mp hw1_] at hmr2_
            have ⟨hq2z, _⟩ := divModH_unique C.hM C.hsH r1a.2 hr1_ hm2_ hmr2_
              ((mul_zero_left C.hM (C.std 0) C.hz0 C.H (C.std 0)).mpr rfl)
              ((add_zero_left C.hM (C.std 0) C.hz0 r1_ r1_).mpr rfl)
            rw [hq2z] at hq_
            have hq1a_eq : q1a.1 = q1_ := (add_zero_iff C).mp hq_
            have hp_eq : p = Classical.choose (mul_exists_of_le_s C rx.2 qy.2) :=
              mul_unique C.hM rx.1 qy.1 p _ hp_ (Classical.choose_spec (mul_exists_of_le_s C rx.2 qy.2)).1
            rw [hp_eq] at hmr1_
            have hdiv := divModH_eq C (q := ⟨q1_, hq1_⟩) (r := ⟨r1_, hr1_⟩) hm1_ hmr1_
            intro htop
            apply this
            apply Subtype.ext
            rw [hdiv]
            exact hq1a_eq.symm.trans (congrArg Subtype.val htop)
          have hma_eq : mulAddD C rx qy q0 =
              (if (addD C false r1a q0).2 then (succD C q1a).1 else q1a, (addD C false r1a q0).1) := by
            obtain ⟨p, q1_, r1_, m1_, s1_, q2_, m2_, hq1_, hr1_, _, hp_, hm1_, hmr1_, hw1_, hm2_, hmr2_, hq_⟩ :=
              mulAddD_spec C rx qy (dZero C)
            rw [(add_zero_iff C).mp hw1_] at hmr2_
            have ⟨hq2z, hr1a_eq⟩ := divModH_unique C.hM C.hsH r1a.2 hr1_ hm2_ hmr2_
              ((mul_zero_left C.hM (C.std 0) C.hz0 C.H (C.std 0)).mpr rfl)
              ((add_zero_left C.hM (C.std 0) C.hz0 r1_ r1_).mpr rfl)
            rw [hq2z] at hq_
            have hq1a_eq : q1a.1 = q1_ := (add_zero_iff C).mp hq_
            obtain ⟨wa1, wa2, ma2, hwa1, hwa2, hma2, hra2⟩ := addD_spec C false r1a q0
            rw [(add_zero_iff C).mp hwa2] at hra2
            rw [hr1a_eq] at hwa1
            cases hc : (addD C false r1a q0).2
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact mulAddD_eq C hq1_ hr1_ (C.hz0 C.s) hp_ hm1_ hmr1_ hwa1
                (by simpa [bVal, hc] using hma2) hra2 (hq1a_eq ▸ (add_zero_iff C).mpr rfl)
            · simp only [↓reduceIte]
              obtain ⟨q1a', hq1as, hsq1a⟩ := addD_true_zero C q1a hq1_lt
              have hs_eq : (succD C q1a).1 = q1a' := by simp [succD, hsq1a]
              rw [hs_eq]
              exact mulAddD_eq C hq1_ hr1_ (dOne C).2 hp_ hm1_ hmr1_ hwa1
                (by simpa [bVal, dOne, hc] using hma2) hra2 (hq1a_eq ▸ (add_one_iff_isSucc C).mpr hq1as)
          rw [hma_eq]
          cases hc : (addD C false r1a q0).2
          · simp [hc, addCarry]
          · obtain ⟨q1a', _, hsq1a⟩ := addD_true_zero C q1a hq1_lt
            simp [hc, addCarry, succL, succD, hsq1a]
      rw [mul_comm C.hM x y z, hcomm_K]
      exact hqy0_case y x z hqx0
    · -- Both qx ≠ 0 and qy ≠ 0 -> BOTH sides are False!
      constructor
      · intro hxyz
        exfalso
        -- x >= H and y >= H, so H * H <= x * y = z exists, contradicting hnoH!
        have hHx : Le C.H x := by
          have h1qx : Le (C.std 1) qx.1 :=
            (succ_le_iff C.hM (C.hstep 0)).mpr ⟨C.hz0 qx.1, fun h => hqx0 (Subtype.ext h)⟩
          obtain ⟨m1, hm1, hm1le⟩ := mul_downward_left C.hM qx.1 (C.std 1) C.H mx h1qx hmx
          have h1H : Mul (C.std 1) C.H C.H := (mul_comm C.hM C.H (C.std 1) C.H).mp
            ((mul_one_right C.hM C.hz0 (C.hstep 0) C.H C.H).mpr rfl)
          rw [mul_unique C.hM (C.std 1) C.H m1 C.H hm1 h1H] at hm1le
          exact C.hM.le_trans C.H mx x hm1le (add_le_left C.hM mx rx.1 x hax)
        have hHy : Le C.H y := by
          have h1qy : Le (C.std 1) qy.1 :=
            (succ_le_iff C.hM (C.hstep 0)).mpr ⟨C.hz0 qy.1, fun h => hqy0 (Subtype.ext h)⟩
          obtain ⟨m1, hm1, hm1le⟩ := mul_downward_left C.hM qy.1 (C.std 1) C.H my h1qy hmy
          have h1H : Mul (C.std 1) C.H C.H := (mul_comm C.hM C.H (C.std 1) C.H).mp
            ((mul_one_right C.hM C.hz0 (C.hstep 0) C.H C.H).mpr rfl)
          rw [mul_unique C.hM (C.std 1) C.H m1 C.H hm1 h1H] at hm1le
          exact C.hM.le_trans C.H my y hm1le (add_le_left C.hM my ry.1 y hay)
        obtain ⟨w1, hw1, _⟩ := mul_downward_left C.hM x C.H y z hHx hxyz
        obtain ⟨w2, hw2, _⟩ := mul_downward_right C.hM C.H y C.H w1 hHy hw1
        exact C.hnoH ⟨w2, hw2⟩
      · intro heq
        exfalso
        -- In K, mulK [rx, qx] [ry, qy] >= [0, 0, 1] has length >= 3, while embedM z has length <= 2!
        have hlen_z : (embedM C z).1.length ≤ 2 := embedM_length_le_two C z
        -- Show (mulK (embedM x) (embedM y)).1.length >= 3!
        -- Wait: mulL [rx, qx] [ry, qy] = addCarry false (mulDigitL ry 0 [rx, qx]) (0 :: mulDigitL qy 0 [rx, qx])
        -- Look at 2nd digit (index 2) of `0 :: mulDigitL qy 0 [rx, qx]`: it is `(mulAddD qy qx q0).2` (or carry `q1` at index 3)!
        -- Even simpler: qx >= 1 and qy >= 1, so in `mulDigitL qy 0 [rx, qx] = [r0, r1, q1]`:
        -- Can BOTH r1 = 0 AND q1 = 0?!
        -- If r1 = 0 and q1 = 0, then qy * qx + q0 = 0 -> qy * qx = 0 -> qy = 0 or qx = 0, impossible!
        -- Therefore `0 :: mulDigitL qy 0 [rx, qx]` has normL of length >= 3!
        -- And by `leK_addK_left` (with comm), `mulK (embedM x) (embedM y) >= mkK (0 :: mulDigitL qy 0 [rx, qx])`,
        -- hence length >= 3 > 2 >= (embedM z).1.length!!
        -- OH!! WHAT A 5-LINE PROOF!!
        have h3le : 3 ≤ (mkK C (dZero C :: mulDigitL C qy (dZero C) [rx, qx])).1.length := by
          set q0 := (mulAddD C qy rx (dZero C)).1
          set r0 := (mulAddD C qy rx (dZero C)).2
          set q1 := (mulAddD C qy qx q0).1
          set r1 := (mulAddD C qy qx q0).2
          have hnot00 : ¬ (q1 = dZero C ∧ r1 = dZero C) := by
            rintro ⟨hq1z, hr1z⟩
            obtain ⟨p, qp, rp, mp, sp, qp', mp', _, hrp, _, hp, hmp, hmrp, hsp, hmp', hmrp', hq⟩ :=
              mulAddD_spec C qy qx q0
            have hq1_0 : q1.1 = C.std 0 := congrArg Subtype.val hq1z
            have hr1_0 : r1.1 = C.std 0 := congrArg Subtype.val hr1z
            rw [hq1_0] at hq
            have hqp0 : qp = C.std 0 := C.hM.le_antisymm _ _ (add_le_left C.hM _ _ _ hq) (C.hz0 _)
            have hqp'0 : qp' = C.std 0 := C.hM.le_antisymm _ _ (add_le_right C.hM _ _ _ hq) (C.hz0 _)
            rw [hqp'0] at hmp'; rw [(mul_zero_left C.hM (C.std 0) C.hz0 C.H mp').mp hmp', hr1_0] at hmrp'
            have hsp0 : sp = C.std 0 := (add_zero_iff C).mp hmrp'
            rw [hsp0] at hsp
            have hrp0 : rp = C.std 0 := C.hM.le_antisymm _ _ (add_le_left C.hM _ _ _ hsp) (C.hz0 _)
            rw [hqp0] at hmp; rw [(mul_zero_left C.hM (C.std 0) C.hz0 C.H mp).mp hmp, hrp0] at hmrp
            have hp0 : p = C.std 0 := (add_zero_iff C).mp hmrp
            rw [hp0] at hp
            -- qy * qx = 0 with qx ≠ 0 and qy ≠ 0: impossible!
            rcases zero_or_succ C.hM (C.std 0) C.hz0 qx.1 with h0 | ⟨px, hpx⟩
            · exact hqx0 (Subtype.ext h0)
            · obtain ⟨v, _, hvqy⟩ := (C.hM.mul_succ qy.1 px qx.1 (C.std 0) hpx).mp hp
              exact hqy0 (Subtype.ext (C.hM.le_antisymm _ _ (add_le_right C.hM _ _ _ hvqy) (C.hz0 _)))
          change 3 ≤ (normL C [dZero C, r0, r1, q1]).length
          classical
          by_cases hq1 : q1 = dZero C
          · have hr1 : r1 ≠ dZero C := fun h => hnot00 ⟨hq1, h⟩
            have h1 : normL C [q1] = [] := by rw [hq1]; simp [normL]
            have h2 : normL C [r1, q1] = [r1] := by rw [normL_cons_of_nil C h1, if_neg hr1]
            have h3 : normL C [r0, r1, q1] = [r0, r1] := normL_cons_of_cons C h2
            rw [normL_cons_of_cons C h3]; simp
          · have h1 : normL C [q1] = [q1] := by simp [normL, hq1]
            have h2 : normL C [r1, q1] = [r1, q1] := normL_cons_of_cons C h1
            have h3 : normL C [r0, r1, q1] = [r0, r1, q1] := normL_cons_of_cons C h2
            rw [normL_cons_of_cons C h3]; simp
        have hle_mul : leK C (mkK C (dZero C :: mulDigitL C qy (dZero C) [rx, qx]))
            (mulK C (embedM C x) (embedM C y)) := by
          have h1 := leK_addK_left C (mkK C (dZero C :: mulDigitL C qy (dZero C) [rx, qx]))
            (mkK C (mulDigitL C ry (dZero C) [rx, qx]))
          have h2 : addK C (mkK C (dZero C :: mulDigitL C qy (dZero C) [rx, qx]))
              (mkK C (mulDigitL C ry (dZero C) [rx, qx])) = mulK C (embedM C x) (embedM C y) := by
            apply Subtype.ext
            simp only [addK, mulK, embedM, mkK]
            change normL C (addCarry C false (normL C (dZero C :: mulDigitL C qy (dZero C) [rx, qx]))
              (normL C (mulDigitL C ry (dZero C) [rx, qx]))) =
              normL C (mulL C (normL C [rx, qx]) (normL C [ry, qy]))
            rw [← normL_addCarry, addCarry_comm]
            have hemy : normL C [ry, qy] = [ry, qy] := by
              classical
              simp [normL, hqy0]
            rw [← normL_mulL_left C [rx, qx] _, hemy]
            simp only [mulL]
            have h0 : normL C [dZero C] = [] := by simp [normL]
            have hinner : normL C (addCarry C false (mulDigitL C qy (dZero C) [rx, qx]) [dZero C]) =
                normL C (mulDigitL C qy (dZero C) [rx, qx]) := by
              rw [normL_addCarry, h0, addCarry_nil_right, if_neg (by decide), normL_idem]
            conv_rhs =>
              rw [normL_addCarry, normL_cons_eq C (dZero C) (addCarry C false _ [dZero C]), hinner,
                ← normL_cons_eq, ← normL_addCarry]
          rwa [h2] at h1
        rw [heq] at hle_mul
        rcases hle_mul with hlt | ⟨heq_len, _⟩ <;> omega

/-- The `arith.Structure` on `K C`. -/
private noncomputable def instStructureK : arith.Structure (K C) where
  funMap f := Empty.elim f
  RelMap
    | Rel.le, v => leK C (v 0) (v 1)
    | Rel.add, v => addK C (v 0) (v 1) = v 2
    | Rel.mul, v => mulK C (v 0) (v 1) = v 2

end BaseHModel

-- ============================================================================
-- Section 4: Delta_0 formula translation, L-fold lexicographic induction,
--            and assembly of OMA.solution
-- ============================================================================

section Delta0Induction

variable {M : Type} [arith.Structure M] (C : BaseCtx M)

private inductive IsDelta0 {α : Type*} : ∀ {n : ℕ}, arith.BoundedFormula α n → Prop
  | falsum {n : ℕ} : IsDelta0 (BoundedFormula.falsum : arith.BoundedFormula α n)
  | equal {n : ℕ} (t₁ t₂ : arith.Term (α ⊕ Fin n)) : IsDelta0 (BoundedFormula.equal t₁ t₂)
  | rel {n l : ℕ} (R : arith.Relations l) (ts : Fin l → arith.Term (α ⊕ Fin n)) :
      IsDelta0 (BoundedFormula.rel R ts)
  | imp {n : ℕ} {φ₁ φ₂ : arith.BoundedFormula α n} :
      IsDelta0 φ₁ → IsDelta0 φ₂ → IsDelta0 (BoundedFormula.imp φ₁ φ₂)
  | ball {n : ℕ} (b : arith.Term (α ⊕ Fin n)) {φ : arith.BoundedFormula α (n + 1)} :
      IsDelta0 φ →
      IsDelta0 (BoundedFormula.all
        (BoundedFormula.imp
          (BoundedFormula.rel Rel.le
            ![Term.var (Sum.inr (Fin.last n)), b.relabel (Sum.map id Fin.castSucc)])
          φ))

-- ----------------------------------------------------------------------------
-- 4.1 Fixed-length base-H vectors and normL/leK/succL properties
-- ----------------------------------------------------------------------------

private lemma normL_length_le (l : List (D C)) : (normL C l).length ≤ l.length := by
  classical
  induction l with
  | nil => exact le_rfl
  | cons a rest ih =>
    cases hr : normL C rest with
    | nil =>
      rw [normL_cons_of_nil C hr]
      by_cases ha : a = dZero C <;> simp [ha]
    | cons r rs =>
      rw [normL_cons_of_cons C hr]
      rw [hr] at ih
      simpa using Nat.succ_le_succ ih

private lemma normL_cons_inj (a b : D C) (l₁ l₂ : List (D C)) :
    normL C (a :: l₁) = normL C (b :: l₂) ↔ a = b ∧ normL C l₁ = normL C l₂ := by
  classical
  constructor
  · intro h
    cases h1 : normL C l₁ with
    | nil =>
      rw [normL_cons_of_nil C h1] at h
      cases h2 : normL C l₂ with
      | nil =>
        rw [normL_cons_of_nil C h2] at h
        by_cases ha : a = dZero C <;> by_cases hb : b = dZero C
        · exact ⟨ha.trans hb.symm, rfl⟩
        · simp [ha, hb] at h
        · simp [ha, hb] at h
        · simp [ha, hb] at h; exact ⟨h, rfl⟩
      | cons r rs =>
        rw [normL_cons_of_cons C h2] at h
        by_cases ha : a = dZero C <;> simp [ha] at h
    | cons x xs =>
      rw [normL_cons_of_cons C h1] at h
      cases h2 : normL C l₂ with
      | nil =>
        rw [normL_cons_of_nil C h2] at h
        by_cases hb : b = dZero C <;> simp [hb] at h
      | cons r rs =>
        rw [normL_cons_of_cons C h2] at h
        exact List.cons.inj h
  · rintro ⟨rfl, h⟩
    rw [normL_cons_eq, h, ← normL_cons_eq]

private lemma normL_eq_of_same_len : ∀ {l₁ l₂ : List (D C)},
    l₁.length = l₂.length → normL C l₁ = normL C l₂ → l₁ = l₂
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hlen, hnorm => by
    have ⟨hab, htail⟩ := (normL_cons_inj C a b as bs).mp hnorm
    rw [hab, normL_eq_of_same_len (Nat.succ.inj hlen) htail]
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen

private lemma normL_replicate_zero (m : ℕ) :
    normL C (List.replicate m (dZero C)) = [] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, normL_cons_of_nil C ih, if_pos rfl]

private lemma normL_append_zeros (l : List (D C)) (m : ℕ) :
    normL C (l ++ List.replicate m (dZero C)) = normL C l := by
  induction l with
  | nil => exact normL_replicate_zero C m
  | cons a rest ih =>
    rw [List.cons_append, normL_cons_eq, ih, ← normL_cons_eq]

private lemma leK_mkK_iff_leSameLen : ∀ {l₁ l₂ : List (D C)},
    l₁.length = l₂.length → (leK C (mkK C l₁) (mkK C l₂) ↔ leSameLen C l₁ l₂)
  | [], [], _ => by simp [leK, mkK, normL, leSameLen]
  | a :: as, b :: bs, hlen => by
    have hlen' : as.length = bs.length := Nat.succ.inj hlen
    have ih := leK_mkK_iff_leSameLen (l₁ := as) (l₂ := bs) hlen'
    classical
    by_cases htail_eq : normL C as = normL C bs
    · have has_bs : as = bs := normL_eq_of_same_len C hlen' htail_eq
      subst has_bs
      simp only [leSameLen, true_and, ne_eq, not_true_eq_false, false_and, or_false]
      cases h1 : normL C as with
      | nil =>
        have hl : (mkK C (a :: as)).1 = if a = dZero C then [] else [a] := normL_cons_of_nil C h1
        have hr : (mkK C (b :: as)).1 = if b = dZero C then [] else [b] := normL_cons_of_nil C h1
        unfold leK
        rw [hl, hr]
        by_cases ha : a = dZero C <;> by_cases hb : b = dZero C
        · simp [ha, hb, leSameLen, C.hM.le_refl]
        · simp only [ha, hb, ↓reduceIte, List.length_nil, List.length_cons, Nat.zero_lt_succ, true_or, true_iff]
          exact C.hz0 b.1
        · simp only [ha, hb, ↓reduceIte, List.length_cons, List.length_nil, Nat.not_lt_zero,
            Nat.succ_ne_zero, false_and, or_false, false_iff]
          intro hle
          exact ha (Subtype.ext (C.hM.le_antisymm a.1 (C.std 0) hle (C.hz0 a.1)))
        · simp [ha, hb, leSameLen]
      | cons r rs =>
        have hl : (mkK C (a :: as)).1 = a :: r :: rs := normL_cons_of_cons C h1
        have hr : (mkK C (b :: as)).1 = b :: r :: rs := normL_cons_of_cons C h1
        unfold leK
        rw [hl, hr]
        simp [leSameLen]
    · have has_ne : as ≠ bs := fun h => htail_eq (h ▸ rfl)
      simp only [leSameLen, has_ne, false_and, false_or, ne_eq, not_false_eq_true, true_and]
      rw [← ih]
      cases h1 : normL C as with
      | nil =>
        cases h2 : normL C bs with
        | nil => exact absurd (h1.trans h2.symm) htail_eq
        | cons r rs =>
          have hl : (mkK C (a :: as)).1 = if a = dZero C then [] else [a] := normL_cons_of_nil C h1
          have hr : (mkK C (b :: bs)).1 = b :: r :: rs := normL_cons_of_cons C h2
          have h12 : (mkK C (a :: as)).1.length < (mkK C (b :: bs)).1.length := by
            rw [hl, hr]; by_cases ha : a = dZero C <;> simp [ha] <;> omega
          have h12' : (mkK C as).1.length < (mkK C bs).1.length := by
            simp [mkK, h1, h2]
          exact ⟨fun _ => Or.inl h12', fun _ => Or.inl h12⟩
      | cons x xs =>
        cases h2 : normL C bs with
        | nil =>
          have hl : (mkK C (a :: as)).1 = a :: x :: xs := normL_cons_of_cons C h1
          have hr : (mkK C (b :: bs)).1 = if b = dZero C then [] else [b] := normL_cons_of_nil C h2
          have hnot1 : ¬ leK C (mkK C (a :: as)) (mkK C (b :: bs)) := by
            unfold leK; rw [hl, hr]
            by_cases hb : b = dZero C <;> simp [hb] <;> omega
          have hnot2 : ¬ leK C (mkK C as) (mkK C bs) := by
            unfold leK; simp [mkK, h1, h2]
          exact ⟨fun h => absurd h hnot1, fun h => absurd h hnot2⟩
        | cons r rs =>
          have hl : (mkK C (a :: as)).1 = a :: x :: xs := normL_cons_of_cons C h1
          have hr : (mkK C (b :: bs)).1 = b :: r :: rs := normL_cons_of_cons C h2
          have hne_xr : x :: xs ≠ r :: rs := by rw [← h1, ← h2]; exact htail_eq
          unfold leK
          rw [hl, hr]
          simp only [mkK, h1, h2, List.length_cons, Nat.succ_lt_succ_iff, Nat.succ_inj, leSameLen,
            hne_xr, false_and, false_or, ne_eq, not_false_eq_true, true_and]
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

private noncomputable def evalL (L : ℕ) (v : Fin L → D C) : K C :=
  mkK C (List.ofFn v)

private noncomputable def padL (L : ℕ) (x : K C) : Fin L → D C :=
  fun i => if h : i.1 < x.1.length then x.1[i.1]'h else dZero C

private lemma evalL_length_le (L : ℕ) (v : Fin L → D C) : (evalL C L v).1.length ≤ L := by
  calc (evalL C L v).1.length ≤ (List.ofFn v).length := normL_length_le C _
    _ = L := List.length_ofFn

private lemma evalL_padL {L : ℕ} {x : K C} (hx : x.1.length ≤ L) :
    evalL C L (padL C L x) = x := by
  apply Subtype.ext
  have hlist : List.ofFn (padL C L x) = x.1 ++ List.replicate (L - x.1.length) (dZero C) := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      by_cases hi : i < x.1.length <;> simp [List.getElem_ofFn, padL, List.getElem_append, List.getElem_replicate, hi]
  simp only [evalL, mkK, hlist, normL_append_zeros, x.2]

private lemma exists_evalL_of_leK {L : ℕ} {v : Fin L → D C} {y : K C}
    (hy : leK C y (evalL C L v)) : ∃ u : Fin L → D C, evalL C L u = y := by
  have hlen : y.1.length ≤ L := by
    have hv := evalL_length_le C L v
    rcases hy with hlt | ⟨heq, _⟩ <;> omega
  exact ⟨padL C L y, evalL_padL C hlen⟩

private lemma evalL_inj {L : ℕ} {u v : Fin L → D C} :
    evalL C L u = evalL C L v ↔ u = v := by
  constructor
  · intro h
    have hnorm : normL C (List.ofFn u) = normL C (List.ofFn v) := congrArg Subtype.val h
    have heq : List.ofFn u = List.ofFn v :=
      normL_eq_of_same_len C (by simp) hnorm
    exact List.ofFn_injective heq
  · rintro rfl; rfl

private lemma leK_evalL_iff {L : ℕ} (u v : Fin L → D C) :
    leK C (evalL C L u) (evalL C L v) ↔ leSameLen C (List.ofFn u) (List.ofFn v) :=
  leK_mkK_iff_leSameLen C (by simp)

-- Helper lemmas for succL on appended lists (used in lexicographic induction)
private lemma succL_append_of_same_len : ∀ {l : List (D C)} (d : D C),
    (succL C l).length = l.length → succL C (l ++ [d]) = succL C l ++ [d]
  | [], _, h => by simp [succL] at h
  | a :: rest, d, h => by
    simp only [List.cons_append, succL] at h ⊢
    by_cases hat : a = dTop C
    · subst hat
      simp only [addD_true_top_zero C, succD, ↓reduceIte, List.length_cons, List.cons_append] at h ⊢
      rw [succL_append_of_same_len d (Nat.succ.inj h)]
    · obtain ⟨a', _, hsa⟩ := addD_true_zero C a hat
      simp only [succD, hsa, Bool.false_eq_true, ↓reduceIte, List.cons_append]

private lemma succL_replicate_top_append (r : ℕ) {d d' : D C} (hdd' : IsSucc d.1 d'.1) :
    succL C (List.replicate r (dTop C) ++ [d]) = List.replicate r (dZero C) ++ [d'] := by
  induction r with
  | zero =>
    have hdt : d ≠ dTop C := fun h => isSucc_not_le C.hM hdd' (h ▸ d'.2)
    obtain ⟨d'', hdd'', hsd⟩ := addD_true_zero C d hdt
    have hd_eq : d'' = d' := Subtype.ext (isSucc_unique C.hM hdd'' hdd')
    subst hd_eq
    simp [succL, succD, hsd]
  | succ r ih =>
    simp only [List.replicate_succ, List.cons_append, succL, addD_true_top_zero C, succD, ↓reduceIte, ih]

private lemma list_ofFn_const {α : Type*} (n : ℕ) (a : α) :
    List.ofFn (fun _ : Fin n => a) = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.ofFn_succ, List.replicate_succ, ih]

private lemma list_ofFn_snoc {α : Type*} {r : ℕ} (u : Fin r → α) (d : α) :
    List.ofFn (Fin.snoc u d) = List.ofFn u ++ [d] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_ofFn] at h1
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_singleton]
    by_cases hi : i < r
    · simp only [hi, ↓reduceDIte]
      have hcast : (⟨i, h1⟩ : Fin (r + 1)) = (⟨i, hi⟩ : Fin r).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
    · have hieq : i = r := by omega
      subst hieq
      simp only [lt_self_iff_false, ↓reduceDIte]
      exact Fin.snoc_last (α := fun _ => α) d u

-- ----------------------------------------------------------------------------
-- 4.2 Vector quantifier combinators in `arith`
-- ----------------------------------------------------------------------------

private def appendFin {α : Type*} : ∀ {n m : ℕ}, (Fin n → α) → (Fin m → α) → (Fin (n + m) → α)
  | _, 0, xs, _ => xs
  | _, m + 1, xs, ys => Fin.snoc (α := fun _ => α) (appendFin xs (ys ∘ Fin.castSucc)) (ys (Fin.last m))

private lemma appendFin_castAdd {α : Type*} {n : ℕ} :
    ∀ {m : ℕ} (xs : Fin n → α) (ys : Fin m → α) (i : Fin n),
      appendFin xs ys (Fin.castAdd m i) = xs i
  | 0, _, _, _ => rfl
  | m + 1, xs, ys, i => by
    change Fin.snoc (α := fun _ => α) (appendFin xs (ys ∘ Fin.castSucc)) (ys (Fin.last m))
      (Fin.castSucc (Fin.castAdd m i)) = xs i
    rw [Fin.snoc_castSucc (α := fun _ => α), appendFin_castAdd]

private lemma appendFin_natAdd {α : Type*} {n : ℕ} :
    ∀ {m : ℕ} (xs : Fin n → α) (ys : Fin m → α) (j : Fin m),
      appendFin xs ys (Fin.natAdd n j) = ys j
  | 0, _, _, j => Fin.elim0 j
  | m + 1, xs, ys, j => by
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · change Fin.snoc (α := fun _ => α) (appendFin xs (ys ∘ Fin.castSucc)) (ys (Fin.last m))
        (Fin.last (n + m)) = ys (Fin.last m)
      exact Fin.snoc_last (α := fun _ => α) _ _
    · change Fin.snoc (α := fun _ => α) (appendFin xs (ys ∘ Fin.castSucc)) (ys (Fin.last m))
        (Fin.castSucc (Fin.natAdd n j')) = ys j'.castSucc
      rw [Fin.snoc_castSucc (α := fun _ => α), appendFin_natAdd]
      rfl

private def bfAllVec0 {α : Type*} : ∀ (m : ℕ),
    arith.BoundedFormula α m → arith.BoundedFormula α 0
  | 0, φ => φ
  | m + 1, φ => bfAllVec0 m (all φ)

private lemma realize_bfAllVec0 {α : Type*} :
    ∀ (m : ℕ) (φ : arith.BoundedFormula α m) (v : α → M),
      (bfAllVec0 m φ).Realize v Fin.elim0 ↔ ∀ ys : Fin m → M, φ.Realize v ys
  | 0, φ, v => by
    simp only [bfAllVec0]
    exact ⟨fun h ys => by rw [Subsingleton.elim ys Fin.elim0]; exact h, fun h => h Fin.elim0⟩
  | m + 1, φ, v => by
    simp only [bfAllVec0]
    rw [realize_bfAllVec0 m (all φ) v]
    simp only [BoundedFormula.Realize]
    constructor
    · intro h ys
      have hsn : Fin.snoc (α := fun _ => M) (ys ∘ Fin.castSucc) (ys (Fin.last m)) = ys := by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc]
      rw [← hsn]
      exact h (ys ∘ Fin.castSucc) (ys (Fin.last m))
    · intro h ys' y
      exact h (Fin.snoc (α := fun _ => M) ys' y)

private def bfAllVec {α : Type*} : ∀ (m : ℕ) {n : ℕ},
    arith.BoundedFormula α (n + m) → arith.BoundedFormula α n
  | 0, _, φ => φ
  | m + 1, _, φ => bfAllVec m (all φ)

private def bfExVec {α : Type*} : ∀ (m : ℕ) {n : ℕ},
    arith.BoundedFormula α (n + m) → arith.BoundedFormula α n
  | 0, _, φ => φ
  | m + 1, _, φ => bfExVec m (bfEx φ)

private lemma realize_bfAllVec {α : Type*} :
    ∀ (m : ℕ) {n : ℕ} (φ : arith.BoundedFormula α (n + m)) (v : α → M) (xs : Fin n → M),
      (bfAllVec m φ).Realize v xs ↔ ∀ ys : Fin m → M, φ.Realize v (appendFin xs ys)
  | 0, _, φ, v, xs => by
    simp only [bfAllVec, appendFin]
    exact ⟨fun h _ => h, fun h => h Fin.elim0⟩
  | m + 1, _, φ, v, xs => by
    simp only [bfAllVec]
    rw [realize_bfAllVec m (all φ) v xs]
    simp only [BoundedFormula.Realize]
    constructor
    · intro h ys
      exact h (ys ∘ Fin.castSucc) (ys (Fin.last m))
    · intro h ys' y
      have hsnoc : Fin.snoc (appendFin xs ys') y = appendFin xs (Fin.snoc ys' y) := by
        simp only [appendFin, Fin.snoc_last]
        congr 1
        ext i; simp [Fin.snoc_castSucc]
      rw [hsnoc]
      exact h (Fin.snoc ys' y)

private lemma realize_bfExVec {α : Type*} :
    ∀ (m : ℕ) {n : ℕ} (φ : arith.BoundedFormula α (n + m)) (v : α → M) (xs : Fin n → M),
      (bfExVec m φ).Realize v xs ↔ ∃ ys : Fin m → M, φ.Realize v (appendFin xs ys)
  | 0, _, φ, v, xs => by
    simp only [bfExVec, appendFin]
    exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | m + 1, _, φ, v, xs => by
    simp only [bfExVec]
    rw [realize_bfExVec m (bfEx φ) v xs]
    simp only [realize_bfEx]
    constructor
    · rintro ⟨ys', y, h⟩
      refine ⟨Fin.snoc ys' y, ?_⟩
      have hsnoc : Fin.snoc (appendFin xs ys') y = appendFin xs (Fin.snoc ys' y) := by
        simp only [appendFin, Fin.snoc_last]
        congr 1
        ext i; simp [Fin.snoc_castSucc]
      rwa [← hsnoc]
    · rintro ⟨ys, h⟩
      exact ⟨ys ∘ Fin.castSucc, ys (Fin.last m), h⟩

private def liftTm {α : Type*} (m : ℕ) {n : ℕ} (t : arith.Term (α ⊕ Fin n)) :
    arith.Term (α ⊕ Fin (n + m)) :=
  t.relabel (Sum.map id (Fin.castAdd m))

private lemma realize_liftTm {α : Type*} {n m : ℕ} (t : arith.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) (ys : Fin m → M) :
    (liftTm m t).realize (Sum.elim v (appendFin xs ys)) = t.realize (Sum.elim v xs) := by
  obtain ⟨s, rfl⟩ := arithTerm_eq_var t
  cases s with
  | inl a => rfl
  | inr i =>
    simp only [liftTm, Term.relabel, Sum.map_inr, Term.realize, Sum.elim_inr]
    exact appendFin_castAdd xs ys i

private def bvarAdd {α : Type*} (n : ℕ) {m : ℕ} (j : Fin m) : arith.Term (α ⊕ Fin (n + m)) :=
  bvar (Fin.natAdd n j)

private lemma realize_bvarAdd {α : Type*} {n m : ℕ} (v : α → M)
    (xs : Fin n → M) (ys : Fin m → M) (j : Fin m) :
    (bvarAdd n j).realize (Sum.elim v (appendFin xs ys)) = ys j := by
  simp only [bvarAdd, bvar, Term.realize, Sum.elim_inr]
  exact appendFin_natAdd xs ys j

private def bfAndFin {α : Type*} {n : ℕ} :
    ∀ (L : ℕ), (Fin L → arith.BoundedFormula α n) → arith.BoundedFormula α n
  | 0, _ => bfNot falsum
  | L + 1, fs => bfAnd (fs 0) (bfAndFin L (fs ∘ Fin.succ))

private lemma realize_bfAndFin {α : Type*} {n : ℕ} :
    ∀ (L : ℕ) (fs : Fin L → arith.BoundedFormula α n) (v : α → M) (xs : Fin n → M),
      (bfAndFin L fs).Realize v xs ↔ ∀ i : Fin L, (fs i).Realize v xs
  | 0, _, _, _ => by simp [bfAndFin, realize_bfNot, BoundedFormula.Realize]
  | L + 1, fs, v, xs => by
    simp only [bfAndFin, realize_bfAnd, realize_bfAndFin L (fs ∘ Fin.succ) v xs]
    constructor
    · rintro ⟨h0, hrest⟩ i
      exact Fin.cases h0 hrest i
    · intro h
      exact ⟨h 0, fun i => h i.succ⟩

-- ----------------------------------------------------------------------------
-- 4.3 First-order digit and L-tuple arithmetic formulas over M
-- ----------------------------------------------------------------------------

private def constEnv : Fin 4 → M := ![C.std 0, C.std 1, C.s, C.H]

private def tZ {α : Type*} {n : ℕ} : arith.Term ((Fin 4 ⊕ α) ⊕ Fin n) := fvar (Sum.inl 0)
private def tOne {α : Type*} {n : ℕ} : arith.Term ((Fin 4 ⊕ α) ⊕ Fin n) := fvar (Sum.inl 1)
private def tS {α : Type*} {n : ℕ} : arith.Term ((Fin 4 ⊕ α) ⊕ Fin n) := fvar (Sum.inl 2)
private def tH {α : Type*} {n : ℕ} : arith.Term ((Fin 4 ⊕ α) ⊕ Fin n) := fvar (Sum.inl 3)

private lemma realize_tZ {α : Type*} {n : ℕ} (v : α → M) (xs : Fin n → M) :
    (tZ : arith.Term ((Fin 4 ⊕ α) ⊕ Fin n)).realize (Sum.elim (Sum.elim (constEnv C) v) xs) = C.std 0 := rfl
private lemma realize_tOne {α : Type*} {n : ℕ} (v : α → M) (xs : Fin n → M) :
    (tOne : arith.Term ((Fin 4 ⊕ α) ⊕ Fin n)).realize (Sum.elim (Sum.elim (constEnv C) v) xs) = C.std 1 := rfl
private lemma realize_tS {α : Type*} {n : ℕ} (v : α → M) (xs : Fin n → M) :
    (tS : arith.Term ((Fin 4 ⊕ α) ⊕ Fin n)).realize (Sum.elim (Sum.elim (constEnv C) v) xs) = C.s := rfl
private lemma realize_tH {α : Type*} {n : ℕ} (v : α → M) (xs : Fin n → M) :
    (tH : arith.Term ((Fin 4 ⊕ α) ⊕ Fin n)).realize (Sum.elim (Sum.elim (constEnv C) v) xs) = C.H := rfl

private def bfEqL {α : Type*} {n : ℕ} (L : ℕ)
    (u v : Fin L → arith.Term (α ⊕ Fin n)) : arith.BoundedFormula α n :=
  bfAndFin L (fun i => equal (u i) (v i))

private lemma realize_bfEqL {α : Type*} {n L : ℕ}
    (u v : Fin L → arith.Term (α ⊕ Fin n)) (env : α → M) (xs : Fin n → M) :
    (bfEqL L u v).Realize env xs ↔
      ∀ i : Fin L, (u i).realize (Sum.elim env xs) = (v i).realize (Sum.elim env xs) := by
  simp only [bfEqL, realize_bfAndFin, BoundedFormula.Realize]

private def bfAllLeS {α : Type*} {n : ℕ} (L : ℕ)
    (u : Fin L → arith.Term ((Fin 4 ⊕ α) ⊕ Fin n)) : arith.BoundedFormula (Fin 4 ⊕ α) n :=
  bfAndFin L (fun i => bfLe (u i) tS)

private lemma realize_bfAllLeS {α : Type*} {n L : ℕ}
    (u : Fin L → arith.Term ((Fin 4 ⊕ α) ⊕ Fin n)) (env : α → M) (xs : Fin n → M) :
    (bfAllLeS L u).Realize (Sum.elim (constEnv C) env) xs ↔
      ∀ i : Fin L, Le ((u i).realize (Sum.elim (Sum.elim (constEnv C) env) xs)) C.s := by
  simp only [bfAllLeS, realize_bfAndFin, realize_bfLe, realize_tS]

private def bfLeL {α : Type*} {n : ℕ} :
    ∀ (L : ℕ), (Fin L → arith.Term (α ⊕ Fin n)) → (Fin L → arith.Term (α ⊕ Fin n)) →
      arith.BoundedFormula α n
  | 0, _, _ => bfNot falsum
  | L + 1, u, v =>
    bfOr (bfAnd (bfEqL L (u ∘ Fin.succ) (v ∘ Fin.succ)) (bfLe (u 0) (v 0)))
         (bfAnd (bfNot (bfEqL L (u ∘ Fin.succ) (v ∘ Fin.succ)))
                (bfLeL L (u ∘ Fin.succ) (v ∘ Fin.succ)))

private lemma realize_bfLeL {α : Type*} {n : ℕ} :
    ∀ (L : ℕ) (tu tv : Fin L → arith.Term (α ⊕ Fin n))
      (env : α → M) (xs : Fin n → M) (u v : Fin L → D C),
      (∀ i, (tu i).realize (Sum.elim env xs) = (u i).1) →
      (∀ i, (tv i).realize (Sum.elim env xs) = (v i).1) →
      ((bfLeL L tu tv).Realize env xs ↔ leSameLen C (List.ofFn u) (List.ofFn v))
  | 0, _, _, _, _, _, _, _, _ => by
    simp [bfLeL, realize_bfNot, BoundedFormula.Realize, leSameLen]
  | L + 1, tu, tv, env, xs, u, v, hu, hv => by
    simp only [bfLeL, realize_bfOr, realize_bfAnd, realize_bfNot, realize_bfEqL, realize_bfLe,
      List.ofFn_succ, leSameLen]
    have ih := realize_bfLeL L (tu ∘ Fin.succ) (tv ∘ Fin.succ) env xs (u ∘ Fin.succ) (v ∘ Fin.succ)
      (fun i => hu i.succ) (fun i => hv i.succ)
    have heq_iff : (∀ i : Fin L, ((tu ∘ Fin.succ) i).realize (Sum.elim env xs) =
        ((tv ∘ Fin.succ) i).realize (Sum.elim env xs)) ↔
        List.ofFn (u ∘ Fin.succ) = List.ofFn (v ∘ Fin.succ) := by
      constructor
      · intro h
        exact congrArg List.ofFn (funext (fun i => Subtype.ext ((hu i.succ).symm.trans ((h i).trans (hv i.succ)))))
      · intro h i
        have h' := congrFun (List.ofFn_injective h) i
        exact (hu i.succ).trans ((congrArg Subtype.val h').trans (hv i.succ).symm)
    rw [heq_iff, hu 0, hv 0, ih]
    exact Iff.rfl

private def bfAddD {α : Type*} {n : ℕ}
    (tcin ta tb tr tcout : arith.Term ((Fin 4 ⊕ α) ⊕ Fin n)) :
    arith.BoundedFormula (Fin 4 ⊕ α) n :=
  bfExVec 3
    (bfAnd (bfAdd (liftTm 3 ta) (liftTm 3 tb) (bvarAdd n 0))
      (bfAnd (bfAdd (bvarAdd n 0) (liftTm 3 tcin) (bvarAdd n 1))
        (bfAnd (bfMul (liftTm 3 tcout) tH (bvarAdd n 2))
          (bfAdd (bvarAdd n 2) (liftTm 3 tr) (bvarAdd n 1)))))

private lemma realize_bfAddD {α : Type*} {n : ℕ}
    (tcin ta tb tr tcout : arith.Term ((Fin 4 ⊕ α) ⊕ Fin n))
    (env : α → M) (xs : Fin n → M) (cin cout : Bool) (a b r : D C)
    (hcin : tcin.realize (Sum.elim (Sum.elim (constEnv C) env) xs) = bVal C cin)
    (ha : ta.realize (Sum.elim (Sum.elim (constEnv C) env) xs) = a.1)
    (hb : tb.realize (Sum.elim (Sum.elim (constEnv C) env) xs) = b.1)
    (hr : tr.realize (Sum.elim (Sum.elim (constEnv C) env) xs) = r.1)
    (hcout : tcout.realize (Sum.elim (Sum.elim (constEnv C) env) xs) = bVal C cout) :
    (bfAddD tcin ta tb tr tcout).Realize (Sum.elim (constEnv C) env) xs ↔
      addD C cin a b = (r, cout) := by
  simp only [bfAddD, realize_bfExVec, realize_bfAnd, realize_bfAdd, realize_bfMul,
    realize_liftTm, realize_bvarAdd, realize_tH, hcin, ha, hb, hr, hcout]
  constructor
  · rintro ⟨ys, h1, h2, h3, h4⟩
    exact addD_eq C h1 h2 h3 h4
  · intro heq
    obtain ⟨w1, w2, m, h1, h2, h3, h4⟩ := addD_spec C cin a b
    rw [heq] at h3 h4
    exact ⟨![w1, w2, m], h1, h2, h3, h4⟩

private def bfMulAddD {α : Type*} {n : ℕ}
    (ta tb tc tq tr : arith.Term ((Fin 4 ⊕ α) ⊕ Fin n)) :
    arith.BoundedFormula (Fin 4 ⊕ α) n :=
  bfExVec 7
    (bfAnd (bfLe (bvarAdd n 1) tS)
      (bfAnd (bfLe (bvarAdd n 2) tS)
        (bfAnd (bfLe (bvarAdd n 5) tS)
          (bfAnd (bfMul (liftTm 7 ta) (liftTm 7 tb) (bvarAdd n 0))
            (bfAnd (bfMul (bvarAdd n 1) tH (bvarAdd n 3))
              (bfAnd (bfAdd (bvarAdd n 3) (bvarAdd n 2) (bvarAdd n 0))
                (bfAnd (bfAdd (bvarAdd n 2) (liftTm 7 tc) (bvarAdd n 4))
                  (bfAnd (bfMul (bvarAdd n 5) tH (bvarAdd n 6))
                    (bfAnd (bfAdd (bvarAdd n 6) (liftTm 7 tr) (bvarAdd n 4))
                      (bfAdd (bvarAdd n 1) (bvarAdd n 5) (liftTm 7 tq)))))))))))

private lemma realize_bfMulAddD {α : Type*} {n : ℕ}
    (ta tb tc tq tr : arith.Term ((Fin 4 ⊕ α) ⊕ Fin n))
    (env : α → M) (xs : Fin n → M) (a b c q r : D C)
    (ha : ta.realize (Sum.elim (Sum.elim (constEnv C) env) xs) = a.1)
    (hb : tb.realize (Sum.elim (Sum.elim (constEnv C) env) xs) = b.1)
    (hc : tc.realize (Sum.elim (Sum.elim (constEnv C) env) xs) = c.1)
    (hq : tq.realize (Sum.elim (Sum.elim (constEnv C) env) xs) = q.1)
    (hr : tr.realize (Sum.elim (Sum.elim (constEnv C) env) xs) = r.1) :
    (bfMulAddD ta tb tc tq tr).Realize (Sum.elim (constEnv C) env) xs ↔
      mulAddD C a b c = (q, r) := by
  simp only [bfMulAddD, realize_bfExVec, realize_bfAnd, realize_bfLe, realize_bfAdd, realize_bfMul,
    realize_liftTm, realize_bvarAdd, realize_tS, realize_tH, ha, hb, hc, hq, hr]
  constructor
  · rintro ⟨ys, hq1, hr1, hq2, hp, hm1, hmr1, hw1, hm2, hmr2, hq'⟩
    exact mulAddD_eq C hq1 hr1 hq2 hp hm1 hmr1 hw1 hm2 hmr2 hq'
  · intro heq
    obtain ⟨p, q1, r1, m1, s1, q2, m2, hq1, hr1, hq2, hp, hm1, hmr1, hw1, hm2, hmr2, hq'⟩ :=
      mulAddD_spec C a b c
    rw [heq] at hmr2 hq'
    exact ⟨![p, q1, r1, m1, s1, q2, m2], hq1, hr1, hq2, hp, hm1, hmr1, hw1, hm2, hmr2, hq'⟩

private def bfAddCarryL {α : Type*} :
    ∀ (L : ℕ) {n : ℕ},
      arith.Term ((Fin 4 ⊕ α) ⊕ Fin n) →
      (Fin L → arith.Term ((Fin 4 ⊕ α) ⊕ Fin n)) →
      (Fin L → arith.Term ((Fin 4 ⊕ α) ⊕ Fin n)) →
      (Fin L → arith.Term ((Fin 4 ⊕ α) ⊕ Fin n)) →
      arith.BoundedFormula (Fin 4 ⊕ α) n
  | 0, _, tcin, _, _, _ => equal tcin tZ
  | L + 1, n, tcin, tu, tv, tw =>
    bfExVec 1
      (bfAnd (bfOr (equal (bvarAdd n 0) tZ) (equal (bvarAdd n 0) tOne))
        (bfAnd (bfAddD (liftTm 1 tcin) (liftTm 1 (tu 0)) (liftTm 1 (tv 0)) (liftTm 1 (tw 0)) (bvarAdd n 0))
               (bfAddCarryL L (bvarAdd n 0)
                 (fun i => liftTm 1 (tu i.succ))
                 (fun i => liftTm 1 (tv i.succ))
                 (fun i => liftTm 1 (tw i.succ)))))

private lemma realize_bfAddCarryL {α : Type*} :
    ∀ (L : ℕ) {n : ℕ} (tcin : arith.Term ((Fin 4 ⊕ α) ⊕ Fin n))
      (tu tv tw : Fin L → arith.Term ((Fin 4 ⊕ α) ⊕ Fin n))
      (env : α → M) (xs : Fin n → M) (cin : Bool) (u v w : Fin L → D C),
      tcin.realize (Sum.elim (Sum.elim (constEnv C) env) xs) = bVal C cin →
      (∀ i, (tu i).realize (Sum.elim (Sum.elim (constEnv C) env) xs) = (u i).1) →
      (∀ i, (tv i).realize (Sum.elim (Sum.elim (constEnv C) env) xs) = (v i).1) →
      (∀ i, (tw i).realize (Sum.elim (Sum.elim (constEnv C) env) xs) = (w i).1) →
      ((bfAddCarryL L tcin tu tv tw).Realize (Sum.elim (constEnv C) env) xs ↔
        mkK C (addCarry C cin (List.ofFn u) (List.ofFn v)) = evalL C L w)
  | 0, _, tcin, _, _, _, env, xs, cin, _, _, _, hcin, _, _, _ => by
    simp only [bfAddCarryL, BoundedFormula.Realize, realize_tZ, hcin, evalL, List.ofFn_zero]
    cases cin
    · simp [bVal, addCarry, mkK, normL]
    · simp only [bVal, ↓reduceIte, addCarry, succL, mkK, Subtype.mk.injEq]
      have h10 : dOne C ≠ dZero C := fun h => (C.hstep 0).1 (congrArg Subtype.val h).symm
      constructor
      · intro h; exact absurd h.symm (C.hstep 0).1
      · intro h; simp [normL, h10] at h
  | L + 1, n, tcin, tu, tv, tw, env, xs, cin, u, v, w, hcin, hu, hv, hw => by
    simp only [bfAddCarryL, realize_bfExVec, realize_bfAnd, realize_bfOr, BoundedFormula.Realize,
      realize_bvarAdd, realize_tZ, realize_tOne]
    constructor
    · rintro ⟨ys, hc01, hadd, hrest⟩
      have hex_b : ∃ cout : Bool, ys 0 = bVal C cout := by
        rcases hc01 with h0 | h1
        · exact ⟨false, h0⟩
        · exact ⟨true, h1⟩
      obtain ⟨cout, hcout⟩ := hex_b
      have hadd' : addD C cin (u 0) (v 0) = (w 0, cout) :=
        (realize_bfAddD C _ _ _ _ _ env (appendFin xs ys) cin cout (u 0) (v 0) (w 0)
          (by rw [realize_liftTm, hcin])
          (by rw [realize_liftTm, hu 0])
          (by rw [realize_liftTm, hv 0])
          (by rw [realize_liftTm, hw 0])
          (by rw [realize_bvarAdd, hcout])).mp hadd
      have hrest' : mkK C (addCarry C cout (List.ofFn (u ∘ Fin.succ)) (List.ofFn (v ∘ Fin.succ))) =
          evalL C L (w ∘ Fin.succ) :=
        (realize_bfAddCarryL L (bvarAdd n 0)
          (fun i => liftTm 1 (tu i.succ)) (fun i => liftTm 1 (tv i.succ)) (fun i => liftTm 1 (tw i.succ))
          env (appendFin xs ys) cout (u ∘ Fin.succ) (v ∘ Fin.succ) (w ∘ Fin.succ)
          (by rw [realize_bvarAdd, hcout])
          (fun i => by rw [realize_liftTm, hu i.succ]; rfl)
          (fun i => by rw [realize_liftTm, hv i.succ]; rfl)
          (fun i => by rw [realize_liftTm, hw i.succ]; rfl)).mp hrest
      apply Subtype.ext
      simp only [mkK, evalL, List.ofFn_succ, addCarry, hadd']
      exact (normL_cons_inj C (w 0) (w 0) _ _).mpr ⟨rfl, congrArg Subtype.val hrest'⟩
    · intro heq
      have hval : normL C ((addD C cin (u 0) (v 0)).1 ::
          addCarry C (addD C cin (u 0) (v 0)).2 (List.ofFn (u ∘ Fin.succ)) (List.ofFn (v ∘ Fin.succ))) =
          normL C (w 0 :: List.ofFn (w ∘ Fin.succ)) := by
        have h := congrArg Subtype.val heq
        simp only [mkK, evalL, List.ofFn_succ, addCarry] at h
        exact h
      obtain ⟨hw0, htail⟩ := (normL_cons_inj C _ _ _ _).mp hval
      set cout := (addD C cin (u 0) (v 0)).2
      refine ⟨![bVal C cout], ?_, ?_, ?_⟩
      · cases cout <;> simp [bVal]
      · exact (realize_bfAddD C _ _ _ _ _ env (appendFin xs ![bVal C cout]) cin cout (u 0) (v 0) (w 0)
          (by rw [realize_liftTm, hcin])
          (by rw [realize_liftTm, hu 0])
          (by rw [realize_liftTm, hv 0])
          (by rw [realize_liftTm, hw 0])
          (by rw [realize_bvarAdd]; rfl)).mpr (Prod.ext hw0 rfl)
      · exact (realize_bfAddCarryL L (bvarAdd n 0)
          (fun i => liftTm 1 (tu i.succ)) (fun i => liftTm 1 (tv i.succ)) (fun i => liftTm 1 (tw i.succ))
          env (appendFin xs ![bVal C cout]) cout (u ∘ Fin.succ) (v ∘ Fin.succ) (w ∘ Fin.succ)
          (by rw [realize_bvarAdd]; rfl)
          (fun i => by rw [realize_liftTm, hu i.succ]; rfl)
          (fun i => by rw [realize_liftTm, hv i.succ]; rfl)
          (fun i => by rw [realize_liftTm, hw i.succ]; rfl)).mpr (Subtype.ext htail)

private def bfMulDigitL {α : Type*} :
    ∀ (L : ℕ) {n : ℕ},
      arith.Term ((Fin 4 ⊕ α) ⊕ Fin n) →
      arith.Term ((Fin 4 ⊕ α) ⊕ Fin n) →
      (Fin L → arith.Term ((Fin 4 ⊕ α) ⊕ Fin n)) →
      (Fin L → arith.Term ((Fin 4 ⊕ α) ⊕ Fin n)) →
      arith.BoundedFormula (Fin 4 ⊕ α) n
  | 0, _, _, tc, _, _ => equal tc tZ
  | L + 1, n, ta, tc, tu, tw =>
    bfExVec 1
      (bfAnd (bfLe (bvarAdd n 0) tS)
        (bfAnd (bfMulAddD (liftTm 1 ta) (liftTm 1 (tu 0)) (liftTm 1 tc) (bvarAdd n 0) (liftTm 1 (tw 0)))
               (bfMulDigitL L (liftTm 1 ta) (bvarAdd n 0)
                 (fun i => liftTm 1 (tu i.succ))
                 (fun i => liftTm 1 (tw i.succ)))))

private lemma realize_bfMulDigitL {α : Type*} :
    ∀ (L : ℕ) {n : ℕ} (ta tc : arith.Term ((Fin 4 ⊕ α) ⊕ Fin n))
      (tu tw : Fin L → arith.Term ((Fin 4 ⊕ α) ⊕ Fin n))
      (env : α → M) (xs : Fin n → M) (a c : D C) (u w : Fin L → D C),
      ta.realize (Sum.elim (Sum.elim (constEnv C) env) xs) = a.1 →
      tc.realize (Sum.elim (Sum.elim (constEnv C) env) xs) = c.1 →
      (∀ i, (tu i).realize (Sum.elim (Sum.elim (constEnv C) env) xs) = (u i).1) →
      (∀ i, (tw i).realize (Sum.elim (Sum.elim (constEnv C) env) xs) = (w i).1) →
      ((bfMulDigitL L ta tc tu tw).Realize (Sum.elim (constEnv C) env) xs ↔
        mkK C (mulDigitL C a c (List.ofFn u)) = evalL C L w)
  | 0, _, _, tc, _, _, env, xs, _, c, _, _, _, hc, _, _ => by
    simp only [bfMulDigitL, BoundedFormula.Realize, realize_tZ, hc, evalL, List.ofFn_zero,
      mulDigitL, mkK, Subtype.mk.injEq]
    classical
    by_cases hcz : c = dZero C
    · simp [hcz, dZero, normL]
    · simp only [normL, hcz, ↓reduceIte, List.cons_ne_nil, iff_false]
      exact fun h => hcz (Subtype.ext h)
  | L + 1, n, ta, tc, tu, tw, env, xs, a, c, u, w, ha, hc, hu, hw => by
    simp only [bfMulDigitL, realize_bfExVec, realize_bfAnd, realize_bfLe, realize_bvarAdd, realize_tS]
    constructor
    · rintro ⟨ys, hle, hmul, hrest⟩
      set q : D C := ⟨ys 0, hle⟩
      have hmul' : mulAddD C a (u 0) c = (q, w 0) :=
        (realize_bfMulAddD C _ _ _ _ _ env (appendFin xs ys) a (u 0) c q (w 0)
          (by rw [realize_liftTm, ha])
          (by rw [realize_liftTm, hu 0])
          (by rw [realize_liftTm, hc])
          (by rw [realize_bvarAdd])
          (by rw [realize_liftTm, hw 0])).mp hmul
      have hrest' : mkK C (mulDigitL C a q (List.ofFn (u ∘ Fin.succ))) = evalL C L (w ∘ Fin.succ) :=
        (realize_bfMulDigitL L (liftTm 1 ta) (bvarAdd n 0)
          (fun i => liftTm 1 (tu i.succ)) (fun i => liftTm 1 (tw i.succ))
          env (appendFin xs ys) a q (u ∘ Fin.succ) (w ∘ Fin.succ)
          (by rw [realize_liftTm, ha])
          (by rw [realize_bvarAdd])
          (fun i => by rw [realize_liftTm, hu i.succ]; rfl)
          (fun i => by rw [realize_liftTm, hw i.succ]; rfl)).mp hrest
      apply Subtype.ext
      simp only [mkK, evalL, List.ofFn_succ, mulDigitL, hmul']
      exact (normL_cons_inj C (w 0) (w 0) _ _).mpr ⟨rfl, congrArg Subtype.val hrest'⟩
    · intro heq
      have hval : normL C ((mulAddD C a (u 0) c).2 ::
          mulDigitL C a (mulAddD C a (u 0) c).1 (List.ofFn (u ∘ Fin.succ))) =
          normL C (w 0 :: List.ofFn (w ∘ Fin.succ)) := by
        have h := congrArg Subtype.val heq
        simp only [mkK, evalL, List.ofFn_succ, mulDigitL] at h
        exact h
      obtain ⟨hw0, htail⟩ := (normL_cons_inj C _ _ _ _).mp hval
      set q := (mulAddD C a (u 0) c).1
      refine ⟨![q.1], q.2, ?_, ?_⟩
      · exact (realize_bfMulAddD C _ _ _ _ _ env (appendFin xs ![q.1]) a (u 0) c q (w 0)
          (by rw [realize_liftTm, ha])
          (by rw [realize_liftTm, hu 0])
          (by rw [realize_liftTm, hc])
          (by rw [realize_bvarAdd]; rfl)
          (by rw [realize_liftTm, hw 0])).mpr (Prod.ext rfl hw0)
      · exact (realize_bfMulDigitL L (liftTm 1 ta) (bvarAdd n 0)
          (fun i => liftTm 1 (tu i.succ)) (fun i => liftTm 1 (tw i.succ))
          env (appendFin xs ![q.1]) a q (u ∘ Fin.succ) (w ∘ Fin.succ)
          (by rw [realize_liftTm, ha])
          (by rw [realize_bvarAdd]; rfl)
          (fun i => by rw [realize_liftTm, hu i.succ]; rfl)
          (fun i => by rw [realize_liftTm, hw i.succ]; rfl)).mpr (Subtype.ext htail)

private def shiftVecT {α : Type*} {n L' : ℕ}
    (q : Fin (L' + 1) → arith.Term ((Fin 4 ⊕ α) ⊕ Fin n)) :
    Fin (L' + 1) → arith.Term ((Fin 4 ⊕ α) ⊕ Fin n) :=
  Fin.cases tZ (fun i => q i.castSucc)

private def shiftVecD {L' : ℕ} (q : Fin (L' + 1) → D C) : Fin (L' + 1) → D C :=
  Fin.cases (dZero C) (fun i => q i.castSucc)

private lemma evalL_shiftVecD {L' : ℕ} (q : Fin (L' + 1) → D C) (hq : q (Fin.last L') = dZero C) :
    evalL C (L' + 1) (shiftVecD C q) = mkK C (dZero C :: (evalL C (L' + 1) q).1) := by
  apply Subtype.ext
  have h1 : List.ofFn (shiftVecD C q) = dZero C :: List.ofFn (q ∘ Fin.castSucc) := by
    rw [List.ofFn_succ]; rfl
  have h2 : List.ofFn q = List.ofFn (q ∘ Fin.castSucc) ++ [dZero C] := by
    have hsn : q = Fin.snoc (q ∘ Fin.castSucc) (q (Fin.last L')) := by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc]
    conv_lhs => rw [hsn, hq, list_ofFn_snoc]
  simp only [evalL, mkK, h1]
  rw [normL_cons_eq, h2]
  have h3 := normL_append_zeros C (List.ofFn (q ∘ Fin.castSucc)) 1
  simp only [List.replicate_one] at h3
  rw [h3, ← normL_cons_eq]

private def bfMulRecL {α : Type*} (L' : ℕ) :
    ∀ (m : ℕ) {n : ℕ},
      (Fin (L' + 1) → arith.Term ((Fin 4 ⊕ α) ⊕ Fin n)) →
      (Fin m → arith.Term ((Fin 4 ⊕ α) ⊕ Fin n)) →
      (Fin (L' + 1) → arith.Term ((Fin 4 ⊕ α) ⊕ Fin n)) →
      arith.BoundedFormula (Fin 4 ⊕ α) n
  | 0, _, _, _, tw => bfEqL (L' + 1) tw (fun _ => tZ)
  | m + 1, n, tu, tv, tw =>
    bfExVec (L' + 1)
      (bfExVec (L' + 1)
        (bfAnd (bfAllLeS (L' + 1) (fun i => liftTm (L' + 1) (bvarAdd n i)))
          (bfAnd (bfAllLeS (L' + 1) (bvarAdd (n + (L' + 1))))
            (bfAnd (equal (bvarAdd (n + (L' + 1)) (Fin.last L')) tZ)
              (bfAnd (bfMulDigitL (L' + 1) (liftTm (L' + 1) (liftTm (L' + 1) (tv 0))) tZ
                        (fun i => liftTm (L' + 1) (liftTm (L' + 1) (tu i)))
                        (fun i => liftTm (L' + 1) (bvarAdd n i)))
                (bfAnd (bfMulRecL L' m
                          (fun i => liftTm (L' + 1) (liftTm (L' + 1) (tu i)))
                          (fun i => liftTm (L' + 1) (liftTm (L' + 1) (tv i.succ)))
                          (bvarAdd (n + (L' + 1))))
                  (bfAddCarryL (L' + 1) tZ
                    (fun i => liftTm (L' + 1) (bvarAdd n i))
                    (shiftVecT (bvarAdd (n + (L' + 1))))
                    (fun i => liftTm (L' + 1) (liftTm (L' + 1) (tw i))))))))))

private lemma realize_bfMulRecL {α : Type*} (L' : ℕ) :
    ∀ (m : ℕ) {n : ℕ}
      (tu : Fin (L' + 1) → arith.Term ((Fin 4 ⊕ α) ⊕ Fin n))
      (tv : Fin m → arith.Term ((Fin 4 ⊕ α) ⊕ Fin n))
      (tw : Fin (L' + 1) → arith.Term ((Fin 4 ⊕ α) ⊕ Fin n))
      (env : α → M) (xs : Fin n → M)
      (u : Fin (L' + 1) → D C) (v : Fin m → D C) (w : Fin (L' + 1) → D C),
      (∀ i, (tu i).realize (Sum.elim (Sum.elim (constEnv C) env) xs) = (u i).1) →
      (∀ i, (tv i).realize (Sum.elim (Sum.elim (constEnv C) env) xs) = (v i).1) →
      (∀ i, (tw i).realize (Sum.elim (Sum.elim (constEnv C) env) xs) = (w i).1) →
      ((bfMulRecL L' m tu tv tw).Realize (Sum.elim (constEnv C) env) xs ↔
        mkK C (mulL C (List.ofFn u) (List.ofFn v)) = evalL C (L' + 1) w)
  | 0, _, _, _, tw, env, xs, u, _, w, _, _, hw => by
    simp only [bfMulRecL, realize_bfEqL, realize_tZ, List.ofFn_zero, mulL, mkK, normL, evalL]
    have hrep : List.ofFn (fun _ : Fin (L' + 1) => dZero C) = List.replicate (L' + 1) (dZero C) :=
      list_ofFn_const (L' + 1) (dZero C)
    constructor
    · intro h
      have hwz : w = fun _ => dZero C := by
        ext i; exact show (w i).1 = (dZero C).1 from (hw i).symm.trans (h i)
      rw [hwz]
      apply Subtype.ext
      simp only [hrep, normL_replicate_zero]
    · intro h i
      have h0 : evalL C (L' + 1) (fun _ => dZero C) = evalL C (L' + 1) w := by
        apply Subtype.ext; simp only [evalL, mkK, hrep, normL_replicate_zero]
        exact congrArg Subtype.val h
      have hwz := (evalL_inj C).mp h0
      exact (hw i).trans (congrArg Subtype.val (congrFun hwz.symm i))
  | m + 1, n, tu, tv, tw, env, xs, u, v, w, hu, hv, hw => by
    simp only [bfMulRecL, realize_bfExVec, realize_bfAnd, realize_bfAllLeS, BoundedFormula.Realize,
      realize_liftTm, realize_bvarAdd, realize_tZ]
    constructor
    · rintro ⟨ps, qs, hple, hqle, hqlast, hmd, hrec, hadd⟩
      let p : Fin (L' + 1) → D C := fun i => ⟨ps i, hple i⟩
      let q : Fin (L' + 1) → D C := fun i => ⟨qs i, hqle i⟩
      have hq_last : q (Fin.last L') = dZero C := Subtype.ext hqlast
      have hmd' : mkK C (mulDigitL C (v 0) (dZero C) (List.ofFn u)) = evalL C (L' + 1) p :=
        (realize_bfMulDigitL C (L' + 1)
          (liftTm (L' + 1) (liftTm (L' + 1) (tv 0))) tZ
          (fun i => liftTm (L' + 1) (liftTm (L' + 1) (tu i)))
          (fun i => liftTm (L' + 1) (bvarAdd n i))
          env (appendFin (appendFin xs ps) qs) (v 0) (dZero C) u p
          (by rw [realize_liftTm, realize_liftTm, hv 0]) rfl
          (fun i => by rw [realize_liftTm, realize_liftTm, hu i])
          (fun i => by rw [realize_liftTm, realize_bvarAdd])).mp hmd
      have hrec' : mkK C (mulL C (List.ofFn u) (List.ofFn (v ∘ Fin.succ))) = evalL C (L' + 1) q :=
        (realize_bfMulRecL L' m
          (fun i => liftTm (L' + 1) (liftTm (L' + 1) (tu i)))
          (fun i => liftTm (L' + 1) (liftTm (L' + 1) (tv i.succ)))
          (bvarAdd (n + (L' + 1)))
          env (appendFin (appendFin xs ps) qs) u (v ∘ Fin.succ) q
          (fun i => by rw [realize_liftTm, realize_liftTm, hu i])
          (fun i => by rw [realize_liftTm, realize_liftTm, hv i.succ]; rfl)
          (fun i => by rw [realize_bvarAdd])).mp hrec
      have hadd' : mkK C (addCarry C false (List.ofFn p) (List.ofFn (shiftVecD C q))) = evalL C (L' + 1) w :=
        (realize_bfAddCarryL C (L' + 1) tZ
          (fun i => liftTm (L' + 1) (bvarAdd n i))
          (shiftVecT (bvarAdd (n + (L' + 1))))
          (fun i => liftTm (L' + 1) (liftTm (L' + 1) (tw i)))
          env (appendFin (appendFin xs ps) qs) false p (shiftVecD C q) w
          rfl
          (fun i => by rw [realize_liftTm, realize_bvarAdd])
          (fun i => by
            refine Fin.cases ?_ (fun j => ?_) i
            · rfl
            · simp only [shiftVecT, shiftVecD, Fin.cases_succ, realize_bvarAdd]; rfl)
          (fun i => by rw [realize_liftTm, realize_liftTm, hw i])).mp hadd
      apply Subtype.ext
      simp only [mkK]
      conv_lhs => rw [List.ofFn_succ (f := v)]
      simp only [mulL]
      have hmd'' : normL C (mulDigitL C (v 0) (dZero C) (List.ofFn u)) = (evalL C (L' + 1) p).1 :=
        congrArg Subtype.val hmd'
      have hrec'' : normL C (mulL C (List.ofFn u) (List.ofFn (fun i => v i.succ))) = (evalL C (L' + 1) q).1 :=
        congrArg Subtype.val hrec'
      rw [normL_addCarry, hmd'', normL_cons_eq, hrec'']
      have hsh : normL C (List.ofFn (shiftVecD C q)) = normL C (dZero C :: (evalL C (L' + 1) q).1) :=
        congrArg Subtype.val (evalL_shiftVecD C q hq_last)
      rw [← hsh]
      simp only [evalL, mkK]
      rw [← normL_addCarry]
      exact congrArg Subtype.val hadd'
    · intro heq
      set P := mkK C (mulDigitL C (v 0) (dZero C) (List.ofFn u))
      set Q := mkK C (mulL C (List.ofFn u) (List.ofFn (v ∘ Fin.succ)))
      set Q' := mkK C (dZero C :: Q.1)
      have hsum : addK C P Q' = evalL C (L' + 1) w := by
        apply Subtype.ext
        simp only [addK, mkK, P, Q', Q]
        rw [← normL_addCarry, normL_addCarry, normL_cons_eq, normL_idem, ← normL_cons_eq, ← normL_addCarry]
        have h := congrArg Subtype.val heq
        simp only [mkK] at h
        rw [List.ofFn_succ (f := v)] at h
        exact h
      have hPle : leK C P (evalL C (L' + 1) w) := hsum ▸ leK_addK_left C P Q'
      have hQ'le : leK C Q' (evalL C (L' + 1) w) := hsum ▸ (addK_comm C P Q' ▸ leK_addK_left C Q' P)
      obtain ⟨p, hp⟩ := exists_evalL_of_leK C hPle
      have hQ'_len : Q'.1.length ≤ L' + 1 := by
        have hwlen := evalL_length_le C (L' + 1) w
        rcases hQ'le with hlt | ⟨heq', _⟩ <;> omega
      have hQ_len : Q.1.length ≤ L' := by
        cases hq1 : Q.1 with
        | nil => simp [hq1]
        | cons r rs =>
          have hq' : Q'.1 = dZero C :: r :: rs := by
            simp only [Q', mkK]; exact normL_cons_of_cons C (by rw [Q.2, hq1])
          rw [hq'] at hQ'_len; simp at hQ'_len ⊢; omega
      let q : Fin (L' + 1) → D C := padL C (L' + 1) Q
      have hq : evalL C (L' + 1) q = Q := evalL_padL C (Nat.le_succ_of_le hQ_len)
      have hq_last : q (Fin.last L') = dZero C := by
        simp only [q, padL, Fin.val_last]
        have hnot : ¬ L' < Q.1.length := Nat.not_lt.mpr hQ_len
        rw [dif_neg hnot]
      refine ⟨fun i => (p i).1, fun i => (q i).1, fun i => (p i).2, fun i => (q i).2,
        congrArg Subtype.val hq_last, ?_, ?_, ?_⟩
      · exact (realize_bfMulDigitL C (L' + 1)
          (liftTm (L' + 1) (liftTm (L' + 1) (tv 0))) tZ
          (fun i => liftTm (L' + 1) (liftTm (L' + 1) (tu i)))
          (fun i => liftTm (L' + 1) (bvarAdd n i))
          env (appendFin (appendFin xs (fun i => (p i).1)) (fun i => (q i).1))
          (v 0) (dZero C) u p
          (by rw [realize_liftTm, realize_liftTm, hv 0]) rfl
          (fun i => by rw [realize_liftTm, realize_liftTm, hu i])
          (fun i => by rw [realize_liftTm, realize_bvarAdd])).mpr hp.symm
      · exact (realize_bfMulRecL L' m
          (fun i => liftTm (L' + 1) (liftTm (L' + 1) (tu i)))
          (fun i => liftTm (L' + 1) (liftTm (L' + 1) (tv i.succ)))
          (bvarAdd (n + (L' + 1)))
          env (appendFin (appendFin xs (fun i => (p i).1)) (fun i => (q i).1))
          u (v ∘ Fin.succ) q
          (fun i => by rw [realize_liftTm, realize_liftTm, hu i])
          (fun i => by rw [realize_liftTm, realize_liftTm, hv i.succ]; rfl)
          (fun i => by rw [realize_bvarAdd])).mpr hq.symm
      · apply (realize_bfAddCarryL C (L' + 1) tZ
          (fun i => liftTm (L' + 1) (bvarAdd n i))
          (shiftVecT (bvarAdd (n + (L' + 1))))
          (fun i => liftTm (L' + 1) (liftTm (L' + 1) (tw i)))
          env (appendFin (appendFin xs (fun i => (p i).1)) (fun i => (q i).1))
          false p (shiftVecD C q) w rfl
          (fun i => by rw [realize_liftTm, realize_bvarAdd])
          (fun i => by
            refine Fin.cases ?_ (fun j => ?_) i
            · rfl
            · simp only [shiftVecT, shiftVecD, Fin.cases_succ, realize_bvarAdd])
          (fun i => by rw [realize_liftTm, realize_liftTm, hw i])).mpr
        rw [← hsum]
        apply Subtype.ext
        simp only [addK, mkK, ← hp, Q', ← hq]
        have hsh : normL C (List.ofFn (shiftVecD C q)) = normL C (dZero C :: (evalL C (L' + 1) q).1) :=
          congrArg Subtype.val (evalL_shiftVecD C q hq_last)
        rw [normL_addCarry, hsh]
        simp only [evalL, mkK, normL_idem]

private def bfMulL {α : Type*} {n : ℕ} :
    ∀ (L : ℕ),
      (Fin L → arith.Term ((Fin 4 ⊕ α) ⊕ Fin n)) →
      (Fin L → arith.Term ((Fin 4 ⊕ α) ⊕ Fin n)) →
      (Fin L → arith.Term ((Fin 4 ⊕ α) ⊕ Fin n)) →
      arith.BoundedFormula (Fin 4 ⊕ α) n
  | 0, _, _, _ => bfNot falsum
  | L' + 1, tu, tv, tw => bfMulRecL L' (L' + 1) tu tv tw

private lemma realize_bfMulL {α : Type*} {n L : ℕ}
    (tu tv tw : Fin L → arith.Term ((Fin 4 ⊕ α) ⊕ Fin n))
    (env : α → M) (xs : Fin n → M) (u v w : Fin L → D C)
    (hu : ∀ i, (tu i).realize (Sum.elim (Sum.elim (constEnv C) env) xs) = (u i).1)
    (hv : ∀ i, (tv i).realize (Sum.elim (Sum.elim (constEnv C) env) xs) = (v i).1)
    (hw : ∀ i, (tw i).realize (Sum.elim (Sum.elim (constEnv C) env) xs) = (w i).1) :
    (bfMulL L tu tv tw).Realize (Sum.elim (constEnv C) env) xs ↔
      mulK C (evalL C L u) (evalL C L v) = evalL C L w := by
  cases L with
  | zero =>
    simp [bfMulL, realize_bfNot, BoundedFormula.Realize, mulK, evalL, mkK, mulL, normL]
  | succ L' =>
    rw [bfMulL, realize_bfMulRecL C L' (L' + 1) tu tv tw env xs u v w hu hv hw]
    have hmul : mulK C (evalL C (L' + 1) u) (evalL C (L' + 1) v) =
        mkK C (mulL C (List.ofFn u) (List.ofFn v)) := by
      apply Subtype.ext
      simp only [mulK, evalL, mkK]
      rw [← normL_mulL_left, ← normL_mulL_right]
    rw [hmul]

-- ----------------------------------------------------------------------------
-- 4.4 Translation of Delta_0 formulas over K into first-order formulas over M
-- ----------------------------------------------------------------------------

private def transTerm {k m : ℕ} (L : ℕ) :
    arith.Term (Fin (k + 1) ⊕ Fin m) → Fin L →
      arith.Term ((Fin 4 ⊕ (Fin (k + 1) × Fin L)) ⊕ Fin (L * m))
  | Term.var (Sum.inl a), j => fvar (Sum.inr (a, j))
  | Term.var (Sum.inr i), j =>
      bvar ⟨L * i.1 + j.1, by
        have h1 : L * (i.1 + 1) ≤ L * m := Nat.mul_le_mul_left L i.2
        have h2 : L * i.1 + j.1 < L * (i.1 + 1) := by
          rw [Nat.mul_succ]; exact Nat.add_lt_add_left j.2 _
        exact Nat.lt_of_lt_of_le h2 h1⟩
  | Term.func f _, _ => Empty.elim f

private def flattenD {L : ℕ} : ∀ {m : ℕ}, (Fin m → Fin L → D C) → (Fin (L * m) → M)
  | 0, _ => Fin.elim0
  | m + 1, xs => appendFin (flattenD (xs ∘ Fin.castSucc)) (fun j => (xs (Fin.last m) j).1)

private lemma flattenD_snoc {L m : ℕ} (xs : Fin m → Fin L → D C) (y : Fin L → D C) :
    flattenD C (Fin.snoc (α := fun _ => Fin L → D C) xs y) = appendFin (flattenD C xs) (fun j => (y j).1) := by
  simp only [flattenD, Fin.snoc_last (α := fun _ => Fin L → D C)]
  congr 1
  ext i j; simp [Fin.snoc_castSucc (α := fun _ => Fin L → D C)]

private lemma flattenD_index {L : ℕ} :
    ∀ {m : ℕ} (xs : Fin m → Fin L → D C) (i : Fin m) (j : Fin L) (h : L * i.1 + j.1 < L * m),
      flattenD C xs ⟨L * i.1 + j.1, h⟩ = (xs i j).1
  | 0, _, i, _, _ => Fin.elim0 i
  | m + 1, xs, i, j, h => by
    revert h
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · intro h
      have heq : (⟨L * (Fin.last m).1 + j.1, h⟩ : Fin (L * (m + 1))) = Fin.natAdd (L * m) j := by
        ext; simp
      rw [heq, flattenD]
      exact appendFin_natAdd (flattenD C (xs ∘ Fin.castSucc)) (fun j => (xs (Fin.last m) j).1) j
    · intro h
      have h' : L * i'.1 + j.1 < L * m := by
        have h1 : L * (i'.1 + 1) ≤ L * m := Nat.mul_le_mul_left L i'.2
        have h2 : L * i'.1 + j.1 < L * (i'.1 + 1) := by
          rw [Nat.mul_succ]; exact Nat.add_lt_add_left j.2 _
        exact Nat.lt_of_lt_of_le h2 h1
      have heq : (⟨L * i'.castSucc.1 + j.1, h⟩ : Fin (L * (m + 1))) = Fin.castAdd L ⟨L * i'.1 + j.1, h'⟩ := by
        ext; simp
      rw [heq, flattenD]
      rw [appendFin_castAdd (flattenD C (xs ∘ Fin.castSucc)) (fun j => (xs (Fin.last m) j).1) ⟨L * i'.1 + j.1, h'⟩]
      exact flattenD_index (xs ∘ Fin.castSucc) i' j h'

private def termVec {k m L : ℕ} (t : arith.Term (Fin (k + 1) ⊕ Fin m))
    (v : Fin (k + 1) → Fin L → D C) (xs : Fin m → Fin L → D C) : Fin L → D C :=
  match t with
  | Term.var (Sum.inl a) => v a
  | Term.var (Sum.inr i) => xs i
  | Term.func f _ => Empty.elim f

private lemma evalL_termVec {k m L : ℕ} (t : arith.Term (Fin (k + 1) ⊕ Fin m))
    (v : Fin (k + 1) → Fin L → D C) (xs : Fin m → Fin L → D C) :
    letI : arith.Structure (K C) := instStructureK C
    evalL C L (termVec C t v xs) =
      t.realize (Sum.elim (fun a => evalL C L (v a)) (fun i => evalL C L (xs i))) := by
  obtain ⟨s, rfl⟩ := arithTerm_eq_var t
  cases s <;> rfl

private lemma realize_transTerm_eq {k m L : ℕ} (t : arith.Term (Fin (k + 1) ⊕ Fin m))
    (v : Fin (k + 1) → Fin L → D C) (xs : Fin m → Fin L → D C) (j : Fin L) :
    (transTerm L t j).realize (Sum.elim (Sum.elim (constEnv C) (fun p => (v p.1 p.2).1)) (flattenD C xs)) =
      (termVec C t v xs j).1 := by
  obtain ⟨s, rfl⟩ := arithTerm_eq_var t
  cases s with
  | inl a => rfl
  | inr i =>
    simp only [transTerm, termVec, bvar, Term.realize, Sum.elim_inr]
    exact flattenD_index C xs i j _

private def transL {k : ℕ} (L : ℕ) :
    ∀ {m : ℕ}, arith.BoundedFormula (Fin (k + 1)) m →
      arith.BoundedFormula (Fin 4 ⊕ (Fin (k + 1) × Fin L)) (L * m)
  | _, BoundedFormula.falsum => falsum
  | _, BoundedFormula.equal t₁ t₂ => bfEqL L (transTerm L t₁) (transTerm L t₂)
  | _, BoundedFormula.rel Rel.le ts => bfLeL L (transTerm L (ts 0)) (transTerm L (ts 1))
  | _, BoundedFormula.rel Rel.add ts =>
      bfAddCarryL L tZ (transTerm L (ts 0)) (transTerm L (ts 1)) (transTerm L (ts 2))
  | _, BoundedFormula.rel Rel.mul ts =>
      bfMulL L (transTerm L (ts 0)) (transTerm L (ts 1)) (transTerm L (ts 2))
  | _, BoundedFormula.imp φ₁ φ₂ => imp (transL L φ₁) (transL L φ₂)
  | m, BoundedFormula.all (BoundedFormula.imp (BoundedFormula.rel Rel.le ts) ψ) =>
      bfAllVec L
        ((bfAllLeS L (bvarAdd (L * m))).imp
          ((bfLeL L (bvarAdd (L * m)) (fun j => transTerm L (ts 1) j)).imp
            (transL L ψ)))
  | _, BoundedFormula.all _ => falsum

private lemma realize_transL {k L : ℕ} :
    ∀ {m : ℕ} {φ : arith.BoundedFormula (Fin (k + 1)) m}, IsDelta0 φ →
      ∀ (v : Fin (k + 1) → Fin L → D C) (xs : Fin m → Fin L → D C),
      (transL L φ).Realize (Sum.elim (constEnv C) (fun p => (v p.1 p.2).1)) (flattenD C xs) ↔
        @BoundedFormula.Realize arith (K C) (instStructureK C) _ _ φ
          (fun a => evalL C L (v a)) (fun i => evalL C L (xs i))
  | _, _, IsDelta0.falsum, _, _ => Iff.rfl
  | _, _, IsDelta0.equal t₁ t₂, v, xs => by
    letI : arith.Structure (K C) := instStructureK C
    simp only [transL, realize_bfEqL, BoundedFormula.Realize]
    rw [← evalL_termVec C t₁ v xs, ← evalL_termVec C t₂ v xs, evalL_inj C]
    constructor
    · intro h
      ext j
      exact (realize_transTerm_eq C t₁ v xs j).symm.trans
        ((h j).trans (realize_transTerm_eq C t₂ v xs j))
    · intro h j
      rw [realize_transTerm_eq C t₁ v xs j, realize_transTerm_eq C t₂ v xs j, h]
  | _, _, IsDelta0.rel Rel.le ts, v, xs => by
    letI : arith.Structure (K C) := instStructureK C
    simp only [transL, BoundedFormula.Realize, relMap_le_iff]
    change (bfLeL L (transTerm L (ts 0)) (transTerm L (ts 1))).Realize _ _ ↔
      leK C ((ts 0).realize _) ((ts 1).realize _)
    rw [← evalL_termVec C (ts 0) v xs, ← evalL_termVec C (ts 1) v xs, leK_evalL_iff C]
    exact realize_bfLeL C L (transTerm L (ts 0)) (transTerm L (ts 1)) _ (flattenD C xs)
      (termVec C (ts 0) v xs) (termVec C (ts 1) v xs)
      (realize_transTerm_eq C (ts 0) v xs) (realize_transTerm_eq C (ts 1) v xs)
  | _, _, IsDelta0.rel Rel.add ts, v, xs => by
    letI : arith.Structure (K C) := instStructureK C
    simp only [transL, BoundedFormula.Realize, relMap_add_iff]
    change (bfAddCarryL L tZ _ _ _).Realize _ _ ↔
      addK C ((ts 0).realize _) ((ts 1).realize _) = (ts 2).realize _
    rw [← evalL_termVec C (ts 0) v xs, ← evalL_termVec C (ts 1) v xs, ← evalL_termVec C (ts 2) v xs]
    rw [realize_bfAddCarryL C L tZ _ _ _ _ (flattenD C xs) false
      (termVec C (ts 0) v xs) (termVec C (ts 1) v xs) (termVec C (ts 2) v xs)
      rfl (realize_transTerm_eq C (ts 0) v xs) (realize_transTerm_eq C (ts 1) v xs)
      (realize_transTerm_eq C (ts 2) v xs)]
    have hadd : addK C (evalL C L (termVec C (ts 0) v xs)) (evalL C L (termVec C (ts 1) v xs)) =
        mkK C (addCarry C false (List.ofFn (termVec C (ts 0) v xs)) (List.ofFn (termVec C (ts 1) v xs))) := by
      apply Subtype.ext; simp only [addK, evalL, mkK]; rw [← normL_addCarry]
    rw [hadd]
  | _, _, IsDelta0.rel Rel.mul ts, v, xs => by
    letI : arith.Structure (K C) := instStructureK C
    simp only [transL, BoundedFormula.Realize, relMap_mul_iff]
    change (bfMulL L _ _ _).Realize _ _ ↔
      mulK C ((ts 0).realize _) ((ts 1).realize _) = (ts 2).realize _
    rw [← evalL_termVec C (ts 0) v xs, ← evalL_termVec C (ts 1) v xs, ← evalL_termVec C (ts 2) v xs]
    exact realize_bfMulL C _ _ _ _ (flattenD C xs)
      (termVec C (ts 0) v xs) (termVec C (ts 1) v xs) (termVec C (ts 2) v xs)
      (realize_transTerm_eq C (ts 0) v xs) (realize_transTerm_eq C (ts 1) v xs)
      (realize_transTerm_eq C (ts 2) v xs)
  | _, _, IsDelta0.imp h₁ h₂, v, xs => by
    letI : arith.Structure (K C) := instStructureK C
    simp only [transL, BoundedFormula.Realize]
    rw [realize_transL h₁ v xs, realize_transL h₂ v xs]
  | m, _, IsDelta0.ball b hψ, v, xs => by
    letI : arith.Structure (K C) := instStructureK C
    simp only [transL, realize_bfAllVec, BoundedFormula.Realize, realize_bfAllLeS, realize_bvarAdd]
    have hbrel_tv : ∀ u : Fin L → D C,
        termVec C (b.relabel (Sum.map id Fin.castSucc)) v (Fin.snoc (α := fun _ => Fin L → D C) xs u) =
          termVec C b v xs := by
      intro u; obtain ⟨s, rfl⟩ := arithTerm_eq_var b
      cases s with
      | inl a => rfl
      | inr i => simp [termVec, Term.relabel, Fin.snoc_castSucc (α := fun _ => Fin L → D C)]
    constructor
    · intro h y hy
      have hle_y : leK C y (evalL C L (termVec C b v xs)) := by
        have hy' : leK C y ((b.relabel (Sum.map id Fin.castSucc)).realize
            (Sum.elim (fun a => evalL C L (v a)) (Fin.snoc (fun i => evalL C L (xs i)) y))) := by
          rw [relMap_le_iff] at hy
          change leK C _ _ at hy
          simpa [Term.realize, Fin.snoc_last] using hy
        have hbrel : (b.relabel (Sum.map id Fin.castSucc)).realize
            (Sum.elim (fun a => evalL C L (v a)) (Fin.snoc (fun i => evalL C L (xs i)) y)) =
            evalL C L (termVec C b v xs) := by
          rw [evalL_termVec C b v xs]
          obtain ⟨s, rfl⟩ := arithTerm_eq_var b
          cases s <;> simp [Term.relabel, Term.realize, Fin.snoc_castSucc]
        rwa [hbrel] at hy'
      obtain ⟨u, rfl⟩ := exists_evalL_of_leK C hle_y
      have hle_bf : (bfLeL L (bvarAdd (L * m))
          (fun j => transTerm L ((![Term.var (Sum.inr (Fin.last m)), b.relabel (Sum.map id Fin.castSucc)] :
            Fin 2 → arith.Term (Fin (k + 1) ⊕ Fin (m + 1))) 1) j)).Realize
          (Sum.elim (constEnv C) (fun p => (v p.1 p.2).1)) (appendFin (flattenD C xs) (fun j => (u j).1)) := by
        rw [realize_bfLeL C L (bvarAdd (L * m))
          (fun j => transTerm L ((![Term.var (Sum.inr (Fin.last m)), b.relabel (Sum.map id Fin.castSucc)] :
            Fin 2 → arith.Term (Fin (k + 1) ⊕ Fin (m + 1))) 1) j) _ _ u (termVec C b v xs)
          (fun j => realize_bvarAdd _ _ _ j)
          (fun j => by
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [← flattenD_snoc C xs u, realize_transTerm_eq C _ v (Fin.snoc (α := fun _ => Fin L → D C) xs u) j,
              hbrel_tv u])]
        exact (leK_evalL_iff C u (termVec C b v xs)).mp hle_y
      have hres := h (fun j => (u j).1) (fun j => (u j).2) hle_bf
      rw [← flattenD_snoc C xs u] at hres
      have hsnoc : (fun i : Fin (m + 1) => evalL C L (Fin.snoc (α := fun _ => Fin L → D C) xs u i)) =
          Fin.snoc (fun i => evalL C L (xs i)) (evalL C L u) := by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc]
      rw [← hsnoc]
      exact (realize_transL hψ v (Fin.snoc (α := fun _ => Fin L → D C) xs u)).mp hres
    · intro h ys hys hle_bf
      let u : Fin L → D C := fun j => ⟨ys j, hys j⟩
      have hle_u : leK C (evalL C L u) (evalL C L (termVec C b v xs)) := by
        rw [leK_evalL_iff C]
        exact (realize_bfLeL C L (bvarAdd (L * m))
          (fun j => transTerm L ((![Term.var (Sum.inr (Fin.last m)), b.relabel (Sum.map id Fin.castSucc)] :
            Fin 2 → arith.Term (Fin (k + 1) ⊕ Fin (m + 1))) 1) j) _ _ u (termVec C b v xs)
          (fun j => realize_bvarAdd _ _ _ j)
          (fun j => by
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [show appendFin (flattenD C xs) ys = flattenD C (Fin.snoc (α := fun _ => Fin L → D C) xs u) from
              (flattenD_snoc C xs u).symm,
              realize_transTerm_eq C _ v (Fin.snoc (α := fun _ => Fin L → D C) xs u) j,
              hbrel_tv u])).mp hle_bf
      have hy : Language.Structure.RelMap (L := arith) Rel.le
          (fun i =>
            (![Term.var (Sum.inr (Fin.last m)), b.relabel (Sum.map id Fin.castSucc)] i).realize
              (Sum.elim (fun a => evalL C L (v a)) (Fin.snoc (fun i => evalL C L (xs i)) (evalL C L u)))) := by
        rw [relMap_le_iff]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize, Sum.elim_inr, Fin.snoc_last]
        change leK C (evalL C L u) ((b.relabel (Sum.map id Fin.castSucc)).realize
          (Sum.elim (fun a => evalL C L (v a)) (Fin.snoc (fun i => evalL C L (xs i)) (evalL C L u))))
        have hbrel : (b.relabel (Sum.map id Fin.castSucc)).realize
            (Sum.elim (fun a => evalL C L (v a)) (Fin.snoc (fun i => evalL C L (xs i)) (evalL C L u))) =
            evalL C L (termVec C b v xs) := by
          rw [evalL_termVec C b v xs]
          obtain ⟨s, rfl⟩ := arithTerm_eq_var b
          cases s <;> simp [Term.relabel, Term.realize, Fin.snoc_castSucc]
        rwa [hbrel]
      have hres := h (evalL C L u) hy
      have hsnoc : (fun i : Fin (m + 1) => evalL C L (Fin.snoc (α := fun _ => Fin L → D C) xs u i)) =
          Fin.snoc (fun i => evalL C L (xs i)) (evalL C L u) := by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc]
      rw [← hsnoc] at hres
      have hys_eq : ys = fun j => (u j).1 := rfl
      rw [hys_eq, ← flattenD_snoc C xs u]
      exact (realize_transL hψ v (Fin.snoc (α := fun _ => Fin L → D C) xs u)).mpr hres

-- ----------------------------------------------------------------------------
-- 4.5 L-fold lexicographic PA^top induction and Delta_0 induction on K
-- ----------------------------------------------------------------------------

/-- Relabel free variables of a bounded formula without touching bound variables. -/
private def relabelFree {α β : Type*} (f : α → β) :
    ∀ {n : ℕ}, arith.BoundedFormula α n → arith.BoundedFormula β n
  | _, BoundedFormula.falsum => falsum
  | _, BoundedFormula.equal t₁ t₂ =>
      equal (t₁.relabel (Sum.map f id)) (t₂.relabel (Sum.map f id))
  | _, BoundedFormula.rel R ts =>
      rel R (fun i => (ts i).relabel (Sum.map f id))
  | _, BoundedFormula.imp φ₁ φ₂ =>
      imp (relabelFree f φ₁) (relabelFree f φ₂)
  | _, BoundedFormula.all φ =>
      all (relabelFree f φ)

private lemma realize_relabelFree {α β : Type*} (f : α → β) :
    ∀ {n : ℕ} (φ : arith.BoundedFormula α n) (v : β → M) (xs : Fin n → M),
      (relabelFree f φ).Realize v xs ↔ φ.Realize (v ∘ f) xs
  | _, BoundedFormula.falsum, _, _ => Iff.rfl
  | _, BoundedFormula.equal t₁ t₂, v, xs => by
    simp only [relabelFree, BoundedFormula.Realize]
    obtain ⟨s₁, rfl⟩ := arithTerm_eq_var t₁
    obtain ⟨s₂, rfl⟩ := arithTerm_eq_var t₂
    cases s₁ <;> cases s₂ <;> rfl
  | _, BoundedFormula.rel R ts, v, xs => by
    simp only [relabelFree, BoundedFormula.Realize]
    have hts : (fun i => ((ts i).relabel (Sum.map f id)).realize (Sum.elim v xs)) =
        (fun i => (ts i).realize (Sum.elim (v ∘ f) xs)) := by
      ext i
      obtain ⟨s, hs⟩ := arithTerm_eq_var (ts i)
      rw [hs]; cases s <;> rfl
    rw [hts]
  | _, BoundedFormula.imp φ₁ φ₂, v, xs => by
    simp only [relabelFree, BoundedFormula.Realize]
    rw [realize_relabelFree f φ₁ v xs, realize_relabelFree f φ₂ v xs]
  | _, BoundedFormula.all φ, v, xs => by
    simp only [relabelFree, BoundedFormula.Realize]
    exact forall_congr' (fun x => realize_relabelFree f φ v (Fin.snoc xs x))

/-- Convert free variables in `α` into a mix of free variables in `β` and bound variables in `Fin r`. -/
private def substFreeToBound {α β : Type*} {r : ℕ} (g : α → β ⊕ Fin r) :
    ∀ {n : ℕ}, arith.BoundedFormula α n → arith.BoundedFormula β (r + n)
  | _, BoundedFormula.falsum => falsum
  | n, BoundedFormula.equal t₁ t₂ =>
      equal
        (t₁.relabel (Sum.elim (Sum.map id (Fin.castAdd n) ∘ g) (fun i => Sum.inr (Fin.natAdd r i))))
        (t₂.relabel (Sum.elim (Sum.map id (Fin.castAdd n) ∘ g) (fun i => Sum.inr (Fin.natAdd r i))))
  | n, BoundedFormula.rel R ts =>
      rel R (fun i =>
        (ts i).relabel (Sum.elim (Sum.map id (Fin.castAdd n) ∘ g) (fun j => Sum.inr (Fin.natAdd r j))))
  | _, BoundedFormula.imp φ₁ φ₂ =>
      imp (substFreeToBound g φ₁) (substFreeToBound g φ₂)
  | _, BoundedFormula.all φ =>
      all (substFreeToBound g φ)

private lemma realize_substFreeToBound {α β : Type*} {r : ℕ} (g : α → β ⊕ Fin r) :
    ∀ {n : ℕ} (φ : arith.BoundedFormula α n) (v : β → M) (ys : Fin r → M) (xs : Fin n → M),
      (substFreeToBound g φ).Realize v (appendFin ys xs) ↔
        φ.Realize (Sum.elim v ys ∘ g) xs
  | _, BoundedFormula.falsum, _, _, _ => Iff.rfl
  | n, BoundedFormula.equal t₁ t₂, v, ys, xs => by
    simp only [substFreeToBound, BoundedFormula.Realize]
    have ht : ∀ t : arith.Term (α ⊕ Fin n),
        (t.relabel (Sum.elim (Sum.map id (Fin.castAdd n) ∘ g) (fun i => Sum.inr (Fin.natAdd r i)))).realize
          (Sum.elim v (appendFin ys xs)) = t.realize (Sum.elim (Sum.elim v ys ∘ g) xs) := by
      intro t; obtain ⟨s, rfl⟩ := arithTerm_eq_var t
      cases s with
      | inl a =>
        simp only [Term.relabel, Sum.elim_inl, Function.comp_apply]
        cases hga : g a with
        | inl b => simp [Term.realize, hga]
        | inr j => simp [Term.realize, hga, appendFin_castAdd]
      | inr i =>
        simp only [Term.relabel, Sum.elim_inr, Term.realize, appendFin_natAdd]
    rw [ht t₁, ht t₂]
  | n, BoundedFormula.rel R ts, v, ys, xs => by
    simp only [substFreeToBound, BoundedFormula.Realize]
    have hts : (fun i => ((ts i).relabel
        (Sum.elim (Sum.map id (Fin.castAdd n) ∘ g) (fun j => Sum.inr (Fin.natAdd r j)))).realize
          (Sum.elim v (appendFin ys xs))) =
        (fun i => (ts i).realize (Sum.elim (Sum.elim v ys ∘ g) xs)) := by
      ext i; obtain ⟨s, hs⟩ := arithTerm_eq_var (ts i); rw [hs]
      cases s with
      | inl a =>
        simp only [Term.relabel, Sum.elim_inl, Function.comp_apply]
        cases hga : g a with
        | inl b => simp [Term.realize, hga]
        | inr j => simp [Term.realize, hga, appendFin_castAdd]
      | inr j =>
        simp only [Term.relabel, Sum.elim_inr, Term.realize, appendFin_natAdd]
    rw [hts]
  | _, BoundedFormula.imp φ₁ φ₂, v, ys, xs => by
    simp only [substFreeToBound, BoundedFormula.Realize]
    rw [realize_substFreeToBound g φ₁ v ys xs, realize_substFreeToBound g φ₂ v ys xs]
  | n, BoundedFormula.all φ, v, ys, xs => by
    simp only [substFreeToBound, BoundedFormula.Realize]
    refine forall_congr' (fun x => ?_)
    have hsnoc : Fin.snoc (appendFin ys xs) x = appendFin ys (Fin.snoc xs x) := by
      simp only [appendFin, Fin.snoc_last]
      congr 1; ext i; simp [Fin.snoc_castSucc]
    rw [hsnoc]
    exact realize_substFreeToBound g φ v ys (Fin.snoc xs x)

/-- Meta-induction on `r`: lexicographic induction over `Fin r → D C` using `PA^top` induction in `M`. -/
private lemma lex_ind :
    ∀ (r m : ℕ) (Φ : arith.Formula (Fin r ⊕ Fin (m + 1))) (env : Fin (m + 1) → M),
      env 0 = C.s →
      Φ.Realize (Sum.elim (fun _ => (dZero C).1) env) →
      (∀ u v : Fin r → D C, evalL C r v = succK C (evalL C r u) →
        Φ.Realize (Sum.elim (fun i => (u i).1) env) →
        Φ.Realize (Sum.elim (fun i => (v i).1) env)) →
      ∀ u : Fin r → D C, Φ.Realize (Sum.elim (fun i => (u i).1) env)
  | 0, _, Φ, env, _, hbase, _, u => by
    have hu : (fun i : Fin 0 => (u i).1) = (fun _ => (dZero C).1) := funext (fun i => Fin.elim0 i)
    rw [hu]; exact hbase
  | r + 1, m, Φ, env, hcs, hbase, hstep, u => by
    -- Build formula Θ(d, env) := Le d s → ∀ u₀..u_{r-1} ≤ s, Φ(snoc u d, env)
    let gBound : Fin (r + 1) ⊕ Fin (m + 1) → Fin (m + 2) ⊕ Fin r :=
      Sum.elim
        (Fin.lastCases (Sum.inl 0) (fun i => Sum.inr i))
        (fun j => Sum.inl j.succ)
    let Φ_bound : arith.BoundedFormula (Fin (m + 2)) r :=
      substFreeToBound gBound Φ
    let Θ : arith.Formula (Fin (m + 2)) :=
      (bfLe (fvar 0) (fvar 1)).imp
        (bfAllVec0 r ((bfAndFin r (fun i => bfLe (bvar i) (fvar 1))).imp Φ_bound))
    -- Helper: Φ_fix for fixing the MSB digit d as an extra parameter at index 1 in Fin (m + 2)
    let fFix : Fin (r + 1) ⊕ Fin (m + 1) → Fin r ⊕ Fin (m + 2) :=
      Sum.elim
        (Fin.lastCases (Sum.inr 1) (fun i => Sum.inl i))
        (Fin.cases (Sum.inr 0) (fun j => Sum.inr j.succ.succ))
    let Φ_fix : arith.Formula (Fin r ⊕ Fin (m + 2)) := relabelFree fFix Φ
    have hfix_realize : ∀ (d : D C) (u' : Fin r → D C),
        Φ_fix.Realize (Sum.elim (fun i => (u' i).1) (Fin.cons C.s (Fin.cons d.1 (env ∘ Fin.succ)))) ↔
          Φ.Realize (Sum.elim (fun i => (Fin.snoc (α := fun _ => D C) u' d i).1) env) := by
      intro d u'
      change BoundedFormula.Realize (relabelFree fFix Φ) _ Fin.elim0 ↔ BoundedFormula.Realize Φ _ Fin.elim0
      rw [realize_relabelFree]
      have hfun : (Sum.elim (fun i => (u' i).1) (Fin.cons C.s (Fin.cons d.1 (env ∘ Fin.succ))) ∘ fFix) =
          Sum.elim (fun i => (Fin.snoc (α := fun _ => D C) u' d i).1) env := by
        ext x
        cases x with
        | inl i =>
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [fFix, Fin.snoc_last (α := fun _ => D C)]
          · simp [fFix, Fin.snoc_castSucc (α := fun _ => D C)]
        | inr j =>
          refine Fin.cases ?_ (fun j' => ?_) j
          · simp [fFix, hcs]
          · simp [fFix]
      rw [hfun]
    have hΘ_realize : ∀ d : M,
        BoundedFormula.Realize Θ (Fin.cons d env) Fin.elim0 ↔
          (∀ hd : Le d C.s, ∀ u' : Fin r → D C,
            Φ.Realize (Sum.elim (fun i => (Fin.snoc (α := fun _ => D C) u' ⟨d, hd⟩ i).1) env)) := by
      intro d
      simp only [Θ, BoundedFormula.Realize, realize_bfLe, realize_bfAllVec0, realize_bfAndFin,
        fvar, bvar, Term.realize, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_one, Fin.cons_succ, hcs]
      constructor
      · intro h hd u'
        have hres := h hd (fun i => (u' i).1) (fun i => (u' i).2)
        have hr := (realize_substFreeToBound gBound Φ (Fin.cons d env) (fun i => (u' i).1) Fin.elim0).mp hres
        have hfun : (Sum.elim (Fin.cons d env) (fun i => (u' i).1) ∘ gBound) =
            Sum.elim (fun i => (Fin.snoc (α := fun _ => D C) u' ⟨d, hd⟩ i).1) env := by
          ext x; cases x with
          | inl i =>
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [gBound, Fin.snoc_last (α := fun _ => D C)]
            · simp [gBound, Fin.snoc_castSucc (α := fun _ => D C)]
          | inr j => simp [gBound]
        rw [hfun] at hr
        exact hr
      · intro h hd ys hys
        let u' : Fin r → D C := fun i => ⟨ys i, hys i⟩
        apply (realize_substFreeToBound gBound Φ (Fin.cons d env) (fun i => (u' i).1) Fin.elim0).mpr
        have hfun : (Sum.elim (Fin.cons d env) (fun i => (u' i).1) ∘ gBound) =
            Sum.elim (fun i => (Fin.snoc (α := fun _ => D C) u' ⟨d, hd⟩ i).1) env := by
          ext x; cases x with
          | inl i =>
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [gBound, Fin.snoc_last (α := fun _ => D C)]
            · simp [gBound, Fin.snoc_castSucc (α := fun _ => D C)]
          | inr j => simp [gBound]
        rw [hfun]
        exact h hd u'
    -- Apply PA^top induction on d!
    have hpa := pa_ind C.hM (m + 1) Θ env
      (fun z hz => by
        rw [hΘ_realize]
        intro hzs
        have hzeq : (⟨z, hzs⟩ : D C) = dZero C := Subtype.ext (C.hM.le_antisymm z (C.std 0) (hz (C.std 0)) (C.hz0 z))
        rw [hzeq]
        intro u'
        rw [← hfix_realize (dZero C) u']
        refine lex_ind r (m + 1) Φ_fix (Fin.cons C.s (Fin.cons (dZero C).1 (env ∘ Fin.succ))) rfl ?_ ?_ u'
        · rw [hfix_realize]
          have h0 : (fun i : Fin (r + 1) => (Fin.snoc (α := fun _ => D C) (fun _ : Fin r => dZero C) (dZero C) i).1) =
              (fun _ => (dZero C).1) := by
            ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc]
          rw [h0]; exact hbase
        · intro u1 v1 huv1 hu1
          rw [hfix_realize] at hu1 ⊢
          have hsucc_ext : evalL C (r + 1) (Fin.snoc (α := fun _ => D C) v1 (dZero C)) =
              succK C (evalL C (r + 1) (Fin.snoc (α := fun _ => D C) u1 (dZero C))) := by
            have hz_strip : ∀ w : Fin r → D C, evalL C (r + 1) (Fin.snoc (α := fun _ => D C) w (dZero C)) = evalL C r w := by
              intro w; apply Subtype.ext
              simp only [evalL, mkK, list_ofFn_snoc]
              have h1 := normL_append_zeros C (List.ofFn w) 1
              simpa [List.replicate_one] using h1
            rw [hz_strip v1, hz_strip u1]; exact huv1
          exact hstep _ _ hsucc_ext hu1)
      (fun d d' hdd' ih => by
        rw [hΘ_realize] at ih ⊢
        intro hd's
        have hds : Le d C.s := C.hM.le_trans d d' C.s hdd'.2.1 hd's
        have ih_top : Φ.Realize (Sum.elim (fun i => (Fin.snoc (α := fun _ => D C) (fun _ : Fin r => dTop C) ⟨d, hds⟩ i).1) env) :=
          ih hds (fun _ => dTop C)
        intro u'
        rw [← hfix_realize ⟨d', hd's⟩ u']
        refine lex_ind r (m + 1) Φ_fix (Fin.cons C.s (Fin.cons (⟨d', hd's⟩ : D C).1 (env ∘ Fin.succ))) rfl ?_ ?_ u'
        · rw [hfix_realize ⟨d', hd's⟩ (fun _ => dZero C)]
          have hwrap : evalL C (r + 1) (Fin.snoc (α := fun _ => D C) (fun _ : Fin r => dZero C) ⟨d', hd's⟩) =
              succK C (evalL C (r + 1) (Fin.snoc (α := fun _ => D C) (fun _ : Fin r => dTop C) ⟨d, hds⟩)) := by
            apply Subtype.ext
            simp only [evalL, succK, mkK, list_ofFn_snoc, ← normL_succL]
            have hrep0 : List.ofFn (fun _ : Fin r => dZero C) = List.replicate r (dZero C) :=
              list_ofFn_const r (dZero C)
            have hrept : List.ofFn (fun _ : Fin r => dTop C) = List.replicate r (dTop C) :=
              list_ofFn_const r (dTop C)
            rw [hrep0, hrept, succL_replicate_top_append C r (d := ⟨d, hds⟩) (d' := ⟨d', hd's⟩) hdd']
          exact hstep _ _ hwrap ih_top
        · intro u1 v1 huv1 hu1
          rw [hfix_realize ⟨d', hd's⟩ u1] at hu1
          rw [hfix_realize ⟨d', hd's⟩ v1]
          have hslen : (succL C (List.ofFn u1)).length = r := by
            rcases succL_length_cases C (List.ofFn u1) with hsame | ⟨hinc, hrep_s, _⟩
            · simpa using hsame
            · exfalso
              have hv_len : (evalL C r v1).1.length ≤ r := evalL_length_le C r v1
              have hs_eq : (succK C (evalL C r u1)).1 = normL C (succL C (List.ofFn u1)) := by
                simp only [succK, evalL, mkK, ← normL_succL]
              rw [huv1, hs_eq, hrep_s] at hv_len
              have h10 : dOne C ≠ dZero C := fun h => (C.hstep 0).1 (congrArg Subtype.val h).symm
              have hnorm_rep : ∀ t : ℕ, normL C (List.replicate t (dZero C) ++ [dOne C]) =
                  List.replicate t (dZero C) ++ [dOne C] := by
                intro t; induction t with
                | zero => simp [normL, h10]
                | succ t iht =>
                  rw [List.replicate_succ, List.cons_append]
                  have hne : List.replicate t (dZero C) ++ [dOne C] ≠ [] := by simp
                  cases hlist : List.replicate t (dZero C) ++ [dOne C] with
                  | nil => exact absurd hlist hne
                  | cons y ys =>
                    rw [hlist] at iht
                    exact normL_cons_of_cons C iht
              rw [hnorm_rep] at hv_len
              simp at hv_len
          have hsucc_ext : evalL C (r + 1) (Fin.snoc (α := fun _ => D C) v1 ⟨d', hd's⟩) =
              succK C (evalL C (r + 1) (Fin.snoc (α := fun _ => D C) u1 ⟨d', hd's⟩)) := by
            apply Subtype.ext
            simp only [evalL, succK, mkK, list_ofFn_snoc, ← normL_succL]
            rw [succL_append_of_same_len C ⟨d', hd's⟩ (by simpa using hslen)]
            have hsu : succL C (List.ofFn u1) = List.ofFn v1 := by
              apply normL_eq_of_same_len C (by simp [hslen])
              have := congrArg Subtype.val huv1
              simpa [evalL, succK, mkK, ← normL_succL] using this.symm
            rw [hsu]
          exact hstep _ _ hsucc_ext hu1)
      (u (Fin.last r)).1
    have hfin := (hΘ_realize (u (Fin.last r)).1).mp hpa (u (Fin.last r)).2 (u ∘ Fin.castSucc)
    have husnoc : Fin.snoc (α := fun _ => D C) (u ∘ Fin.castSucc) (u (Fin.last r)) = u := by
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc]
    rwa [husnoc] at hfin

/-- Full `Delta_0` induction in `K C`! -/
private theorem delta0_induction_K (k : ℕ) (φ : arith.Formula (Fin (k + 1))) (hφ : IsDelta0 φ)
    (p : Fin k → K C)
    (hbase : ∀ z, @IsZero (K C) (instStructureK C) z →
      @Formula.Realize arith (K C) (instStructureK C) _ φ (Fin.cons z p))
    (hstep : ∀ x y, @IsSucc (K C) (instStructureK C) x y →
      @Formula.Realize arith (K C) (instStructureK C) _ φ (Fin.cons x p) →
      @Formula.Realize arith (K C) (instStructureK C) _ φ (Fin.cons y p))
    (x : K C) :
    @Formula.Realize arith (K C) (instStructureK C) _ φ (Fin.cons x p) := by
  letI : arith.Structure (K C) := instStructureK C
  let L : ℕ := max x.1.length (Finset.univ.sup (fun i : Fin k => (p i).1.length))
  have hxL : x.1.length ≤ L := le_max_left _ _
  have hpL : ∀ i : Fin k, (p i).1.length ≤ L := fun i =>
    le_trans (Finset.le_sup (f := fun i : Fin k => (p i).1.length) (Finset.mem_univ i)) (le_max_right _ _)
  let pv : Fin k → Fin L → D C := fun i => padL C L (p i)
  have hp_eq : ∀ i : Fin k, evalL C L (pv i) = p i := fun i => evalL_padL C (hpL i)
  let env : Fin (4 + k * L + 1) → M :=
    Fin.cons C.s
      (fun idx : Fin (4 + k * L) =>
        if h4 : idx.1 < 4 then constEnv C ⟨idx.1, h4⟩
        else
          let rem := idx.1 - 4
          if hL : L = 0 then C.std 0
          else
            let qi : ℕ := rem / L
            let rj : ℕ := rem % L
            if hq : qi < k then (pv ⟨qi, hq⟩ ⟨rj, Nat.mod_lt _ (Nat.pos_of_ne_zero hL)⟩).1
            else C.std 0)
  let rmap : Fin 4 ⊕ (Fin (k + 1) × Fin L) → Fin L ⊕ Fin (4 + k * L + 1) :=
    fun s =>
      match s with
      | Sum.inl c => Sum.inr (Fin.succ ⟨c.1, by omega⟩)
      | Sum.inr (a, j) =>
        Fin.cases (Sum.inl j)
          (fun i => Sum.inr (Fin.succ ⟨4 + (i.1 * L + j.1), by
            have h1 : (i.1 + 1) * L ≤ k * L := Nat.mul_le_mul_right L i.2
            have h2 : i.1 * L + j.1 < (i.1 + 1) * L := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left j.2 _
            omega⟩)) a
  let Φ : arith.Formula (Fin L ⊕ Fin (4 + k * L + 1)) := relabelFree rmap (transL L φ)
  have hΦ_iff : ∀ u : Fin L → D C,
      Φ.Realize (Sum.elim (fun j => (u j).1) env) ↔ φ.Realize (Fin.cons (evalL C L u) p) := by
    intro u
    change (relabelFree rmap (transL L φ)).Realize _ Fin.elim0 ↔ _
    rw [realize_relabelFree]
    have hmatch : (Sum.elim (fun j => (u j).1) env ∘ rmap) =
        Sum.elim (constEnv C) (fun q : Fin (k + 1) × Fin L => ((Fin.cons (α := fun _ => Fin L → D C) u pv q.1) q.2).1) := by
      ext s
      cases s with
      | inl c =>
        simp only [Function.comp_apply, rmap, Sum.elim_inr, Sum.elim_inl, env, Fin.cons_succ]
        rw [dif_pos c.2]
      | inr aj =>
        rcases aj with ⟨a, j⟩
        refine Fin.cases ?_ (fun i => ?_) a
        · simp [rmap]
        · simp only [Function.comp_apply, rmap, Fin.cases_succ, Sum.elim_inr, env, Fin.cons_succ]
          have hnot4 : ¬ (4 + (i.1 * L + j.1) < 4) := by omega
          rw [dif_neg hnot4]
          have hLne : L ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2)
          rw [dif_neg hLne]
          have hsub : 4 + (i.1 * L + j.1) - 4 = i.1 * L + j.1 := by omega
          have hdiv : (i.1 * L + j.1) / L = i.1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero hLne), Nat.div_eq_of_lt j.2, Nat.zero_add]
          have hmod : (i.1 * L + j.1) % L = j.1 := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
          simp only [hsub, hdiv, hmod, i.2, ↓reduceDIte]
    rw [hmatch]
    have htr := realize_transL C hφ (Fin.cons (α := fun _ => Fin L → D C) u pv) Fin.elim0
    have hcons : (fun a : Fin (k + 1) => evalL C L (Fin.cons (α := fun _ => Fin L → D C) u pv a)) = Fin.cons (evalL C L u) p := by
      funext a
      refine Fin.cases ?_ (fun i => ?_) a
      · rfl
      · exact hp_eq i
    rw [hcons] at htr
    simpa only [Formula.Realize, flattenD,
      Subsingleton.elim (fun i : Fin 0 => evalL C L (Fin.elim0 i)) (Fin.elim0 : Fin 0 → K C),
      Subsingleton.elim (default : Fin 0 → K C) (Fin.elim0 : Fin 0 → K C)] using htr
  have hall := lex_ind C L (4 + k * L) Φ env rfl
    (by
      rw [hΦ_iff]
      apply hbase
      have h0 : evalL C L (fun _ => dZero C) = zeroK C := by
        apply Subtype.ext
        have hrep : List.ofFn (fun _ : Fin L => dZero C) = List.replicate L (dZero C) :=
          list_ofFn_const L (dZero C)
        simp only [evalL, mkK, zeroK, hrep, normL_replicate_zero]
      rw [h0]
      exact zeroK_le C)
    (fun u v huv hu => by
      rw [hΦ_iff] at hu ⊢
      have hsucc : IsSucc (evalL C L u) (evalL C L v) := by
        rw [huv]; exact isSuccK_succK C (evalL C L u)
      exact hstep _ _ hsucc hu)
    (padL C L x)
  rw [hΦ_iff, evalL_padL C hxL] at hall
  exact hall

end Delta0Induction

end OMA.P_mo_327057_R1_H1

-- ============================================================================
-- Final theorem: OMA.solution
-- ============================================================================

open OMA.S_mo_327057 OMA.P_mo_327057_R1_H1 in
theorem OMA.solution : OMA.R_mo_327057_R1.H1 := by
  intro M instM infM hM
  obtain ⟨std, hz0, hstep, s, H, s2, hsH, h4s, hs2, hnoH⟩ := exists_base_H hM
  let C : BaseCtx M := ⟨hM, std, hz0, hstep, s, H, s2, hsH, h4s, hs2, hnoH⟩
  obtain ⟨topM, htopM⟩ := hM.exists_top
  letI : arith.Structure (K C) := instStructureK C
  have hisZeroK_iff : ∀ z : K C, IsZero z ↔ z = zeroK C := by
    intro z
    constructor
    · intro hz
      exact leK_antisymm C z (zeroK C) (hz (zeroK C)) (zeroK_le C z)
    · rintro rfl w
      exact zeroK_le C w
  have hisSuccK_iff : ∀ x y : K C, IsSucc x y ↔ y = succK C x := by
    intro x y
    constructor
    · rintro ⟨hne, hxy, hmin⟩
      have hs := isSuccK_succK C x
      exact leK_antisymm C y (succK C x) (hmin (succK C x) hs.2.1 hs.1.symm) (hs.2.2 y hxy hne.symm)
    · rintro rfl
      exact isSuccK_succK C x
  refine ⟨K C, instStructureK C, embedM C, embedM C topM,
    ⟨zeroK C, zeroK_le C⟩, ?_, ?_, ?_, embedM_inj C, embedM_range C topM htopM, ?_⟩
  · intro x y z
    refine ⟨leK_refl C x, leK_trans C x y z, leK_antisymm C x y, leK_total C x y,
      ⟨succK C x, isSuccK_succK C x⟩, ?_, ?_, ⟨addK C x y, rfl⟩, ⟨mulK C x y, rfl⟩⟩
    · intro hy0
      have hy : y = zeroK C := (hisZeroK_iff y).mp hy0
      subst hy
      exact ⟨by change addK C x (zeroK C) = z ↔ z = x; rw [addK_zero_right, eq_comm],
             by change mulK C x (zeroK C) = z ↔ z = zeroK C; rw [mulK_zero_right, eq_comm]⟩
    · intro hadd
      change addK C x y = z at hadd
      rw [← hadd]
      exact leK_addK_left C x y
  · intro x y y' w hyy'
    have hy' : y' = succK C y := (hisSuccK_iff y y').mp hyy'
    subst hy'
    constructor
    · change addK C x (succK C y) = w ↔ ∃ v, addK C x y = v ∧ IsSucc v w
      rw [addK_succ_right]
      constructor
      · rintro rfl; exact ⟨addK C x y, rfl, isSuccK_succK C _⟩
      · rintro ⟨v, rfl, hvw⟩; exact ((hisSuccK_iff _ _).mp hvw).symm
    · change mulK C x (succK C y) = w ↔ ∃ v, mulK C x y = v ∧ addK C v x = w
      rw [mulK_succ_right]
      constructor
      · rintro rfl; exact ⟨mulK C x y, rfl, rfl⟩
      · rintro ⟨v, rfl, rfl⟩; rfl
  · intro k φ hchurch p hbase hstep
    have hφ : IsDelta0 φ :=
      hchurch (fun _ ψ => IsDelta0 ψ) (fun _ => IsDelta0.falsum) (fun _ => IsDelta0.equal)
        (fun _ _ => IsDelta0.rel) (fun _ _ _ => IsDelta0.imp) (fun _ b _ => IsDelta0.ball b)
    exact delta0_induction_K C k φ hφ p hbase hstep
  · intro x y z
    exact ⟨embedM_le_iff C x y, embedM_add_iff C x y z, embedM_mul_iff C x y z⟩
