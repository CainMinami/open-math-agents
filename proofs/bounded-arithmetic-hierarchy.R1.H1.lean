import OMAReductions.R_bounded_arithmetic_hierarchy_R1
import Mathlib

open OMA.S_bounded_arithmetic_hierarchy

private theorem class_mono {r₁ r₂ : ℕ} {p : Bool} {f : BA.Fml}
    (hle : r₁ ≤ r₂) (hc : BA.Class r₁ p f) : BA.Class r₂ p f := by
  induction r₂, hle using Nat.le_induction with
  | base => exact hc
  | succ k _ ih => exact BA.Class.raise ih

private theorem theory_mono (r₁ r₂ : ℕ) (p : BA.Fml)
    (hle : r₁ ≤ r₂) (ht : BA.theory r₁ p) : BA.theory r₂ p := by
  intro A M hbasic hind v
  exact ht A M hbasic (fun f hf => hind f (class_mono hle hf)) v

private theorem term_subst_congr {A : Type} (M : BA.Model A) :
    ∀ (t : BA.Term) (d : ℕ) (v₁ v₂ : ℕ → A),
      t.scoped d → (∀ i < d, v₁ i = v₂ i) → BA.subst M v₁ t = BA.subst M v₂ t
  | .v i, d, v₁, v₂, hsc, hv => hv i hsc
  | .zero, _, _, _, _, _ => rfl
  | .one, _, _, _, _, _ => rfl
  | .add a b, d, v₁, v₂, hsc, hv => by
    simp [BA.subst, term_subst_congr M a d v₁ v₂ hsc.1 hv,
      term_subst_congr M b d v₁ v₂ hsc.2 hv]
  | .mul a b, d, v₁, v₂, hsc, hv => by
    simp [BA.subst, term_subst_congr M a d v₁ v₂ hsc.1 hv,
      term_subst_congr M b d v₁ v₂ hsc.2 hv]
  | .smash a b, d, v₁, v₂, hsc, hv => by
    simp [BA.subst, term_subst_congr M a d v₁ v₂ hsc.1 hv,
      term_subst_congr M b d v₁ v₂ hsc.2 hv]
  | .half a, d, v₁, v₂, hsc, hv => by
    simp [BA.subst, term_subst_congr M a d v₁ v₂ hsc hv]
  | .len a, d, v₁, v₂, hsc, hv => by
    simp [BA.subst, term_subst_congr M a d v₁ v₂ hsc hv]

private theorem fml_holds_congr {A : Type} (M : BA.Model A) :
    ∀ (p : BA.Fml) (d : ℕ) (v₁ v₂ : ℕ → A),
      p.scoped d → (∀ i < d, v₁ i = v₂ i) → (BA.holds M p v₁ ↔ BA.holds M p v₂)
  | .atom o s t, d, v₁, v₂, hsc, hv => by
    simp [BA.holds, term_subst_congr M s d v₁ v₂ hsc.1 hv,
      term_subst_congr M t d v₁ v₂ hsc.2 hv]
  | .neg p, d, v₁, v₂, hsc, hv => by
    simp [BA.holds, fml_holds_congr M p d v₁ v₂ hsc hv]
  | .conj p q, d, v₁, v₂, hsc, hv => by
    simp [BA.holds, fml_holds_congr M p d v₁ v₂ hsc.1 hv,
      fml_holds_congr M q d v₁ v₂ hsc.2 hv]
  | .disj p q, d, v₁, v₂, hsc, hv => by
    simp [BA.holds, fml_holds_congr M p d v₁ v₂ hsc.1 hv,
      fml_holds_congr M q d v₁ v₂ hsc.2 hv]
  | .quant isEx b p, d, v₁, v₂, hsc, hv => by
    have hok : ∀ x : A,
        (∀ t, b = some t → M.le x (BA.subst M v₁ t)) ↔
        (∀ t, b = some t → M.le x (BA.subst M v₂ t)) := by
      intro x
      constructor <;> intro h t ht
      · rw [← term_subst_congr M t d v₁ v₂ (hsc.1 t ht) hv]; exact h t ht
      · rw [term_subst_congr M t d v₁ v₂ (hsc.1 t ht) hv]; exact h t ht
    have hpush : ∀ x : A, ∀ i < d + 1, BA.push x v₁ i = BA.push x v₂ i := by
      intro x i hi
      cases i with
      | zero => rfl
      | succ i => exact hv i (Nat.lt_of_succ_lt_succ hi)
    have hbody : ∀ x : A, BA.holds M p (BA.push x v₁) ↔ BA.holds M p (BA.push x v₂) :=
      fun x => fml_holds_congr M p (d + 1) (BA.push x v₁) (BA.push x v₂) hsc.2 (hpush x)
    cases isEx <;> simp [BA.holds, hok, hbody]

private theorem sentence_invariance (A : Type) (M : BA.Model A) (p : BA.Fml) (hsc : p.scoped 0)
    (v₁ v₂ : ℕ → A) : BA.holds M p v₁ ↔ BA.holds M p v₂ :=
  fml_holds_congr M p 0 v₁ v₂ hsc (fun i hi => absurd hi (Nat.not_lt_zero i))

private def stdModel : BA.Model ℕ where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  smash := fun a b => 2 ^ (a.size * b.size)
  len := Nat.size
  half := (· / 2)
  le := (· ≤ ·)

private theorem size_two_pow (k : ℕ) : (2 ^ k).size = k + 1 := by
  have hpos : 0 < 2 ^ k := by positivity
  exact le_antisymm
    (Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)))
    (by
      by_contra hlt
      push Not at hlt
      have h1 : 2 ^ k < 2 ^ (2 ^ k).size := Nat.lt_size_self (2 ^ k)
      have h2 : 2 ^ (2 ^ k).size ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega)

private theorem size_mono {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size :=
  Nat.size_le.mpr (lt_of_le_of_lt h (Nat.lt_size_self b))

private theorem size_dbl {a : ℕ} (ha : a ≠ 0) : (2 * a).size = a.size + 1 := by
  have hle : (2 * a).size ≤ a.size + 1 :=
    Nat.size_le.mpr (by rw [pow_succ]; have := Nat.lt_size_self a; omega)
  have hge : a.size + 1 ≤ (2 * a).size := by
    by_contra hlt
    push Not at hlt
    have h1 : 2 * a < 2 ^ (2 * a).size := Nat.lt_size_self (2 * a)
    have h2 : 2 ^ (2 * a).size ≤ 2 ^ a.size := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ (a.size - 1) ≤ a := by
      have ha_pos : 0 < a.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero ha)
      have := Nat.size_le.not.mp (show ¬ a.size ≤ a.size - 1 by omega)
      omega
    have h4 : 2 ^ a.size = 2 * 2 ^ (a.size - 1) := by
      have ha_pos : 0 < a.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero ha)
      conv_lhs => rw [show a.size = (a.size - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    omega
  omega

private theorem size_dbl_succ {a : ℕ} (ha : a ≠ 0) : (2 * a + 1).size = a.size + 1 := by
  have hle : (2 * a + 1).size ≤ a.size + 1 :=
    Nat.size_le.mpr (by rw [pow_succ]; have := Nat.lt_size_self a; omega)
  have hge : a.size + 1 ≤ (2 * a + 1).size := by
    have := size_mono (show 2 * a ≤ 2 * a + 1 by omega)
    rw [size_dbl ha] at this
    exact this
  omega

private theorem stdModel_basic : BA.basic stdModel := by
  intro a b c d
  simp only [stdModel]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; omega
  · omega
  · omega
  · intro h1 h2; omega
  · intro ha; omega
  · omega
  · intro h1 h2; omega
  · intro h1 h2; omega
  · omega
  · intro h1 h2; omega
  · omega
  · omega
  · omega
  · omega
  · intro h; omega
  · simp
  · ring
  · ring
  · ring
  · intro ha
    constructor
    · intro h; exact Nat.le_of_mul_le_mul_left h (by omega)
    · intro h; exact Nat.mul_le_mul_left a h
  · simp
  · decide
  · intro h; exact size_mono h
  · intro ha; exact ⟨size_dbl ha, by rw [show (1 + 1) * a + 1 = 2 * a + 1 by ring]; exact size_dbl_succ ha⟩
  · rw [size_two_pow]
  · simp
  · intro ha
    have h1 : (1 : ℕ).size = 1 := by decide
    have hds : ((1 + 1) * a + 1).size = a.size + 1 := by
      rw [show (1 + 1) * a + 1 = 2 * a + 1 by ring]; exact size_dbl_succ ha
    have hd : ((1 + 1) * a).size = a.size + 1 := by
      rw [show (1 + 1) * a = 2 * a by ring]; exact size_dbl ha
    constructor
    · rw [h1, hd, one_mul, one_mul, pow_succ]; ring
    · rw [h1, hds, one_mul, one_mul, pow_succ]; ring
  · rw [mul_comm]
  · intro h; rw [h]
  · intro h; rw [h, add_mul, pow_add]
  · intro ha
    have hdiv : a = 2 * (a / 2) ∨ a = 2 * (a / 2) + 1 := by omega
    by_cases h0 : a / 2 = 0
    · have ha1 : a = 1 := by omega
      subst ha1; decide
    · rcases hdiv with h | h
      · conv_lhs => rw [h]
        exact size_dbl h0
      · conv_lhs => rw [h]
        exact size_dbl_succ h0
  · omega

private theorem stdModel_sound :
    ∃ M : BA.Model ℕ, BA.basic M ∧ ∀ r p, BA.theory r p → ∀ v : ℕ → ℕ, BA.holds M p v := by
  refine ⟨stdModel, stdModel_basic, fun r p ht v => ?_⟩
  exact ht ℕ stdModel stdModel_basic (fun f _ v h0 hs x => by
    induction x with
    | zero => exact h0
    | succ k ih => exact hs k ih) v

theorem OMA.solution : OMA.R_bounded_arithmetic_hierarchy_R1.H1 :=
  ⟨theory_mono, sentence_invariance, stdModel_sound⟩
