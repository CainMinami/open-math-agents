import OMAStatements.S_arxiv_2607_11225_c2
import Mathlib

namespace PfSkew
open OMA.S_arxiv_2607_11225_c2

instance {n : ℕ} (c : Fin n → ℕ × ℕ) (x y : Fin n) : Decidable (Le c x y) := by unfold Le; infer_instance
instance {n : ℕ} (c : Fin n → ℕ × ℕ) (r : Fin n → Fin n) (y : Fin n) : Decidable (LeftChild c r y) := by
  unfold LeftChild; infer_instance
instance {n : ℕ} (c : Fin n → ℕ × ℕ) (r : Fin n → Fin n) (y : Fin n) : Decidable (LeftParent c r y) := by
  unfold LeftParent; infer_instance

lemma valid_iff {n : ℕ} (c : Fin n → ℕ × ℕ) (σ : Equiv.Perm (Fin n)) (r : Fin n → Fin n) : Valid c σ r ↔
    (∀ x, r (r x) = r x) ∧ (∀ y, r y = y ↔ ¬ LeftChild c r y ∧ ¬ LeftParent c r y) ∧
    (∀ x y z, r x = r z → Le c x y → Le c y z → r y = r x) ∧
    (∀ y, r y ≠ y → ¬ LeftParent c r y → σ y < σ (r y)) ∧
    (∀ y, r y ≠ y → ¬ LeftChild c r y → σ (r y) < σ y) ∧
    (∀ y z, Le c y z → r y ≠ r z → σ (r y) < σ (r z)) :=
  ⟨fun h => ⟨h.1, h.3, h.2, h.4, h.5, h.6⟩, fun h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

instance {n : ℕ} (c : Fin n → ℕ × ℕ) (σ : Equiv.Perm (Fin n)) (r : Fin n → Fin n) : Decidable (Valid c σ r) :=
  decidable_of_iff _ (valid_iff c σ r).symm

def vs (σ : Equiv.Perm (Fin 4)) : Finset (Fin 4 → Fin 4) := Finset.univ.filter (fun r => Valid square σ r)

set_option maxRecDepth 100000 in
lemma uniq : ∀ σ : Equiv.Perm (Fin 4), (vs σ).card = 1 := by decide +kernel

def comp (σ : Equiv.Perm (Fin 4)) : ℕ := ∑ r ∈ vs σ, (Finset.univ.image r).card

set_option maxRecDepth 100000 in
lemma counts : ((Finset.univ : Finset (Equiv.Perm (Fin 4))).val.map comp) =
    Multiset.replicate 4 1 + Multiset.replicate 10 2 + Multiset.replicate 8 3 + Multiset.replicate 2 4 := by
  decide +kernel

lemma bl_eq (σ : Equiv.Perm (Fin 4)) : bl square σ = comp σ := by
  obtain ⟨r, hr⟩ := Finset.card_eq_one.1 (uniq σ)
  have hm : ∀ s, Valid square σ s ↔ s = r := by
    intro s
    have : s ∈ vs σ ↔ s ∈ ({r} : Finset _) := by rw [hr]
    rwa [vs, Finset.mem_filter, Finset.mem_singleton, and_iff_right (Finset.mem_univ _)] at this
  have : {k | ∃ r, Valid square σ r ∧ (Finset.univ.image r).card = k} = {(Finset.univ.image r).card} := by
    ext k
    simp [hm, eq_comm]
  rw [bl, this, csInf_singleton, comp, hr, Finset.sum_singleton]

lemma rhs (t : ℕ) : ∑ σ : Equiv.Perm (Fin 4), t ^ bl square σ = 4 * t + 10 * t ^ 2 + 8 * t ^ 3 + 2 * t ^ 4 := by
  simp only [bl_eq]
  have : ∑ σ : Equiv.Perm (Fin 4), t ^ comp σ =
      (((Finset.univ : Finset (Equiv.Perm (Fin 4))).val.map comp).map (fun k => t ^ k)).sum := by
    rw [Multiset.map_map]; rfl
  rw [this, counts]
  simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, pow_one]

lemma squares (t : ℕ) : 6 * ∑ a ∈ Finset.range t, (a + 1) ^ 2 = t * (t + 1) * (2 * t + 1) := by
  induction t with
  | zero => simp
  | succ t ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

lemma dbl (t : ℕ) : 12 * ∑ d ∈ Finset.range t, ∑ a ∈ Finset.range t, (d + 1 - a) ^ 2 =
    t * (t + 1) ^ 2 * (t + 2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : ∑ d ∈ Finset.range t, ∑ a ∈ Finset.range (t + 1), (d + 1 - a) ^ 2 =
        ∑ d ∈ Finset.range t, ∑ a ∈ Finset.range t, (d + 1 - a) ^ 2 := by
      apply Finset.sum_congr rfl
      intro d hd
      have := Finset.mem_range.1 hd
      rw [Finset.sum_range_succ, Nat.sub_eq_zero_of_le (by omega)]
      simp
    have h2 : ∑ a ∈ Finset.range (t + 1), (t + 1 - a) ^ 2 = ∑ a ∈ Finset.range (t + 1), (a + 1) ^ 2 := by
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro a ha
      have := Finset.mem_range.1 ha
      congr 1
      omega
    rw [Finset.sum_range_succ, h1, h2, mul_add, ih]
    have := squares (t + 1)
    linear_combination 2 * this

lemma mono4 {t : ℕ} (a b c d : Fin t) (h1 : d ≤ b) (h2 : b ≤ a) (h3 : d ≤ c) (h4 : c ≤ a) :
    ∀ x y, Le square x y → (![a, b, c, d] : Fin 4 → Fin t) x ≤ (![a, b, c, d] : Fin 4 → Fin t) y := by
  have h5 := h1.trans h2
  intro x y hxy
  fin_cases x <;> fin_cases y
  · exact le_refl _
  · exact absurd hxy (by decide)
  · exact absurd hxy (by decide)
  · exact absurd hxy (by decide)
  · exact h2
  · exact le_refl _
  · exact absurd hxy (by decide)
  · exact absurd hxy (by decide)
  · exact h4
  · exact absurd hxy (by decide)
  · exact le_refl _
  · exact absurd hxy (by decide)
  · exact h5
  · exact h1
  · exact h3
  · exact le_refl _

def eqv (t : ℕ) : {f : Fin 4 → Fin t // ∀ x y, Le square x y → f x ≤ f y} ≃
    (Σ p : Fin t × Fin t, (Finset.Icc p.2 p.1) × (Finset.Icc p.2 p.1)) where
  toFun f := ⟨(f.1 0, f.1 3),
    ⟨f.1 1, Finset.mem_Icc.2 ⟨f.2 3 1 (by decide), f.2 1 0 (by decide)⟩⟩,
    ⟨f.1 2, Finset.mem_Icc.2 ⟨f.2 3 2 (by decide), f.2 2 0 (by decide)⟩⟩⟩
  invFun p := ⟨![p.1.1, p.2.1.1, p.2.2.1, p.1.2], by
    have h1 := Finset.mem_Icc.1 p.2.1.2
    have h2 := Finset.mem_Icc.1 p.2.2.2
    exact mono4 _ _ _ _ h1.1 h1.2 h2.1 h2.2⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    obtain ⟨⟨a, b⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := p
    rfl

lemma omega_eq (t : ℕ) : orderPoly square t = ∑ d ∈ Finset.range t, ∑ a ∈ Finset.range t, (d + 1 - a) ^ 2 := by
  rw [orderPoly, Nat.card_congr (eqv t), Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.sum_prod_type,
    Finset.sum_range]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.card_prod, Fintype.card_coe, Fin.card_Icc, pow_two]

end PfSkew

open OMA.S_arxiv_2607_11225_c2 PfSkew in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_11225_c2.main := by
  constructor
  · intro σ
    obtain ⟨r, hr⟩ := Finset.card_eq_one.1 (uniq σ)
    have hm : ∀ s, Valid square σ s ↔ s = r := by
      intro s
      have : s ∈ vs σ ↔ s ∈ ({r} : Finset _) := by rw [hr]
      rwa [vs, Finset.mem_filter, Finset.mem_singleton, and_iff_right (Finset.mem_univ _)] at this
    exact ⟨r, (hm r).2 rfl, fun s hs => (hm s).1 hs⟩
  · intro t
    rw [rhs, omega_eq]
    have := dbl t
    have h4 : Nat.factorial 4 = 24 := rfl
    rw [h4]
    linear_combination 2 * this
