import OMAStatements.S_arxiv_1803_08472_c2
import Mathlib

namespace OMAProof.S_arxiv_1803_08472_c2

open OMA.S_arxiv_1803_08472_c2

open Relation

def Rel (k : ℕ) (v : ℤ × ℤ) (i j : ℤ) : ℤ × ℤ := (v.1 - 2 * i + j, v.2 + i - 2 * j)

lemma fires_A2 (k : ℕ) (μ μ' : ℤ × ℤ) : Fires A2 k μ μ' ↔
    (μ' = (μ.1 + 2, μ.2 - 1) ∧ -(k:ℤ) ≤ μ.1 ∧ μ.1 < k) ∨
    (μ' = (μ.1 - 1, μ.2 + 2) ∧ -(k:ℤ) ≤ μ.2 ∧ μ.2 < k) ∨
    (μ' = (μ.1 + 1, μ.2 + 1) ∧ -(k:ℤ) ≤ μ.1 + μ.2 ∧ μ.1 + μ.2 < k) := by
  have h3 : Fires A2 k μ μ' ↔ ∃ i : Fin 3, μ' = μ + A2.root i ∧
    -(k : ℤ) + 1 ≤ A2.pair i μ + 1 ∧ A2.pair i μ + 1 ≤ k := Iff.rfl
  rw [h3, Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_succ]
  simp only [A2, IsEmpty.exists_iff, or_false]
  simp [Prod.ext_iff, sub_eq_add_neg, Int.add_one_le_iff]

lemma core (k : ℕ) (v : ℤ × ℤ) (F : Finset (ℤ × ℤ)) (M : ℤ → ℤ → Prop)
    (hF : ∀ i j, (i, j) ∈ F ↔ M i j)
    (h0 : M 0 0) (hpos : ∀ i j, M i j → 0 ≤ i ∧ 0 ≤ j)
    (hst : ¬ (-(k:ℤ) ≤ v.1 ∧ v.1 < k) ∧ ¬ (-(k:ℤ) ≤ v.2 ∧ v.2 < k) ∧
      ¬ (-(k:ℤ) ≤ v.1 + v.2 ∧ v.1 + v.2 < k))
    (b1 : ∀ i j, M i j → -(k:ℤ) ≤ v.1 - 2 * (i + 1) + j → v.1 - 2 * (i + 1) + j < k → M (i + 1) j)
    (b2 : ∀ i j, M i j → -(k:ℤ) ≤ v.2 + i - 2 * (j + 1) → v.2 + i - 2 * (j + 1) < k → M i (j + 1))
    (b3 : ∀ i j, M i j → -(k:ℤ) ≤ v.1 + v.2 - (i + 1) - (j + 1) →
      v.1 + v.2 - (i + 1) - (j + 1) < k → M (i + 1) (j + 1))
    (hf : ∀ i j, M i j → ¬ (i = 0 ∧ j = 0) →
      (M (i - 1) j ∧ -(k:ℤ) ≤ v.1 - 2 * i + j ∧ v.1 - 2 * i + j < k) ∨
      (M i (j - 1) ∧ -(k:ℤ) ≤ v.2 + i - 2 * j ∧ v.2 + i - 2 * j < k) ∨
      (M (i - 1) (j - 1) ∧ -(k:ℤ) ≤ v.1 + v.2 - i - j ∧ v.1 + v.2 - i - j < k)) :
    Set.ncard {μ | Stabilizes A2 k μ v} = F.card := by
  have hinj : Function.Injective (fun p : ℤ × ℤ => Rel k v p.1 p.2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Rel, Prod.mk.injEq] at h ⊢
    omega
  have hs : {μ | Stabilizes A2 k μ v} = (F.image (fun p : ℤ × ℤ => Rel k v p.1 p.2) : Finset _) := by
    ext μ
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, Prod.exists]
    constructor
    · rintro ⟨h, -⟩
      induction h using ReflTransGen.head_induction_on with
      | refl => exact ⟨0, 0, (hF _ _).2 h0, by simp [Rel]⟩
      | @head a c hab _ ih =>
        obtain ⟨i, j, hm, rfl⟩ := ih
        rw [hF] at hm
        obtain ⟨a1, a2⟩ := a
        rw [fires_A2] at hab
        simp only [Rel, Prod.mk.injEq] at hab ⊢
        rcases hab with ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩
        · exact ⟨i + 1, j, (hF _ _).2 (b1 i j hm (by omega) (by omega)), by omega, by omega⟩
        · exact ⟨i, j + 1, (hF _ _).2 (b2 i j hm (by omega) (by omega)), by omega, by omega⟩
        · exact ⟨i + 1, j + 1, (hF _ _).2 (b3 i j hm (by omega) (by omega)), by omega, by omega⟩
    · rintro ⟨i, j, hm, rfl⟩
      rw [hF] at hm
      refine ⟨?_, ?_⟩
      · have key : ∀ n : ℕ, ∀ i j : ℤ, M i j → i + j ≤ n →
            ReflTransGen (Fires A2 k) (Rel k v i j) v := by
          intro n
          induction n with
          | zero =>
            intro i j hm hn
            have := hpos i j hm
            have h1 : i = 0 := by push_cast at hn; omega
            have h2 : j = 0 := by push_cast at hn; omega
            subst h1; subst h2; simp [Rel]; exact ReflTransGen.refl
          | succ n ih =>
            intro i j hm hn
            push_cast at hn
            by_cases h00 : i = 0 ∧ j = 0
            · obtain ⟨rfl, rfl⟩ := h00; simp [Rel]; exact ReflTransGen.refl
            · rcases hf i j hm h00 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
              · refine ReflTransGen.head ?_ (ih _ _ h1 (by omega))
                rw [fires_A2]; left; simp only [Rel, Prod.mk.injEq]; omega
              · refine ReflTransGen.head ?_ (ih _ _ h1 (by omega))
                rw [fires_A2]; right; left; simp only [Rel, Prod.mk.injEq]; omega
              · refine ReflTransGen.head ?_ (ih _ _ h1 (by omega))
                rw [fires_A2]; right; right; simp only [Rel, Prod.mk.injEq]; omega
        exact key (i + j).toNat i j hm (by omega)
      · intro ν' h
        rw [fires_A2] at h
        rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
        · exact hst.1 h
        · exact hst.2.1 h
        · exact hst.2.2 h
  rw [hs, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj]

def sg (x : ℤ) : ℤ := if 0 ≤ x then 1 else -1

def etaA2 (k : ℕ) (a b : ℤ) : ℤ × ℤ :=
  if 0 ≤ a ∧ 0 ≤ b then (a + k, b + k)
  else if 0 ≤ a ∧ 0 ≤ a + b then (a + 2 * k, b - k)
  else if 0 ≤ b ∧ 0 ≤ a + b then (a - k, b + 2 * k)
  else if 0 ≤ a then (a + k, b - 2 * k)
  else if 0 ≤ b then (a - 2 * k, b + k)
  else (a - k, b - k)

lemma eta_spec (k : ℕ) (a b : ℤ) :
    (0 ≤ a ∧ 0 ≤ b ∧ (etaA2 k a b).1 = a + k ∧ (etaA2 k a b).2 = b + k) ∨
    (0 ≤ a ∧ b < 0 ∧ 0 ≤ a + b ∧ (etaA2 k a b).1 = a + 2 * k ∧ (etaA2 k a b).2 = b - k) ∨
    (a < 0 ∧ 0 ≤ b ∧ 0 ≤ a + b ∧ (etaA2 k a b).1 = a - k ∧ (etaA2 k a b).2 = b + 2 * k) ∨
    (0 ≤ a ∧ a + b < 0 ∧ (etaA2 k a b).1 = a + k ∧ (etaA2 k a b).2 = b - 2 * k) ∨
    (0 ≤ b ∧ a + b < 0 ∧ (etaA2 k a b).1 = a - 2 * k ∧ (etaA2 k a b).2 = b + k) ∨
    (a < 0 ∧ b < 0 ∧ (etaA2 k a b).1 = a - k ∧ (etaA2 k a b).2 = b - k) := by
  by_cases h1 : 0 ≤ a <;> by_cases h2 : 0 ≤ b <;> by_cases h3 : 0 ≤ a + b <;>
    simp [etaA2, h1, h2, h3] <;> omega

lemma isEta_A2 (k : ℕ) (a b : ℤ) (ν : ℤ × ℤ) : IsEta A2 k (a, b) ν ↔ ν = etaA2 k a b := by
  obtain ⟨x, y⟩ := ν
  have h : IsEta A2 k (a, b) (x, y) ↔ (2 : ℤ) • ((x, y) : ℤ × ℤ) = (2 : ℤ) • ((a, b) : ℤ × ℤ) +
    (k : ℤ) • ∑ i : Fin 3, (if 0 ≤ A2.pair i (a, b) then (1 : ℤ) else -1) • A2.root i := Iff.rfl
  rw [h, Fin.sum_univ_three]
  simp only [A2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hs := eta_spec k a b
  rw [Prod.ext_iff (x := (x, y)) (y := etaA2 k a b)]
  by_cases h1 : 0 ≤ a <;> by_cases h2 : 0 ≤ b <;> by_cases h3 : 0 ≤ a + b <;>
    simp [h1, h2, h3] <;> omega

lemma L_A2 (k : ℕ) (a b : ℤ) :
    L A2 (a, b) k = Set.ncard {μ | Stabilizes A2 k μ (etaA2 k a b)} := by
  unfold L
  congr 1
  ext μ
  simp [isEta_A2]

/-- hexagon -/
def hex (k : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.range (2 * k + 1)).sigma (fun i => Finset.Icc (i - k) (min (2 * k) (i + k)))).image
    (fun p => ((p.1 : ℤ), (p.2 : ℤ)))

lemma mem_hex (k : ℕ) (i j : ℤ) : (i, j) ∈ hex k ↔
    0 ≤ i ∧ 0 ≤ j ∧ i ≤ 2 * k ∧ j ≤ 2 * k ∧ i - j ≤ k ∧ j - i ≤ k := by
  simp only [hex, Finset.mem_image, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc,
    Prod.mk.injEq, Sigma.exists]
  constructor
  · rintro ⟨a, b, ⟨h1, h2, h3⟩, rfl, rfl⟩
    have := le_min_iff.1 h3
    omega
  · intro h
    refine ⟨i.toNat, j.toNat, ⟨by omega, by omega, le_min (by omega) (by omega)⟩, by omega, by omega⟩

lemma card_hex (k : ℕ) : (hex k).card = 3 * k ^ 2 + 3 * k + 1 := by
  unfold hex
  rw [Finset.card_image_of_injective, Finset.card_sigma]
  · have h1 : 2 * k + 1 = k + (k + 1) := by ring
    simp only [Nat.card_Icc]
    rw [h1, Finset.sum_range_add]
    have e1 : ∑ x ∈ Finset.range k, (min (2 * k) (x + k) + 1 - (x - k))
        = ∑ x ∈ Finset.range k, (x + (k + 1)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have := Finset.mem_range.1 hx
      omega
    have e2 : ∑ x ∈ Finset.range (k + 1), (min (2 * k) (k + x + k) + 1 - (k + x - k))
        = ∑ x ∈ Finset.range (k + 1), (x + (k + 1)) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun x hx => ?_
      have := Finset.mem_range.1 hx
      omega
    rw [e1, e2]; simp only [Finset.sum_add_distrib]
    have g1 := Finset.sum_range_id_mul_two k
    have g2 := Finset.sum_range_id_mul_two (k + 1)
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at *
    have g3 : k * (k - 1) + k = k * k := by cases k <;> simp <;> ring
    simp only [Nat.add_sub_cancel] at g2
    nlinarith
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    obtain ⟨rfl, rfl⟩ := h; rfl

/-- a segment -/
def seg (n : ℕ) (x y p q : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.range n).image (fun t : ℕ => (x + (t : ℤ) * p, y + (t : ℤ) * q))

lemma card_seg (n : ℕ) (x y p q : ℤ) (h : p = 1 ∨ q = 1) : (seg n x y p q).card = n := by
  unfold seg
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro a b hab
  simp only [Prod.mk.injEq] at hab
  rcases h with rfl | rfl <;> omega

lemma mem_seg (n : ℕ) (x y p q i j : ℤ) : (i, j) ∈ seg n x y p q ↔
    ∃ t : ℤ, 0 ≤ t ∧ t < n ∧ i = x + t * p ∧ j = y + t * q := by
  simp only [seg, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨t, h, rfl, rfl⟩; exact ⟨t, by omega, by omega, rfl, rfl⟩
  · rintro ⟨t, h0, h, rfl, rfl⟩
    exact ⟨t.toNat, by omega, by rw [Int.toNat_of_nonneg h0], by rw [Int.toNat_of_nonneg h0]⟩

lemma two_seg (k : ℕ) (x y p q p' q' : ℤ) (h : p = 1 ∨ q = 1) (h' : p' = 1 ∨ q' = 1)
    (hd : ∀ i j, (i, j) ∈ seg (k + 1) 0 0 p q → (i, j) ∈ seg k x y p' q' → False) :
    (seg (k + 1) 0 0 p q ∪ seg k x y p' q').card = 2 * k + 1 := by
  rw [Finset.card_union_of_disjoint, card_seg _ _ _ _ _ h, card_seg _ _ _ _ _ h']
  · ring
  · rw [Finset.disjoint_left]
    rintro ⟨i, j⟩ h1 h2; exact hd i j h1 h2

lemma flat_eq (a b : ℤ) : flatRoots (a, b) = (if a = 0 ∨ a = 1 then 1 else 0) +
    (if b = 0 ∨ b = 1 then 1 else 0) + (if a + b = 0 ∨ a + b = 1 then 1 else 0) := by
  unfold flatRoots
  rw [Finset.card_filter, Fin.sum_univ_three]
  simp [A2]

lemma case0 (a b : ℤ) (k : ℕ) (ha : (a = 0 ∨ a = 1)) (hb : (b = 0 ∨ b = 1)) (hc : (a + b = 0 ∨ a + b = 1)) :
    L A2 (a, b) k =
    1 + flatRoots (a, b) * k + (if flatRoots (a, b) = 3 then 3 * k ^ 2 else 0) := by
  rw [L_A2, flat_eq]
  have hs : 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ (etaA2 k a b).1 = a + k ∧ (etaA2 k a b).2 = b + k := by
    have := eta_spec k a b
    omega
  rw [core k _ (hex k) _ (mem_hex k), card_hex]
  · simp [ha, hb, hc]; ring
  all_goals (clear ha hb hc; intros; (try beta_reduce at *); omega)

lemma case1 (a b : ℤ) (k : ℕ) (ha : (a = 0 ∨ a = 1)) (hb : (b = 0 ∨ b = 1)) (hc : ¬ (a + b = 0 ∨ a + b = 1)) :
    L A2 (a, b) k =
    1 + flatRoots (a, b) * k + (if flatRoots (a, b) = 3 then 3 * k ^ 2 else 0) := by
  rw [L_A2, flat_eq]
  have hs : (etaA2 k a b).1 = 1 + k ∧ (etaA2 k a b).2 = 1 + k := by
    have := eta_spec k a b
    omega
  rw [core k _ (seg (k + 1) 0 0 1 0 ∪ seg k 0 1 0 1)
    (fun i j => (0 ≤ i ∧ i ≤ k ∧ j = 0) ∨ (i = 0 ∧ 1 ≤ j ∧ j ≤ k)), two_seg]
  · simp [ha, hb, hc]; ring
  · simp
  · simp
  · intro i j; simp only [mem_seg]; rintro ⟨t, h⟩ ⟨s, h'⟩; omega
  · intro i j
    simp only [Finset.mem_union, mem_seg]
    constructor
    · rintro (⟨t, h⟩ | ⟨t, h⟩) <;> omega
    · rintro (h | h)
      · exact Or.inl ⟨i, by omega⟩
      · exact Or.inr ⟨j - 1, by omega⟩
  all_goals (clear ha hb hc; (try (intro i j hm; rcases hm with hm | hm)) <;> intros <;> (try beta_reduce at *) <;> omega)

lemma case2 (a b : ℤ) (k : ℕ) (ha : (a = 0 ∨ a = 1)) (hb : ¬ (b = 0 ∨ b = 1)) (hc : (a + b = 0 ∨ a + b = 1)) :
    L A2 (a, b) k =
    1 + flatRoots (a, b) * k + (if flatRoots (a, b) = 3 then 3 * k ^ 2 else 0) := by
  rw [L_A2, flat_eq]
  have hs : (etaA2 k a b).1 = 1 + 2 * k ∧ (etaA2 k a b).2 = -1 - k := by
    have := eta_spec k a b
    omega
  rw [core k _ (seg (k + 1) 0 0 1 1 ∪ seg k (k + 1) k 1 0)
    (fun i j => (0 ≤ i ∧ i ≤ k ∧ j = i) ∨ (j = k ∧ k + 1 ≤ i ∧ i ≤ 2 * k)), two_seg]
  · simp [ha, hb, hc]; ring
  · simp
  · simp
  · intro i j; simp only [mem_seg]; rintro ⟨t, h⟩ ⟨s, h'⟩; omega
  · intro i j
    simp only [Finset.mem_union, mem_seg]
    constructor
    · rintro (⟨t, h⟩ | ⟨t, h⟩) <;> omega
    · rintro (h | h)
      · exact Or.inl ⟨i, by omega⟩
      · exact Or.inr ⟨i - (k + 1), by omega⟩
  all_goals (clear ha hb hc; (try (intro i j hm; rcases hm with hm | hm)) <;> intros <;> (try beta_reduce at *) <;> omega)

lemma case3 (a b : ℤ) (k : ℕ) (ha : (a = 0 ∨ a = 1)) (hb : ¬ (b = 0 ∨ b = 1)) (hc : ¬ (a + b = 0 ∨ a + b = 1)) :
    L A2 (a, b) k =
    1 + flatRoots (a, b) * k + (if flatRoots (a, b) = 3 then 3 * k ^ 2 else 0) := by
  rw [L_A2, flat_eq]
  have hs := eta_spec k a b
  rw [core k _ (seg (k + 1) 0 0 1 0) (fun i j => 0 ≤ i ∧ i ≤ k ∧ j = 0), card_seg]
  · simp [ha, hb, hc]; ring
  · simp
  · intro i j
    simp only [mem_seg]
    constructor
    · rintro ⟨t, h⟩; omega
    · intro h; exact ⟨i, by omega⟩
  all_goals (intros; (try beta_reduce at *); omega)

lemma case4 (a b : ℤ) (k : ℕ) (ha : ¬ (a = 0 ∨ a = 1)) (hb : (b = 0 ∨ b = 1)) (hc : (a + b = 0 ∨ a + b = 1)) :
    L A2 (a, b) k =
    1 + flatRoots (a, b) * k + (if flatRoots (a, b) = 3 then 3 * k ^ 2 else 0) := by
  rw [L_A2, flat_eq]
  have hs : (etaA2 k a b).1 = -1 - k ∧ (etaA2 k a b).2 = 1 + 2 * k := by
    have := eta_spec k a b
    omega
  rw [core k _ (seg (k + 1) 0 0 1 1 ∪ seg k k (k + 1) 0 1)
    (fun i j => (0 ≤ i ∧ i ≤ k ∧ j = i) ∨ (i = k ∧ k + 1 ≤ j ∧ j ≤ 2 * k)), two_seg]
  · simp [ha, hb, hc]; ring
  · simp
  · simp
  · intro i j; simp only [mem_seg]; rintro ⟨t, h⟩ ⟨s, h'⟩; omega
  · intro i j
    simp only [Finset.mem_union, mem_seg]
    constructor
    · rintro (⟨t, h⟩ | ⟨t, h⟩) <;> omega
    · rintro (h | h)
      · exact Or.inl ⟨i, by omega⟩
      · exact Or.inr ⟨j - (k + 1), by omega⟩
  all_goals (clear ha hb hc; (try (intro i j hm; rcases hm with hm | hm)) <;> intros <;> (try beta_reduce at *) <;> omega)

lemma case5 (a b : ℤ) (k : ℕ) (ha : ¬ (a = 0 ∨ a = 1)) (hb : (b = 0 ∨ b = 1)) (hc : ¬ (a + b = 0 ∨ a + b = 1)) :
    L A2 (a, b) k =
    1 + flatRoots (a, b) * k + (if flatRoots (a, b) = 3 then 3 * k ^ 2 else 0) := by
  rw [L_A2, flat_eq]
  have hs := eta_spec k a b
  rw [core k _ (seg (k + 1) 0 0 0 1) (fun i j => 0 ≤ j ∧ j ≤ k ∧ i = 0), card_seg]
  · simp [ha, hb, hc]; ring
  · simp
  · intro i j
    simp only [mem_seg]
    constructor
    · rintro ⟨t, h⟩; omega
    · intro h; exact ⟨j, by omega⟩
  all_goals (intros; (try beta_reduce at *); omega)

lemma case6 (a b : ℤ) (k : ℕ) (ha : ¬ (a = 0 ∨ a = 1)) (hb : ¬ (b = 0 ∨ b = 1)) (hc : (a + b = 0 ∨ a + b = 1)) :
    L A2 (a, b) k =
    1 + flatRoots (a, b) * k + (if flatRoots (a, b) = 3 then 3 * k ^ 2 else 0) := by
  rw [L_A2, flat_eq]
  have hs := eta_spec k a b
  rw [core k _ (seg (k + 1) 0 0 1 1) (fun i j => 0 ≤ i ∧ i ≤ k ∧ j = i), card_seg]
  · simp [ha, hb, hc]; ring
  · simp
  · intro i j
    simp only [mem_seg]
    constructor
    · rintro ⟨t, h⟩; omega
    · intro h; exact ⟨i, by omega⟩
  all_goals (intros; (try beta_reduce at *); omega)

lemma case7 (a b : ℤ) (k : ℕ) (ha : ¬ (a = 0 ∨ a = 1)) (hb : ¬ (b = 0 ∨ b = 1)) (hc : ¬ (a + b = 0 ∨ a + b = 1)) :
    L A2 (a, b) k =
    1 + flatRoots (a, b) * k + (if flatRoots (a, b) = 3 then 3 * k ^ 2 else 0) := by
  rw [L_A2, flat_eq]
  have hs := eta_spec k a b
  rw [core k _ {(0, 0)} (fun i j => i = 0 ∧ j = 0)]
  · simp [ha, hb, hc]
  · intro i j; simp
  all_goals (intros; (try beta_reduce at *); omega)

lemma A2_formula (a b : ℤ) (k : ℕ) : L A2 (a, b) k =
    1 + flatRoots (a, b) * k + (if flatRoots (a, b) = 3 then 3 * k ^ 2 else 0) := by
  by_cases ha : a = 0 ∨ a = 1 <;> by_cases hb : b = 0 ∨ b = 1 <;>
    by_cases hc : a + b = 0 ∨ a + b = 1
  · exact case0 a b k ha hb hc
  · exact case1 a b k ha hb hc
  · exact case2 a b k ha hb hc
  · exact case3 a b k ha hb hc
  · exact case4 a b k ha hb hc
  · exact case5 a b k ha hb hc
  · exact case6 a b k ha hb hc
  · exact case7 a b k ha hb hc

lemma fires_A1 (k : ℕ) (μ μ' : ℤ) : Fires A1 k μ μ' ↔ μ' = μ + 2 ∧ -(k:ℤ) ≤ μ ∧ μ < k := by
  have h3 : Fires A1 k μ μ' ↔ ∃ _ : Unit, μ' = μ + 2 ∧
    -(k : ℤ) + 1 ≤ μ + 1 ∧ μ + 1 ≤ k := Iff.rfl
  rw [h3]; simp [Int.add_one_le_iff]

lemma isEta_A1 (k : ℕ) (a ν : ℤ) : IsEta A1 k a ν ↔ ν = if 0 ≤ a then a + k else a - k := by
  have h : IsEta A1 k a ν ↔ (2 : ℤ) • ν = (2 : ℤ) • a +
    (k : ℤ) • ∑ _i : Unit, (if 0 ≤ a then (1 : ℤ) else -1) • (2 : ℤ) := Iff.rfl
  rw [h]
  split_ifs <;> simp <;> omega

lemma A1_formula (a : ℤ) (k : ℕ) : L A1 a k = if a = 0 ∨ a = 1 then k + 1 else 1 := by
  have hs : {μ : ℤ | ∃ ν, IsEta A1 k a ν ∧ Stabilizes A1 k μ ν} =
      (if a = 0 ∨ a = 1 then (Finset.range (k + 1)).image (fun t : ℕ => a + k - 2 * (t:ℤ))
        else {if 0 ≤ a then a + k else a - k} : Finset ℤ) := by
    ext μ
    simp only [isEta_A1, exists_eq_left, Set.mem_ofPred_eq, Finset.mem_coe]
    set v : ℤ := if 0 ≤ a then a + k else a - k with hv
    have hst : ∀ ν', ¬ Fires A1 k v ν' := by
      intro ν' h; rw [fires_A1] at h; split_ifs at hv <;> omega
    have hmem : Stabilizes A1 k μ v ↔
        ∃ t : ℕ, μ = v - 2 * t ∧ (t = 0 ∨ (-(k:ℤ) ≤ μ ∧ v ≤ k + 1)) := by
      constructor
      · rintro ⟨h, -⟩
        induction h using ReflTransGen.head_induction_on with
        | refl => exact ⟨0, by simp, Or.inl rfl⟩
        | head hab _ ih =>
          obtain ⟨t, h1, h2⟩ := ih
          rw [fires_A1] at hab
          exact ⟨t + 1, by push_cast; omega, by omega⟩
      · rintro ⟨t, h1, h2⟩
        refine ⟨?_, hst⟩
        induction t generalizing μ with
        | zero => simp at h1; rw [h1]
        | succ t ih =>
          push_cast at h1
          refine ReflTransGen.head ((fires_A1 k μ (μ + 2)).2 ⟨rfl, by omega, by omega⟩)
            (ih (μ + 2) (by omega) (by omega))
    rw [hmem]
    split_ifs with h
    · simp only [Finset.mem_image, Finset.mem_range]
      have : v = a + k := by rw [hv, if_pos (by omega)]
      constructor
      · rintro ⟨t, h1, h2⟩; exact ⟨t, by omega, by omega⟩
      · rintro ⟨t, h1, h2⟩; exact ⟨t, by omega, by omega⟩
    · rw [Finset.mem_singleton]
      constructor
      · rintro ⟨t, h1, h2⟩; split_ifs at hv <;> omega
      · intro h1; exact ⟨0, by simpa using h1, Or.inl rfl⟩
  unfold L
  rw [hs, Set.ncard_coe_finset]
  split_ifs with h
  · rw [Finset.card_image_of_injective, Finset.card_range]
    intro x y hxy; simp only at hxy; omega
  · simp
  · simp

section sum
variable {Λ M : Type} [AddCommGroup Λ] [AddCommGroup M] (R : PositiveRoots Λ) (S : PositiveRoots M)

lemma fires_sum (k : ℕ) (μ μ' : Λ × M) : Fires (directSum R S) k μ μ' ↔
    (Fires R k μ.1 μ'.1 ∧ μ'.2 = μ.2) ∨ (Fires S k μ.2 μ'.2 ∧ μ'.1 = μ.1) := by
  constructor
  · rintro ⟨i | j, h, h1, h2⟩
    · left; subst h; exact ⟨⟨i, rfl, h1, h2⟩, by simp [directSum]⟩
    · right; subst h; exact ⟨⟨j, rfl, h1, h2⟩, by simp [directSum]⟩
  · rintro (⟨⟨i, h, h1, h2⟩, h3⟩ | ⟨⟨j, h, h1, h2⟩, h3⟩)
    · exact ⟨Sum.inl i, Prod.ext (by simpa [directSum] using h) (by simpa [directSum] using h3), h1, h2⟩
    · exact ⟨Sum.inr j, Prod.ext (by simpa [directSum] using h3) (by simpa [directSum] using h), h1, h2⟩

lemma stab_sum (k : ℕ) (μ ν : Λ × M) : Stabilizes (directSum R S) k μ ν ↔
    Stabilizes R k μ.1 ν.1 ∧ Stabilizes S k μ.2 ν.2 := by
  constructor
  · rintro ⟨h, hs⟩
    refine ⟨⟨?_, fun a ha => hs (a, ν.2) ((fires_sum R S k _ _).2 (Or.inl ⟨ha, rfl⟩))⟩,
      ⟨?_, fun a ha => hs (ν.1, a) ((fires_sum R S k _ _).2 (Or.inr ⟨ha, rfl⟩))⟩⟩
    · clear hs
      induction h with
      | refl => exact ReflTransGen.refl
      | tail _ hbc ih =>
        rcases (fires_sum R S k _ _).1 hbc with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ih.tail h1
        · rw [h2]; exact ih
    · clear hs
      induction h with
      | refl => exact ReflTransGen.refl
      | tail _ hbc ih =>
        rcases (fires_sum R S k _ _).1 hbc with ⟨_, h2⟩ | ⟨h1, _⟩
        · rw [h2]; exact ih
        · exact ih.tail h1
  · rintro ⟨⟨h1, s1⟩, ⟨h2, s2⟩⟩
    obtain ⟨a, b⟩ := μ
    obtain ⟨c, d⟩ := ν
    refine ⟨?_, fun a ha => ?_⟩
    · have e1 : ReflTransGen (Fires (directSum R S) k) (a, b) (c, b) :=
        h1.lift (fun x => (x, b)) (fun x y h => (fires_sum R S k _ _).2 (Or.inl ⟨h, rfl⟩))
      have e2 : ReflTransGen (Fires (directSum R S) k) (c, b) (c, d) :=
        h2.lift (fun x => (c, x)) (fun x y h => (fires_sum R S k _ _).2 (Or.inr ⟨h, rfl⟩))
      exact e1.trans e2
    · rcases (fires_sum R S k _ _).1 ha with ⟨h, _⟩ | ⟨h, _⟩
      · exact s1 _ h
      · exact s2 _ h

lemma eta_sum (k : ℕ) (lam ν : Λ × M) : IsEta (directSum R S) k lam ν ↔
    IsEta R k lam.1 ν.1 ∧ IsEta S k lam.2 ν.2 := by
  let _ := R.fin
  let _ := S.fin
  have h : IsEta (directSum R S) k lam ν ↔ (2 : ℤ) • ν = (2 : ℤ) • lam +
    (k : ℤ) • ∑ i : R.ι ⊕ S.ι, (if 0 ≤ (directSum R S).pair i lam then (1 : ℤ) else -1) •
      (directSum R S).root i := Iff.rfl
  rw [h, Fintype.sum_sum_type]
  simp only [IsEta, directSum, Sum.elim_inl, Sum.elim_inr, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_sum, Prod.snd_sum, smul_zero, Finset.sum_const_zero,
    add_zero, zero_add]
  exact Iff.rfl

lemma L_sum (k : ℕ) (x : Λ) (y : M) : L (directSum R S) (x, y) k = L R x k * L S y k := by
  unfold L
  rw [← Set.ncard_prod]
  congr 1
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_prod, eta_sum, stab_sum, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨a, h1, h3⟩, ⟨b, h2, h4⟩⟩
  · rintro ⟨⟨a, h1, h3⟩, ⟨b, h2, h4⟩⟩; exact ⟨a, b, ⟨h1, h2⟩, h3, h4⟩
end sum

theorem final :
    (∀ (lam : ℤ × ℤ) (k : ℕ), L A2 lam k =
      1 + flatRoots lam * k + (if flatRoots lam = 3 then 3 * k ^ 2 else 0)) ∧
    TruncatedPositivity A2 ∧
    (∀ (lam : ℤ) (k : ℕ), L A1 lam k = if lam = 0 ∨ lam = 1 then k + 1 else 1) ∧
    TruncatedPositivity A1 ∧
    (∀ (Λ M : Type) [AddCommGroup Λ] [AddCommGroup M] (R : PositiveRoots Λ) (S : PositiveRoots M),
      (∀ (x : Λ) (y : M) (k : ℕ), L (directSum R S) (x, y) k = L R x k * L S y k) ∧
      (TruncatedPositivity R → TruncatedPositivity S → TruncatedPositivity (directSum R S))) := by
  refine ⟨fun lam k => A2_formula lam.1 lam.2 k, ?_, A1_formula, ?_, ?_⟩
  · intro lam
    refine ⟨1 + Polynomial.C (flatRoots lam) * Polynomial.X +
      (if flatRoots lam = 3 then 3 * Polynomial.X ^ 2 else 0), fun k => ?_⟩
    rw [show L A2 lam k = _ from A2_formula lam.1 lam.2 k]
    split_ifs <;> simp
  · intro a
    refine ⟨if a = 0 ∨ a = 1 then Polynomial.X + 1 else 1, fun k => ?_⟩
    rw [A1_formula]
    split_ifs <;> simp
  · intro Λ M _ _ R S
    refine ⟨fun x y k => L_sum R S k x y, fun hR hS => ?_⟩
    rintro ⟨x, y⟩
    obtain ⟨p, hp⟩ := hR x
    obtain ⟨q, hq⟩ := hS y
    exact ⟨p * q, fun k => by rw [L_sum, hp, hq, Polynomial.eval_mul]⟩

end OMAProof.S_arxiv_1803_08472_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08472_c2.main := @OMAProof.S_arxiv_1803_08472_c2.final
