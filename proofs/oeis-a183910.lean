import OMAStatements.S_oeis_a183910
import Mathlib

/-!
# A183910: nondecreasing arrangements of n+2 numbers in 0..7, each the sum mod 8 of two others

Write N = n + 2. A nondecreasing arrangement s of N numbers in 0..7 is fixed by the numbers
α, β, γ, δ, ε, ζ, η of its entries 0, ..., 6 (the remaining N - (α + β + γ + δ + ε + ζ + η) entries are 7): s is the step
arrangement of these counts. Each number is the sum mod 8 of two others exactly when the
counts satisfy the condition `mc` below (for each present value v, one of the pairs u + w = v
mod 8 is available among the other entries). So a(n) is the number F(N) of count vectors of
sum N satisfying `mc`.

The validity of a count vector stabilizes once its zero count reaches 3 and
all other counts reach 2. Summing one coordinate with a constant tail gives a
geometric denominator. We retain its numerator as a list and check the finite
calculation in the kernel. Taking coefficients gives the recurrence.
-/

namespace OMA.P183910

open OMA.S_oeis_a183910 PowerSeries

open _root_ renaming and_congr_left' → andL
open Nat renaming sub_add_cancel → saC
open Finset renaming mem_coe → inCo, mem_filter → inFi, mem_range → inRa

/-- The value at position p of the step arrangement with the given counts. -/
def sv (α β γ δ ε ζ η p : ℕ) : ℕ :=
  if p < α then 0 else if p < α + β then 1 else if p < α + β + γ then 2 else if p < α + β + γ + δ then 3 else if p < α + β + γ + δ + ε then 4 else if p < α + β + γ + δ + ε + ζ then 5 else if p < α + β + γ + δ + ε + ζ + η then 6 else 7

lemma sv_spec (α β γ δ ε ζ η p : ℕ) :
    (p < α ∧ sv α β γ δ ε ζ η p = 0) ∨
    (α ≤ p ∧ p < α + β ∧ sv α β γ δ ε ζ η p = 1) ∨
    (α + β ≤ p ∧ p < α + β + γ ∧ sv α β γ δ ε ζ η p = 2) ∨
    (α + β + γ ≤ p ∧ p < α + β + γ + δ ∧ sv α β γ δ ε ζ η p = 3) ∨
    (α + β + γ + δ ≤ p ∧ p < α + β + γ + δ + ε ∧ sv α β γ δ ε ζ η p = 4) ∨
    (α + β + γ + δ + ε ≤ p ∧ p < α + β + γ + δ + ε + ζ ∧ sv α β γ δ ε ζ η p = 5) ∨
    (α + β + γ + δ + ε + ζ ≤ p ∧ p < α + β + γ + δ + ε + ζ + η ∧ sv α β γ δ ε ζ η p = 6) ∨
    (α + β + γ + δ + ε + ζ + η ≤ p ∧ sv α β γ δ ε ζ η p = 7) := by
  unfold sv
  split_ifs <;> omega

lemma sv0 (α β γ δ ε ζ η p : ℕ) (h : p < α) :
    sv α β γ δ ε ζ η p = 0 := by
  have := sv_spec α β γ δ ε ζ η p
  omega

lemma sv1 (α β γ δ ε ζ η p : ℕ) (h1 : α ≤ p) (h2 : p < α + β) :
    sv α β γ δ ε ζ η p = 1 := by
  have := sv_spec α β γ δ ε ζ η p
  omega

lemma sv2 (α β γ δ ε ζ η p : ℕ) (h1 : α + β ≤ p) (h2 : p < α + β + γ) :
    sv α β γ δ ε ζ η p = 2 := by
  have := sv_spec α β γ δ ε ζ η p
  omega

lemma sv3 (α β γ δ ε ζ η p : ℕ) (h1 : α + β + γ ≤ p) (h2 : p < α + β + γ + δ) :
    sv α β γ δ ε ζ η p = 3 := by
  have := sv_spec α β γ δ ε ζ η p
  omega

lemma sv4 (α β γ δ ε ζ η p : ℕ) (h1 : α + β + γ + δ ≤ p) (h2 : p < α + β + γ + δ + ε) :
    sv α β γ δ ε ζ η p = 4 := by
  have := sv_spec α β γ δ ε ζ η p
  omega

lemma sv5 (α β γ δ ε ζ η p : ℕ) (h1 : α + β + γ + δ + ε ≤ p) (h2 : p < α + β + γ + δ + ε + ζ) :
    sv α β γ δ ε ζ η p = 5 := by
  have := sv_spec α β γ δ ε ζ η p
  omega

lemma sv6 (α β γ δ ε ζ η p : ℕ) (h1 : α + β + γ + δ + ε + ζ ≤ p) (h2 : p < α + β + γ + δ + ε + ζ + η) :
    sv α β γ δ ε ζ η p = 6 := by
  have := sv_spec α β γ δ ε ζ η p
  omega

lemma sv7 (α β γ δ ε ζ η p : ℕ) (h1 : α + β + γ + δ + ε + ζ + η ≤ p) :
    sv α β γ δ ε ζ η p = 7 := by
  have := sv_spec α β γ δ ε ζ η p
  omega

/-- The step arrangement with the given counts. -/
def st (N α β γ δ ε ζ η : ℕ) : Fin N → Fin 8 := λ i ↦
  ⟨sv α β γ δ ε ζ η i.val, by
    have := sv_spec α β γ δ ε ζ η i.val
    omega⟩

lemma st_val (N α β γ δ ε ζ η : ℕ) (i : Fin N) :
    (st N α β γ δ ε ζ η i).val = sv α β γ δ ε ζ η i.val := rfl

/-- A present 0 is the sum mod 8 of two other entries. -/
def k0 (α β γ δ ε ζ η θ : ℕ) : Prop :=
  0 < α → (3 ≤ α ∨ (0 < β ∧ 0 < θ) ∨ (0 < γ ∧ 0 < η) ∨ (0 < δ ∧ 0 < ζ) ∨ 2 ≤ ε)

instance k0Dec (α β γ δ ε ζ η θ : ℕ) : Decidable (k0 α β γ δ ε ζ η θ) := by
  unfold k0
  infer_instance

/-- A present 1 is the sum mod 8 of two other entries. -/
def k1 (α β γ δ ε ζ η θ : ℕ) : Prop :=
  0 < β → ((2 ≤ β ∧ 0 < α) ∨ (0 < γ ∧ 0 < θ) ∨ (0 < δ ∧ 0 < η) ∨ (0 < ε ∧ 0 < ζ))

instance k1Dec (α β γ δ ε ζ η θ : ℕ) : Decidable (k1 α β γ δ ε ζ η θ) := by
  unfold k1
  infer_instance

/-- A present 2 is the sum mod 8 of two other entries. -/
def k2 (α β γ δ ε ζ η θ : ℕ) : Prop :=
  0 < γ → ((2 ≤ γ ∧ 0 < α) ∨ 2 ≤ β ∨ (0 < δ ∧ 0 < θ) ∨ (0 < ε ∧ 0 < η) ∨ 2 ≤ ζ)

instance k2Dec (α β γ δ ε ζ η θ : ℕ) : Decidable (k2 α β γ δ ε ζ η θ) := by
  unfold k2
  infer_instance

/-- A present 3 is the sum mod 8 of two other entries. -/
def k3 (α β γ δ ε ζ η θ : ℕ) : Prop :=
  0 < δ → ((2 ≤ δ ∧ 0 < α) ∨ (0 < β ∧ 0 < γ) ∨ (0 < ε ∧ 0 < θ) ∨ (0 < ζ ∧ 0 < η))

instance k3Dec (α β γ δ ε ζ η θ : ℕ) : Decidable (k3 α β γ δ ε ζ η θ) := by
  unfold k3
  infer_instance

/-- A present 4 is the sum mod 8 of two other entries. -/
def k4 (α β γ δ ε ζ η θ : ℕ) : Prop :=
  0 < ε → ((2 ≤ ε ∧ 0 < α) ∨ (0 < β ∧ 0 < δ) ∨ 2 ≤ γ ∨ (0 < ζ ∧ 0 < θ) ∨ 2 ≤ η)

instance k4Dec (α β γ δ ε ζ η θ : ℕ) : Decidable (k4 α β γ δ ε ζ η θ) := by
  unfold k4
  infer_instance

/-- A present 5 is the sum mod 8 of two other entries. -/
def k5 (α β γ δ ε ζ η θ : ℕ) : Prop :=
  0 < ζ → ((2 ≤ ζ ∧ 0 < α) ∨ (0 < β ∧ 0 < ε) ∨ (0 < γ ∧ 0 < δ) ∨ (0 < η ∧ 0 < θ))

instance k5Dec (α β γ δ ε ζ η θ : ℕ) : Decidable (k5 α β γ δ ε ζ η θ) := by
  unfold k5
  infer_instance

/-- A present 6 is the sum mod 8 of two other entries. -/
def k6 (α β γ δ ε ζ η θ : ℕ) : Prop :=
  0 < η → ((2 ≤ η ∧ 0 < α) ∨ (0 < β ∧ 0 < ζ) ∨ (0 < γ ∧ 0 < ε) ∨ 2 ≤ δ ∨ 2 ≤ θ)

instance k6Dec (α β γ δ ε ζ η θ : ℕ) : Decidable (k6 α β γ δ ε ζ η θ) := by
  unfold k6
  infer_instance

/-- A present 7 is the sum mod 8 of two other entries. -/
def k7 (α β γ δ ε ζ η θ : ℕ) : Prop :=
  0 < θ → ((2 ≤ θ ∧ 0 < α) ∨ (0 < β ∧ 0 < η) ∨ (0 < γ ∧ 0 < ζ) ∨ (0 < δ ∧ 0 < ε))

instance k7Dec (α β γ δ ε ζ η θ : ℕ) : Decidable (k7 α β γ δ ε ζ η θ) := by
  unfold k7
  infer_instance

/-- The condition on the counts of 0, ..., 7. -/
def mc (α β γ δ ε ζ η θ : ℕ) : Prop :=
  k0 α β γ δ ε ζ η θ ∧ k1 α β γ δ ε ζ η θ ∧ k2 α β γ δ ε ζ η θ ∧ k3 α β γ δ ε ζ η θ ∧ k4 α β γ δ ε ζ η θ ∧ k5 α β γ δ ε ζ η θ ∧ k6 α β γ δ ε ζ η θ ∧ k7 α β γ δ ε ζ η θ

instance mcDec (α β γ δ ε ζ η θ : ℕ) : Decidable (mc α β γ δ ε ζ η θ) := by
  unfold mc
  infer_instance

lemma card_lt (N m : ℕ) (hm : m ≤ N) :
    (Finset.univ.filter (λ j : Fin N => j.val < m)).card = m := by
  rw [← Finset.card_range m]
  apply Finset.card_bij (λ j _ ↦ j.val)
  · intro j hj
    simp only [inFi, Finset.mem_univ, true_and] at hj
    simpa using hj
  · intro j1 _ j2 _ h
    exact Fin.ext h
  · intro b hb
    simp only [inRa] at hb
    exact ⟨⟨b, by omega⟩, by simp [hb], rfl⟩

/-- The number of entries of s below v. -/
def cnt {N : ℕ} (s : Fin N → Fin 8) (v : ℕ) : ℕ :=
  (Finset.univ.filter (λ j : Fin N => (s j).val < v)).card

lemma mono_iff {N : ℕ} (s : Fin N → Fin 8) (hs : ∀ i j : Fin N, i ≤ j → s i ≤ s j) (v : ℕ)
    (i : Fin N) : (s i).val < v ↔ i.val < cnt s v := by
  unfold cnt
  have hi := i.is_lt
  constructor
  · intro h
    have hsub : Finset.univ.filter (λ j : Fin N => j.val < i.val + 1) ⊆
        Finset.univ.filter (λ j : Fin N => (s j).val < v) := by
      intro j hj
      simp only [inFi, Finset.mem_univ, true_and] at hj ⊢
      have := hs j i (by rw [Fin.le_iff_val_le_val]; omega)
      rw [Fin.le_iff_val_le_val] at this
      omega
    have := Finset.card_le_card hsub
    rw [card_lt N (i.val + 1) (by omega)] at this
    omega
  · intro h
    by_contra hc
    have hsub : Finset.univ.filter (λ j : Fin N => (s j).val < v) ⊆
        Finset.univ.filter (λ j : Fin N => j.val < i.val) := by
      intro j hj
      simp only [inFi, Finset.mem_univ, true_and] at hj ⊢
      by_contra hji
      have := hs i j (by rw [Fin.le_iff_val_le_val]; omega)
      rw [Fin.le_iff_val_le_val] at this
      omega
    have := Finset.card_le_card hsub
    rw [card_lt N i.val (by omega)] at this
    omega

lemma cnt_mono {N : ℕ} (s : Fin N → Fin 8) (v w : ℕ) (h : v ≤ w) : cnt s v ≤ cnt s w := by
  unfold cnt
  apply Finset.card_le_card
  intro j hj
  simp only [inFi, Finset.mem_univ, true_and] at hj ⊢
  omega

lemma cnt_le {N : ℕ} (s : Fin N → Fin 8) (v : ℕ) : cnt s v ≤ N := by
  unfold cnt
  have h := Finset.card_filter_le Finset.univ (λ j : Fin N => (s j).val < v)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- A nondecreasing arrangement is the step arrangement of its counts. -/
lemma st_eq {N : ℕ} (s : Fin N → Fin 8) (hs : ∀ i j : Fin N, i ≤ j → s i ≤ s j) :
    st N (cnt s 1) (cnt s 2 - cnt s 1) (cnt s 3 - cnt s 2) (cnt s 4 - cnt s 3) (cnt s 5 - cnt s 4) (cnt s 6 - cnt s 5) (cnt s 7 - cnt s 6) = s := by
  funext i
  have h1 := mono_iff s hs 1 i
  have h2 := mono_iff s hs 2 i
  have h3 := mono_iff s hs 3 i
  have h4 := mono_iff s hs 4 i
  have h5 := mono_iff s hs 5 i
  have h6 := mono_iff s hs 6 i
  have h7 := mono_iff s hs 7 i
  have m1 := cnt_mono s 1 2 (by norm_num)
  have m2 := cnt_mono s 2 3 (by norm_num)
  have m3 := cnt_mono s 3 4 (by norm_num)
  have m4 := cnt_mono s 4 5 (by norm_num)
  have m5 := cnt_mono s 5 6 (by norm_num)
  have m6 := cnt_mono s 6 7 (by norm_num)
  have hlt := (s i).is_lt
  apply Fin.ext
  rw [st_val]
  have := sv_spec (cnt s 1) (cnt s 2 - cnt s 1) (cnt s 3 - cnt s 2) (cnt s 4 - cnt s 3) (cnt s 5 - cnt s 4) (cnt s 6 - cnt s 5) (cnt s 7 - cnt s 6) i.val
  omega

lemma st_mono (N α β γ δ ε ζ η : ℕ) :
    ∀ i j : Fin N, i ≤ j → st N α β γ δ ε ζ η i ≤ st N α β γ δ ε ζ η j := by
  intro i j hij
  rw [Fin.le_iff_val_le_val] at hij ⊢
  rw [st_val, st_val]
  rcases sv_spec α β γ δ ε ζ η i.val with si | si | si | si | si | si | si | si <;>
  rcases sv_spec α β γ δ ε ζ η j.val with sj | sj | sj | sj | sj | sj | sj | sj <;>
  omega

lemma cnt_st_aux (N α β γ δ ε ζ η v t : ℕ) (ht : t ≤ N)
    (h : ∀ j : Fin N, (st N α β γ δ ε ζ η j).val < v ↔ j.val < t) :
    cnt (st N α β γ δ ε ζ η) v = t := by
  unfold cnt
  rw [Finset.filter_congr (λ j _ ↦ h j)]
  exact card_lt N t ht

lemma card_st (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N) :
    cnt (st N α β γ δ ε ζ η) 1 = α ∧
    cnt (st N α β γ δ ε ζ η) 2 = α + β ∧
    cnt (st N α β γ δ ε ζ η) 3 = α + β + γ ∧
    cnt (st N α β γ δ ε ζ η) 4 = α + β + γ + δ ∧
    cnt (st N α β γ δ ε ζ η) 5 = α + β + γ + δ + ε ∧
    cnt (st N α β γ δ ε ζ η) 6 = α + β + γ + δ + ε + ζ ∧
    cnt (st N α β γ δ ε ζ η) 7 = α + β + γ + δ + ε + ζ + η := by
  refine ⟨cnt_st_aux N α β γ δ ε ζ η 1 (α) (by omega) ?_,
    cnt_st_aux N α β γ δ ε ζ η 2 (α + β) (by omega) ?_,
    cnt_st_aux N α β γ δ ε ζ η 3 (α + β + γ) (by omega) ?_,
    cnt_st_aux N α β γ δ ε ζ η 4 (α + β + γ + δ) (by omega) ?_,
    cnt_st_aux N α β γ δ ε ζ η 5 (α + β + γ + δ + ε) (by omega) ?_,
    cnt_st_aux N α β γ δ ε ζ η 6 (α + β + γ + δ + ε + ζ) (by omega) ?_,
    cnt_st_aux N α β γ δ ε ζ η 7 (α + β + γ + δ + ε + ζ + η) (by omega) ?_⟩
  · intro j
    rw [st_val]
    have := sv_spec α β γ δ ε ζ η j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec α β γ δ ε ζ η j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec α β γ δ ε ζ η j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec α β γ δ ε ζ η j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec α β γ δ ε ζ η j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec α β γ δ ε ζ η j.val
    omega
  · intro j
    rw [st_val]
    have := sv_spec α β γ δ ε ζ η j.val
    omega

/-- Position i of the step arrangement is the sum mod 8 of two others. -/
abbrev Wit (N α β γ δ ε ζ η : ℕ) (i : Fin N) : Prop :=
  ∃ j k : Fin N, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
    ((st N α β γ δ ε ζ η i) : ℕ) =
      (((st N α β γ δ ε ζ η j) : ℕ) + ((st N α β γ δ ε ζ η k) : ℕ)) % 8

lemma P_at (N α β γ δ ε ζ η : ℕ)
    (h : ∀ i, Wit N α β γ δ ε ζ η i)
    (p : ℕ) (hp : p < N) :
    ∃ x y : ℕ, x < N ∧ y < N ∧ x ≠ p ∧ y ≠ p ∧ x ≠ y ∧
      sv α β γ δ ε ζ η p = (sv α β γ δ ε ζ η x + sv α β γ δ ε ζ η y) % 8 := by
  obtain ⟨j, k, hj, hk, hjk, he⟩ := h ⟨p, hp⟩
  exact ⟨j.val, k.val, j.is_lt, k.is_lt, λ e ↦ hj (Fin.ext e), λ e ↦ hk (Fin.ext e),
    λ e ↦ hjk (Fin.ext e), he⟩

set_option maxHeartbeats 1000000 in
lemma pm0 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N)
    (h : ∀ i, Wit N α β γ δ ε ζ η i)
    (hp : 0 < α) :
    3 ≤ α ∨ (0 < β ∧ 0 < N - (α + β + γ + δ + ε + ζ + η)) ∨ (0 < γ ∧ 0 < η) ∨ (0 < δ ∧ 0 < ζ) ∨ 2 ≤ ε := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N α β γ δ ε ζ η h (0) (by omega)
  have e1 := sv0 α β γ δ ε ζ η (0) (by omega)
  rcases sv_spec α β γ δ ε ζ η x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec α β γ δ ε ζ η y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm1 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N)
    (h : ∀ i, Wit N α β γ δ ε ζ η i)
    (hp : 0 < β) :
    (2 ≤ β ∧ 0 < α) ∨ (0 < γ ∧ 0 < N - (α + β + γ + δ + ε + ζ + η)) ∨ (0 < δ ∧ 0 < η) ∨ (0 < ε ∧ 0 < ζ) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N α β γ δ ε ζ η h (α) (by omega)
  have e1 := sv1 α β γ δ ε ζ η (α) (by omega) (by omega)
  rcases sv_spec α β γ δ ε ζ η x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec α β γ δ ε ζ η y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm2 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N)
    (h : ∀ i, Wit N α β γ δ ε ζ η i)
    (hp : 0 < γ) :
    (2 ≤ γ ∧ 0 < α) ∨ 2 ≤ β ∨ (0 < δ ∧ 0 < N - (α + β + γ + δ + ε + ζ + η)) ∨ (0 < ε ∧ 0 < η) ∨ 2 ≤ ζ := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N α β γ δ ε ζ η h (α + β) (by omega)
  have e1 := sv2 α β γ δ ε ζ η (α + β) (by omega) (by omega)
  rcases sv_spec α β γ δ ε ζ η x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec α β γ δ ε ζ η y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm3 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N)
    (h : ∀ i, Wit N α β γ δ ε ζ η i)
    (hp : 0 < δ) :
    (2 ≤ δ ∧ 0 < α) ∨ (0 < β ∧ 0 < γ) ∨ (0 < ε ∧ 0 < N - (α + β + γ + δ + ε + ζ + η)) ∨ (0 < ζ ∧ 0 < η) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N α β γ δ ε ζ η h (α + β + γ) (by omega)
  have e1 := sv3 α β γ δ ε ζ η (α + β + γ) (by omega) (by omega)
  rcases sv_spec α β γ δ ε ζ η x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec α β γ δ ε ζ η y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm4 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N)
    (h : ∀ i, Wit N α β γ δ ε ζ η i)
    (hp : 0 < ε) :
    (2 ≤ ε ∧ 0 < α) ∨ (0 < β ∧ 0 < δ) ∨ 2 ≤ γ ∨ (0 < ζ ∧ 0 < N - (α + β + γ + δ + ε + ζ + η)) ∨ 2 ≤ η := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N α β γ δ ε ζ η h (α + β + γ + δ) (by omega)
  have e1 := sv4 α β γ δ ε ζ η (α + β + γ + δ) (by omega) (by omega)
  rcases sv_spec α β γ δ ε ζ η x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec α β γ δ ε ζ η y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm5 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N)
    (h : ∀ i, Wit N α β γ δ ε ζ η i)
    (hp : 0 < ζ) :
    (2 ≤ ζ ∧ 0 < α) ∨ (0 < β ∧ 0 < ε) ∨ (0 < γ ∧ 0 < δ) ∨ (0 < η ∧ 0 < N - (α + β + γ + δ + ε + ζ + η)) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N α β γ δ ε ζ η h (α + β + γ + δ + ε) (by omega)
  have e1 := sv5 α β γ δ ε ζ η (α + β + γ + δ + ε) (by omega) (by omega)
  rcases sv_spec α β γ δ ε ζ η x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec α β γ δ ε ζ η y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm6 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N)
    (h : ∀ i, Wit N α β γ δ ε ζ η i)
    (hp : 0 < η) :
    (2 ≤ η ∧ 0 < α) ∨ (0 < β ∧ 0 < ζ) ∨ (0 < γ ∧ 0 < ε) ∨ 2 ≤ δ ∨ 2 ≤ N - (α + β + γ + δ + ε + ζ + η) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N α β γ δ ε ζ η h (α + β + γ + δ + ε + ζ) (by omega)
  have e1 := sv6 α β γ δ ε ζ η (α + β + γ + δ + ε + ζ) (by omega) (by omega)
  rcases sv_spec α β γ δ ε ζ η x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec α β γ δ ε ζ η y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

set_option maxHeartbeats 1000000 in
lemma pm7 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N)
    (h : ∀ i, Wit N α β γ δ ε ζ η i)
    (hp : 0 < N - (α + β + γ + δ + ε + ζ + η)) :
    (2 ≤ N - (α + β + γ + δ + ε + ζ + η) ∧ 0 < α) ∨ (0 < β ∧ 0 < η) ∨ (0 < γ ∧ 0 < ζ) ∨ (0 < δ ∧ 0 < ε) := by
  obtain ⟨x, y, hx, hy, hxp, hyp, hxy, he⟩ := P_at N α β γ δ ε ζ η h (α + β + γ + δ + ε + ζ + η) (by omega)
  have e1 := sv7 α β γ δ ε ζ η (α + β + γ + δ + ε + ζ + η) (by omega)
  rcases sv_spec α β γ δ ε ζ η x with sx | sx | sx | sx | sx | sx | sx | sx <;>
  rcases sv_spec α β γ δ ε ζ η y with sy | sy | sy | sy | sy | sy | sy | sy <;>
  omega

lemma P_imp_mc (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N)
    (h : ∀ i, Wit N α β γ δ ε ζ η i) :
    mc α β γ δ ε ζ η (N - (α + β + γ + δ + ε + ζ + η)) := by
  unfold mc k0 k1 k2 k3 k4 k5 k6 k7
  exact ⟨λ hp ↦ pm0 N α β γ δ ε ζ η hle h hp,
    λ hp ↦ pm1 N α β γ δ ε ζ η hle h hp,
    λ hp ↦ pm2 N α β γ δ ε ζ η hle h hp,
    λ hp ↦ pm3 N α β γ δ ε ζ η hle h hp,
    λ hp ↦ pm4 N α β γ δ ε ζ η hle h hp,
    λ hp ↦ pm5 N α β γ δ ε ζ η hle h hp,
    λ hp ↦ pm6 N α β γ δ ε ζ η hle h hp,
    λ hp ↦ pm7 N α β γ δ ε ζ η hle h hp⟩

lemma wit {N α β γ δ ε ζ η : ℕ} {i : Fin N} (p q : ℕ)
    (h : p < N ∧ q < N ∧ p ≠ i.val ∧ q ≠ i.val ∧ p ≠ q ∧
      sv α β γ δ ε ζ η i.val = (sv α β γ δ ε ζ η p + sv α β γ δ ε ζ η q) % 8 := by
      refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
      simp (disch := omega) only [sv, if_pos, if_neg] <;> decide) :
    Wit N α β γ δ ε ζ η i := by
  obtain ⟨hp,hq,hpi,hqi,hpq,hv⟩ := h
  exact ⟨⟨p,hp⟩, ⟨q,hq⟩, λ e ↦ hpi (congrArg Fin.val e),
    λ e ↦ hqi (congrArg Fin.val e), λ e ↦ hpq (congrArg Fin.val e), hv⟩

set_option maxHeartbeats 2500000 in
lemma blk0 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N) (i : Fin N)
    (b1 : i.val < α)
    (hk : 3 ≤ α ∨ (0 < β ∧ 0 < N - (α + β + γ + δ + ε + ζ + η)) ∨ (0 < γ ∧ 0 < η) ∨ (0 < δ ∧ 0 < ζ) ∨ 2 ≤ ε) :
    Wit N α β γ δ ε ζ η i := by
  have hi := i.is_lt
  rcases hk with h | h | h | h | h
  · rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ 2 ≤ i.val) with h0 | h0 | h0
    · exact wit (1) (2)
    · exact wit (0) (2)
    · exact wit (0) (1)
  · exact wit (α) (α + β + γ + δ + ε + ζ + η)
  · exact wit (α + β) (α + β + γ + δ + ε + ζ)
  · exact wit (α + β + γ) (α + β + γ + δ + ε)
  · exact wit (α + β + γ + δ) (α + β + γ + δ + 1)

set_option maxHeartbeats 2500000 in
lemma blk1 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N) (i : Fin N)
    (b0 : α ≤ i.val) (b1 : i.val < α + β)
    (hk : (2 ≤ β ∧ 0 < α) ∨ (0 < γ ∧ 0 < N - (α + β + γ + δ + ε + ζ + η)) ∨ (0 < δ ∧ 0 < η) ∨ (0 < ε ∧ 0 < ζ)) :
    Wit N α β γ δ ε ζ η i := by
  have hi := i.is_lt
  rcases hk with h | h | h | h
  · rcases (by omega : i.val = α ∨ α < i.val) with h0 | h0
    · exact wit (0) (α + 1)
    · exact wit (0) (α)
  · exact wit (α + β) (α + β + γ + δ + ε + ζ + η)
  · exact wit (α + β + γ) (α + β + γ + δ + ε + ζ)
  · exact wit (α + β + γ + δ) (α + β + γ + δ + ε)

set_option maxHeartbeats 2500000 in
lemma blk2 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N) (i : Fin N)
    (b0 : α + β ≤ i.val) (b1 : i.val < α + β + γ)
    (hk : (2 ≤ γ ∧ 0 < α) ∨ 2 ≤ β ∨ (0 < δ ∧ 0 < N - (α + β + γ + δ + ε + ζ + η)) ∨ (0 < ε ∧ 0 < η) ∨ 2 ≤ ζ) :
    Wit N α β γ δ ε ζ η i := by
  have hi := i.is_lt
  rcases hk with h | h | h | h | h
  · rcases (by omega : i.val = α + β ∨ α + β < i.val) with h0 | h0
    · exact wit (0) (α + β + 1)
    · exact wit (0) (α + β)
  · exact wit (α) (α + 1)
  · exact wit (α + β + γ) (α + β + γ + δ + ε + ζ + η)
  · exact wit (α + β + γ + δ) (α + β + γ + δ + ε + ζ)
  · exact wit (α + β + γ + δ + ε) (α + β + γ + δ + ε + 1)

set_option maxHeartbeats 2500000 in
lemma blk3 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N) (i : Fin N)
    (b0 : α + β + γ ≤ i.val) (b1 : i.val < α + β + γ + δ)
    (hk : (2 ≤ δ ∧ 0 < α) ∨ (0 < β ∧ 0 < γ) ∨ (0 < ε ∧ 0 < N - (α + β + γ + δ + ε + ζ + η)) ∨ (0 < ζ ∧ 0 < η)) :
    Wit N α β γ δ ε ζ η i := by
  have hi := i.is_lt
  rcases hk with h | h | h | h
  · rcases (by omega : i.val = α + β + γ ∨ α + β + γ < i.val) with h0 | h0
    · exact wit (0) (α + β + γ + 1)
    · exact wit (0) (α + β + γ)
  · exact wit (α) (α + β)
  · exact wit (α + β + γ + δ) (α + β + γ + δ + ε + ζ + η)
  · exact wit (α + β + γ + δ + ε) (α + β + γ + δ + ε + ζ)

set_option maxHeartbeats 2500000 in
lemma blk4 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N) (i : Fin N)
    (b0 : α + β + γ + δ ≤ i.val) (b1 : i.val < α + β + γ + δ + ε)
    (hk : (2 ≤ ε ∧ 0 < α) ∨ (0 < β ∧ 0 < δ) ∨ 2 ≤ γ ∨ (0 < ζ ∧ 0 < N - (α + β + γ + δ + ε + ζ + η)) ∨ 2 ≤ η) :
    Wit N α β γ δ ε ζ η i := by
  have hi := i.is_lt
  rcases hk with h | h | h | h | h
  · rcases (by omega : i.val = α + β + γ + δ ∨ α + β + γ + δ < i.val) with h0 | h0
    · exact wit (0) (α + β + γ + δ + 1)
    · exact wit (0) (α + β + γ + δ)
  · exact wit (α) (α + β + γ)
  · exact wit (α + β) (α + β + 1)
  · exact wit (α + β + γ + δ + ε) (α + β + γ + δ + ε + ζ + η)
  · exact wit (α + β + γ + δ + ε + ζ) (α + β + γ + δ + ε + ζ + 1)

set_option maxHeartbeats 2500000 in
lemma blk5 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N) (i : Fin N)
    (b0 : α + β + γ + δ + ε ≤ i.val) (b1 : i.val < α + β + γ + δ + ε + ζ)
    (hk : (2 ≤ ζ ∧ 0 < α) ∨ (0 < β ∧ 0 < ε) ∨ (0 < γ ∧ 0 < δ) ∨ (0 < η ∧ 0 < N - (α + β + γ + δ + ε + ζ + η))) :
    Wit N α β γ δ ε ζ η i := by
  have hi := i.is_lt
  rcases hk with h | h | h | h
  · rcases (by omega : i.val = α + β + γ + δ + ε ∨ α + β + γ + δ + ε < i.val) with h0 | h0
    · exact wit (0) (α + β + γ + δ + ε + 1)
    · exact wit (0) (α + β + γ + δ + ε)
  · exact wit (α) (α + β + γ + δ)
  · exact wit (α + β) (α + β + γ)
  · exact wit (α + β + γ + δ + ε + ζ) (α + β + γ + δ + ε + ζ + η)

set_option maxHeartbeats 2500000 in
lemma blk6 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N) (i : Fin N)
    (b0 : α + β + γ + δ + ε + ζ ≤ i.val) (b1 : i.val < α + β + γ + δ + ε + ζ + η)
    (hk : (2 ≤ η ∧ 0 < α) ∨ (0 < β ∧ 0 < ζ) ∨ (0 < γ ∧ 0 < ε) ∨ 2 ≤ δ ∨ 2 ≤ N - (α + β + γ + δ + ε + ζ + η)) :
    Wit N α β γ δ ε ζ η i := by
  have hi := i.is_lt
  rcases hk with h | h | h | h | h
  · rcases (by omega : i.val = α + β + γ + δ + ε + ζ ∨ α + β + γ + δ + ε + ζ < i.val) with h0 | h0
    · exact wit (0) (α + β + γ + δ + ε + ζ + 1)
    · exact wit (0) (α + β + γ + δ + ε + ζ)
  · exact wit (α) (α + β + γ + δ + ε)
  · exact wit (α + β) (α + β + γ + δ)
  · exact wit (α + β + γ) (α + β + γ + 1)
  · exact wit (α + β + γ + δ + ε + ζ + η) (α + β + γ + δ + ε + ζ + η + 1)

set_option maxHeartbeats 2500000 in
lemma blk7 (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N) (i : Fin N)
    (b0 : α + β + γ + δ + ε + ζ + η ≤ i.val)
    (hk : (2 ≤ N - (α + β + γ + δ + ε + ζ + η) ∧ 0 < α) ∨ (0 < β ∧ 0 < η) ∨ (0 < γ ∧ 0 < ζ) ∨ (0 < δ ∧ 0 < ε)) :
    Wit N α β γ δ ε ζ η i := by
  have hi := i.is_lt
  rcases hk with h | h | h | h
  · rcases (by omega : i.val = α + β + γ + δ + ε + ζ + η ∨ α + β + γ + δ + ε + ζ + η < i.val) with h0 | h0
    · exact wit (0) (α + β + γ + δ + ε + ζ + η + 1)
    · exact wit (0) (α + β + γ + δ + ε + ζ + η)
  · exact wit (α) (α + β + γ + δ + ε + ζ)
  · exact wit (α + β) (α + β + γ + δ + ε)
  · exact wit (α + β + γ) (α + β + γ + δ)

lemma mc_imp_P (N α β γ δ ε ζ η : ℕ) (hle : α + β + γ + δ + ε + ζ + η ≤ N)
    (hc : mc α β γ δ ε ζ η (N - (α + β + γ + δ + ε + ζ + η))) : ∀ i : Fin N, Wit N α β γ δ ε ζ η i := by
  intro i
  have hi := i.is_lt
  unfold mc k0 k1 k2 k3 k4 k5 k6 k7 at hc
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7⟩ := hc
  by_cases h1 : i.val < α
  · exact blk0 N α β γ δ ε ζ η hle i h1 (q0 (by omega))
  · by_cases h2 : i.val < α + β
    · exact blk1 N α β γ δ ε ζ η hle i (by omega) h2 (q1 (by omega))
    · by_cases h3 : i.val < α + β + γ
      · exact blk2 N α β γ δ ε ζ η hle i (by omega) h3 (q2 (by omega))
      · by_cases h4 : i.val < α + β + γ + δ
        · exact blk3 N α β γ δ ε ζ η hle i (by omega) h4 (q3 (by omega))
        · by_cases h5 : i.val < α + β + γ + δ + ε
          · exact blk4 N α β γ δ ε ζ η hle i (by omega) h5 (q4 (by omega))
          · by_cases h6 : i.val < α + β + γ + δ + ε + ζ
            · exact blk5 N α β γ δ ε ζ η hle i (by omega) h6 (q5 (by omega))
            · by_cases h7 : i.val < α + β + γ + δ + ε + ζ + η
              · exact blk6 N α β γ δ ε ζ η hle i (by omega) h7 (q6 (by omega))
              · exact blk7 N α β γ δ ε ζ η hle i (by omega) (q7 (by omega))

section counting

variable (R : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
  [∀ x0 x1 x2 x3 x4 x5 x6 x7, Decidable (R x0 x1 x2 x3 x4 x5 x6 x7)]

/-- The count vectors of sum N satisfying R (the last count is N minus the others). -/
def V (N : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1) ×ˢ
    Finset.range (N + 1)).filter
    (λ c ↦ c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2.1 + c.2.2.2.2.2.2 ≤ N ∧
      R c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2 (N - (c.1 + c.2.1 + c.2.2.1 + c.2.2.2.1 + c.2.2.2.2.1 + c.2.2.2.2.2.1 + c.2.2.2.2.2.2)))

lemma mem_V (N α β γ δ ε ζ η : ℕ) :
    (α, β, γ, δ, ε, ζ, η) ∈ V R N ↔
      α + β + γ + δ + ε + ζ + η ≤ N ∧ R α β γ δ ε ζ η (N - (α + β + γ + δ + ε + ζ + η)) := by
  simp only [V, inFi, Finset.mem_product, inRa]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h1, h2⟩

/-- The same count vectors, listed without waste: each count runs only up to what is left. -/
def W (N : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  Finset.filter
    (λ x : (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
      R x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2
        (N - (x.1 + x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2.1 + x.2.2.2.2.2.1 + x.2.2.2.2.2.2)))
    (Finset.sigma (Finset.range (N + 1)) λ α ↦
      Finset.sigma (Finset.range (N - (α) + 1)) λ β ↦
      Finset.sigma (Finset.range (N - (α + β) + 1)) λ γ ↦
      Finset.sigma (Finset.range (N - (α + β + γ) + 1)) λ δ ↦
      Finset.sigma (Finset.range (N - (α + β + γ + δ) + 1)) λ ε ↦
      Finset.sigma (Finset.range (N - (α + β + γ + δ + ε) + 1)) λ ζ ↦
      Finset.range (N - (α + β + γ + δ + ε + ζ) + 1) :
      Finset (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ))

lemma mem_W (N α β γ δ ε ζ η : ℕ) :
    (⟨α, β, γ, δ, ε, ζ, η⟩ : Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ W R N ↔
      α + β + γ + δ + ε + ζ + η ≤ N ∧ R α β γ δ ε ζ η (N - (α + β + γ + δ + ε + ζ + η)) := by
  simp only [W, inFi, Finset.mem_sigma, inRa]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨by omega, h⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2⟩

lemma card_V_W (N : ℕ) : (V R N).card = (W R N).card := by
  refine Finset.card_nbij' (s := V R N) (t := W R N)
    (λ c : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      (⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2⟩ : Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ))
    (λ x : (Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ) =>
      ((x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) ?_ ?_ ?_ ?_
  · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
    rw [inCo, mem_V] at h
    exact (mem_W R N α β γ δ ε ζ η).2 h
  · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ h
    rw [inCo, mem_W] at h
    exact (mem_V R N α β γ δ ε ζ η).2 h
  · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ _
    rfl
  · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ _
    rfl

end counting

lemma a_eq (n : ℕ) : a n = (V mc (n + 2)).card := by
  unfold a
  apply Finset.card_nbij'
    (λ s ↦ (cnt s 1, cnt s 2 - cnt s 1, cnt s 3 - cnt s 2, cnt s 4 - cnt s 3, cnt s 5 - cnt s 4, cnt s 6 - cnt s 5, cnt s 7 - cnt s 6))
    (λ c ↦ st (n + 2) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2)
  · intro s hs
    simp only [inCo, inFi, Finset.mem_univ, true_and] at hs
    obtain ⟨hm, hP⟩ := hs
    have he := st_eq s hm
    have m1 := cnt_mono s 1 2 (by norm_num)
    have m2 := cnt_mono s 2 3 (by norm_num)
    have m3 := cnt_mono s 3 4 (by norm_num)
    have m4 := cnt_mono s 4 5 (by norm_num)
    have m5 := cnt_mono s 5 6 (by norm_num)
    have m6 := cnt_mono s 6 7 (by norm_num)
    have mtop := cnt_le s 7
    have hle : cnt s 1 + (cnt s 2 - cnt s 1) + (cnt s 3 - cnt s 2) + (cnt s 4 - cnt s 3) + (cnt s 5 - cnt s 4) + (cnt s 6 - cnt s 5) + (cnt s 7 - cnt s 6) ≤
        n + 2 := by omega
    refine (mem_V mc (n + 2) (cnt s 1) (cnt s 2 - cnt s 1) (cnt s 3 - cnt s 2) (cnt s 4 - cnt s 3) (cnt s 5 - cnt s 4) (cnt s 6 - cnt s 5) (cnt s 7 - cnt s 6)).2 ⟨hle, ?_⟩
    apply P_imp_mc (n + 2) _ _ _ _ _ _ _ hle
    unfold Wit
    rw [he]
    exact hP
  · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ hc
    rw [inCo, mem_V] at hc
    simp only [inCo, inFi, Finset.mem_univ, true_and]
    exact ⟨st_mono _ _ _ _ _ _ _ _, mc_imp_P _ _ _ _ _ _ _ _ hc.1 hc.2⟩
  · intro s hs
    simp only [inCo, inFi, Finset.mem_univ, true_and] at hs
    exact st_eq s hs.1
  · rintro ⟨α, β, γ, δ, ε, ζ, η⟩ hc
    rw [inCo, mem_V] at hc
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := card_st (n + 2) α β γ δ ε ζ η hc.1
    show (cnt (st (n + 2) α β γ δ ε ζ η) 1,
      cnt (st (n + 2) α β γ δ ε ζ η) 2 - cnt (st (n + 2) α β γ δ ε ζ η) 1,
      cnt (st (n + 2) α β γ δ ε ζ η) 3 - cnt (st (n + 2) α β γ δ ε ζ η) 2,
      cnt (st (n + 2) α β γ δ ε ζ η) 4 - cnt (st (n + 2) α β γ δ ε ζ η) 3,
      cnt (st (n + 2) α β γ δ ε ζ η) 5 - cnt (st (n + 2) α β γ δ ε ζ η) 4,
      cnt (st (n + 2) α β γ δ ε ζ η) 6 - cnt (st (n + 2) α β γ δ ε ζ η) 5,
      cnt (st (n + 2) α β γ δ ε ζ η) 7 - cnt (st (n + 2) α β γ δ ε ζ η) 6) =
      (α, β, γ, δ, ε, ζ, η)
    rw [h1, h2, h3, h4, h5, h6, h7]
    have e1 : α + β - (α) = β := by omega
    have e2 : α + β + γ - (α + β) = γ := by omega
    have e3 : α + β + γ + δ - (α + β + γ) = δ := by omega
    have e4 : α + β + γ + δ + ε - (α + β + γ + δ) = ε := by omega
    have e5 : α + β + γ + δ + ε + ζ - (α + β + γ + δ + ε) = ζ := by omega
    have e6 : α + β + γ + δ + ε + ζ + η - (α + β + γ + δ + ε + ζ) = η := by omega
    rw [e1, e2, e3, e4, e5, e6]


/-- Sum over the possible sizes of one more part, passing the remaining size inwards. -/
def slice (f : ℕ → ℕ → ℕ) (n : ℕ) := ∑ i ∈ Finset.range (n+1), f i (n-i)

def atom (t n : ℕ) := if n = 0 then t else 0

lemma slice_atom (f : ℕ → ℕ) : slice (fun i => atom (f i)) = f := by
  funext n
  unfold slice atom
  rw [Finset.sum_eq_single n]
  · simp
  · intro j hj h
    rw [inRa] at hj
    exact if_neg (by omega)
  · simp

noncomputable def series (f : ℕ → ℕ) := PowerSeries.mk fun i => (f i : ℤ)

lemma series_slice (f : ℕ → ℕ → ℕ) :
    series (slice f) = series (f 0) + X * series (slice (fun i => f (i+1))) := by
  ext (_ | n)
  · simp [series, slice]
  rw [map_add, coeff_succ_X_mul]
  simp only [series, coeff_mk, slice]
  rw [Finset.sum_range_succ']
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.cast_add, add_comm]

lemma series_atom (t : ℕ) : series (atom t) = C (t : ℤ) := by
  ext n
  rw [series, coeff_mk, coeff_C]
  by_cases e : n = 0 <;> simp [atom,e]

/- Coefficients of the numerator in increasing degree.
   Raising a threshold by one transforms A and B into (1-X)A + XB. -/
def mix (d : Int) : List Int → List Int → List Int
  | [], b => d :: b
  | x :: xs, [] => (x+d) :: mix (-x) xs []
  | x :: xs, y :: ys => (x+d) :: mix (y-x) xs ys

def trim : Nat → (Nat → List Int) → List Int
  | 0, f => f 0
  | k+1, f => mix 0 (f 0) (trim k (fun i => f (i+1)))

noncomputable def val : List ℤ → PowerSeries ℤ
  | [] => 0
  | a :: l => C a + X * val l

lemma val_mix (d : ℤ) (a b : List ℤ) :
    val (mix d a b) = C d + (1-X) * val a + X * val b := by
  induction a generalizing d b with
  | nil => simp [mix, val]
  | cons x xs ih =>
    cases b <;> simp only [mix, val, ih, map_add, map_sub, map_neg] <;> ring

lemma collapse (k t : ℕ) (f : ℕ → ℕ → ℕ) (p : ℕ → List ℤ)
    (stable : ∀ i, k ≤ i → f (i+1) = f i)
    (eval : ∀ i, series (f i) * (1-X)^t = val (p i)) :
    series (slice f) * (1-X)^(t+1) = val (trim k p) := by
  induction k generalizing f p with
  | zero =>
    have e := series_slice f
    rw [show (fun i => f (i+1)) = f from funext fun i => stable i (Nat.zero_le i)] at e
    rw [trim, ← eval, pow_succ]
    linear_combination (1-X)^t * e
  | succ k ih =>
    have e := ih (fun i => f (i+1)) (fun i => p (i+1))
      (fun i hi => stable (i+1) (by omega)) (fun i => eval (i+1))
    rw [trim, val_mix, ← e, ← eval, series_slice, pow_succ, map_zero]
    ring

def tailPoly (α β : ℕ) :=
  trim 2 fun γ => trim 2 fun δ => trim 2 fun ε => trim 2 fun ζ => trim 2 fun η => trim 2 fun θ => [if mc α β γ δ ε ζ η θ then 1 else 0]

def total := trim 3 fun α => trim 2 fun β => tailPoly α β

lemma tailPoly00 : tailPoly 0 0 = [1, -6, 15, -20, 17, -10, 19, -25, 11, -1, 0, 0, 0] := by decide +kernel

lemma tailPoly01 : tailPoly 0 1 = [0, 0, 0, 0, 8, 2, -26, 22, -5, 0, 0, 0, 0] := by decide +kernel

lemma tailPoly02 : tailPoly 0 2 = [0, 0, 0, 0, 15, -20, -2, 12, -4, 0, 0, 0, 0] := by decide +kernel

lemma tailPoly10 : tailPoly 1 0 = [0, 0, 1, -5, 21, -37, 71, -115, 96, -35, 4, 0, 0] := by decide +kernel

lemma tailPoly11 : tailPoly 1 1 = [0, 0, 0, 1, 11, 1, -58, 79, -40, 7, 0, 0, 0] := by decide +kernel

lemma tailPoly12 : tailPoly 1 2 = [0, 0, 2, -1, 21, -54, 40, 3, -14, 4, 0, 0, 0] := by decide +kernel

lemma tailPoly20 : tailPoly 2 0 = [0, 0, 1, -5, 21, -37, 71, -115, 96, -35, 4, 0, 0] := by decide +kernel

lemma tailPoly21 : tailPoly 2 1 = [0, 0, 0, 1, 11, 1, -58, 79, -40, 7, 0, 0, 0] := by decide +kernel

lemma tailPoly22 : tailPoly 2 2 = [0, 0, 2, -1, 21, -54, 40, 3, -14, 4, 0, 0, 0] := by decide +kernel

lemma tailPoly30 : tailPoly 3 0 = [1, -6, 21, -45, 71, -68, 55, -69, 65, -28, 4, 0, 0] := by decide +kernel

lemma tailPoly31 : tailPoly 3 1 = [0, 0, 0, 2, 10, -5, -44, 68, -37, 7, 0, 0, 0] := by decide +kernel

lemma tailPoly32 : tailPoly 3 2 = [1, -5, 16, -23, 34, -47, 28, 7, -14, 4, 0, 0, 0] := by decide +kernel

lemma evalTotal : total = [1, -8, 28, -54, 59, 0, -57, 94, -230, 302, -129, -44, 49, -10, 0, 0, 0, 0] := by
  simp only [total, trim, Nat.reduceAdd, tailPoly00, tailPoly01, tailPoly02, tailPoly10, tailPoly11, tailPoly12, tailPoly20, tailPoly21, tailPoly22, tailPoly30, tailPoly31, tailPoly32]
  decide +kernel

def counts :=
  slice fun α => slice fun β => slice fun γ => slice fun δ => slice fun ε => slice fun ζ => slice fun η => slice fun θ => atom (if mc α β γ δ ε ζ η θ then 1 else 0)

lemma card_counts (N : ℕ) : (W mc N).card = counts N := by
  unfold counts
  simp only [slice_atom]
  simp only [W, Finset.card_filter, Finset.sum_sigma, slice, Nat.sub_sub]

set_option maxHeartbeats 1400000 in
lemma numerator : series counts * (1-X)^8 = val total := by
  unfold counts total tailPoly
  refine collapse 3 7 _ _ ?_ ?_
  · intro i h
    have u : 0 < i+1 ↔ 0 < i := by omega
    have w : 3 ≤ i+1 ↔ 3 ≤ i := by omega
    iterate 7 (apply congrArg slice; funext b)
    refine congrArg atom (ite_cond_congr (propext ?_))
    simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, u, w]
  intro α
  refine collapse 2 6 _ _ ?_ ?_
  · intro i h
    have u : 0 < i+1 ↔ 0 < i := by omega
    have w : 2 ≤ i+1 ↔ 2 ≤ i := by omega
    iterate 6 (apply congrArg slice; funext b)
    refine congrArg atom (ite_cond_congr (propext ?_))
    simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, u, w]
  intro β
  refine collapse 2 5 _ _ ?_ ?_
  · intro i h
    have u : 0 < i+1 ↔ 0 < i := by omega
    have w : 2 ≤ i+1 ↔ 2 ≤ i := by omega
    iterate 5 (apply congrArg slice; funext b)
    refine congrArg atom (ite_cond_congr (propext ?_))
    simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, u, w]
  intro γ
  refine collapse 2 4 _ _ ?_ ?_
  · intro i h
    have u : 0 < i+1 ↔ 0 < i := by omega
    have w : 2 ≤ i+1 ↔ 2 ≤ i := by omega
    iterate 4 (apply congrArg slice; funext b)
    refine congrArg atom (ite_cond_congr (propext ?_))
    simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, u, w]
  intro δ
  refine collapse 2 3 _ _ ?_ ?_
  · intro i h
    have u : 0 < i+1 ↔ 0 < i := by omega
    have w : 2 ≤ i+1 ↔ 2 ≤ i := by omega
    iterate 3 (apply congrArg slice; funext b)
    refine congrArg atom (ite_cond_congr (propext ?_))
    simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, u, w]
  intro ε
  refine collapse 2 2 _ _ ?_ ?_
  · intro i h
    have u : 0 < i+1 ↔ 0 < i := by omega
    have w : 2 ≤ i+1 ↔ 2 ≤ i := by omega
    iterate 2 (apply congrArg slice; funext b)
    refine congrArg atom (ite_cond_congr (propext ?_))
    simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, u, w]
  intro ζ
  refine collapse 2 1 _ _ ?_ ?_
  · intro i h
    have u : 0 < i+1 ↔ 0 < i := by omega
    have w : 2 ≤ i+1 ↔ 2 ≤ i := by omega
    iterate 1 (apply congrArg slice; funext b)
    refine congrArg atom (ite_cond_congr (propext ?_))
    simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, u, w]
  intro η
  refine collapse 2 0 _ _ ?_ ?_
  · intro i h
    have u : 0 < i+1 ↔ 0 < i := by omega
    have w : 2 ≤ i+1 ↔ 2 ≤ i := by omega
    refine congrArg atom (ite_cond_congr (propext ?_))
    simp only [mc, k0, k1, k2, k3, k4, k5, k6, k7, u, w]
  intro θ
  rw [pow_zero, mul_one, series_atom]
  split <;> simp [val]

lemma initial_shift : series counts = 1 + X * (X * series a) := by
  ext n
  rw [map_add, coeff_one]
  rcases n with _ | _ | n
  · rw [coeff_zero_X_mul, add_zero, if_pos rfl, series, coeff_mk]
    exact_mod_cast (show counts 0 = 1 by decide +kernel)
  · rw [coeff_succ_X_mul, coeff_zero_X_mul, add_zero, if_neg (by decide), series, coeff_mk]
    exact_mod_cast (show counts 1 = 0 by decide +kernel)
  · rw [coeff_succ_X_mul, coeff_succ_X_mul, if_neg (by omega), zero_add]
    simp only [series, coeff_mk, a_eq, card_V_W, card_counts]

lemma gf : PowerSeries.mk (λ n ↦ (a n : ℤ)) * ((1 - X) ^ 8 : PowerSeries ℤ) =
    X * (2 - 11 * X + 56 * X ^ 2 - 85 * X ^ 3 + 102 * X ^ 4 - 231 * X ^ 5 + 302 * X ^ 6 - 129 * X ^ 7 - 44 * X ^ 8 + 49 * X ^ 9 - 10 * X ^ 10) := by
  have h := numerator
  rw [initial_shift, evalTotal] at h
  simp only [val, map_zero, map_one, map_ofNat, map_neg] at h
  unfold series at h
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R := ℤ)))
  linear_combination h

lemma recur (n : ℕ) (hn : 11 < n) :
    (a n : ℤ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
  have e : PowerSeries.mk (λ n ↦ (a n : ℤ)) * ((1 - X) ^ 8 : PowerSeries ℤ) =
      PowerSeries.mk (λ n ↦ (a n : ℤ))
      - PowerSeries.mk (λ n ↦ (a n : ℤ)) * C 8 * X ^ 1
      + PowerSeries.mk (λ n ↦ (a n : ℤ)) * C 28 * X ^ 2
      - PowerSeries.mk (λ n ↦ (a n : ℤ)) * C 56 * X ^ 3
      + PowerSeries.mk (λ n ↦ (a n : ℤ)) * C 70 * X ^ 4
      - PowerSeries.mk (λ n ↦ (a n : ℤ)) * C 56 * X ^ 5
      + PowerSeries.mk (λ n ↦ (a n : ℤ)) * C 28 * X ^ 6
      - PowerSeries.mk (λ n ↦ (a n : ℤ)) * C 8 * X ^ 7
      + PowerSeries.mk (λ n ↦ (a n : ℤ)) * X ^ 8 := by
    simp only [map_ofNat]
    ring
  have hN : (X * (2 - 11 * X + 56 * X ^ 2 - 85 * X ^ 3 + 102 * X ^ 4 - 231 * X ^ 5 + 302 * X ^ 6 - 129 * X ^ 7 - 44 * X ^ 8 + 49 * X ^ 9 - 10 * X ^ 10) :
      PowerSeries ℤ) =
      C 2 * X ^ 1 - C 11 * X ^ 2 + C 56 * X ^ 3 - C 85 * X ^ 4 + C 102 * X ^ 5 - C 231 * X ^ 6 + C 302 * X ^ 7 - C 129 * X ^ 8 - C 44 * X ^ 9 + C 49 * X ^ 10 - C 10 * X ^ 11 := by
    simp only [map_ofNat]
    ring
  have h := gf
  rw [e, hN] at h
  have d := congrArg (coeff n) h
  simp (disch := omega) only [map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_C,
    coeff_mul_C, if_pos, if_neg] at d
  linear_combination d

theorem sol : type_of% @OMA.S_oeis_a183910.main := ⟨gf, recur⟩

end OMA.P183910

theorem OMA.solution : type_of% @OMA.S_oeis_a183910.main := OMA.P183910.sol
