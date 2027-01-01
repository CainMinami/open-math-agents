import OMAStatements.S_oeis_a368096
import Mathlib
open Finset

namespace OMA.A368096Proof

open OMA.S_oeis_a368096

theorem card_image_congr {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (X : Finset α)
    (f : α → β) (g : α → γ) (h : ∀ x ∈ X, ∀ y ∈ X, f x = f y ↔ g x = g y) :
    (X.image f).card = (X.image g).card := by
  have e1 : (X.image (fun x => (f x, g x))).image Prod.fst = X.image f := image_image
  have e2 : (X.image (fun x => (f x, g x))).image Prod.snd = X.image g := image_image
  rw [← e1, ← e2]
  trans (X.image (fun x => (f x, g x))).card
  · apply card_image_of_injOn
    simp only [Set.InjOn, mem_coe, mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    exact Prod.ext he ((h x hx y hy).mp he)
  · symm
    apply card_image_of_injOn
    simp only [Set.InjOn, mem_coe, mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    exact Prod.ext ((h x hx y hy).mpr he) he

/-- The action of a permutation on a set-system. -/
def act {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  S.image (fun s => s.map σ.toEmbedding)

theorem mem_orb {n : ℕ} (S X : Finset (Finset (Fin n))) :
    X ∈ orb n S ↔ ∃ σ : Equiv.Perm (Fin n), act σ S = X := by
  simp only [orb, act, mem_image, mem_univ, true_and]

theorem act_trans {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (S : Finset (Finset (Fin n))) :
    act τ (act σ S) = act (σ.trans τ) S := by
  simp only [act, image_image, Function.comp_def, map_map, Equiv.trans_toEmbedding]

theorem act_refl {n : ℕ} (S : Finset (Finset (Fin n))) : act (Equiv.refl (Fin n)) S = S := by
  simp [act]

theorem orb_eq_of_act {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Finset (Fin n))) :
    orb n (act σ S) = orb n S := by
  ext X
  rw [mem_orb, mem_orb]
  constructor
  · rintro ⟨τ, rfl⟩
    exact ⟨σ.trans τ, (act_trans σ τ S).symm⟩
  · rintro ⟨τ, rfl⟩
    refine ⟨σ.symm.trans τ, ?_⟩
    rw [act_trans, ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]

theorem orb_eq_iff {n : ℕ} (S S' : Finset (Finset (Fin n))) :
    orb n S = orb n S' ↔ ∃ σ : Equiv.Perm (Fin n), act σ S = S' := by
  constructor
  · intro h
    have hm : S' ∈ orb n S := by
      rw [h, mem_orb]
      exact ⟨Equiv.refl _, act_refl S'⟩
    exact (mem_orb S S').1 hm
  · rintro ⟨σ, rfl⟩
    exact (orb_eq_of_act σ S).symm

/-- The set-system of an ordered pair. -/
def pr {n : ℕ} (p : Finset (Fin n) × Finset (Fin n)) : Finset (Finset (Fin n)) := {p.1, p.2}

/-- The two block sizes and the size of the intersection. -/
def rsz {n : ℕ} (p : Finset (Fin n) × Finset (Fin n)) : ℕ × ℕ × ℕ :=
  (p.1.card, p.2.card, (p.1 ∩ p.2).card)

/-- Ordered pairs giving the two-block systems of weight `n`, the smaller block first. -/
def Good (n : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  univ.filter (fun p => p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ≠ p.2 ∧
    p.1.card + p.2.card = n ∧ p.1.card ≤ p.2.card)

theorem act_pr {n : ℕ} (σ : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) :
    act σ {A, B} = {A.map σ.toEmbedding, B.map σ.toEmbedding} := by
  simp only [act, image_insert, image_singleton]

theorem rsz_eq_of_orb {n : ℕ} {p q : Finset (Fin n) × Finset (Fin n)} (hp : p ∈ Good n)
    (hq : q ∈ Good n) (h : orb n (pr p) = orb n (pr q)) : rsz p = rsz q := by
  obtain ⟨A, B⟩ := p
  obtain ⟨A', B'⟩ := q
  simp only [Good, mem_filter, mem_univ, true_and] at hp hq
  obtain ⟨σ, hσ⟩ := (orb_eq_iff _ _).1 h
  simp only [pr, act_pr] at hσ
  have he := congrArg (fun S : Finset (Finset (Fin n)) => (S : Set (Finset (Fin n)))) hσ
  simp only [coe_insert, coe_singleton, Set.pair_eq_pair_iff] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [rsz, ← map_inter]
  · have h1 := hp.2.2.2.2
    have h2 := hq.2.2.2.2
    simp only [card_map] at h2
    simp [rsz, ← map_inter, inter_comm B A, le_antisymm h1 h2]

/-- The region label of a vertex. -/
def lab {n : ℕ} (A B : Finset (Fin n)) (x : Fin n) : Bool × Bool := (decide (x ∈ A), decide (x ∈ B))

theorem fib_tt {n : ℕ} (A B : Finset (Fin n)) :
    Fintype.card {x // lab A B x = (true, true)} = (A ∩ B).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext x
  simp [lab]

theorem fib_tf {n : ℕ} (A B : Finset (Fin n)) :
    Fintype.card {x // lab A B x = (true, false)} = (A \ B).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext x
  simp [lab]

theorem fib_ft {n : ℕ} (A B : Finset (Fin n)) :
    Fintype.card {x // lab A B x = (false, true)} = (B \ A).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext x
  simp [lab]
  tauto

theorem fib_ff {n : ℕ} (A B : Finset (Fin n)) :
    Fintype.card {x // lab A B x = (false, false)} = ((A ∪ B)ᶜ).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext x
  simp [lab]

theorem exists_perm_of_rsz {n : ℕ} {A B A' B' : Finset (Fin n)} (h : rsz (A, B) = rsz (A', B')) :
    ∃ σ : Equiv.Perm (Fin n), A.map σ.toEmbedding = A' ∧ B.map σ.toEmbedding = B' := by
  simp only [rsz, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have sizes (A B : Finset (Fin n)) :
      (A ∪ B).card = A.card + B.card - (A ∩ B).card ∧
      (A \ B).card = A.card - (A ∩ B).card := by
    have := card_union_add_card_inter A B
    have := card_sdiff_add_card_inter A B
    omega
  have d := sizes A B
  have d' := sizes A' B'
  have e := sizes B A
  have e' := sizes B' A'
  rw [inter_comm B A] at e
  rw [inter_comm B' A'] at e'
  have hf : ∀ c : Bool × Bool,
      Fintype.card {x // lab A B x = c} = Fintype.card {x // lab A' B' x = c} := by
    rintro ⟨_ | _, _ | _⟩ <;>
      simp only [fib_ff, fib_ft, fib_tf, fib_tt, card_compl] <;> omega
  let σ := Equiv.ofFiberEquiv (fun c => Fintype.equivOfCardEq (hf c))
  have key (y : Fin n) : lab A' B' (σ (σ.symm y)) = lab A B (σ.symm y) :=
    Equiv.ofFiberEquiv_map _ _
  simp only [Equiv.apply_symm_apply, lab, Prod.mk.injEq, decide_eq_decide] at key
  exact ⟨σ, by ext y; rw [mem_map_equiv]; exact (key y).1.symm,
    by ext y; rw [mem_map_equiv]; exact (key y).2.symm⟩

theorem orb_eq_of_rsz {n : ℕ} {p q : Finset (Fin n) × Finset (Fin n)} (h : rsz p = rsz q) :
    orb n (pr p) = orb n (pr q) := by
  obtain ⟨A, B⟩ := p
  obtain ⟨A', B'⟩ := q
  obtain ⟨σ, h1, h2⟩ := exists_perm_of_rsz h
  rw [orb_eq_iff]
  exact ⟨σ, by simp only [pr, act_pr, h1, h2]⟩

theorem sys_eq (n : ℕ) : univ.filter (IsSys n 2) = (Good n).image pr := by
  ext S
  simp only [mem_filter, mem_univ, true_and, mem_image, Good, Prod.exists,
    IsSys]
  constructor
  · rintro ⟨hne, hc, hs⟩
    obtain ⟨A, B, hAB, rfl⟩ := card_eq_two.1 hc
    rw [sum_pair hAB] at hs
    have hA : A.Nonempty := hne A (by simp)
    have hB : B.Nonempty := hne B (by simp)
    rcases le_total A.card B.card with hle | hle
    · exact ⟨A, B, ⟨hA, hB, hAB, hs, hle⟩, rfl⟩
    · exact ⟨B, A, ⟨hB, hA, hAB.symm, by omega, hle⟩, pair_comm B A⟩
  · rintro ⟨A, B, ⟨hA, hB, hAB, hs, _⟩, rfl⟩
    refine ⟨?_, card_pair hAB, ?_⟩
    · intro s hs'
      simp only [pr, mem_insert, mem_singleton] at hs'
      rcases hs' with rfl | rfl
      · exact hA
      · exact hB
    · simp only [pr]
      rw [sum_pair hAB]
      exact hs

theorem T_two_eq (n : ℕ) : T n 2 = ((Good n).image rsz).card := by
  unfold T
  rw [sys_eq, image_image]
  apply card_image_congr
  intro p hp q hq
  exact ⟨rsz_eq_of_orb hp hq, orb_eq_of_rsz⟩

theorem card_Iv (n lo hi : ℕ) (h : hi ≤ n) :
    (univ.filter (fun x : Fin n => lo ≤ x.val ∧ x.val < hi)).card = hi - lo := by
  rw [← card_map Fin.valEmbedding, ← Nat.card_Ico lo hi]
  congr 1
  ext k
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply,
    mem_Ico]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hk
    exact ⟨⟨k, by omega⟩, hk, rfl⟩

-- For ordered sizes a ≤ b the intersection can have any size up to a,
-- with equality forbidden when a = b since the blocks must be distinct.
theorem mem_sizes (n a b c : ℕ) :
    (a, b, c) ∈ (Good n).image rsz ↔ 0 < a ∧ a ≤ b ∧ a + b = n ∧ c ≤ a ∧ c < b := by
  simp only [Good, mem_image, mem_filter, mem_univ, true_and, Prod.exists, rsz, Prod.mk.injEq]
  constructor
  · rintro ⟨A, B, ⟨ha, _, ne, he, h⟩, rfl, rfl, rfl⟩
    have le := card_le_card (show A ∩ B ⊆ A from inter_subset_left)
    refine ⟨card_pos.2 ha, h, he, le, ?_⟩
    by_contra! ge
    exact ne ((eq_of_subset_of_card_le (show A ∩ B ⊆ A from inter_subset_left) (by omega)).symm.trans
      (eq_of_subset_of_card_le (show A ∩ B ⊆ B from inter_subset_right) ge))
  rintro ⟨ha, hab, he, hl, hr⟩
  let A := univ.filter (fun x : Fin n => 0 ≤ x.val ∧ x.val < a)
  let B := univ.filter (fun x : Fin n => a-c ≤ x.val ∧ x.val < n-c)
  have hi : A ∩ B = univ.filter (fun x : Fin n => a-c ≤ x.val ∧ x.val < a) := by
    ext x; simp [A, B]; omega
  have hA : A.card = a := by unfold A; rw [card_Iv n _ _ (by omega), Nat.sub_zero]
  have hB : B.card = b := by unfold B; rw [card_Iv n _ _ (by omega)]; omega
  have hc : (A ∩ B).card = c := by rw [hi, card_Iv n _ _ (by omega)]; omega
  refine ⟨A, B, ⟨card_pos.mp (by omega), card_pos.mp (by omega), ?_, by omega,
    by omega⟩, hA, hB, hc⟩
  intro h
  rw [h, inter_self] at hc
  omega

-- Count one row for each possible size of the smaller block.
theorem count (n : ℕ) : T n 2 = ∑ i ∈ range (n/2), min (i+2) ((n+1)/2) := by
  rw [T_two_eq]
  let f (t : ℕ × ℕ × ℕ) := t.1 - 1
  have hm : ((Good n).image rsz : Set _).MapsTo f (range (n/2)) := by
    rintro ⟨a, b, c⟩ h
    rw [mem_coe, mem_sizes] at h
    simp only [f, mem_coe, mem_range]
    omega
  rw [card_eq_sum_card_fiberwise hm]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have row : ((Good n).image rsz).filter (fun t => f t = i) =
      (range (min (i+2) ((n+1)/2))).image (fun c => (i+1, n-(i+1), c)) := by
    ext ⟨a, b, c⟩
    rw [mem_filter, mem_sizes, mem_image]
    simp only [mem_range, f, Prod.mk.injEq, lt_min_iff]
    constructor
    · intro h; exact ⟨c, by omega, by omega, by omega, rfl⟩
    · rintro ⟨_, h, rfl, rfl, rfl⟩; omega
  rw [row, card_image_of_injective _ (by intro x y h; exact congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h), card_range]

theorem main_proof (n : ℕ) (hn : 2 ≤ n) : T n 2 = A101881 (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hs (j : ℕ) : st j = (∑ i ∈ range j, (i+2)) + j + 1 := by
    induction j with
    | zero => simp [st]
    | succ j ih => rw [st, ih, sum_range_succ]; omega
  rw [count, show (m+2)/2 = m/2+1 by omega, Nat.add_sub_cancel, sum_range_succ, A101881, hs]
  have h : (∑ i ∈ range (m/2), min (i+2) ((m+2+1)/2)) = ∑ i ∈ range (m/2), (i+2) :=
    sum_congr rfl fun i hi => min_eq_left (by have := mem_range.mp hi; omega)
  rw [h]
  omega

end OMA.A368096Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a368096.main := by
  intro n hn
  exact OMA.A368096Proof.main_proof n hn
