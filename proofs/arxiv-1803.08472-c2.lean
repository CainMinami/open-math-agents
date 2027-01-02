import OMAStatements.S_arxiv_1803_08472_c2
import Mathlib

namespace OMAProof.S_arxiv_1803_08472_c2

open OMA.S_arxiv_1803_08472_c2

open Relation

lemma fires_A2 (k : ℕ) (μ μ' : ℤ × ℤ) : Fires A2 k μ μ' ↔
    (μ' = (μ.1 + 2, μ.2 - 1) ∧ -(k:ℤ) ≤ μ.1 ∧ μ.1 < k) ∨
    (μ' = (μ.1 - 1, μ.2 + 2) ∧ -(k:ℤ) ≤ μ.2 ∧ μ.2 < k) ∨
    (μ' = (μ.1 + 1, μ.2 + 1) ∧ -(k:ℤ) ≤ μ.1 + μ.2 ∧ μ.1 + μ.2 < k) := by
  simp [Fires, A2, Fin.exists_fin_succ, Prod.ext_iff, sub_eq_add_neg]

/-- if the predecessors of the stable weight `v` are indexed by `M`, then there are `M.ncard` of them -/
lemma core (k : ℕ) (v : ℤ × ℤ) {M : Set (ℤ × ℤ)} {n : ℕ} (hn : M.ncard = n) (h0 : (0, 0) ∈ M)
    (hst : ∀ μ, ¬ Fires A2 k v μ)
    (H : ∀ i j, (i, j) ∈ M → 0 ≤ i ∧ 0 ≤ j ∧
      (-(k:ℤ) ≤ v.1 - 2 * (i + 1) + j → v.1 - 2 * (i + 1) + j < k → (i + 1, j) ∈ M) ∧
      (-(k:ℤ) ≤ v.2 + i - 2 * (j + 1) → v.2 + i - 2 * (j + 1) < k → (i, j + 1) ∈ M) ∧
      (-(k:ℤ) ≤ v.1 + v.2 - (i + 1) - (j + 1) → v.1 + v.2 - (i + 1) - (j + 1) < k →
        (i + 1, j + 1) ∈ M) ∧
      (¬ (i = 0 ∧ j = 0) →
        ((i - 1, j) ∈ M ∧ -(k:ℤ) ≤ v.1 - 2 * i + j ∧ v.1 - 2 * i + j < k) ∨
        ((i, j - 1) ∈ M ∧ -(k:ℤ) ≤ v.2 + i - 2 * j ∧ v.2 + i - 2 * j < k) ∨
        ((i - 1, j - 1) ∈ M ∧ -(k:ℤ) ≤ v.1 + v.2 - i - j ∧ v.1 + v.2 - i - j < k))) :
    Set.ncard {μ | Stabilizes A2 k μ v} = n := by
  let f : ℤ × ℤ → ℤ × ℤ := fun p => (v.1 - 2 * p.1 + p.2, v.2 + p.1 - 2 * p.2)
  have hs : {μ | Stabilizes A2 k μ v} = f '' M := by
    ext μ
    constructor
    · rintro ⟨h, -⟩
      induction h using ReflTransGen.head_induction_on with
      | refl => exact ⟨0, h0, by simp [f]⟩
      | head hab _ ih =>
        obtain ⟨⟨i, j⟩, hm, rfl⟩ := ih
        obtain ⟨-, -, b1, b2, b3, -⟩ := H i j hm
        rw [fires_A2] at hab
        simp only [f, Prod.ext_iff] at hab
        rcases hab with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact ⟨_, b1 (by omega) (by omega), by ext <;> simp [f] <;> omega⟩
        · exact ⟨_, b2 (by omega) (by omega), by ext <;> simp [f] <;> omega⟩
        · exact ⟨_, b3 (by omega) (by omega), by ext <;> simp [f] <;> omega⟩
    · rintro ⟨⟨i, j⟩, hm, rfl⟩
      refine ⟨?_, hst⟩
      induction h : (i + j).toNat using Nat.strong_induction_on generalizing i j with
      | _ m ih =>
        by_cases h00 : i = 0 ∧ j = 0
        · obtain ⟨rfl, rfl⟩ := h00
          simp [f, ReflTransGen.refl]
        · obtain ⟨_, _, -, -, -, hf⟩ := H i j hm
          rcases hf h00 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
            refine .head ?_ (ih _ (by omega) _ _ h1 rfl) <;>
            rw [fires_A2] <;> simp [f, Prod.ext_iff] <;> omega
  rw [hs, Set.ncard_image_of_injective, hn]
  intro p q h
  simp [f, Prod.ext_iff] at h ⊢
  omega

lemma cnt {α : Type} {n : ℕ} (s : Finset α) (f : α → ℤ × ℤ) (g : ℤ × ℤ → α) (h : Set.LeftInvOn g f s)
    (hn : s.card = n) : Set.ncard {p | g p ∈ s ∧ f (g p) = p} = n := by
  rw [show {p | g p ∈ s ∧ f (g p) = p} = f '' s from Set.ext fun p =>
    ⟨fun ⟨h1, h2⟩ => ⟨g p, h1, h2⟩, by rintro ⟨a, ha, rfl⟩; exact ⟨by rwa [h ha], by rw [h ha]⟩⟩,
    h.injOn.ncard_image, Set.ncard_coe_finset, hn]

lemma seg (n : ℕ) (f : ℤ → ℤ × ℤ) (g : ℤ × ℤ → ℤ) (h : ∀ t, g (f t) = t) {m : ℕ} (hm : n + 1 = m) :
    Set.ncard {p | g p ∈ Finset.Icc 0 (n:ℤ) ∧ f (g p) = p} = m :=
  cnt _ f g (fun t _ => h t) (by simp; omega)

/-- the lattice hexagon, as the image of the triples in `[0, k]³` with a zero coordinate -/
lemma hex_card (k : ℕ) : Set.ncard {p : ℤ × ℤ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ 2 * k ∧ p.2 ≤ 2 * k ∧
    p.1 - p.2 ≤ k ∧ p.2 - p.1 ≤ k} = 3 * k ^ 2 + 3 * k + 1 := by
  refine .trans (congrArg Set.ncard (Set.ext fun p => ?_)) (cnt
    (Finset.Icc 0 ((k:ℤ), (k:ℤ), (k:ℤ)) \ Finset.Icc 1 ((k:ℤ), (k:ℤ), (k:ℤ)))
    (fun x => (x.1 - x.2.2 + k, x.2.1 - x.2.2 + k))
    (fun p => let z := max (k - p.1) (max (k - p.2) 0); (p.1 - k + z, p.2 - k + z, z)) ?_ ?_)
  · simp [Prod.le_def]; omega
  · intro x hx; simp [Prod.le_def, Prod.ext_iff] at hx ⊢; omega
  · rw [Finset.card_sdiff_of_subset (Finset.Icc_subset_Icc_left (by simp))]
    simp [Finset.card_Icc_prod]
    ring_nf; omega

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
  unfold IsEta
  erw [Fin.sum_univ_three]
  have hs := eta_spec k a b
  by_cases h1 : 0 ≤ a <;> by_cases h2 : 0 ≤ b <;> by_cases h3 : 0 ≤ a + b <;>
    simp [A2, h1, h2, h3, Prod.ext_iff] <;> omega

lemma flat_eq (a b : ℤ) : flatRoots (a, b) = (if a = 0 ∨ a = 1 then 1 else 0) +
    (if b = 0 ∨ b = 1 then 1 else 0) + (if a + b = 0 ∨ a + b = 1 then 1 else 0) :=
  (Finset.card_filter _ _).trans (Fin.sum_univ_three _)

set_option maxHeartbeats 1000000 in
lemma A2_formula (a b : ℤ) (k : ℕ) : L A2 (a, b) k =
    1 + flatRoots (a, b) * k + (if flatRoots (a, b) = 3 then 3 * k ^ 2 else 0) := by
  unfold L
  -- interval form of the flatness tests: its negation is a single case split for `omega`
  have e (x : ℤ) : (x = 0 ∨ x = 1) = (0 ≤ x ∧ x ≤ 1) := propext (by omega)
  simp only [isEta_A2, exists_eq_left, flat_eq, e]
  have hs := eta_spec k a b
  by_cases ha : 0 ≤ a ∧ a ≤ 1 <;> by_cases hb : 0 ≤ b ∧ b ≤ 1 <;>
    by_cases hc : 0 ≤ a + b ∧ a + b ≤ 1 <;> simp [ha, hb, hc, -Set.ncard_eq_one]
  replace hs : 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ (etaA2 k a b).1 = a + k ∧ (etaA2 k a b).2 = b + k := by omega
  clear ha hb hc
  refine core k _ ((hex_card k).trans (by omega)) ?_ ?_ ?_
  rotate_left 3
  rw [show etaA2 k a b = ((1 + k, 1 + k) : ℤ × ℤ) by ext <;> dsimp <;> omega]
  clear hs ha hb hc
  refine core k _ (seg (2 * k) (fun t => (t - min t k, k - min t k)) (fun p => p.1 - p.2 + k)
    (fun _ => by dsimp; omega) (by omega)) ?_ ?_ ?_
  rotate_left 3
  rw [show etaA2 k a b = ((1 + 2 * k, -1 - k) : ℤ × ℤ) by ext <;> dsimp <;> omega]
  clear hs ha hb hc
  refine core k _ (seg (2 * k) (fun t => (t, min t k)) Prod.fst (fun _ => rfl) (by omega)) ?_ ?_ ?_
  rotate_left 3
  refine core k _ (seg k (fun t => (t, 0)) Prod.fst (fun _ => rfl) (by omega)) ?_ ?_ ?_
  rotate_left 3
  rw [show etaA2 k a b = ((-1 - k, 1 + 2 * k) : ℤ × ℤ) by ext <;> dsimp <;> omega]
  clear hs ha hb hc
  refine core k _ (seg (2 * k) (fun t => (min t k, t)) Prod.snd (fun _ => rfl) (by omega)) ?_ ?_ ?_
  rotate_left 3
  refine core k _ (seg k (fun t => (0, t)) Prod.snd (fun _ => rfl) (by omega)) ?_ ?_ ?_
  rotate_left 3
  refine core k _ (seg k (fun t => (t, t)) Prod.fst (fun _ => rfl) (by omega)) ?_ ?_ ?_
  rotate_left 3
  refine core k _ (seg 0 (fun t => (t, t)) Prod.fst (fun _ => rfl) (by omega)) ?_ ?_ ?_
  all_goals
    intros
    simp [Prod.ext_iff, fires_A2] at *
    and_intros
    all_goals intros; omega

lemma fires_A1 (k : ℕ) (μ μ' : ℤ) : Fires A1 k μ μ' ↔ μ' = μ + 2 ∧ -(k:ℤ) ≤ μ ∧ μ < k := by
  simp [Fires, A1]

lemma isEta_A1 (k : ℕ) (a ν : ℤ) : IsEta A1 k a ν ↔ ν = if 0 ≤ a then a + k else a - k := by
  change (2 : ℤ) • ν = (2 : ℤ) • a + (k : ℤ) • ∑ _i : Unit, (if 0 ≤ a then (1 : ℤ) else -1) • (2 : ℤ) ↔ _
  split_ifs <;> simp <;> omega

lemma A1_formula (a : ℤ) (k : ℕ) : L A1 a k = if a = 0 ∨ a = 1 then k + 1 else 1 := by
  set n := if a = 0 ∨ a = 1 then k else 0 with hn
  set v : ℤ := if 0 ≤ a then a + k else a - k with hv
  have hs : {μ | ∃ ν, IsEta A1 k a ν ∧ Stabilizes A1 k μ ν} =
      (fun t : ℕ => v - 2 * t) '' Finset.range (n + 1) := by
    ext μ
    simp only [isEta_A1, ← hv, exists_eq_left, Set.mem_ofPred_eq, Finset.coe_range, Set.mem_image,
      Set.mem_Iio]
    constructor
    · rintro ⟨h, -⟩
      induction h using ReflTransGen.head_induction_on with
      | refl => exact ⟨0, by omega, by simp⟩
      | head hab _ ih =>
        obtain ⟨t, ht, rfl⟩ := ih
        rw [fires_A1] at hab
        exact ⟨t + 1, by split_ifs at hv hn <;> omega, by omega⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨?_, fun ν h => by rw [fires_A1] at h; split_ifs at hv <;> omega⟩
      induction t with
      | zero => simp [ReflTransGen.refl]
      | succ t ih =>
        refine .head ((fires_A1 k _ _).2 ?_) (ih (by omega))
        split_ifs at hv hn <;> omega
  unfold L
  rw [hs, Set.ncard_image_of_injective _ fun x y h => by simpa using h, Set.ncard_coe_finset,
    Finset.card_range]
  split_ifs at hn ⊢ <;> omega

section sum
variable {Λ M : Type} [AddCommGroup Λ] [AddCommGroup M] (R : PositiveRoots Λ) (S : PositiveRoots M)

lemma fires_sum (k : ℕ) (μ μ' : Λ × M) : Fires (directSum R S) k μ μ' ↔
    (Fires R k μ.1 μ'.1 ∧ μ'.2 = μ.2) ∨ (Fires S k μ.2 μ'.2 ∧ μ'.1 = μ.1) := by
  dsimp only [Fires, directSum]
  simp only [Sum.exists, Sum.elim_inl, Sum.elim_inr, Prod.ext_iff, Prod.fst_add,
    Prod.snd_add, add_zero, exists_and_left, and_assoc, and_comm, and_left_comm]

lemma stab_sum (k : ℕ) (μ ν : Λ × M) : Stabilizes (directSum R S) k μ ν ↔
    Stabilizes R k μ.1 ν.1 ∧ Stabilizes S k μ.2 ν.2 := by
  constructor
  · rintro ⟨h, hs⟩
    refine ⟨⟨ReflTransGen.lift' Prod.fst (fun a b h => ?_) _ _ h,
        fun a ha => hs (a, ν.2) ((fires_sum R S k _ _).2 (.inl ⟨ha, rfl⟩))⟩,
      ⟨ReflTransGen.lift' Prod.snd (fun a b h => ?_) _ _ h,
        fun a ha => hs (ν.1, a) ((fires_sum R S k _ _).2 (.inr ⟨ha, rfl⟩))⟩⟩
    all_goals rcases (fires_sum R S k _ _).1 h with ⟨h, e⟩ | ⟨h, e⟩
    all_goals first | exact .single h | simp [Function.onFun, e, ReflTransGen.refl]
  · rintro ⟨⟨h1, s1⟩, ⟨h2, s2⟩⟩
    refine ⟨?_, fun a ha => ?_⟩
    · exact (h1.lift (fun x => (x, μ.2)) fun x y h => (fires_sum R S k _ _).2 (.inl ⟨h, rfl⟩)).trans
        (h2.lift (fun x => (ν.1, x)) fun x y h => (fires_sum R S k _ _).2 (.inr ⟨h, rfl⟩))
    · rcases (fires_sum R S k _ _).1 ha with ⟨h, _⟩ | ⟨h, _⟩
      exacts [s1 _ h, s2 _ h]

lemma eta_sum (k : ℕ) (lam ν : Λ × M) : IsEta (directSum R S) k lam ν ↔
    IsEta R k lam.1 ν.1 ∧ IsEta S k lam.2 ν.2 := by
  let _ := R.fin
  let _ := S.fin
  unfold IsEta
  dsimp only [directSum]
  erw [Fintype.sum_sum_type]
  simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, -ite_smul]
  rfl

lemma L_sum (k : ℕ) (x : Λ) (y : M) : L (directSum R S) (x, y) k = L R x k * L S y k := by
  unfold L
  rw [← Set.ncard_prod]
  congr 1
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_prod, eta_sum, stab_sum, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨h1, h2⟩, h3, h4⟩ => ⟨⟨a, h1, h3⟩, b, h2, h4⟩,
    fun ⟨⟨a, h1, h3⟩, b, h2, h4⟩ => ⟨a, b, ⟨h1, h2⟩, h3, h4⟩⟩
end sum

theorem final : type_of% @OMA.S_arxiv_1803_08472_c2.main := by
  refine ⟨fun lam k => A2_formula lam.1 lam.2 k, fun lam => ?_, A1_formula, fun a => ?_,
    fun Λ M _ _ R S => ⟨fun x y k => L_sum R S k x y, fun hR hS ⟨x, y⟩ => ?_⟩⟩
  · refine ⟨1 + Polynomial.C (flatRoots lam) * Polynomial.X +
      (if flatRoots lam = 3 then 3 * Polynomial.X ^ 2 else 0), fun k => ?_⟩
    exact (A2_formula lam.1 lam.2 k).trans (by split_ifs <;> simp)
  · refine ⟨if a = 0 ∨ a = 1 then Polynomial.X + 1 else 1, fun k => ?_⟩
    rw [A1_formula]
    split_ifs <;> simp
  · obtain ⟨p, hp⟩ := hR x
    obtain ⟨q, hq⟩ := hS y
    exact ⟨p * q, fun k => by rw [L_sum, hp, hq, Polynomial.eval_mul]⟩

end OMAProof.S_arxiv_1803_08472_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08472_c2.main := @OMAProof.S_arxiv_1803_08472_c2.final
