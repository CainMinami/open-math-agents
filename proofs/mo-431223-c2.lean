import OMAStatements.S_mo_431223_c2
import Mathlib

/-!
Cauchy's count is read off from Mathlib's count of permutations with a given cycle type. The Poisson weight of an
admissible vector is then a constant multiple of that count, because `θ` only enters through `θ ^ k`.
-/

namespace CycleLaw431223

open OMA.S_mo_431223_c2 Finset Equiv.Perm

lemma sum_by_count {n : ℕ} (m : Multiset ℕ) (h1 : ∀ a ∈ m, 1 ≤ a) (h2 : ∀ a ∈ m, a ≤ n) :
    ∑ i : Fin n, ((i : ℕ) + 1) * m.count ((i : ℕ) + 1) = m.sum := by
  rw [Finset.sum_multiset_count, Fin.sum_univ_eq_sum_range (fun i => (i + 1) * m.count (i + 1)) n]
  rw [← Finset.sum_image (s := range n) (g := fun i => i + 1) (f := fun a => a * m.count a)
    (fun a _ b _ h => Nat.succ_injective h)]
  symm
  simp only [smul_eq_mul, mul_comm (Multiset.count _ m)]
  refine Finset.sum_subset ?_ ?_
  · intro a ha
    rw [Multiset.mem_toFinset] at ha
    have := h1 a ha; have := h2 a ha
    exact Finset.mem_image.mpr ⟨a - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro a _ ha
    rw [Multiset.mem_toFinset] at ha
    rw [Multiset.count_eq_zero.mpr ha, mul_zero]

lemma parts_card_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : ℕ) (ha : a ∈ σ.partition.parts) : a ≤ n := by
  have h := Multiset.le_sum_of_mem ha
  rwa [σ.partition.parts_sum, Fintype.card_fin] at h

lemma weighted_sum {n : ℕ} (σ : Equiv.Perm (Fin n)) : ∑ i : Fin n, ((i : ℕ) + 1) * cycleCount σ i = n := by
  unfold cycleCount
  rw [sum_by_count _ (fun a ha => σ.partition.parts_pos ha) (parts_card_le σ), σ.partition.parts_sum,
    Fintype.card_fin]

/-- The cycle type (cycles of length at least `2`) with counts `c`. -/
def longType {q : ℕ} (c : Fin (q + 1) → ℕ) : Multiset ℕ :=
  ∑ i : Fin q, Multiset.replicate (c i.succ) ((i : ℕ) + 2)

lemma count_longType {q : ℕ} (c : Fin (q + 1) → ℕ) (j : Fin q) :
    (longType c).count ((j : ℕ) + 2) = c j.succ := by
  unfold longType
  rw [Multiset.count_sum', Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [Multiset.count_replicate, if_neg]
    intro h; exact hi (Fin.ext (by omega))
  · simp

lemma mem_longType {q : ℕ} {c : Fin (q + 1) → ℕ} {a : ℕ} (ha : a ∈ longType c) : 2 ≤ a ∧ a ≤ q + 1 := by
  unfold longType at ha
  rw [Multiset.mem_sum] at ha
  obtain ⟨i, _, hi⟩ := ha
  have := Multiset.eq_of_mem_replicate hi
  omega

lemma sum_longType {q : ℕ} (c : Fin (q + 1) → ℕ) :
    (longType c).sum = ∑ i : Fin q, ((i : ℕ) + 2) * c i.succ := by
  unfold longType
  rw [Multiset.sum_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]

lemma count_eq_iff {q : ℕ} (c : Fin (q + 1) → ℕ) (hc : ∑ i : Fin (q + 1), ((i : ℕ) + 1) * c i = q + 1)
    (σ : Equiv.Perm (Fin (q + 1))) : cycleCount σ = c ↔ σ.cycleType = longType c := by
  have hs : c 0 + (longType c).sum = q + 1 := by
    rw [sum_longType]
    rw [Fin.sum_univ_succ] at hc
    simpa [add_assoc] using hc
  have hlong : ∀ i : Fin q, cycleCount σ i.succ = σ.cycleType.count ((i : ℕ) + 2) := by
    intro i
    unfold cycleCount
    rw [parts_partition, Multiset.count_add, Multiset.count_replicate, if_neg (by simp)]
    simp [add_assoc]
  constructor
  · rintro rfl
    ext a
    by_cases h : 2 ≤ a ∧ a ≤ q + 1
    · obtain ⟨i, rfl⟩ : ∃ i : Fin q, a = (i : ℕ) + 2 := ⟨⟨a - 2, by omega⟩, by simp; omega⟩
      rw [count_longType, hlong]
    · rw [Multiset.count_eq_zero.mpr (fun h' => h (mem_longType h')), Multiset.count_eq_zero]
      intro h'
      refine h ⟨two_le_of_mem_cycleType h', parts_card_le σ a ?_⟩
      rw [parts_partition]
      exact Multiset.mem_add.mpr (Or.inl h')
  · intro h
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · unfold cycleCount
      rw [parts_partition, Multiset.count_add, ← sum_cycleType, h]
      rw [Multiset.count_eq_zero.mpr (fun h' => by have := (mem_longType h').1; simp at this)]
      simp
      omega
    · rw [hlong, h, count_longType]

lemma cauchy {n : ℕ} (c : Fin n → ℕ) (hc : ∑ i : Fin n, ((i : ℕ) + 1) * c i = n) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => cycleCount σ = c).card *
      ∏ i : Fin n, ((i : ℕ) + 1) ^ c i * (c i).factorial = n.factorial := by
  rcases n with _ | q
  · have : (Finset.univ.filter fun σ : Equiv.Perm (Fin 0) => cycleCount σ = c) = Finset.univ :=
      Finset.filter_true_of_mem fun σ _ => Subsingleton.elim _ _
    rw [this]; simp
  · have hs : c 0 + (longType c).sum = q + 1 := by
      have hc' := hc
      rw [sum_longType]
      rw [Fin.sum_univ_succ] at hc'
      simpa [add_assoc] using hc'
    have h := card_of_cycleType_mul_eq (Fin (q + 1)) (longType c)
    rw [if_pos ⟨by rw [Fintype.card_fin]; omega, fun a ha => (mem_longType ha).1⟩, Fintype.card_fin,
      show q + 1 - (longType c).sum = c 0 by omega] at h
    rw [← h]
    congr 1
    · congr 1
      exact Finset.filter_congr fun σ _ => count_eq_iff c hc σ
    · rw [Fin.prod_univ_succ, Finset.prod_multiset_count, mul_assoc (c 0).factorial, ← Finset.prod_mul_distrib]
      congr 1
      · simp
      · have hi : ∏ i : Fin q, (((i.succ : Fin (q + 1)) : ℕ) + 1) ^ c i.succ * (c i.succ).factorial =
            ∏ a ∈ (Finset.univ : Finset (Fin q)).image (fun i : Fin q => (i : ℕ) + 2),
              a ^ (longType c).count a * ((longType c).count a).factorial := by
          rw [Finset.prod_image (fun a _ b _ h => Fin.ext (by simpa using h))]
          exact Finset.prod_congr rfl fun i _ => by rw [count_longType]; simp [add_assoc]
        rw [hi]
        symm
        refine Finset.prod_subset ?_ ?_
        · intro a ha
          rw [Multiset.mem_toFinset] at ha
          have := mem_longType ha
          exact Finset.mem_image.mpr ⟨⟨a - 2, by omega⟩, Finset.mem_univ _, by simp; omega⟩
        · intro a _ ha
          rw [Multiset.mem_toFinset] at ha
          rw [Multiset.count_eq_zero.mpr ha]; simp

lemma mem_adm {n M k : ℕ} (σ : Equiv.Perm (Fin n)) (h : shortCycles M (cycleCount σ) = k) :
    cycleCount σ ∈ admissible n M k := by
  have hw := weighted_sum σ
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, hw, h⟩
  have h1 := Finset.single_le_sum (f := fun i : Fin n => ((i : ℕ) + 1) * cycleCount σ i)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : cycleCount σ i ≤ ((i : ℕ) + 1) * cycleCount σ i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  simp only [hw] at h1
  omega

lemma adm_iff {n M k : ℕ} {c : Fin n → ℕ} (h : c ∈ admissible n M k) :
    ∑ i : Fin n, ((i : ℕ) + 1) * c i = n ∧ shortCycles M c = k := (Finset.mem_filter.mp h).2

/-- The Poisson weight of an admissible vector is a constant multiple of the number of permutations. -/
lemma weight_eq (n M k : ℕ) (θ : ℝ) (hθ : 0 < θ) : ∃ K : ℝ, K ≠ 0 ∧ ∀ c ∈ admissible n M k,
    poissonWeight M θ c =
      K * ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => cycleCount σ = c).card : ℝ) := by
  refine ⟨(∏ i : Fin n, Real.exp (-((if (i : ℕ) + 1 ≤ M then θ else 1) / ((i : ℕ) + 1)))) * θ ^ k /
    n.factorial, ?_, ?_⟩
  · have : 0 < ∏ i : Fin n, Real.exp (-((if (i : ℕ) + 1 ≤ M then θ else 1) / ((i : ℕ) + 1))) :=
      Finset.prod_pos fun i _ => Real.exp_pos _
    positivity
  · intro c hc
    obtain ⟨h1, h2⟩ := adm_iff hc
    have hC : (((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => cycleCount σ = c).card : ℕ) : ℝ) *
        ∏ i : Fin n, ((((i : ℕ) : ℝ) + 1) ^ c i * ((c i).factorial : ℝ)) = n.factorial := by
      exact_mod_cast cauchy c h1
    have hP : (∏ i : Fin n, ((((i : ℕ) : ℝ) + 1) ^ c i * ((c i).factorial : ℝ))) ≠ 0 :=
      (Finset.prod_pos fun i _ => by positivity).ne'
    have hT : ∏ i : Fin n, (if (i : ℕ) + 1 ≤ M then θ else 1) ^ c i = θ ^ k := by
      rw [← h2, shortCycles, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs <;> simp
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    have hsplit : poissonWeight M θ c =
        (∏ i : Fin n, Real.exp (-((if (i : ℕ) + 1 ≤ M then θ else 1) / ((i : ℕ) + 1)))) *
          (∏ i : Fin n, (if (i : ℕ) + 1 ≤ M then θ else 1) ^ c i) /
          ∏ i : Fin n, ((((i : ℕ) : ℝ) + 1) ^ c i * ((c i).factorial : ℝ)) := by
      unfold poissonWeight
      rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [div_pow]
      have : (((i : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    rw [hsplit, hT, ← hC]
    have hN : (((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => cycleCount σ = c).card : ℕ) : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hC; exact hn hC.symm
    field_simp

lemma count_event {n M k : ℕ} (E : (Fin n → ℕ) → Prop) [DecidablePred E] :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      shortCycles M (cycleCount σ) = k ∧ E (cycleCount σ)).card =
    ∑ c ∈ (admissible n M k).filter E,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => cycleCount σ = c).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun σ => cycleCount σ) (t := (admissible n M k).filter E)]
  · refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mem_filter] at hc
    congr 1
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · rintro rfl
      exact ⟨⟨(adm_iff hc.1).2, hc.2⟩, rfl⟩
  · intro σ hσ
    have h := (Finset.mem_filter.mp hσ).2
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_adm σ h.1, h.2⟩)

end CycleLaw431223

open CycleLaw431223 OMA.S_mo_431223_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_431223_c2.main := by
  intro n M k
  refine ⟨fun c hc => cauchy c (adm_iff hc).1, fun θ hθ E _ => ?_⟩
  obtain ⟨K, hK, hw⟩ := weight_eq n M k θ hθ
  have h1 := count_event (n := n) (M := M) (k := k) E
  have h2 := count_event (n := n) (M := M) (k := k) (fun _ => True)
  simp only [and_true, Finset.filter_true] at h2
  rw [h1, h2, Finset.sum_congr rfl (fun c hc => hw c (Finset.mem_filter.mp hc).1),
    Finset.sum_congr (s₁ := admissible n M k) rfl hw, ← Finset.mul_sum, ← Finset.mul_sum,
    mul_div_mul_left _ _ hK]
  push_cast
  rfl
