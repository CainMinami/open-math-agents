import OMAStatements.S_arxiv_2103_05618_c2
import Mathlib

namespace W2103
open OMA.S_arxiv_2103_05618_c2

section linalg
variable {F : Type} [Field F] {m : ℕ}

/-- The monomial function of the set `T` on the cube. -/
def chi (F : Type) [Field F] {m : ℕ} (T : Finset (Fin m)) (x : Finset (Fin m)) : F :=
  if T ⊆ x then 1 else 0

/-- The functions of degree at most `s` on the cube. -/
def W (F : Type) [Field F] (m s : ℕ) : Submodule F (Finset (Fin m) → F) :=
  Submodule.span F (chi F '' {T | T.card ≤ s})

lemma chi_mem {s : ℕ} {T : Finset (Fin m)} (h : T.card ≤ s) : chi F T ∈ W F m s :=
  Submodule.subset_span ⟨T, h, rfl⟩

lemma W_mono {s t : ℕ} (h : s ≤ t) : W F m s ≤ W F m t :=
  Submodule.span_mono (Set.image_mono fun _ hT => le_trans hT h)

lemma card_eq (A x : Finset (Fin m)) : ((A ∩ x).card : F) = ∑ a ∈ A, chi F {a} x := by
  simp only [chi, Finset.singleton_subset_iff, Finset.sum_boole, Finset.filter_mem_eq_inter]

lemma mul_mem {s : ℕ} {f : Finset (Fin m) → F} (hf : f ∈ W F m s) (A : Finset (Fin m)) (l : F) :
    (fun x => f x * (((A ∩ x).card : F) - l)) ∈ W F m (s + 1) := by
  induction hf using Submodule.span_induction with
  | zero => simp only [Pi.zero_apply, zero_mul]; exact zero_mem _
  | add f g _ _ hf hg => simp only [Pi.add_apply, add_mul]; exact add_mem hf hg
  | smul c f _ hf =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact Submodule.smul_mem _ c hf
  | mem f hf =>
    obtain ⟨T, hT, rfl⟩ := hf
    have hT : T.card ≤ s := hT
    have e : (fun x => chi F T x * (((A ∩ x).card : F) - l)) =
        ∑ a ∈ A, chi F (insert a T) - l • chi F T := by
      funext x
      rw [card_eq, mul_sub, Finset.mul_sum, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, mul_comm l]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [chi, Finset.singleton_subset_iff, Finset.insert_subset_iff]
      by_cases h1 : a ∈ x <;> by_cases h2 : T ⊆ x <;> simp [h1, h2]
    rw [e]
    refine sub_mem (sum_mem fun a _ => chi_mem ?_) (Submodule.smul_mem _ _ (chi_mem (by omega)))
    exact (Finset.card_insert_le _ _).trans (by omega)

lemma prod_mem (A : Finset (Fin m)) (L : Finset F) :
    (fun x => ∏ l ∈ L, (((A ∩ x).card : F) - l)) ∈ W F m L.card := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty]
    have : (fun _ => 1 : Finset (Fin m) → F) = chi F ∅ := by funext x; simp [chi]
    rw [this]; exact chi_mem (by simp)
  | insert l L hl ih =>
    rw [Finset.card_insert_of_notMem hl]
    simp only [Finset.prod_insert hl]
    have := mul_mem ih A l
    simpa only [mul_comm] using this

lemma W_rank (s : ℕ) : Module.finrank F (W F m s) ≤ ∑ i ∈ Finset.range (s + 1), m.choose i := by
  classical
  let T : Finset (Finset (Fin m)) := Finset.univ.filter fun T => T.card ≤ s
  have h1 : W F m s = Submodule.span F ((T.image (chi F) : Finset _) : Set (Finset (Fin m) → F)) := by
    unfold W; congr 1; ext; simp [T]
  rw [h1]
  refine (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans ?_)
  have h2 : T ⊆ (Finset.range (s + 1)).biUnion fun i => Finset.powersetCard i Finset.univ := by
    intro A hA
    simp only [T, Finset.mem_filter] at hA
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨A.card, by omega, Finset.subset_univ _, rfl⟩
  refine (Finset.card_le_card h2).trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma bound (S : Finset (Finset (Fin m))) (L : Finset F) {s : ℕ} (hs : L.card ≤ s)
    (h1 : ∀ A ∈ S, ∏ l ∈ L, ((A.card : F) - l) ≠ 0)
    (h2 : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ∏ l ∈ L, (((A ∩ B).card : F) - l) = 0) :
    S.card ≤ ∑ i ∈ Finset.range (s + 1), m.choose i := by
  classical
  let v : S → W F m s := fun A =>
    ⟨fun x => ∏ l ∈ L, (((A.1 ∩ x).card : F) - l), W_mono hs (prod_mem A.1 L)⟩
  have hv : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc B
    have h := congrFun (congrArg Subtype.val hc) B.1
    have h' : ∑ A : S, c A * ∏ l ∈ L, (((A.1 ∩ B.1).card : F) - l) = 0 := by
      simpa [v, Finset.sum_apply] using h
    rw [Finset.sum_eq_single B] at h'
    · rw [Finset.inter_self] at h'
      exact (mul_eq_zero.1 h').resolve_right (h1 B.1 B.2)
    · intro A _ hA
      rw [h2 A.1 A.2 B.1 B.2 (fun e => hA (Subtype.ext e)), mul_zero]
    · simp
  have := hv.fintype_card_le_finrank
  rw [Fintype.card_coe] at this
  exact this.trans (W_rank s)

end linalg

lemma pow_le_choose (p : ℕ) (k n : ℕ) (h : p * k ≤ n) (hp : 0 < p) : p ^ k ≤ n.choose k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have : 0 < p * (k + 1) := by positivity
                                                     omega⟩
    have h' : p * k ≤ n := by rw [mul_add, mul_one] at h; omega
    have h2 := Nat.add_one_mul_choose_eq n k
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos k)
    calc p ^ (k + 1) * (k + 1) = (p * (k + 1)) * p ^ k := by ring
      _ ≤ (n + 1) * n.choose k := Nat.mul_le_mul h (ih n h')
      _ = _ := h2

lemma sum_choose_le (m s : ℕ) : ∑ i ∈ Finset.range (s + 1), m.choose i ≤ (m + 1) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ]
    have h1 : m.choose (s + 1) ≤ m ^ (s + 1) := Nat.choose_le_pow m (s + 1)
    have h2 : m ^ s ≤ (m + 1) ^ s := Nat.pow_le_pow_left (Nat.le_succ m) s
    calc _ ≤ (m + 1) ^ s + m ^ (s + 1) := add_le_add ih h1
      _ = (m + 1) ^ s + m ^ s * m := by rw [pow_succ]
      _ ≤ (m + 1) ^ s + (m + 1) ^ s * m := by gcongr
      _ = (m + 1) ^ (s + 1) := by ring

lemma cast_iff {p : ℕ} (hp : p.Prime) (n : ℕ) : (n : ZMod p) = -1 ↔ n % p = p - 1 := by
  have h2 := hp.two_le
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_one, ← Nat.cast_add, ZMod.natCast_eq_zero_iff,
    Nat.dvd_iff_mod_eq_zero]
  have h3 := Nat.mod_lt n hp.pos
  have h4 := Nat.div_add_mod n p
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h
    have h5 : p ∣ n % p + 1 := by
      refine (Nat.dvd_add_right (Dvd.intro (n / p) rfl)).1 (?_ : p ∣ p * (n / p) + (n % p + 1))
      rw [← add_assoc, h4]; exact ⟨c, hc⟩
    have := Nat.le_of_dvd (Nat.succ_pos _) h5
    omega
  · intro h
    apply Nat.mod_eq_zero_of_dvd
    refine ⟨n / p + 1, ?_⟩
    rw [mul_add, mul_one]
    omega

lemma indep {p : ℕ} (hp : p.Prime) (S : Finset (Finset (Fin (p ^ 3))))
    (hS : ∀ A ∈ S, A.card = p ^ 2 - 1)
    (h : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card % p ≠ p - 1) :
    S.card ≤ ∑ i ∈ Finset.range (p - 1 + 1), (p ^ 3).choose i := by
  haveI := Fact.mk hp
  refine bound (F := ZMod p) S (Finset.univ.erase (-1)) ?_ ?_ ?_
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  · intro A hA
    have : (A.card : ZMod p) = -1 := by
      rw [hS A hA, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]
      simp
    rw [this, Finset.prod_ne_zero_iff]
    intro l hl
    exact sub_ne_zero.2 (Finset.ne_of_mem_erase hl).symm
  · intro A hA B hB hAB
    refine Finset.prod_eq_zero (i := ((A ∩ B).card : ZMod p)) ?_ (sub_self _)
    exact Finset.mem_erase.2 ⟨fun e => h A hA B hB hAB ((cast_iff hp _).1 e), Finset.mem_univ _⟩

lemma clique {p : ℕ} (hp : p.Prime) (S : Finset (Finset (Fin (p ^ 3))))
    (hS : ∀ A ∈ S, A.card = p ^ 2 - 1)
    (h : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → (A ∩ B).card % p = p - 1) :
    S.card ≤ ∑ i ∈ Finset.range (p - 1 + 1), (p ^ 3).choose i := by
  have h0 := hp.two_le
  have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp.pos
  refine bound (F := ℚ) S ((Finset.range (p - 1)).image fun i : ℕ => (p : ℚ) * ((i : ℚ) + 1) - 1) ?_ ?_ ?_
  · exact Finset.card_image_le.trans (by simp)
  · intro A hA
    rw [hS A hA, Finset.prod_ne_zero_iff]
    intro l hl
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hl
    rw [Nat.cast_sub hp2]
    intro e
    have e1 : (p : ℚ) * p = p * (i + 1) := by push_cast at e; linarith
    have e2 : p * p = p * (i + 1) := by exact_mod_cast e1
    have := Nat.eq_of_mul_eq_mul_left hp.pos e2
    have := Finset.mem_range.1 hi
    omega
  · intro A hA B hB hAB
    have hm := h A hA B hB hAB
    have hlt : (A ∩ B).card < p ^ 2 - 1 := by
      rw [← hS A hA]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, ?_⟩)
      intro e
      have hsub : A ⊆ B := Finset.inter_eq_left.1 e
      exact hAB (Finset.eq_of_subset_of_card_le hsub (by rw [hS A hA, hS B hB]))
    have h4 := Nat.div_add_mod (A ∩ B).card p
    set n := (A ∩ B).card
    have h5 : n + 1 = p * (n / p + 1) := by rw [mul_add, mul_one]; omega
    have h6 : n / p < p - 1 := by
      have : p * (n / p + 1) < p * p := by rw [← h5, ← pow_two]; omega
      have := Nat.lt_of_mul_lt_mul_left this
      omega
    refine Finset.prod_eq_zero (i := (n : ℚ)) ?_ (sub_self _)
    refine Finset.mem_image.2 ⟨n / p, Finset.mem_range.2 h6, ?_⟩
    have h7 : (n : ℚ) + 1 = p * (((n / p : ℕ) : ℚ) + 1) := by exact_mod_cast h5
    linarith

end W2103

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_05618_c2.main := by
  intro p hp
  have h2 := hp.two_le
  have hc : Fintype.card (OMA.S_arxiv_2103_05618_c2.Vert p) = (p ^ 3).choose (p ^ 2 - 1) := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  have hN : p ^ (p ^ 2 - 1) ≤ Fintype.card (OMA.S_arxiv_2103_05618_c2.Vert p) := by
    rw [hc]
    refine W2103.pow_le_choose p _ _ ?_ hp.pos
    calc p * (p ^ 2 - 1) ≤ p * p ^ 2 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = p ^ 3 := by ring
  refine ⟨hN, fun S hS => ?_⟩
  have hp1 : p - 1 + 1 = p := by omega
  have key : S.card ≤ ∑ i ∈ Finset.range (p - 1 + 1), (p ^ 3).choose i := by
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    rcases hS with hS | hS
    · refine W2103.clique hp _ ?_ ?_
      · intro A hA
        obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hA
        exact a.2
      · intro A hA B hB hAB
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hA
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hB
        exact (hS ha hb (fun e => hAB (by rw [e]))).2
    · refine W2103.indep hp _ ?_ ?_
      · intro A hA
        obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hA
        exact a.2
      · intro A hA B hB hAB e
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hA
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hB
        have hab : a ≠ b := fun e => hAB (by rw [e])
        exact hS ha hb hab ⟨hab, e⟩
  refine ⟨by rwa [hp1] at key, ?_⟩
  have h3 : p ^ 3 + 1 ≤ p ^ 4 := by
    have : 1 ≤ p ^ 3 := Nat.one_le_pow _ _ hp.pos
    calc p ^ 3 + 1 ≤ p ^ 3 * 2 := by omega
      _ ≤ p ^ 3 * p := Nat.mul_le_mul_left _ h2
      _ = p ^ 4 := by ring
  have h4 : S.card ≤ (p ^ 4) ^ (p - 1) :=
    (key.trans (W2103.sum_choose_le _ _)).trans (Nat.pow_le_pow_left h3 _)
  have h5 : (p - 1) * (p + 1) = p ^ 2 - 1 := by
    have := Nat.sq_sub_sq p 1
    rw [one_pow] at this
    rw [this, mul_comm]
  calc S.card ^ (p + 1) ≤ ((p ^ 4) ^ (p - 1)) ^ (p + 1) := Nat.pow_le_pow_left h4 _
    _ = (p ^ (p ^ 2 - 1)) ^ 4 := by rw [← pow_mul, h5, ← pow_mul, ← pow_mul, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left hN 4
