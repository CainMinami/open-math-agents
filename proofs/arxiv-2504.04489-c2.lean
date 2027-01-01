import OMAStatements.S_arxiv_2504_04489_c2
import Mathlib

namespace KB1_2504

open DihedralGroup OMA.S_arxiv_2504_04489_c2

def zi (j : ZMod 0) : ℤ := j
def iz (j : ℤ) : ZMod 0 := j

@[simp] lemma zi_iz (j : ℤ) : zi (iz j) = j := rfl
@[simp] lemma iz_zi (j : ZMod 0) : iz (zi j) = j := rfl
@[simp] lemma zi_add (a b : ZMod 0) : zi (a + b) = zi a + zi b := rfl
@[simp] lemma zi_sub (a b : ZMod 0) : zi (a - b) = zi a - zi b := rfl
@[simp] lemma zi_neg (a : ZMod 0) : zi (-a) = - zi a := rfl
@[simp] lemma zi_zero : zi 0 = 0 := rfl
@[simp] lemma zi_one : zi 1 = 1 := rfl

lemma iz_eq {a : ZMod 0} {b : ℤ} (h : zi a = b) : a = iz b := h

/-- The explicit length of an element of the infinite dihedral group. -/
def L : DihedralGroup 0 → ℕ
  | r j => 2 * (zi j).natAbs
  | sr i => (2 * zi i - 1).natAbs

/-- The alternating word of length `k` starting with the letter `b`. -/
def alt : Bool → ℕ → List Bool
  | _, 0 => []
  | b, k + 1 => b :: alt (!b) k

lemma length_alt : ∀ (b : Bool) (k : ℕ), (alt b k).length = k
  | _, 0 => rfl
  | b, k + 1 => by simp [alt, length_alt (!b) k]

lemma wordProd_cons (b : Bool) (ω : List Bool) : wordProd (b :: ω) = gen b * wordProd ω := by
  simp [wordProd]

lemma wordProd_nil : wordProd [] = 1 := rfl

lemma L_one : L 1 = 0 := rfl

lemma L_gen_mul (b : Bool) (x : DihedralGroup 0) : L (gen b * x) ≤ L x + 1 := by
  cases b <;> cases x <;> simp [gen, L] <;> omega

lemma L_le : ∀ ω : List Bool, L (wordProd ω) ≤ ω.length
  | [] => by simp [wordProd_nil, L_one]
  | b :: ω => by
    rw [wordProd_cons, List.length_cons]
    exact le_trans (L_gen_mul b _) (Nat.add_le_add_right (L_le ω) 1)

lemma prod_alt (j : ℕ) :
    wordProd (alt false (2 * j)) = r (iz j) ∧ wordProd (alt true (2 * j)) = r (iz (-j)) ∧
    wordProd (alt false (2 * j + 1)) = sr (iz (-j)) ∧ wordProd (alt true (2 * j + 1)) = sr (iz (1 + j)) := by
  induction j with
  | zero => refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [alt, wordProd_cons, wordProd_nil, gen] <;> rfl
  | succ j ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have e1 : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
    rw [e1]
    simp only [alt, Bool.not_false, Bool.not_true, wordProd_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1]; simp only [gen, sr_mul_r, sr_mul_sr]; congr 1; apply iz_eq
      simp only [zi_add, zi_sub, zi_zero, zi_one, zi_iz]; push_cast; ring
    · rw [h2]; simp only [gen, sr_mul_r, sr_mul_sr]; congr 1; apply iz_eq
      simp only [zi_add, zi_sub, zi_zero, zi_one, zi_iz]; push_cast; ring
    · rw [h2]; simp only [gen, sr_mul_r, sr_mul_sr]; congr 1; apply iz_eq
      simp only [zi_add, zi_sub, zi_zero, zi_one, zi_iz]; push_cast; ring
    · rw [h1]; simp only [gen, sr_mul_r, sr_mul_sr]; congr 1; apply iz_eq
      simp only [zi_add, zi_sub, zi_zero, zi_one, zi_iz]; push_cast; ring

lemma L_alt (b : Bool) (k : ℕ) : L (wordProd (alt b k)) = k := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · cases b
    · rw [(prod_alt j).1]; simp [L]
    · rw [(prod_alt j).2.1]; simp [L]
  · cases b
    · rw [(prod_alt j).2.2.1]; simp [L]; omega
    · rw [(prod_alt j).2.2.2]; simp [L]; omega

lemma exists_alt (x : DihedralGroup 0) : ∃ b, wordProd (alt b (L x)) = x := by
  cases x with
  | r j =>
    rcases le_or_gt 0 (zi j) with h | h
    · refine ⟨false, ?_⟩
      have e : L (r j) = 2 * (zi j).toNat := by simp only [L]; omega
      rw [e, (prod_alt _).1]; congr 1; symm; apply iz_eq; omega
    · refine ⟨true, ?_⟩
      have e : L (r j) = 2 * (-zi j).toNat := by simp only [L]; omega
      rw [e, (prod_alt _).2.1]; congr 1; symm; apply iz_eq; omega
  | sr i =>
    rcases le_or_gt (zi i) 0 with h | h
    · refine ⟨false, ?_⟩
      have e : L (sr i) = 2 * (-zi i).toNat + 1 := by simp only [L]; omega
      rw [e, (prod_alt _).2.2.1]; congr 1; symm; apply iz_eq; omega
    · refine ⟨true, ?_⟩
      have e : L (sr i) = 2 * (zi i - 1).toNat + 1 := by simp only [L]; omega
      rw [e, (prod_alt _).2.2.2]; congr 1; symm; apply iz_eq; omega

lemma len_eq (x : DihedralGroup 0) : len x = L x := by
  obtain ⟨b, hb⟩ := exists_alt x
  unfold len
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨alt b (L x), length_alt b _, hb⟩
  · apply le_csInf
    · exact ⟨L x, alt b (L x), length_alt b _, hb⟩
    · rintro k ⟨ω, rfl, hω⟩
      rw [← hω]
      exact L_le ω

lemma alt_sub : ∀ (n : ℕ) (b : Bool) (k : ℕ), k ≤ n → (alt b k).Sublist (alt b n)
  | 0, b, k, h => by
    have : k = 0 := by omega
    subst this; exact List.Sublist.refl _
  | n + 1, b, 0, _ => List.nil_sublist _
  | n + 1, b, k + 1, h => by
    simp only [alt]
    exact (alt_sub n (!b) k (by omega)).cons_cons b

lemma alt_sub' (b c : Bool) {k n : ℕ} (h : k < n) : (alt c k).Sublist (alt b n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_cases hcb : c = b
  · subst hcb; exact alt_sub _ c k h.le
  · have : c = !b := by cases b <;> cases c <;> simp_all
    subst this
    simp only [alt]
    exact (alt_sub m (!b) k (by omega)).cons b

/-- All elements of explicit length `< n`. -/
def T (n : ℕ) : Finset (DihedralGroup 0) :=
  (Finset.range n).biUnion fun k => {wordProd (alt false k), wordProd (alt true k)}

lemma mem_T (n : ℕ) (x : DihedralGroup 0) : x ∈ T n ↔ L x < n := by
  constructor
  · intro hx
    simp only [T, Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hx
    obtain ⟨k, hk, rfl | rfl⟩ := hx <;> rw [L_alt] <;> exact hk
  · intro hx
    obtain ⟨b, hb⟩ := exists_alt x
    simp only [T, Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨L x, hx, ?_⟩
    cases b
    · exact Or.inl hb.symm
    · exact Or.inr hb.symm

lemma alt_ne (n : ℕ) (hn : 1 ≤ n) : wordProd (alt false n) ≠ wordProd (alt true n) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [(prod_alt j).1, (prod_alt j).2.1]
    intro h
    have := congrArg zi (r.inj h)
    simp at this
    omega
  · rw [(prod_alt j).2.2.1, (prod_alt j).2.2.2]
    intro h
    have := congrArg zi (sr.inj h)
    simp at this
    omega

lemma card_T : ∀ n : ℕ, (T (n + 1)).card = 2 * n + 1
  | 0 => by
    have : T 1 = {1} := by
      simp [T, alt, wordProd_nil]
    rw [this]; rfl
  | n + 1 => by
    have hT : T (n + 1 + 1) = {wordProd (alt false (n + 1)), wordProd (alt true (n + 1))} ∪ T (n + 1) := by
      simp only [T]
      rw [Finset.range_add_one, Finset.biUnion_insert]
    rw [hT, Finset.card_union_of_disjoint, Finset.card_pair (alt_ne _ (by omega)), card_T n]
    · ring
    · rw [Finset.disjoint_left]
      intro x hx hx'
      rw [mem_T] at hx'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rw [L_alt] at hx' <;> omega

end KB1_2504

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_04489_c2.main := by
  intro w hw
  open KB1_2504 OMA.S_arxiv_2504_04489_c2 in
  obtain ⟨b, hb⟩ := exists_alt w
  have hn : 1 ≤ L w := by
    by_contra h
    have h0 : L w = 0 := by omega
    rw [h0] at hb
    exact hw (by rw [← hb]; rfl)
  have hset : {x | bruhatLE x w} = ↑(insert w (T (L w))) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, mem_T]
    constructor
    · rintro ⟨ω, ω', hω, hlen, hsub, hx⟩
      have h1 : L x ≤ ω'.length := hx ▸ L_le ω'
      have h2 := hsub.length_le
      rw [hlen, len_eq] at h2
      by_cases heq : ω'.length = ω.length
      · left
        rw [← hx, ← hω, hsub.eq_of_length heq]
      · right
        rw [hlen, len_eq] at heq
        omega
    · rintro (rfl | hx)
      · exact ⟨alt b (L x), alt b (L x), hb, by rw [length_alt, len_eq], List.Sublist.refl _, hb⟩
      · obtain ⟨c, hc⟩ := exists_alt x
        exact ⟨alt b (L w), alt c (L x), hb, by rw [length_alt, len_eq], alt_sub' b c hx, hc⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_insert_of_notMem (by rw [mem_T]; omega), len_eq]
  obtain ⟨m, hm⟩ : ∃ m, L w = m + 1 := ⟨L w - 1, by omega⟩
  rw [hm, card_T]
  ring
