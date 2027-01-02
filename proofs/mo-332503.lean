import OMAStatements.S_mo_332503

namespace OMA.S_mo_332503

open Finset

variable {E : Type*} [DecidableEq E] [Fintype E]

namespace Poly

def eval (G : Finset E) (p : Poly E) : ℚ := (p.map fun a => if a.1 ⊆ G then a.2 else 0).sum

@[simp] theorem eval_scalar (G : Finset E) (q : ℚ) : eval G (scalar q) = q := by
  simp [eval, scalar]

@[simp] theorem eval_mono (G s : Finset E) : eval G (mono s) = if s ⊆ G then 1 else 0 := by
  simp [eval, mono]

@[simp] theorem eval_add (G : Finset E) (p q : Poly E) :
    eval G (add p q) = eval G p + eval G q := by simp [eval, add]

@[simp] theorem eval_scale (G : Finset E) (s : ℚ) (p : Poly E) :
    eval G (scale s p) = s * eval G p := by
  simp [eval, scale, ← List.sum_map_mul_left, Function.comp_def, mul_ite]

@[simp] theorem eval_mul (G : Finset E) (p q : Poly E) :
    eval G (mul p q) = eval G p * eval G q := by
  simp only [eval, mul, List.map_flatMap, List.map_map]
  rw [List.flatMap_def, List.sum_flatten, List.map_map, ← List.sum_map_mul_right]
  congr 2 with a
  by_cases h : a.1 ⊆ G <;> simp [Function.comp_def, h, union_subset_iff, ← List.sum_map_mul_left, mul_ite]

@[simp] theorem eval_oneMinus (G : Finset E) (p : Poly E) :
    eval G (oneMinus p) = 1 - eval G p := by simp [oneMinus,sub_eq_add_neg]

@[simp] theorem eval_prod {I : Type*} (G : Finset E) (s : Finset I) (f : I → Poly E) :
    eval G (prod s f) = ∏ i ∈ s, eval G (f i) := by
  rw [← prod_map_toList, prod]
  induction s.toList <;> simp_all

@[simp] theorem eval_sum {I : Type*} (G : Finset E) (s : Finset I) (f : I → Poly E) :
    eval G (sum s f) = ∑ i ∈ s, eval G (f i) := by
  rw [← sum_map_toList, sum]
  induction s.toList <;> simp_all [eval, add]

theorem sum_eval (p : Poly E) :
    (∑ G : Finset E, eval G p) = 2^Fintype.card E * average p := by
  induction p with
  | nil => simp [eval, average]
  | cons a p ih =>
    have h : univ.filter (a.1 ⊆ ·) = Icc a.1 univ := by ext; simp
    change ∑ G : Finset E, ((if a.1 ⊆ G then a.2 else 0) + eval G p) =
      2^Fintype.card E * (a.2 / 2^a.1.card + average p)
    simp [sum_add_distrib, ih, mul_add, ← sum_filter, h, card_Icc_finset, pow_sub₀, card_le_univ]
    ring

end Poly

open Poly

theorem required (K F G : Finset E) : K \ F ⊆ G ↔ K ⊆ F ∪ G := by grind

open Classical in
theorem eval_avoid (B : Finset (Finset E)) (F G : Finset E) :
    eval G (avoidPoly B F) = if avoids B (F ∪ G) then 1 else 0 := by
  simp [avoidPoly, required, sub_ite, prod_ite, zero_pow_eq, filter_eq_empty_iff]
  exact if_congr .rfl rfl rfl

theorem eval_match (M : Finset (Finset E)) (F G : Finset E) (u : ℚ) :
    eval G (matchPoly M F u) = u ^ count M (F ∪ G) := by
  simp [matchPoly, required, count, ← prod_const, prod_filter]
  exact prod_congr rfl fun K _ => by split_ifs <;> ring

theorem mem_legal {B : Finset (Finset E)} {e : E} {G : Finset E} :
    e ∈ legal B G ↔ e ∉ G ∧ avoids B (insert e G) := by
  classical simp [legal]

theorem eval_addable (B : Finset (Finset E)) (e : E) (G : Finset E) :
    eval G (addable B e) = if e ∈ legal B G then 1 else 0 := by
  classical
  simp [addable, eval_avoid, mem_legal, ite_and, sub_ite, ite_mul]
  congr!

theorem eval_inv (p : Poly E) (G : Finset E) {a N : ℕ} (ha : 0 < a)
    (hp : eval G p = a) (hN : a ≤ N) : eval G (Poly.invCount p N) = 1 / a := by
  have : (a:ℚ) ≠ 0 := by positivity
  induction N with
  | zero => omega
  | succ N ih =>
    simp [Poly.invCount, hp]
    obtain rfl | h := hN.eq_or_lt
    · push_cast; field_simp; ring
    · simp [ih (by omega), this]

theorem count_old {M : Finset (Finset E)} {e : E} {G : Finset E}
    (h : e ∉ G) : count (M.filter (e ∉ ·)) G = count M G := by
  unfold count; congr 1; grind

theorem count_new {M : Finset (Finset E)} {e : E} {G : Finset E}
    (h : e ∉ G) : count (M.filter (e ∈ ·)) (insert e G) = count M (insert e G) - count M G := by
  unfold count
  rw [← card_sdiff_of_subset (monotone_filter_right M fun _ _ h => h.trans (subset_insert _ _))]
  congr 1; grind

theorem initial_identity (B M : Finset (Finset E)) (u : ℚ) :
    initialLaw B M u = 2^Fintype.card E * initial B M u := by
  classical
  simp [initialLaw, initial, ← sum_eval, eval_avoid, eval_match]

theorem pair_identity (B M : Finset (Finset E)) (q : Bool) (u v : ℚ) :
    pairLaw B M q u v = 2^Fintype.card E * joint B M q u v := by
  rw [pairLaw, joint, ← sum_eval]
  refine sum_congr rfl fun G _ => ?_
  conv_rhs => simp only [eval_mul, eval_sum, eval_addable, ite_mul, one_mul, zero_mul, sum_ite_mem,
    univ_inter, mul_sum]
  refine sum_congr rfl fun e he => ?_
  have h := (mem_legal.1 he).1
  rw [eval_match, eval_match, empty_union, singleton_union, count_old h, count_new h]
  congr 1
  cases q
  · simp
  · exact (eval_inv (Poly.sum univ (addable B)) G (card_pos.2 ⟨e,he⟩) (by simp [eval_addable])
      (card_le_univ _)).symm

theorem insert_sum (e : E) (g : Finset E → ℕ) :
    (∑ G : Finset E, if e ∉ G then g (insert e G) else 0) =
    ∑ H : Finset E, if e ∈ H then g H else 0 := by
  rw [← sum_filter, ← sum_filter]
  apply sum_bij' (fun G _ => insert e G) (fun H _ => H.erase e) <;> simp_all [insert_erase]

theorem marks (M : Finset (Finset E)) (n : ℕ) (hM : ∀ K ∈ M, K.card = n) (H : Finset E) :
    (∑ e ∈ H, count (M.filter (e ∈ ·)) H) = n * count M H := by
  simp only [count, card_filter, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun K hK => ?_
  by_cases h : K ⊆ H <;> simp [h, inter_eq_right.2, hM K hK]

theorem marked_identity (B M : Finset (Finset E)) (n : ℕ) (hM : ∀ K ∈ M, K.card = n) :
    (∑ G : Finset E, ∑ e ∈ legal B G, (count M (insert e G) - count M G)) =
    n * ∑ H : Finset E, if (B.filter (· ⊆ H)).Nonempty then 0 else count M H := by
  classical
  let g := fun (e : E) (H : Finset E) => if avoids B H then count (M.filter (e ∈ ·)) H else 0
  trans ∑ e : E, ∑ H : Finset E, if e ∈ H then g e H else 0
  · simp only [← insert_sum]
    rw [sum_comm]
    refine sum_congr rfl fun G _ => ?_
    simp only [legal, sum_filter, ite_and]
    refine sum_congr rfl fun e _ => ?_
    split_ifs <;> simp_all [g, count_new]
  · rw [sum_comm, mul_sum]
    refine sum_congr rfl fun H _ => ?_
    have : (B.filter (· ⊆ H)).Nonempty ↔ ¬avoids B H := by simp [avoids, filter_nonempty_iff]
    by_cases h : avoids B H <;> simp [g, h, this, sum_ite_mem, marks M n hM]

theorem all_matchings_size (n : ℕ) (K : Finset (Edges n)) (hK : K ∈ matchings n) :
    K.card = n := by
  obtain ⟨π,_,rfl⟩ := mem_image.1 hK
  rw [card_image_of_injective _ fun _ _ h => congrArg Prod.fst h, card_fin]

end OMA.S_mo_332503

open OMA.S_mo_332503 in
theorem OMA.solution : type_of% @OMA.S_mo_332503.main := by
  intro n u v q
  refine ⟨?_, ?_, marked_identity _ _ _ (all_matchings_size n)⟩ <;>
    simp [initial_identity, pair_identity, mul_div_mul_left]
