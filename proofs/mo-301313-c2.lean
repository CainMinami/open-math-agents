import OMAStatements.S_mo_301313_c2
import Mathlib

open Matrix OMA.S_mo_301313_c2

namespace Mo301313c2

/-- A 0-1 column of height three. -/
abbrev Col := Bool × Bool × Bool

/-- Entry of a column. -/
def bit (c : Col) (i : Fin 3) : Bool := if i = 0 then c.1 else if i = 1 then c.2.1 else c.2.2

/-- Unsigned entry. -/
def plus (c : Col) (i : Fin 3) : ℤ := if bit c i then 1 else 0

/-- Entry after the sign rule. -/
def alt (c : Col) (i : Fin 3) : ℤ :=
  if bit c i then (if (i = 1 ∧ bit c 0) ∨ (i = 2 ∧ (bit c 0 ∨ bit c 1)) then -1 else 1) else 0

/-- Allowed value of a minor. -/
def small (x : ℤ) : Bool := x == 0 || x == 1 || x == -1

/-- The minor conditions of size one, two, three for a family of columns. -/
def Good (v : Col → Fin 3 → ℤ) (ok : Col → Bool) : Prop :=
  (∀ i a, ok a → small (v a i)) ∧
  (∀ i j a b, ok a → ok b → small (v a i * v b j - v b i * v a j)) ∧
  (∀ i j k, (i ≠ j ∧ i ≠ k ∧ j ≠ k) → ∀ a b c, ok a → ok b → ok c →
    small (v a i * v b j * v c k - v a i * v c j * v b k - v b i * v a j * v c k
      + v b i * v c j * v a k + v c i * v a j * v b k - v c i * v b j * v a k))

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
instance (v ok) : Decidable (Good v ok) := by unfold Good; infer_instance

lemma good1 : Good plus (fun c => c != (true, true, false)) := by decide +kernel
lemma good2 : Good plus (fun c => c != (true, false, true)) := by decide +kernel
lemma good3 : Good plus (fun c => c != (false, true, true)) := by decide +kernel
lemma good4 : Good alt (fun c => c != (true, true, true)) := by decide +kernel

lemma small_range {x : ℤ} (h : small x) : x ∈ Set.range SignType.cast := by
  simp only [small, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩
  · exact ⟨-1, by simp [h]⟩

lemma range_cases {x : ℤ} (h : x ∈ Set.range SignType.cast) : x = 0 ∨ x = 1 ∨ x = -1 := by
  obtain ⟨s, rfl⟩ := h
  cases s <;> simp

lemma tu_of_good {n : ℕ} {v : Col → Fin 3 → ℤ} {ok : Col → Bool} (h : Good v ok)
    (c : Fin n → Col) (hc : ∀ j, ok (c j)) (A : Matrix (Fin 3) (Fin n) ℤ)
    (hA : ∀ i j, A i j = v (c j) i) : A.IsTotallyUnimodular := by
  intro k f g hf hg
  have hk : k ≤ 3 := by simpa using Fintype.card_le_of_injective f hf
  apply small_range
  interval_cases k
  · simp [small]
  · simpa [hA] using h.1 (f 0) (c (g 0)) (hc _)
  · simpa [det_fin_two, hA] using h.2.1 (f 0) (f 1) (c (g 0)) (c (g 1)) (hc _) (hc _)
  · simpa [det_fin_three, hA] using
      h.2.2 (f 0) (f 1) (f 2) ⟨hf.ne (by decide), hf.ne (by decide), hf.ne (by decide)⟩ (c (g 0)) (c (g 1)) (c (g 2)) (hc _) (hc _) (hc _)

/-- Sign of a boolean. -/
def sg (b : Bool) : ℤ := if b then 1 else -1

lemma no_signs : ∀ a b c d e f x y z : Bool,
    ¬ (small (sg a * sg y - sg x * sg b) ∧ small (sg c * sg z - sg x * sg d) ∧
      small (sg e * sg z - sg y * sg f) ∧
      small (sg a * (0 * sg f - sg e * sg d) - sg c * (sg b * sg f - sg e * 0)
        + 0 * (sg b * sg d - 0 * 0))) := by
  decide +kernel

lemma sg_of {s m : ℤ} (h : s = m ∨ s = -m) (hm : m = 1) : ∃ b, s = sg b := by
  rcases h with h | h
  · exact ⟨true, by simp [sg, h, hm]⟩
  · exact ⟨false, by simp [sg, h, hm]⟩

lemma zero_of {s m : ℤ} (h : s = m ∨ s = -m) (hm : m = 0) : s = 0 := by
  rcases h with h | h <;> simp [h, hm]

lemma small_of_range {x : ℤ} (h : x ∈ Set.range SignType.cast) : small x := by
  rcases range_cases h with h | h | h <;> simp [small, h]

lemma obstruction {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℤ) (h : Signable M) : ¬ Obstructed M := by
  rintro ⟨⟨p, p0, p1, p2⟩, ⟨q, q0, q1, q2⟩, ⟨r, r0, r1, r2⟩, ⟨s, s0, s1, s2⟩⟩
  obtain ⟨S, hS, hT⟩ := h
  rw [isTotallyUnimodular_iff] at hT
  obtain ⟨a, ha⟩ := sg_of (hS 0 p) p0
  obtain ⟨b, hb⟩ := sg_of (hS 1 p) p1
  obtain ⟨c, hc⟩ := sg_of (hS 0 q) q0
  obtain ⟨d, hd⟩ := sg_of (hS 2 q) q2
  obtain ⟨e, he⟩ := sg_of (hS 1 r) r1
  obtain ⟨f, hf⟩ := sg_of (hS 2 r) r2
  obtain ⟨x, hx⟩ := sg_of (hS 0 s) s0
  obtain ⟨y, hy⟩ := sg_of (hS 1 s) s1
  obtain ⟨z, hz⟩ := sg_of (hS 2 s) s2
  have zp := zero_of (hS 2 p) p2
  have zq := zero_of (hS 1 q) q1
  have zr := zero_of (hS 0 r) r0
  have h1 := small_of_range (hT 2 ![0, 1] ![p, s])
  have h2 := small_of_range (hT 2 ![0, 2] ![q, s])
  have h3 := small_of_range (hT 2 ![1, 2] ![r, s])
  have h4 := small_of_range (hT 3 ![0, 1, 2] ![p, q, r])
  simp only [det_fin_two, det_fin_three, submatrix_apply, cons_val_zero, cons_val_one,
    cons_val, ha, hb, hc, hd, he, hf, hx, hy, hz, zp, zq, zr] at h1 h2 h3 h4
  refine no_signs a b c d e f x y z ⟨h1, h2, h3, ?_⟩
  convert h4 using 2
  ring

lemma output_pos {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℤ) (h : HasCol M 1 1 1) :
    output M = M := by
  simp [output, h]

open Classical in
lemma output_neg {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℤ) (h : ¬ HasCol M 1 1 1) (i j) :
    output M i j = if ∃ k, k < i ∧ M k j = 1 then -M i j else M i j := by
  have : output M = fun i j => if ∃ k, k < i ∧ M k j = 1 then -M i j else M i j := by
    simp only [output, h, if_false]
    funext i j
    congr
  rw [this]

lemma output_signing {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℤ) : IsSigning M (output M) := by
  intro i j
  by_cases h : HasCol M 1 1 1
  · exact Or.inl (by rw [output_pos M h])
  · rw [output_neg M h]
    by_cases h2 : ∃ k, k < i ∧ M k j = 1
    · exact Or.inr (if_pos h2)
    · exact Or.inl (if_neg h2)

/-- Column code. -/
def code {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℤ) (j : Fin n) : Col :=
  (decide (M 0 j = 1), decide (M 1 j = 1), decide (M 2 j = 1))

lemma plus_code {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℤ) (hM : IsZeroOne M) (i j) :
    M i j = plus (code M j) i := by
  have h := hM i j
  fin_cases i <;> rcases h with h | h <;> simp_all [plus, code, bit]

lemma output_tu {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℤ) (hM : IsZeroOne M)
    (h : ¬ Obstructed M) : (output M).IsTotallyUnimodular := by
  classical
  have e0 : ∀ i j, M i j ≠ 1 → M i j = 0 := fun i j h => (hM i j).resolve_right h
  by_cases h1 : HasCol M 1 1 1
  · have hout := output_pos M h1
    rw [hout]
    have h' : ¬ HasCol M 1 1 0 ∨ ¬ HasCol M 1 0 1 ∨ ¬ HasCol M 0 1 1 := by
      unfold Obstructed at h
      tauto
    rcases h' with h' | h' | h'
    · refine tu_of_good good1 (code M) (fun j => ?_) M (plus_code M hM)
      simp only [bne_iff_ne, ne_eq]
      intro hj
      simp only [code, Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hj
      exact h' ⟨j, hj.1, hj.2.1, e0 _ _ hj.2.2⟩
    · refine tu_of_good good2 (code M) (fun j => ?_) M (plus_code M hM)
      simp only [bne_iff_ne, ne_eq]
      intro hj
      simp only [code, Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hj
      exact h' ⟨j, hj.1, e0 _ _ hj.2.1, hj.2.2⟩
    · refine tu_of_good good3 (code M) (fun j => ?_) M (plus_code M hM)
      simp only [bne_iff_ne, ne_eq]
      intro hj
      simp only [code, Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not] at hj
      exact h' ⟨j, e0 _ _ hj.1, hj.2.1, hj.2.2⟩
  · refine tu_of_good good4 (code M) (fun j => ?_) (output M) (fun i j => ?_)
    · simp only [bne_iff_ne, ne_eq]
      intro hj
      simp only [code, Prod.mk.injEq, decide_eq_true_eq] at hj
      exact h1 ⟨j, hj.1, hj.2.1, hj.2.2⟩
    · rw [output_neg M h1]
      have a0 := hM 0 j
      have a1 := hM 1 j
      have a2 := hM 2 j
      fin_cases i <;> rcases a0 with a0 | a0 <;> rcases a1 with a1 | a1 <;>
        rcases a2 with a2 | a2 <;>
        simp [alt, code, bit, a0, a1, a2, Fin.exists_fin_succ]

end Mo301313c2

open Mo301313c2 in
theorem OMA.solution : type_of% @OMA.S_mo_301313_c2.main := by
  refine ⟨fun n M hM => ⟨⟨obstruction M, fun h => ⟨output M, output_signing M, output_tu M hM h⟩⟩,
    fun h => ⟨output_signing M, output_tu M hM h⟩⟩, ?_⟩
  rintro m n M ⟨S, hS, hT⟩ r
  exact obstruction _ ⟨S.submatrix r id, fun i j => hS (r i) j, hT.submatrix r id⟩
