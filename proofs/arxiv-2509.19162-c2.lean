import OMAStatements.S_arxiv_2509_19162_c2
import Mathlib

namespace Proof_S_arxiv_2509_19162_c2

open OMA.S_arxiv_2509_19162_c2

def mat {m : ℕ} (a b c : ZMod m) : Matrix (Fin 3) (Fin 3) (ZMod m) :=
  !![1, a, c; 0, 1, b; 0, 0, 1]

lemma mat_mul {m : ℕ} (a b c a' b' c' : ZMod m) :
    mat a b c * mat a' b' c' = mat (a + a') (b + b') (c + c' + a * b') := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [mat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma mat_one {m : ℕ} : (mat 0 0 0 : Matrix (Fin 3) (Fin 3) (ZMod m)) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat]

lemma powX {m : ℕ} (s : ZMod m) (k : ℕ) : (mat s 0 0) ^ k = mat ((k : ZMod m) * s) 0 0 := by
  induction k with
  | zero => simp [mat_one]
  | succ k ih => rw [pow_succ, ih, mat_mul]; congr 1 <;> push_cast <;> ring

lemma powY {m : ℕ} (s : ZMod m) (k : ℕ) : (mat 0 s 0) ^ k = mat 0 ((k : ZMod m) * s) 0 := by
  induction k with
  | zero => simp [mat_one]
  | succ k ih => rw [pow_succ, ih, mat_mul]; congr 1 <;> push_cast <;> ring

def sgn {m : ℕ} (e : Bool) : ZMod m := if e then 1 else -1

lemma sgn_sq {m : ℕ} (e : Bool) : (sgn e : ZMod m) * sgn e = 1 := by
  cases e <;> simp [sgn]

lemma neg_sgn {m : ℕ} (e : Bool) : -(sgn e : ZMod m) = sgn (!e) := by
  cases e <;> simp [sgn]

lemma gx_mem {m : ℕ} (e : Bool) : mat (sgn e) 0 0 ∈ fundGens m := by
  cases e <;> simp [fundGens, sgn, mat]

lemma gy_mem {m : ℕ} (e : Bool) : mat 0 (sgn e) 0 ∈ fundGens m := by
  cases e <;> simp [fundGens, sgn, mat]


lemma word_prod {m : ℕ} (σ τ : Bool) (j i i2 t d1 d2 : ℕ) :
    (List.replicate j (mat 0 (sgn τ) 0) ++ List.replicate i (mat (sgn σ) 0 0) ++
      [mat 0 (sgn τ) 0] ++ List.replicate i2 (mat (sgn σ) 0 0) ++
      List.replicate t (mat 0 (sgn τ) 0) ++ List.replicate d1 (mat (sgn (!σ)) 0 0) ++
      List.replicate d2 (mat 0 (sgn (!τ)) 0)).prod =
    mat ((sgn σ : ZMod m) * ((i : ZMod m) + (i2 : ZMod m) - (d1 : ZMod m)))
      ((sgn τ : ZMod m) * ((j : ZMod m) + 1 + (t : ZMod m) - (d2 : ZMod m)))
      ((sgn σ : ZMod m) * (sgn τ : ZMod m) * ((i : ZMod m) + ((i : ZMod m) + (i2 : ZMod m)) * (t : ZMod m)
        - ((i : ZMod m) + (i2 : ZMod m) - (d1 : ZMod m)) * (d2 : ZMod m))) := by
  simp only [List.prod_append, List.prod_replicate, List.prod_cons, List.prod_nil, mul_one,
    powX, powY, mat_mul, ← neg_sgn]
  congr 1 <;> ring

lemma pick {m : ℕ} [NeZero m] (a : ZMod m) :
    ∃ e : Bool, ∃ A : ℕ, A ≤ m / 2 ∧ (sgn e : ZMod m) * (A : ZMod m) = a := by
  by_cases h : a.val ≤ m / 2
  · exact ⟨true, a.val, h, by simp [sgn, ZMod.natCast_zmod_val]⟩
  · refine ⟨false, (-a).val, ?_, by simp [sgn, ZMod.natCast_zmod_val]⟩
    have ha : a ≠ 0 := by
      rintro rfl
      simp at h
    rw [ZMod.neg_val, if_neg ha]
    have := ZMod.val_lt a
    omega

lemma unitri_eq {m : ℕ} (g : Matrix (Fin 3) (Fin 3) (ZMod m)) (hg : IsUnitriangular g) :
    g = mat (g 0 1) (g 1 2) (g 0 2) := by
  obtain ⟨hd, hl⟩ := hg
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat, hd, hl]

lemma upper (m : ℕ) (hm : 20 ≤ m) (g : Matrix (Fin 3) (Fin 3) (ZMod m))
    (hg : IsUnitriangular g) :
    ∃ w : List (Matrix (Fin 3) (Fin 3) (ZMod m)),
      (∀ s ∈ w, s ∈ fundGens m) ∧ w.prod = g ∧ w.length ≤ 2 * (m / 2) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨σ, A, hA, hσ⟩ := pick (g 0 1)
  obtain ⟨τ, B, hB, hτ⟩ := pick (g 1 2)
  set u := m / 4 with hu
  set P := max A u with hP
  set Q := max B u with hQ
  have hAP : A ≤ P := le_max_left _ _
  have huP : u ≤ P := le_max_right _ _
  have hBQ : B ≤ Q := le_max_left _ _
  have huQ : u ≤ Q := le_max_right _ _
  have hPc : P = A ∨ P = u := max_choice _ _
  have hQc : Q = B ∨ Q = u := max_choice _ _
  have hu5 : 5 ≤ u := by omega
  have hm4 : m < 4 * u + 4 := by omega
  have hmu : m ≤ u * u := by nlinarith
  have hPQ : u * u ≤ P * Q := Nat.mul_le_mul huP huQ
  set r := ((sgn σ : ZMod m) * sgn τ * g 0 2 + (A : ZMod m) * ((Q - B : ℕ) : ZMod m)).val with hr
  have hrm : r < m := ZMod.val_lt _
  have hPpos : 0 < P := by omega
  have ht : r / P < Q := by
    rw [Nat.div_lt_iff_lt_mul hPpos]; nlinarith
  have hi : r % P < P := Nat.mod_lt _ hPpos
  refine ⟨List.replicate (Q - 1 - r / P) (mat 0 (sgn τ) 0) ++ List.replicate (r % P) (mat (sgn σ) 0 0) ++
      [mat 0 (sgn τ) 0] ++ List.replicate (P - r % P) (mat (sgn σ) 0 0) ++
      List.replicate (r / P) (mat 0 (sgn τ) 0) ++ List.replicate (P - A) (mat (sgn (!σ)) 0 0) ++
      List.replicate (Q - B) (mat 0 (sgn (!τ)) 0), ?_, ?_, ?_⟩
  · intro s hs
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hs
    rcases hs with ((((((⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩)
    exacts [gy_mem _, gx_mem _, gy_mem _, gx_mem _, gy_mem _, gx_mem _, gy_mem _]
  · rw [word_prod, unitri_eq g hg]
    have e1 : ((r % P : ℕ) : ZMod m) + ((P - r % P : ℕ) : ZMod m) - ((P - A : ℕ) : ZMod m) = A := by
      have h1 : r % P + (P - r % P) = A + (P - A) := by omega
      have h2 := congrArg (Nat.cast : ℕ → ZMod m) h1
      push_cast at h2
      linear_combination h2
    have e2 : ((Q - 1 - r / P : ℕ) : ZMod m) + 1 + ((r / P : ℕ) : ZMod m) - ((Q - B : ℕ) : ZMod m) = B := by
      have h1 : (Q - 1 - r / P) + 1 + r / P = B + (Q - B) := by omega
      have h2 := congrArg (Nat.cast : ℕ → ZMod m) h1
      push_cast at h2
      linear_combination h2
    have e3 : ((r % P : ℕ) : ZMod m) + ((P - r % P : ℕ) : ZMod m) = P := by
      have h1 : r % P + (P - r % P) = P := by omega
      have h2 := congrArg (Nat.cast : ℕ → ZMod m) h1
      push_cast at h2
      exact h2
    have e4 : ((r % P : ℕ) : ZMod m) + (P : ZMod m) * ((r / P : ℕ) : ZMod m) = (r : ZMod m) := by
      have h1 := Nat.mod_add_div r P
      have h2 := congrArg (Nat.cast : ℕ → ZMod m) h1
      push_cast at h2
      exact h2
    have e5 : (r : ZMod m) = sgn σ * sgn τ * g 0 2 + (A : ZMod m) * ((Q - B : ℕ) : ZMod m) := by
      rw [hr, ZMod.natCast_zmod_val]
    rw [e1, e2, e3, hσ, hτ]
    congr 1
    have s1 := sgn_sq (m := m) σ
    have s2 := sgn_sq (m := m) τ
    linear_combination (sgn σ * sgn τ) * e4 + (sgn σ * sgn τ) * e5 + (g 0 2 * sgn τ * sgn τ) * s1 + g 0 2 * s2
  · simp only [List.length_append, List.length_replicate, List.length_singleton]
    omega


lemma word_form {m : ℕ} (w : List (Matrix (Fin 3) (Fin 3) (ZMod m)))
    (hw : ∀ s ∈ w, s ∈ fundGens m) :
    ∃ p q : ℤ, ∃ c : ZMod m, w.prod = mat (p : ZMod m) (q : ZMod m) c ∧
      |p| + |q| ≤ (w.length : ℤ) := by
  induction w with
  | nil => exact ⟨0, 0, 0, by simp [mat_one], by simp⟩
  | cons s w ih =>
    obtain ⟨p, q, c, hpr, hb⟩ := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    have hs := hw s List.mem_cons_self
    simp only [fundGens, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rw [List.prod_cons, hpr, List.length_cons]
    push_cast
    rcases hs with rfl | rfl | rfl | rfl
    · refine ⟨p + 1, q, c + (q : ZMod m), ?_, ?_⟩
      · change mat 1 0 0 * _ = _
        rw [mat_mul]; congr 1 <;> push_cast <;> ring
      · have := abs_add_le p 1; simp at this; linarith
    · refine ⟨p - 1, q, c - (q : ZMod m), ?_, ?_⟩
      · change mat (-1) 0 0 * _ = _
        rw [mat_mul]; congr 1 <;> push_cast <;> ring
      · have := abs_sub p 1; simp at this; linarith
    · refine ⟨p, q + 1, c, ?_, ?_⟩
      · change mat 0 1 0 * _ = _
        rw [mat_mul]; congr 1 <;> push_cast <;> ring
      · have := abs_add_le q 1; simp at this; linarith
    · refine ⟨p, q - 1, c, ?_, ?_⟩
      · change mat 0 (-1) 0 * _ = _
        rw [mat_mul]; congr 1 <;> push_cast <;> ring
      · have := abs_sub q 1; simp at this; linarith

lemma abs_bound (m : ℕ) (p : ℤ) (h : (p : ZMod m) = ((m / 2 : ℕ) : ZMod m)) :
    ((m / 2 : ℕ) : ℤ) ≤ |p| := by
  rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  have h2 : 2 * ((m / 2 : ℕ) : ℤ) ≤ m := by exact_mod_cast Nat.mul_div_le m 2
  have h0 : (0 : ℤ) ≤ ((m / 2 : ℕ) : ℤ) := by positivity
  rcases le_or_gt k 0 with hk0 | hk0
  · have : (m : ℤ) * k ≤ 0 := by nlinarith
    rw [le_abs]; left; linarith
  · have : (m : ℤ) ≤ (m : ℤ) * k := by nlinarith
    rw [le_abs]; right; linarith

lemma lower (m : ℕ) (w : List (Matrix (Fin 3) (Fin 3) (ZMod m)))
    (hw : ∀ s ∈ w, s ∈ fundGens m)
    (hp : w.prod = mat ((m / 2 : ℕ) : ZMod m) ((m / 2 : ℕ) : ZMod m) 0) :
    2 * (m / 2) ≤ w.length := by
  obtain ⟨p, q, c, hpr, hb⟩ := word_form w hw
  rw [hpr] at hp
  have h1 := congrArg (fun M => M 0 1) hp
  have h2 := congrArg (fun M => M 1 2) hp
  simp [mat] at h1 h2
  have := abs_bound m p h1
  have := abs_bound m q h2
  omega

lemma unitri_mat {m : ℕ} :
    IsUnitriangular (mat ((m / 2 : ℕ) : ZMod m) ((m / 2 : ℕ) : ZMod m) 0) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> simp [mat]
  · fin_cases i <;> fin_cases j <;> simp [mat] at hij ⊢

end Proof_S_arxiv_2509_19162_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_19162_c2.main := by
  intro m hm
  exact ⟨fun g hg => Proof_S_arxiv_2509_19162_c2.upper m hm g hg,
    _, Proof_S_arxiv_2509_19162_c2.unitri_mat,
    fun w hw hp => Proof_S_arxiv_2509_19162_c2.lower m w hw hp⟩
