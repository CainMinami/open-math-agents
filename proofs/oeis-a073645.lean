import OMAStatements.S_oeis_a073645
import Mathlib

namespace OMA.S_oeis_a073645

def E (l : List ℕ) := l.flatMap (List.range' 1)

def B : ℕ → List ℕ
  | 0 => [3]
  | k + 1 => List.replicate (k + 1) 1 ++ 2 :: B k

def V : ℕ → List ℕ
  | 0 => []
  | K + 1 => V K ++ B K

def tri : ℕ → ℕ
  | 0 => 0
  | m + 1 => tri m + (m + 1)

def tet : ℕ → ℕ
  | 0 => 0
  | k + 1 => tet k + tri (k + 1)

lemma E_append (l l' : List ℕ) : E (l ++ l') = E l ++ E l' := List.flatMap_append

lemma E_B (k : ℕ) : E (B k) = B (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp_all [E, B, List.flatMap_replicate, List.replicate_succ']; rfl

lemma EV (K : ℕ) : 3 :: E (V K) = V (K + 1) := by
  induction K with
  | zero => rfl
  | succ K ih => rw [V, E_append, E_B, ← List.cons_append, ih]; rfl

lemma len_B (k : ℕ) : (B k).length = tri (k + 1) := by
  induction k <;> simp [B, tri, *]
  omega

lemma len_V (K : ℕ) : (V K).length = tet K := by
  induction K <;> simp [V, tet, len_B, *]

lemma tri_strict : StrictMono tri :=
  strictMono_nat_of_lt_succ fun _ => by simp [tri]

lemma tet_strict : StrictMono tet :=
  strictMono_nat_of_lt_succ fun _ => by simp [tet, tri]

lemma V_pos (K : ℕ) : ∀ x ∈ V K, 1 ≤ x := by
  cases K
  · simp [V]
  · simp +contextual [← EV, E, List.mem_range'_1]

lemma key (K t j : ℕ) (hjt : j ≤ t) (hj : j < (V K).length) :
    (3 :: E ((V K).take t)).getD j 0 = (V K).getD j 0 := by
  have := List.length_le_sum_of_one_le ((V K).take t) fun x hx => V_pos K x (List.mem_of_mem_take hx)
  rw [← List.getD_append _ (E ((V K).drop t)) 0 j (by simp [E, List.length_flatMap] at this ⊢; omega),
    List.cons_append, ← E_append, List.take_append_drop, EV]
  exact List.getD_append _ _ _ _ hj

lemma v_eq (K j : ℕ) (hj : j ≤ (V K).length) : gen j = 2 :: 3 :: E ((V K).take j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [gen, ih (by omega), List.getD_cons_succ, key K j j le_rfl hj, List.getD_eq_getElem _ _ hj,
      ← List.take_append_getElem hj, E_append]
    simp [E, -List.take_append_getElem]

lemma tri_q (m : ℕ) : (m : ℚ) * (m + 1) / 2 = tri m := by
  induction m with
  | zero => simp [tri]
  | succ m ih => simp [tri, ← ih]; ring

lemma P_q (k : ℕ) : P k = (1 + tet k : ℕ) := by
  unfold P
  induction k with
  | zero => simp [tet]
  | succ k ih =>
    simp [tet, ← tri_q] at ih ⊢
    linarith

def Spec (d x : ℕ) : Prop :=
  (d = 0 → x = 3) ∧ (0 < d → (∃ m, d = tri m) → x = 2) ∧ ((¬ ∃ m, d = tri m) → x = 1)

lemma Bget : ∀ k e d, e + d + 1 = tri (k + 1) → Spec d ((B k).getD e 0) := by
  intro k
  induction k with
  | zero =>
    intro e d h
    change _ = 1 at h
    obtain ⟨rfl, rfl⟩ : e = 0 ∧ d = 0 := by omega
    exact ⟨fun _ => rfl, nofun, fun h => absurd ⟨0, rfl⟩ h⟩
  | succ k ih =>
    intro e d h
    have ht : tri (k + 1 + 1) = tri (k + 1) + (k + 2) := rfl
    have : 0 < tri (k + 1) := Nat.succ_pos _
    rw [B]
    rcases lt_trichotomy e (k + 1) with he | rfl | he
    · have nt : ¬ ∃ m, d = tri m := fun ⟨m, hm⟩ => by
        have := tri_strict.lt_iff_lt.1 (show tri (k + 1) < tri m by omega)
        have := tri_strict.lt_iff_lt.1 (show tri m < tri (k + 1 + 1) by omega)
        omega
      rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_replicate 1 he]
      exact ⟨by omega, fun _ h => absurd h nt, fun _ => rfl⟩
    · rw [List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.sub_self]
      exact ⟨by omega, fun _ _ => rfl, fun h => absurd ⟨k + 1, by omega⟩ h⟩
    · obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_lt he
      rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate,
        show k + 1 + f + 1 - (k + 1) = f + 1 by omega]
      exact ih f d (by omega)

lemma core (j k d : ℕ) (hk : tet k ≤ j) (h : j + d + 1 = tet (k + 1)) : Spec d (a (j + 2)) := by
  have := tet_strict (show k + 1 < k + 2 by omega)
  have l : j + 2 ≤ (V (k + 2)).length := by rw [len_V]; omega
  have e : a (j + 2) = (V (k + 2)).getD j 0 :=
    (congrArg (·.getD (j + 1) 0) (v_eq _ _ l)).trans (key _ _ _ (by omega) (by omega))
  rw [e, V, List.getD_append _ _ _ _ (by rw [len_V]; omega), V,
    List.getD_append_right _ _ _ _ (by rwa [len_V]), len_V]
  change _ = tet k + tri (k + 1) at h
  exact Bget k _ _ (by omega)

end OMA.S_oeis_a073645

open OMA.S_oeis_a073645 in
theorem OMA.solution : type_of% @OMA.S_oeis_a073645.main := by
  refine ⟨?_, ?_, ?_⟩ <;> intro n hn <;> obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn <;>
    simp only [caseTwo, P_q, tri_q, sub_eq_iff_eq_add', ← Nat.cast_add, Nat.cast_inj, Nat.cast_lt]
  · rintro ⟨_ | c, h⟩
    · simp [tet] at h
    · have := tet_strict (Nat.lt_add_one c)
      exact (core j c 0 (by omega) (by omega)).1 rfl
  · rintro ⟨_ | c, hk, h1, h2, m, h3⟩
    · omega
    · simp at h1
      exact (core j c (tri m) (by omega) (by omega)).2.1 (by omega) ⟨m, rfl⟩
  · intro h1 h2
    obtain ⟨k, hk1, hk2⟩ := tet_strict.exists_between_of_tendsto_atTop tet_strict.tendsto_atTop
      j.succ_pos
    have : j + 2 ≠ 1 + tet (k + 1) := fun h => h1 ⟨_, h⟩
    refine (core j k (tet (k + 1) - (j + 1)) (by omega) (by omega)).2.2 fun ⟨m, hm⟩ =>
      h2 ⟨k + 1, by omega, (by omega : 1 + tet k < j + 2), by omega, m, by omega⟩
