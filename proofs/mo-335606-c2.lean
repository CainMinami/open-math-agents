import OMAStatements.S_mo_335606_c2
import Mathlib

open OMA.S_mo_335606_c2 Finset

namespace P335606


variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- adjacency indicator -/
def m (a b : V) : ℝ := if G.Adj a b then 1 else 0

lemma m_symm (a b : V) : m G a b = m G b a := by simp [m, G.adj_comm]

lemma m_sq (a b : V) : m G a b * m G a b = m G a b := by unfold m; split_ifs <;> simp

/-- number of common neighbours -/
def co (a c : V) : ℝ := ∑ b, m G a b * m G b c

lemma mv (x : V → ℝ) (v : V) : (G.adjMatrix ℝ).mulVec x v = ∑ w, m G v w * x w := by
  simp [Matrix.mulVec, dotProduct, m, SimpleGraph.adjMatrix_apply]

variable {G} {d : ℕ}

lemma row (h : G.IsRegularOfDegree d) (a : V) : ∑ b, m G a b = d := by
  have := h a
  unfold m
  rw [Finset.sum_boole, ← this, ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 2
  ext b; simp

lemma co_sum (h : G.IsRegularOfDegree d) (a : V) : ∑ c, co G a c = (d : ℝ) ^ 2 := by
  unfold co
  rw [sum_comm]
  simp_rw [← mul_sum, row h, ← sum_mul, row h]
  ring

lemma co_self (h : G.IsRegularOfDegree d) (a : V) : co G a a = d := by
  unfold co
  rw [← row h a]
  exact sum_congr rfl fun b _ => by rw [m_symm G b a, m_sq]

lemma count (h : G.IsRegularOfDegree d) :
    ((labelledFourCycles G).card : ℝ) =
      ∑ a, ∑ c, co G a c ^ 2 - (Fintype.card V : ℝ) * (2 * (d : ℝ) ^ 2 - d) := by
  have h1 : ((labelledFourCycles G).card : ℝ) =
      ∑ a, ∑ c, ∑ b, ∑ e, if a ≠ c ∧ b ≠ e then (m G a b * m G b c) * (m G a e * m G e c) else 0 := by
    rw [labelledFourCycles, card_filter]
    push_cast
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => sum_congr rfl fun e _ => ?_
    rw [m_symm G a e, m_symm G e c]
    unfold m
    by_cases a1 : G.Adj a b <;> by_cases a2 : G.Adj b c <;> by_cases a3 : G.Adj c e <;>
      by_cases a4 : G.Adj e a <;> simp [a1, a2, a3, a4]
  have h2 : ∀ a c, (∑ b, ∑ e, if a ≠ c ∧ b ≠ e then (m G a b * m G b c) * (m G a e * m G e c) else 0) =
      (co G a c ^ 2 - co G a c) - if a = c then ((d : ℝ) ^ 2 - d) else 0 := by
    intro a c
    by_cases hac : a = c
    · subst hac
      simp [co_self h]
    · have : ∀ b, (∑ e, if a ≠ c ∧ b ≠ e then (m G a b * m G b c) * (m G a e * m G e c) else 0) =
          (m G a b * m G b c) * co G a c - m G a b * m G b c := by
        intro b
        have e1 : ∀ e, (if a ≠ c ∧ b ≠ e then (m G a b * m G b c) * (m G a e * m G e c) else 0) =
            (m G a b * m G b c) * (m G a e * m G e c) -
              if b = e then (m G a b * m G b c) * (m G a e * m G e c) else 0 := by
          intro e; by_cases hb : b = e <;> simp [hac, hb]
        simp_rw [e1]
        rw [sum_sub_distrib, ← mul_sum, sum_ite_eq]
        simp only [mem_univ, if_true]
        congr 1
        calc _ = (m G a b * m G a b) * (m G b c * m G b c) := by ring
          _ = _ := by rw [m_sq, m_sq]
      simp_rw [this]
      rw [sum_sub_distrib, ← sum_mul, if_neg hac]
      unfold co
      ring
  rw [h1]
  simp_rw [h2, sum_sub_distrib, co_sum h, sum_ite_eq]
  simp only [mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
  ring

/-- the centred point mass -/
noncomputable def p (v w : V) : ℝ := (if w = v then 1 else 0) - 1 / (Fintype.card V : ℝ)

variable [Nonempty V]

lemma N0 : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero

lemma p_sum (v : V) : ∑ w, p v w = 0 := by
  have := N0 (V := V)
  simp [p, sum_sub_distrib, this]

lemma p_sq (v : V) : ∑ w, p v w ^ 2 = 1 - 1 / (Fintype.card V : ℝ) := by
  have h := N0 (V := V)
  have : ∀ w, p v w ^ 2 = (if w = v then 1 - 2 / (Fintype.card V : ℝ) else 0) +
      (1 / (Fintype.card V : ℝ)) ^ 2 := by
    intro w; unfold p; split_ifs <;> ring
  simp_rw [this]
  rw [sum_add_distrib, sum_ite_eq']
  simp only [mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

lemma Ap (h : G.IsRegularOfDegree d) (v u : V) :
    (G.adjMatrix ℝ).mulVec (p v) u = m G u v - d / (Fintype.card V : ℝ) := by
  rw [mv]
  unfold p
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, row h]
  simp [div_eq_mul_inv]

lemma Ap_sum (h : G.IsRegularOfDegree d) (v : V) :
    ∑ u, (G.adjMatrix ℝ).mulVec (p v) u = 0 := by
  have := N0 (V := V)
  simp_rw [Ap h, sum_sub_distrib, m_symm G _ v, row h]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

lemma AAp (h : G.IsRegularOfDegree d) (v u : V) :
    (G.adjMatrix ℝ).mulVec ((G.adjMatrix ℝ).mulVec (p v)) u =
      co G u v - (d : ℝ) ^ 2 / (Fintype.card V : ℝ) := by
  rw [mv]
  simp_rw [Ap h, mul_sub, sum_sub_distrib, ← sum_mul, row h]
  unfold co
  ring

lemma co_symm (a c : V) : co G a c = co G c a := by
  unfold co
  exact sum_congr rfl fun b _ => by rw [m_symm G a b, m_symm G b c]; ring

lemma energy (h : G.IsRegularOfDegree d) :
    ∑ v, ∑ u, (G.adjMatrix ℝ).mulVec ((G.adjMatrix ℝ).mulVec (p v)) u ^ 2 =
      ∑ a, ∑ c, co G a c ^ 2 - (d : ℝ) ^ 4 := by
  have hN := N0 (V := V)
  have : ∀ v, ∑ u, (G.adjMatrix ℝ).mulVec ((G.adjMatrix ℝ).mulVec (p v)) u ^ 2 =
      ∑ c, co G v c ^ 2 - (d : ℝ) ^ 4 / (Fintype.card V : ℝ) := by
    intro v
    have e : ∀ u, (G.adjMatrix ℝ).mulVec ((G.adjMatrix ℝ).mulVec (p v)) u ^ 2 =
        co G v u ^ 2 - 2 * ((d : ℝ) ^ 2 / (Fintype.card V : ℝ)) * co G v u +
          ((d : ℝ) ^ 2 / (Fintype.card V : ℝ)) ^ 2 := by
      intro u; rw [AAp h, co_symm u v]; ring
    simp_rw [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, co_sum h]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  simp_rw [this, sum_sub_distrib]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  field_simp

lemma top_mv (d : ℕ) (x : Fin (d + 1) → ℝ) (hx : ∑ v, x v = 0) (v : Fin (d + 1)) :
    ((⊤ : SimpleGraph (Fin (d + 1))).adjMatrix ℝ).mulVec x v = - x v := by
  rw [mv]
  have : ∀ w, m (⊤ : SimpleGraph (Fin (d + 1))) v w * x w = x w - if v = w then x w else 0 := by
    intro w; by_cases h : v = w <;> simp [m, h]
  simp_rw [this, sum_sub_distrib, hx, sum_ite_eq]
  simp

end P335606

open P335606 in
theorem OMA.solution : type_of% @OMA.S_mo_335606_c2.main := by
  refine ⟨fun V _ _ _ G _ d l h hl => ?_, fun d => ?_⟩
  · have hN := N0 (V := V)
    rw [count h]
    have h1 := energy h
    have h2 : ∑ v, ∑ u, (G.adjMatrix ℝ).mulVec ((G.adjMatrix ℝ).mulVec (p v)) u ^ 2 ≤
        ∑ _v : V, l ^ 4 * (1 - 1 / (Fintype.card V : ℝ)) := by
      refine sum_le_sum fun v _ => ?_
      refine (hl _ (Ap_sum h v)).trans ?_
      have h3 := hl _ (p_sum v)
      rw [p_sq] at h3
      calc _ ≤ l ^ 2 * (l ^ 2 * (1 - 1 / (Fintype.card V : ℝ))) :=
            mul_le_mul_of_nonneg_left h3 (sq_nonneg l)
        _ = _ := by ring
    have h4 : ∑ _v : V, l ^ 4 * (1 - 1 / (Fintype.card V : ℝ)) = ((Fintype.card V : ℝ) - 1) * l ^ 4 := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      field_simp
    linarith
  · have h : (⊤ : SimpleGraph (Fin (d + 1))).IsRegularOfDegree d := by
      have := SimpleGraph.IsRegularOfDegree.top (V := Fin (d + 1))
      intro v
      simpa using this v
    refine ⟨h, fun x hx => ?_, ?_⟩
    · refine le_of_eq ?_
      rw [one_pow, one_mul]
      exact sum_congr rfl fun v _ => by rw [top_mv d x hx]; ring
    · rw [count h]
      have h1 := energy h
      have h2 : ∑ v, ∑ u, ((⊤ : SimpleGraph (Fin (d + 1))).adjMatrix ℝ).mulVec
          (((⊤ : SimpleGraph (Fin (d + 1))).adjMatrix ℝ).mulVec (p v)) u ^ 2 = (d : ℝ) := by
        have : ∀ v : Fin (d + 1), ∑ u, ((⊤ : SimpleGraph (Fin (d + 1))).adjMatrix ℝ).mulVec
          (((⊤ : SimpleGraph (Fin (d + 1))).adjMatrix ℝ).mulVec (p v)) u ^ 2 =
            1 - 1 / (Fintype.card (Fin (d + 1)) : ℝ) := by
          intro v
          rw [← p_sq v]
          refine sum_congr rfl fun u _ => ?_
          rw [top_mv d _ (Ap_sum h v), top_mv d _ (p_sum v)]; ring
        simp_rw [this]
        simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin]
        push_cast
        field_simp
        ring
      rw [h2] at h1
      rw [Fintype.card_fin]
      push_cast
      push_cast at h1
      linarith
