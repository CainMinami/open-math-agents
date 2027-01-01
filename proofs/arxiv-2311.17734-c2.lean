import OMAStatements.S_arxiv_2311_17734_c2
import Mathlib

namespace Y6_17734
open OMA.S_arxiv_2311_17734_c2

lemma gram {d n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin n → ℝ) :
    ‖∑ i, c i • v i‖ ^ 2 = ∑ i, ∑ j, c i * c j * inner ℝ (v i) (v j) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]; ring

lemma up1 (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (d n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)) (h : IsCode {α} v) : n ≤ d := by
  have hl : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have g := gram v c
    rw [hc, norm_zero] at g
    have e : ∀ i j, c i * c j * inner ℝ (v i) (v j) = α * (c i * c j) + (if i = j then (1 - α) * c i ^ 2 else 0) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [real_inner_self_eq_norm_sq, h.1, if_pos rfl]; ring
      · have : inner ℝ (v i) (v j) = α := h.2 i j hij
        rw [this, if_neg hij]; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true] at g
    simp only [← Finset.mul_sum] at g
    rw [← Finset.sum_mul] at g
    have p1 : 0 ≤ α * ((∑ i, c i) * ∑ i, c i) := mul_nonneg h0.le (mul_self_nonneg _)
    have p2 : c i ^ 2 ≤ ∑ i, c i ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)
    have p3 : c i ^ 2 ≤ 0 := by
      by_contra hh
      have : 0 < (1 - α) * ∑ i, c i ^ 2 := mul_pos (by linarith) (by linarith)
      nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm p3 (sq_nonneg _))
  simpa using hl.fintype_card_le_finrank

lemma ex1 (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (d : ℕ) (hd : 1 ≤ d) :
    ∃ v : Fin d → EuclideanSpace ℝ (Fin d), IsCode {α} v := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a ^ 2 = 1 - α := ⟨_, Real.sq_sqrt (by linarith)⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s ^ 2 = a ^ 2 + d * α := ⟨_, Real.sq_sqrt (by positivity)⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, 2 * a * b + d * b ^ 2 = α := ⟨(s - a) / d, by field_simp; linear_combination hs⟩
  have key : ∀ i j : Fin d, inner ℝ (WithLp.toLp 2 (fun k => (if k = i then a else 0) + b) : EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 (fun k => (if k = j then a else 0) + b)) = (if i = j then a ^ 2 else 0) + α := by
    intro i j
    have : ∀ k : Fin d, ((if k = j then a else 0) + b) * ((if k = i then a else 0) + b) =
        (if k = i then (if i = j then a ^ 2 else 0) else 0) + (if k = j then a * b else 0) + (if k = i then a * b else 0) + b ^ 2 := by
      intro k
      by_cases hi : k = i
      · subst hi
        split_ifs <;> ring
      · rw [if_neg hi, if_neg hi, if_neg hi]; split_ifs <;> ring
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, this, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination hb
  refine ⟨fun i => WithLp.toLp 2 (fun k => (if k = i then a else 0) + b), fun i => ?_, fun i j hij => ?_⟩
  · have := key i i
    rw [real_inner_self_eq_norm_sq, if_pos rfl, ha] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [this]; ring)
  · have := key i j
    rw [if_neg hij, zero_add] at this
    exact this

lemma up2 (β : ℝ) (d n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)) (h : IsCode (Set.Icc (-1) (-β)) v) :
    ((n : ℝ) - 1) * β ≤ 1 ∨ n = 0 := by
  by_cases hn : n = 0
  · exact Or.inr hn
  left
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have g := gram v (fun _ => 1)
  have hle : ∑ i, ∑ j, (1:ℝ) * 1 * inner ℝ (v i) (v j) ≤ ∑ i : Fin n, ∑ j : Fin n, (-β + if i = j then 1 + β else 0) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      rw [real_inner_self_eq_norm_sq, h.1, if_pos rfl]; linarith
    · rw [if_neg hij]; linarith [(h.2 i j hij).2]
  rw [← g] at hle
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hle
  have h2 := (sq_nonneg _).trans hle
  have h3 : 0 ≤ n * (1 - ((n:ℝ) - 1) * β) := by linarith
  have := nonneg_of_mul_nonneg_right h3 hn'
  linarith

lemma ex3 (α β : ℝ) (h0 : 0 < α) (h1 : α < 1) (hb : 0 < β) (hab : β ≤ α) (m : ℕ) :
    ∃ v : Fin (2 * m) → EuclideanSpace ℝ (Fin (m + 2)), IsCode (Set.Icc (-1) (-β) ∪ {α}) v := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c ^ 2 = 1 - α := ⟨_, Real.sq_sqrt (by linarith)⟩
  obtain ⟨p, hp0, hp⟩ : ∃ p : ℝ, 0 < p ∧ p ^ 2 = α := ⟨_, Real.sqrt_pos.2 h0, Real.sq_sqrt h0.le⟩
  have hq' : 0 ≤ α - (β / p) ^ 2 := by
    rw [div_pow, hp, sub_nonneg, div_le_iff₀ h0]; nlinarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q ^ 2 = α - (β / p) ^ 2 := ⟨_, Real.sq_sqrt hq'⟩
  have hpr : p * (β / p) = β := by field_simp
  let w : Fin m ⊕ Fin m → EuclideanSpace ℝ (Fin m ⊕ Fin 2) := fun t => WithLp.toLp 2 (match t with
    | .inl i => Sum.elim (fun k => if k = i then c else 0) ![p, 0]
    | .inr i => Sum.elim (fun k => if k = i then -c else 0) ![-(β / p), q])
  have ite2 : ∀ (i j : Fin m) (x y : ℝ), ∑ k, (if k = j then x else 0) * (if k = i then y else 0) = if i = j then x * y else 0 := by
    intro i j x y
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  have w1 : ∀ i j, inner ℝ (w (.inl i)) (w (.inl j)) = (if i = j then c * c else 0) + α := by
    intro i j
    simp only [w, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite2]
    simp; linear_combination hp
  have w2 : ∀ i j, inner ℝ (w (.inr i)) (w (.inr j)) = (if i = j then -c * -c else 0) + α := by
    intro i j
    simp only [w, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite2]
    simp; linear_combination hq
  have w3 : ∀ i j, inner ℝ (w (.inl i)) (w (.inr j)) = (if i = j then -c * c else 0) - β := by
    intro i j
    simp only [w, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite2]
    simp; linear_combination -hpr
  have n1 : ∀ t, ‖w t‖ = 1 := by
    intro t
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [← real_inner_self_eq_norm_sq]
    rcases t with i | i
    · rw [w1, if_pos rfl]; linear_combination hc
    · rw [w2, if_pos rfl]; linear_combination hc
  have low : ∀ s t, -1 ≤ inner ℝ (w s) (w t) := fun s t => by
    have := (abs_le.1 (abs_real_inner_le_norm (w s) (w t))).1
    rwa [n1, n1, mul_one] at this
  have mix : ∀ i j, inner ℝ (w (.inl i)) (w (.inr j)) ≤ -β := fun i j => by
    rw [w3]; split_ifs
    · nlinarith [sq_nonneg c]
    · linarith
  have main : ∀ s t, s ≠ t → inner ℝ (w s) (w t) ∈ Set.Icc (-1) (-β) ∪ {α} := by
    rintro (i | i) (j | j) hst
    · right; rw [w1, if_neg (fun h => hst (by rw [h])), zero_add]; rfl
    · exact Or.inl ⟨low (.inl i) (.inr j), mix i j⟩
    · refine Or.inl ⟨low (.inr i) (.inl j), ?_⟩
      rw [real_inner_comm]; exact mix j i
    · right; rw [w2, if_neg (fun h => hst (by rw [h])), zero_add]; rfl
  let e : Fin (2 * m) ≃ Fin m ⊕ Fin m := (finCongr (two_mul m)).trans finSumFinEquiv.symm
  let T := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv : Fin m ⊕ Fin 2 ≃ Fin (m + 2))
  refine ⟨fun i => T (w (e i)), fun i => by rw [T.norm_map, n1], fun i j hij => ?_⟩
  rw [T.inner_map_map]
  exact main _ _ fun h => hij (e.injective h)

end Y6_17734

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17734_c2.main := fun α β h0 h1 hb _ =>
  ⟨⟨Y6_17734.up1 α h0 h1, Y6_17734.ex1 α h0 h1⟩,
    fun d n v h => (Y6_17734.up2 β d n v h).elim id fun hn => by subst hn; push_cast; linarith,
    fun hab => Y6_17734.ex3 α β h0 h1 hb hab⟩
