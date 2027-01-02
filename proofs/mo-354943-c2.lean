import OMAStatements.S_mo_354943_c2
import Mathlib

namespace Brieskorn354943
open OMA.S_mo_354943_c2 Finset

variable {n : ℕ}

private lemma split_prod (i : Fin n) (g : Fin n → ℂ) :
    ∏ j, g j = (∏ j ∈ univ.filter (· < i), g j) * g i * ∏ j ∈ univ.filter (i < ·), g j := by
  classical
  have h1 : (univ : Finset (Fin n)) =
      (univ.filter (· < i) ∪ {i}) ∪ univ.filter (i < ·) := by
    ext j; simp only [mem_univ, mem_union, mem_filter, true_and, mem_singleton, true_iff]
    rcases lt_trichotomy j i with h | h | h <;> simp [h]
  have d1 : Disjoint (univ.filter (· < i)) ({i} : Finset (Fin n)) := by simp
  have d2 : Disjoint (univ.filter (· < i) ∪ {i}) (univ.filter (i < ·)) := by
    rw [Finset.disjoint_left]
    intro j hj hj'
    simp only [mem_union, mem_filter, mem_univ, true_and, mem_singleton] at hj hj'
    rcases hj with h | h
    · exact absurd hj' (not_lt.2 h.le)
    · exact absurd hj' (by rw [h]; exact lt_irrefl _)
  conv_lhs => rw [h1]
  rw [prod_union d2, prod_union d1, prod_singleton]

private lemma deriv_eq (u : Fin n → ℂ) (i : Fin n) (z : ℂ) (h : z = u i) :
    deriv (fun z => ∏ j, (z - u j)) z = ∏ j ∈ univ.erase i, (z - u j) := by
  have e : (fun z => ∏ j, (z - u j)) = fun z => (z - u i) * ∏ j ∈ univ.erase i, (z - u j) := by
    ext z; rw [mul_prod_erase univ (fun j => z - u j) (mem_univ i)]
  have hd : DifferentiableAt ℂ (fun z => ∏ j ∈ univ.erase i, (z - u j)) z := by fun_prop
  rw [e]
  have := ((hasDerivAt_id z).sub_const (u i)).mul hd.hasDerivAt
  have h2 := this.deriv
  simp only [id] at h2
  refine Eq.trans h2 ?_
  rw [h]; simp

private lemma sing_iff (u : Fin n → ℂ) (p : ℂ × ℂ × ℂ) : p ∈ singular u ↔
    p.1 = 0 ∧ p.2.1 = 0 ∧ ∃ i j, i ≠ j ∧ p.2.2 = u i ∧ p.2.2 = u j := by
  obtain ⟨x, y, z⟩ := p
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    simp only at h2 h3 h4 ⊢
    refine ⟨h3, h2, ?_⟩
    have h0 : ∏ j, (z - u j) = 0 := by
      have : x * y = ∏ j, (z - u j) := h1
      rw [← this, h3, zero_mul]
    obtain ⟨i, _, hi⟩ := prod_eq_zero_iff.1 h0
    have hi' := sub_eq_zero.1 hi
    rw [deriv_eq u i z hi'] at h4
    obtain ⟨j, hj, hj'⟩ := prod_eq_zero_iff.1 h4
    exact ⟨i, j, (ne_of_mem_erase hj).symm, hi', sub_eq_zero.1 hj'⟩
  · rintro ⟨h1, h2, i, j, hij, hi, hj⟩
    simp only at h1 h2 hi hj
    refine ⟨?_, h2, h1, ?_⟩
    · change x * y = ∏ j, (z - u j)
      rw [h1, zero_mul, eq_comm]
      exact prod_eq_zero (mem_univ i) (sub_eq_zero.2 hi)
    · change deriv (fun z => ∏ j, (z - u j)) z = 0
      rw [deriv_eq u i z hi]
      exact prod_eq_zero (mem_erase.2 ⟨hij.symm, mem_univ j⟩) (sub_eq_zero.2 hj)

private lemma chart_mem (u : Fin n → ℂ) (i : Fin n) (q : ℂ × ℂ) : chart u i q ∈ fibre u := by
  change _ * _ = ∏ j, (u i + q.1*q.2 - u j)
  rw [split_prod i]
  simp only [chart]
  ring

private lemma chart_eq (u : Fin n → ℂ) (i : Fin n) (a b x y z : ℂ) (h1 : a*b = z - u i)
    (h2 : x = a * ∏ j ∈ univ.filter (· < i), (z - u j))
    (h3 : y = b * ∏ j ∈ univ.filter (i < ·), (z - u j)) : chart u i (a, b) = (x, y, z) := by
  have : u i + a*b = z := by rw [h1]; ring
  simp only [chart, this, ← h2, ← h3]

private lemma cover (u : Fin n → ℂ) (x y z : ℂ) (h : x*y = ∏ j, (z - u j)) (hne : Nonempty (Fin n)) :
    ∃ i a b, chart u i (a, b) = (x, y, z) := by
  classical
  have hn : x = 0 ∨ y = 0 → ∃ j, z = u j := fun h' => by
    obtain ⟨j, _, hj⟩ := prod_eq_zero_iff.1 (h.symm.trans (mul_eq_zero.2 h'))
    exact ⟨j, sub_eq_zero.1 hj⟩
  by_cases hy : y = 0
  · -- first root
    obtain ⟨j, hj⟩ := hn (Or.inr hy)
    have hs : (univ.filter (fun j => z = u j)).Nonempty := ⟨j, by simpa using hj⟩
    set i := (univ.filter (fun j => z = u j)).min' hs
    have hi : z = u i := (mem_filter.1 (min'_mem _ hs)).2
    have hP : ∏ j ∈ univ.filter (· < i), (z - u j) ≠ 0 := by
      refine prod_ne_zero_iff.2 fun k hk hk' => ?_
      have h1 := (mem_filter.1 hk).2
      have h2 := min'_le (univ.filter (fun j => z = u j)) k (by simpa using sub_eq_zero.1 hk')
      exact absurd h1 (not_lt.2 h2)
    refine ⟨i, x / ∏ j ∈ univ.filter (· < i), (z - u j), 0, chart_eq u i _ _ _ _ _ ?_ ?_ ?_⟩
    · rw [mul_zero, sub_eq_zero.2 hi]
    · rw [div_mul_cancel₀ _ hP]
    · rw [zero_mul, hy]
  · by_cases hx : x = 0
    · obtain ⟨j, hj⟩ := hn (Or.inl hx)
      have hs : (univ.filter (fun j => z = u j)).Nonempty := ⟨j, by simpa using hj⟩
      set i := (univ.filter (fun j => z = u j)).max' hs
      have hi : z = u i := (mem_filter.1 (max'_mem _ hs)).2
      have hP : ∏ j ∈ univ.filter (i < ·), (z - u j) ≠ 0 := by
        refine prod_ne_zero_iff.2 fun k hk hk' => ?_
        have h1 := (mem_filter.1 hk).2
        have h2 := le_max' (univ.filter (fun j => z = u j)) k (by simpa using sub_eq_zero.1 hk')
        exact absurd h1 (not_lt.2 h2)
      refine ⟨i, 0, y / ∏ j ∈ univ.filter (i < ·), (z - u j), chart_eq u i _ _ _ _ _ ?_ ?_ ?_⟩
      · rw [zero_mul, sub_eq_zero.2 hi]
      · rw [zero_mul, hx]
      · rw [div_mul_cancel₀ _ hP]
    · obtain ⟨i⟩ := hne
      have hxy : x*y ≠ 0 := mul_ne_zero hx hy
      rw [h, split_prod i] at hxy
      have hP := left_ne_zero_of_mul (left_ne_zero_of_mul hxy)
      have hQ := right_ne_zero_of_mul hxy
      refine ⟨i, x / ∏ j ∈ univ.filter (· < i), (z - u j),
        y / ∏ j ∈ univ.filter (i < ·), (z - u j), chart_eq u i _ _ _ _ _ ?_ ?_ ?_⟩
      · rw [div_mul_div_comm, h, split_prod i, div_eq_iff (mul_ne_zero hP hQ)]; ring
      · rw [div_mul_cancel₀ _ hP]
      · rw [div_mul_cancel₀ _ hQ]

private lemma inj (u : Fin n → ℂ) (i : Fin n) (p : ℂ × ℂ × ℂ) (hp : p ∉ singular u) :
    (chart u i ⁻¹' {p}).Subsingleton := by
  rintro ⟨a, b⟩ h ⟨a', b'⟩ h'
  obtain ⟨x, y, z⟩ := p
  have h : chart u i (a, b) = (x, y, z) := h
  have h' : chart u i (a', b') = (x, y, z) := h'
  simp only [chart, Prod.mk.injEq] at h h'
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  rw [h3] at h1 h2
  rw [h3'] at h1' h2'
  have hab : a*b = a'*b' := by linear_combination h3 - h3'
  rw [sing_iff] at hp
  by_cases hP : ∏ j ∈ univ.filter (· < i), (z - u j) = 0
  · obtain ⟨k, hk, hk'⟩ := prod_eq_zero_iff.1 hP
    have hki := (mem_filter.1 hk).2
    have hx : x = 0 := by rw [← h1, hP, mul_zero]
    have key : ∀ b, b * ∏ j ∈ univ.filter (i < ·), (z - u j) = y → ∀ a, u i + a*b = z → b ≠ 0 := by
      intro b hb a ha h0
      refine hp ⟨hx, by rw [← hb, h0, zero_mul], k, i, hki.ne, sub_eq_zero.1 hk', ?_⟩
      change z = u i
      rw [← ha, h0]; ring
    have hb := key b h2 a h3
    have hQ : ∏ j ∈ univ.filter (i < ·), (z - u j) ≠ 0 := by
      intro hQ
      obtain ⟨l, hl, hl'⟩ := prod_eq_zero_iff.1 hQ
      have hil := (mem_filter.1 hl).2
      exact hp ⟨hx, by rw [← h2, hQ, mul_zero], k, l, (hki.trans hil).ne, sub_eq_zero.1 hk',
        sub_eq_zero.1 hl'⟩
    have hbb : b = b' := mul_right_cancel₀ hQ (h2.trans h2'.symm)
    subst hbb
    rw [mul_right_cancel₀ hb hab]
  · have haa : a = a' := mul_right_cancel₀ hP (h1.trans h1'.symm)
    subst haa
    by_cases hQ : ∏ j ∈ univ.filter (i < ·), (z - u j) = 0
    · obtain ⟨l, hl, hl'⟩ := prod_eq_zero_iff.1 hQ
      have hil := (mem_filter.1 hl).2
      have ha : a ≠ 0 := by
        intro h0
        refine hp ⟨by rw [← h1, h0, zero_mul], by rw [← h2, hQ, mul_zero], i, l, hil.ne, ?_,
          sub_eq_zero.1 hl'⟩
        change z = u i
        rw [← h3, h0]; ring
      rw [mul_left_cancel₀ ha hab]
    · rw [mul_right_cancel₀ hQ (h2.trans h2'.symm)]

private lemma exc (u : Fin n → ℂ) (p : ℂ × ℂ × ℂ) (hp : p ∈ singular u) :
    ∃ i, (chart u i ⁻¹' {p}).Infinite := by
  obtain ⟨x, y, z⟩ := p
  obtain ⟨hx, hy, i, j, hij, hi, hj⟩ := (sing_iff u _).1 hp
  simp only at hx hy hi hj
  subst hx hy
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hj hi (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  refine ⟨i, (Set.infinite_range_of_injective (f := fun b : ℂ => ((0:ℂ), b))
    (fun a b h => (Prod.mk.inj h).2)).mono ?_⟩
  rintro _ ⟨b, rfl⟩
  refine chart_eq u i _ _ _ _ _ ?_ ?_ ?_
  · rw [zero_mul, sub_eq_zero.2 hi]
  · rw [zero_mul]
  · rw [prod_eq_zero (i := j) (by simpa using hlt) (sub_eq_zero.2 hj), mul_zero]

end Brieskorn354943

open Brieskorn354943 OMA.S_mo_354943_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_354943_c2.main := by
  intro n u hn0
  refine ⟨⟨?_, ?_⟩, sing_iff u, ?_, fun i p hp => inj u i p hp.2, exc u, ?_⟩
  · rintro ⟨p, hp⟩ h
    obtain ⟨_, _, i, j, hij, hi, hj⟩ := (sing_iff u p).1 hp
    exact hij (h (hi.symm.trans hj))
  · intro h
    simp only [Function.Injective, not_forall] at h
    obtain ⟨i, j, h1, h2⟩ := h
    exact ⟨(0, 0, u i), (sing_iff u _).2 ⟨rfl, rfl, i, j, h2, rfl, h1⟩⟩
  · apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun i => ?_
      rintro _ ⟨q, rfl⟩
      exact chart_mem u i q
    · rintro ⟨x, y, z⟩ h
      have h : x*y = ∏ j, (z - u j) := h
      obtain ⟨i, a, b, e⟩ := cover u x y z h ⟨⟨0, hn0⟩⟩
      exact Set.mem_iUnion.2 ⟨i, (a, b), e⟩
  · intro σ
    have e : ∀ z, ∏ j, (z - (u ∘ σ) j) = ∏ j, (z - u j) := fun z =>
      Equiv.prod_comp σ (fun j => z - u j)
    constructor
    · simp only [fibre, e]
    · simp only [singular, fibre, e]
