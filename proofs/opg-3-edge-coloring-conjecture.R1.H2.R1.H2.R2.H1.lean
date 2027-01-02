import OMAReductions.R_opg_3_edge_coloring_conjecture_R1_H2_R1_H2_R2
import Mathlib

/-! A direct cycle-cancellation proof of the integer circulation lifting lemma.
We encode a directed trail by its edge set and its telescoping identity
against arbitrary vertex weights. -/

open Finset OMA.S_opg_3_edge_coloring_conjecture

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

private lemma throughEdge (a b : E → V) (c : E → ℤ)
    (hc : ∀ e, 0 ≤ c e)
    (bal : ∀ w : V → ℤ, ∑ e, (w (b e) - w (a e)) * c e = 0)
    (i : E) (hi : 0 < c i) :
    ∃ C : Finset E, i ∈ C ∧ (∀ e ∈ C, 0 < c e) ∧
      ∀ w : V → ℤ, ∑ e ∈ C, (w (b e) - w (a e)) = 0 := by
  classical
  let good (S : Finset V) := b i ∈ S ∧ ∀ x ∈ S, ∃ C : Finset E,
    i ∈ C ∧ (∀ e ∈ C, 0 < c e ∧ b e ∈ S) ∧
    ∀ w : V → ℤ, ∑ e ∈ C, (w (b e) - w (a e)) = w x - w (a i)
  have init : good {b i} := by
    refine ⟨by simp, fun x hx => ?_⟩
    simp only [mem_singleton] at hx
    subst x
    exact ⟨{i}, by simp, by simp [hi], by simp⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image (univ.filter good) card
    ⟨_, mem_filter.mpr ⟨mem_univ _, init⟩⟩
  obtain ⟨bi,paths⟩ := (mem_filter.mp hS).2
  by_cases ai : a i ∈ S
  · obtain ⟨C,hC,hp,ht⟩ := paths _ ai
    exact ⟨C,hC,fun e he => (hp e he).1,fun w => (ht w).trans (sub_self _)⟩
  -- A positive incoming edge forces a positive outgoing edge across this cut.
  have ex : ∃ e, a e ∈ S ∧ b e ∉ S ∧ 0 < c e := by
    by_contra! h
    let w (v : V) : ℤ := if v ∈ S then 1 else 0
    have z : 0 < ∑ e, (w (b e) - w (a e)) * c e := by
      apply sum_pos' _ ⟨i, mem_univ _, by simp [w, bi, ai, hi]⟩
      intro e _
      by_cases ha : a e ∈ S <;> by_cases hb : b e ∈ S <;>
        simp [w, *]
    exact (bal w).not_gt z
  obtain ⟨e,ha,hb,he⟩ := ex
  have bigger : good (insert (b e) S) := by
    refine ⟨mem_insert_of_mem bi, fun x hx => ?_⟩
    rcases mem_insert.mp hx with rfl | hx
    · obtain ⟨C,hC,hp,ht⟩ := paths _ ha
      have out : e ∉ C := fun h => hb (hp e h).2
      refine ⟨insert e C, mem_insert_of_mem hC, ?_, ?_⟩
      · intro d hd
        rcases mem_insert.mp hd with rfl | hd
        · exact ⟨he, mem_insert_self ..⟩
        exact ⟨(hp d hd).1, mem_insert_of_mem (hp d hd).2⟩
      · intro w
        rw [sum_insert out, ht]
        omega
    obtain ⟨C,hC,hp,ht⟩ := paths _ hx
    exact ⟨C,hC,fun d hd => ⟨(hp d hd).1, mem_insert_of_mem (hp d hd).2⟩,ht⟩
  exact False.elim ((card_lt_card (ssubset_insert hb)).not_ge
    (hmax _ (mem_filter.mpr ⟨mem_univ _, bigger⟩)))

private lemma conserved (src tgt : E → V) (f : E → ℤ) :
    IsConservative src tgt f ↔ ∀ w : V → ℤ, ∑ e, (w (tgt e) - w (src e)) * f e = 0 := by
  constructor
  · intro h w
    have group (t : E → V) : ∑ e, w (t e) * f e =
        ∑ v, w v * ∑ e ∈ univ.filter (fun e => t e = v), f e := by
      rw [← sum_fiberwise univ t (fun e => w (t e) * f e)]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
    unfold IsConservative at h
    simp only [sub_mul, sum_sub_distrib, group, h, sub_self]
  · intro h v
    have z := h (fun u => if u = v then 1 else 0)
    simpa only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
      ← sum_filter, sub_eq_zero] using z

private def cost (x : ℤ) := x.natAbs - 3

theorem OMA.solution : OMA.R_opg_3_edge_coloring_conjecture_R1_H2_R1_H2_R2.H1 := by
  classical
  intro V E _ _ _ src tgt f hf
  let P (n : ℕ) := ∃ g : E → ℤ, IsConservative src tgt g ∧
    (∀ e, (g e : ZMod 4) = (f e : ZMod 4)) ∧ ∑ e, cost (g e) = n
  have ex : ∃ n, P n := ⟨_,f,hf,fun _ => rfl,rfl⟩
  obtain ⟨g,hg,hmod,hmin⟩ := Nat.find_spec ex
  refine ⟨g,hg,fun i => ⟨?_,hmod i⟩⟩
  by_contra! hi
  -- Orient each edge in the direction of the current flow.
  let a (e : E) := if g e < 0 then tgt e else src e
  let b (e : E) := if g e < 0 then src e else tgt e
  have bal (w : V → ℤ) : ∑ e, (w (b e) - w (a e)) * |g e| = 0 := by
    refine Eq.trans (sum_congr rfl ?_) ((conserved src tgt g).mp hg w)
    intro e _
    by_cases h : g e < 0
    · simp [a,b,h,abs_of_neg h, mul_neg]
      ring
    · simp [a,b,h,abs_of_nonneg (le_of_not_gt h)]
  obtain ⟨C,hC,hp,ht⟩ := throughEdge a b (fun e => |g e|)
    (fun _ => abs_nonneg _) bal i (by omega)
  let d (e : E) : ℤ := if g e < 0 then -4 else 4
  let r (e : E) := g e - if e ∈ C then d e else 0
  have hr : IsConservative src tgt r := by
    rw [conserved]
    intro w
    have z : ∑ e ∈ C, (w (tgt e) - w (src e)) * d e = 0 := by
      rw [← mul_zero (4 : ℤ), ← ht w, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      by_cases h : g e < 0 <;> simp [a,b,d,h] <;> ring
    simp only [r, mul_sub, sum_sub_distrib, mul_ite, mul_zero, ← sum_filter,
      (conserved src tgt g).mp hg w]
    simpa using z
  have hm (e : E) : (r e : ZMod 4) = (f e : ZMod 4) := by
    rw [← hmod]
    have four : (4 : ZMod 4) = 0 := by decide
    simp [r,d,apply_ite Int.cast, four]
  have drop : ∑ e, cost (r e) < ∑ e, cost (g e) := by
    apply sum_lt_sum
    · intro e _
      by_cases he : e ∈ C
      · have pos := hp e he
        rw [abs_eq_max_neg] at pos
        simp only [cost,r,if_pos he,d]
        split <;> omega
      · simp [r,he]
    · refine ⟨i,mem_univ i,?_⟩
      rw [abs_eq_max_neg] at hi
      simp only [cost,r,if_pos hC,d]
      split <;> omega
  rw [hmin] at drop
  exact drop.not_ge (Nat.find_min' ex ⟨r,hr,hm,rfl⟩)
