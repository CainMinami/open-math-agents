import OMAReductions.R_oeis_a322051_R1_H1_R2

/-!
# A322051, step R1.H1.R2.H2: self-similarity near the tips, from one periodic corner box

Reduction oeis-a322051.R1.H1.R2.H2.R1 of step oeis-a322051.R1.H1.R2.H2
Credit: @lucianotolomei

The step compares `gen (2^n)` and `gen (2^(n+1))` on octagons around all eight tips.
This reduction keeps one tip, `(1,2)`, seen in the moving corner frame
`(a, b) ↦ (t + a - b, 2t - a)`. In that frame the automaton lives in the quadrant
`a, b ≥ 0`, and the state of a cell at time `t+1` depends only on cells with smaller or
equal coordinates at time `t` (`corner_rule`). So the box `a < 2^m`, `b < 2^(m+1)` is a
finite deterministic system by itself. The two hypotheses separate its period from its
transient:

* `H1` (period): the box is eventually periodic in time, and `2^m` is a period. No bound
  on the length of the transient is asked.
* `H2` (transient): the state of the box at time `2^m` recurs at some later time. Nothing
  is asked about how much later.

Neither hypothesis alone gives the step by the argument below. Together they give equality
of the box at times `2^m` and `2^(m+1)`: go around the cycle until `H1` applies.

Checked by computer: equality of the box at times `2^m` and `2^(m+1)`, which implies both
hypotheses for that `m`, holds for every `m ≤ 15` (exact simulation). Both are open in general.

Proof idea:
* The knight symmetries reduce the eight tips to one (`gen_symm`, `one_tip`).
* For `n ≥ 3` the octagon of radius `(2^n+2)/3` around the tip lies in the box, apart from
  cells outside the quadrant, which are never ON (`corner_out`).
* For `n = 2` the octagon sticks out of the box, and the step is a finite computation
  (`small_case`). There the whole rectangle `a ≤ 4, b ≤ 6` would be false, at `(4, 0)`.
-/

namespace OMA.R_oeis_a322051_R1_H1_R2_H2_R1

open OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R2

/-- The corner box of size `2^m × 2^(m+1)` is eventually periodic with period `2^m`. -/
def H1 : Prop := ∀ m : ℕ, 3 ≤ m → ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ∀ a b : ℕ, a < 2^m → b < 2^(m+1) →
  ((((t + 2^m:ℕ):ℤ) + a - b, 2*((t + 2^m:ℕ):ℤ) - a) ∈ gen (t + 2^m) ↔ ((t:ℤ) + a - b, 2*(t:ℤ) - a) ∈ gen t)

/-- The state of the corner box at time `2^m` recurs at some later time. -/
def H2 : Prop := ∀ m : ℕ, 3 ≤ m → ∃ p : ℕ, 0 < p ∧ ∀ a b : ℕ, a < 2^m → b < 2^(m+1) →
  ((((2^m + p:ℕ):ℤ) + a - b, 2*((2^m + p:ℕ):ℤ) - a) ∈ gen (2^m + p) ↔
    (((2^m:ℕ):ℤ) + a - b, 2*((2^m:ℕ):ℤ) - a) ∈ gen (2^m))

/-- Reach: every ON cell at time `t` lies in the octagon of radius `t`. -/
theorem gen_sub_oct : ∀ t : ℕ, ∀ c : ℤ × ℤ, c ∈ gen t → (-2*((t:ℕ):ℤ) ≤ (c).1 ∧ (c).1 ≤ 2*((t:ℕ):ℤ) ∧ -2*((t:ℕ):ℤ) ≤ (c).2 ∧ (c).2 ≤ 2*((t:ℕ):ℤ) ∧ (c).1 + (c).2 ≤ 3*((t:ℕ):ℤ) ∧ (c).1 - (c).2 ≤ 3*((t:ℕ):ℤ) ∧ -(c).1 + (c).2 ≤ 3*((t:ℕ):ℤ) ∧ -(c).1 - (c).2 ≤ 3*((t:ℕ):ℤ)) := by
  intro t
  induction t with
  | zero =>
    intro c h
    simp only [gen, Finset.mem_singleton] at h
    subst h; simp
  | succ t ih =>
    intro c h
    rw [mem_gen_succ] at h
    rcases h with h | ⟨⟨a, ha, hc⟩, _, _⟩
    · exact oct_mono (ih c h) (Nat.le_succ t)
    · have hd : c - a ∈ knight := (mem_nbrs a c).1 hc
      have := oct_step (ih a ha) hd
      rwa [show a + (c - a) = c by abel] at this

/-- In the corner frame, cells outside the quadrant `a ≥ 0, b ≥ 0` are OFF. -/
lemma corner_out {t : ℕ} {a b : ℤ} (h : ((t:ℤ) + a - b, 2*(t:ℤ) - a) ∈ gen t) : 0 ≤ a ∧ 0 ≤ b := by
  have := gen_sub_oct t _ h
  simp only at this
  omega

/-- Corner rule: the corner frame evolves autonomously. -/
lemma corner_rule (t : ℕ) (a b : ℤ) :
    (((t+1:ℕ):ℤ) + a - b, 2*((t+1:ℕ):ℤ) - a) ∈ gen (t+1) ↔
      ((t:ℤ) + (a-2) - (b-3), 2*(t:ℤ) - (a-2)) ∈ gen t ∨
      (((t:ℤ) + (a-2) - (b-3), 2*(t:ℤ) - (a-2)) ∉ gen t ∧
        (knight.filter (fun d : ℤ × ℤ =>
          ((t:ℤ) + (a - (2 + d.2)) - (b - (3 + d.1 + d.2)), 2*(t:ℤ) - (a - (2 + d.2))) ∈ gen t)).card = 1) := by
  rw [mem_gen_succ', nbr_card]
  have e0 : (((t+1:ℕ):ℤ) + a - b, 2*((t+1:ℕ):ℤ) - a) =
      ((t:ℤ) + (a-2) - (b-3), 2*(t:ℤ) - (a-2)) := by push_cast; ext <;> simp <;> ring
  rw [e0]
  have e1 : ∀ d : ℤ × ℤ, ((t:ℤ) + (a-2) - (b-3), 2*(t:ℤ) - (a-2)) + d =
      ((t:ℤ) + (a - (2 + d.2)) - (b - (3 + d.1 + d.2)), 2*(t:ℤ) - (a - (2 + d.2))) := by
    intro d; ext <;> simp <;> ring
  simp only [e1]

/-- The box evolves by itself: equal states stay equal. -/
lemma box_step {t s : ℕ} {A B : ℤ}
    (h : ∀ a b : ℤ, a < A → b < B → (((t:ℤ) + a - b, 2*(t:ℤ) - a) ∈ gen t ↔ ((s:ℤ) + a - b, 2*(s:ℤ) - a) ∈ gen s)) :
    ∀ a b : ℤ, a < A → b < B →
      (((((t+1:ℕ):ℤ) + a - b, 2*((t+1:ℕ):ℤ) - a) ∈ gen (t+1)) ↔ ((((s+1:ℕ):ℤ) + a - b, 2*((s+1:ℕ):ℤ) - a) ∈ gen (s+1))) := by
  intro a b ha hb
  rw [corner_rule, corner_rule, h (a-2) (b-3) (by omega) (by omega)]
  have e : ∀ d ∈ knight,
      (((t:ℤ) + (a - (2 + d.2)) - (b - (3 + d.1 + d.2)), 2*(t:ℤ) - (a - (2 + d.2))) ∈ gen t ↔
       ((s:ℤ) + (a - (2 + d.2)) - (b - (3 + d.1 + d.2)), 2*(s:ℤ) - (a - (2 + d.2))) ∈ gen s) := by
    intro d hd
    simp only [knight, Finset.mem_insert, Finset.mem_singleton] at hd
    apply h <;> rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  rw [Finset.filter_congr e]

lemma box_steps {t s : ℕ} {A B : ℤ}
    (h : ∀ a b : ℤ, a < A → b < B → (((t:ℤ) + a - b, 2*(t:ℤ) - a) ∈ gen t ↔ ((s:ℤ) + a - b, 2*(s:ℤ) - a) ∈ gen s))
    (i : ℕ) : ∀ a b : ℤ, a < A → b < B →
      (((((t+i:ℕ):ℤ) + a - b, 2*((t+i:ℕ):ℤ) - a) ∈ gen (t+i)) ↔ ((((s+i:ℕ):ℤ) + a - b, 2*((s+i:ℕ):ℤ) - a) ∈ gen (s+i))) := by
  induction i with
  | zero => exact h
  | succ i ih => exact box_step ih

/-- Extend an equality of boxes from natural to integer coordinates. -/
lemma box_int {t s A B : ℕ}
    (h : ∀ a b : ℕ, a < A → b < B → (((t:ℤ) + a - b, 2*(t:ℤ) - a) ∈ gen t ↔ ((s:ℤ) + a - b, 2*(s:ℤ) - a) ∈ gen s)) :
    ∀ a b : ℤ, a < A → b < B → (((t:ℤ) + a - b, 2*(t:ℤ) - a) ∈ gen t ↔ ((s:ℤ) + a - b, 2*(s:ℤ) - a) ∈ gen s) := by
  intro a b ha hb
  by_cases h0 : 0 ≤ a ∧ 0 ≤ b
  · obtain ⟨ha0, hb0⟩ := h0
    lift a to ℕ using ha0
    lift b to ℕ using hb0
    exact h a b (by exact_mod_cast ha) (by exact_mod_cast hb)
  · exact ⟨fun h' => absurd (corner_out h') h0, fun h' => absurd (corner_out h') h0⟩

/-- Period and recurrence give equality of the box at times `2^m` and `2^(m+1)`. -/
lemma box_law (h1 : H1) (h2 : H2) {m : ℕ} (hm : 3 ≤ m) :
    ∀ a b : ℤ, a < (2^m:ℕ) → b < (2^(m+1):ℕ) →
      (((((2^m:ℕ):ℤ) + a - b, 2*((2^m:ℕ):ℤ) - a) ∈ gen (2^m)) ↔ ((((2^(m+1):ℕ):ℤ) + a - b, 2*((2^(m+1):ℕ):ℤ) - a) ∈ gen (2^(m+1)))) := by
  obtain ⟨T, hT⟩ := h1 m hm
  obtain ⟨p, hp, hr⟩ := h2 m hm
  have hr' := box_int hr
  have cyc : ∀ k : ℕ, ∀ a b : ℤ, a < (2^m:ℕ) → b < (2^(m+1):ℕ) →
      (((((2^m + k*p:ℕ):ℤ) + a - b, 2*((2^m + k*p:ℕ):ℤ) - a) ∈ gen (2^m + k*p)) ↔ ((((2^m:ℕ):ℤ) + a - b, 2*((2^m:ℕ):ℤ) - a) ∈ gen (2^m))) := by
    intro k
    induction k with
    | zero => intro a b _ _; simp
    | succ k ih =>
      intro a b ha hb
      have e := box_steps hr' (k*p) a b ha hb
      rw [show 2^m + p + k*p = 2^m + (k+1)*p by ring] at e
      exact e.trans (ih a b ha hb)
  have hbig : T ≤ 2^m + T*p := by nlinarith [Nat.zero_le (2^m)]
  have hper := box_int (hT _ hbig)
  intro a b ha hb
  have e1 := box_steps (cyc T) (2^m) a b ha hb
  have e2 := hper a b ha hb
  have e3 := cyc T a b ha hb
  rw [show 2^(m+1) = 2^m + 2^m by ring]
  exact (e1.symm.trans (e2.trans e3)).symm

/-- `gen` is invariant under any additive bijection of `ℤ²` preserving the knight set. -/
theorem gen_symm (σ τ : ℤ × ℤ → ℤ × ℤ) (hadd : ∀ x y, σ (x + y) = σ x + σ y)
    (hστ : ∀ x, σ (τ x) = x) (hτσ : ∀ x, τ (σ x) = x) (hk : ∀ d, d ∈ knight → σ d ∈ knight)
    (hk' : ∀ d, d ∈ knight → τ d ∈ knight) :
    ∀ t c, c ∈ gen t ↔ σ c ∈ gen t := by
  have h0 : σ 0 = 0 := by
    have := hadd 0 0; simp at this; exact this
  intro t
  induction t with
  | zero =>
    intro c
    simp only [gen, Finset.mem_singleton]
    constructor
    · rintro rfl; exact h0
    · intro h
      have : τ (σ c) = τ (σ 0) := by rw [h, h0]; rfl
      rwa [hτσ, hτσ] at this
  | succ t ih =>
    intro c
    rw [mem_gen_succ', mem_gen_succ', nbr_card, nbr_card, ← ih c]
    have hcard : (knight.filter (fun d => σ c + d ∈ gen t)).card =
        (knight.filter (fun d => c + d ∈ gen t)).card := by
      apply Finset.card_bij (fun d _ => τ d)
      · intro d hd
        simp only [Finset.mem_filter] at hd ⊢
        refine ⟨hk' d hd.1, ?_⟩
        rw [ih, hadd, hστ]; exact hd.2
      · intro a _ b _ h
        have := congrArg σ h; rwa [hστ, hστ] at this
      · intro d hd
        simp only [Finset.mem_filter] at hd
        refine ⟨σ d, ?_, hτσ d⟩
        simp only [Finset.mem_filter]
        refine ⟨hk d hd.1, ?_⟩
        rw [← hadd, ← ih]; exact hd.2
    rw [hcard]

lemma gen_swap (t : ℕ) (x y : ℤ) : (x, y) ∈ gen t ↔ (y, x) ∈ gen t := by
  have := gen_symm (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) (by intro a b; rfl) (by intro; rfl)
    (by intro; rfl)
    (by intro d hd; simp only [knight, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    (by intro d hd; simp only [knight, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) t (x, y)
  exact this

lemma gen_negx (t : ℕ) (x y : ℤ) : (x, y) ∈ gen t ↔ (-x, y) ∈ gen t := by
  have := gen_symm (fun p => (-p.1, p.2)) (fun p => (-p.1, p.2))
    (by intro a b; ext <;> simp; ring) (by intro; simp) (by intro; simp)
    (by intro d hd; simp only [knight, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    (by intro d hd; simp only [knight, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp) t (x, y)
  exact this

lemma gen_negy (t : ℕ) (x y : ℤ) : (x, y) ∈ gen t ↔ (x, -y) ∈ gen t := by
  rw [gen_swap, gen_negx, gen_swap]

/-- Self-similarity at one tip implies it at all eight tips. -/
theorem one_tip {s S m : ℕ}
    (h : ∀ v : ℤ × ℤ, (-2*((m:ℕ):ℤ) ≤ (v).1 ∧ (v).1 ≤ 2*((m:ℕ):ℤ) ∧ -2*((m:ℕ):ℤ) ≤ (v).2 ∧ (v).2 ≤ 2*((m:ℕ):ℤ) ∧ (v).1 + (v).2 ≤ 3*((m:ℕ):ℤ) ∧ (v).1 - (v).2 ≤ 3*((m:ℕ):ℤ) ∧ -(v).1 + (v).2 ≤ 3*((m:ℕ):ℤ) ∧ -(v).1 - (v).2 ≤ 3*((m:ℕ):ℤ)) →
      (((s:ℤ) + v.1, 2*(s:ℤ) + v.2) ∈ gen s ↔ ((S:ℤ) + v.1, 2*(S:ℤ) + v.2) ∈ gen S)) :
    ∀ k ∈ knight, ∀ v : ℤ × ℤ, (-2*((m:ℕ):ℤ) ≤ (v).1 ∧ (v).1 ≤ 2*((m:ℕ):ℤ) ∧ -2*((m:ℕ):ℤ) ≤ (v).2 ∧ (v).2 ≤ 2*((m:ℕ):ℤ) ∧ (v).1 + (v).2 ≤ 3*((m:ℕ):ℤ) ∧ (v).1 - (v).2 ≤ 3*((m:ℕ):ℤ) ∧ -(v).1 + (v).2 ≤ 3*((m:ℕ):ℤ) ∧ -(v).1 - (v).2 ≤ 3*((m:ℕ):ℤ)) →
      (((s:ℤ) • k) + v ∈ gen s ↔ ((S:ℤ) • k) + v ∈ gen S) := by
  intro k hk v hv
  obtain ⟨x, y⟩ := v
  simp only at hv
  simp only [knight, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
  · have e := h (x, y) (by simp only; omega)
    convert e using 3 <;> simp <;> ring
  · have e := h (y, x) (by simp only; omega)
    rw [gen_swap, gen_swap (t := S)]; convert e using 3 <;> simp <;> ring
  · have e := h (-x, y) (by simp only; omega)
    rw [gen_negx, gen_negx (t := S)]; convert e using 3 <;> simp <;> ring
  · have e := h (y, -x) (by simp only; omega)
    rw [gen_negx, gen_negx (t := S), gen_swap, gen_swap (t := S)]; convert e using 3 <;> simp <;> ring
  · have e := h (x, -y) (by simp only; omega)
    rw [gen_negy, gen_negy (t := S)]; convert e using 3 <;> simp <;> ring
  · have e := h (-y, x) (by simp only; omega)
    rw [gen_negy, gen_negy (t := S), gen_swap, gen_swap (t := S)]; convert e using 3 <;> simp <;> ring
  · have e := h (-x, -y) (by simp only; omega)
    rw [gen_negx, gen_negx (t := S), gen_negy, gen_negy (t := S)]; convert e using 3 <;> simp <;> ring
  · have e := h (-y, -x) (by simp only; omega)
    rw [gen_negx, gen_negx (t := S), gen_negy, gen_negy (t := S), gen_swap, gen_swap (t := S)]
    convert e using 3 <;> simp <;> ring

/-- One verified step of the `5 × 7` box, with explicit states `S` and `S'`. -/
lemma small_step (t : ℕ) (S S' : Finset (ℤ × ℤ))
    (h : ∀ a b : ℤ, a < 5 → b < 7 → (((t:ℤ) + a - b, 2*(t:ℤ) - a) ∈ gen t ↔ (a, b) ∈ S))
    (hc : ∀ p ∈ Finset.Icc (0:ℤ) 4 ×ˢ Finset.Icc (0:ℤ) 6, (p ∈ S' ↔ (p.1 - 2, p.2 - 3) ∈ S ∨
      ((p.1 - 2, p.2 - 3) ∉ S ∧
        (knight.filter (fun d : ℤ × ℤ => (p.1 - (2 + d.2), p.2 - (3 + d.1 + d.2)) ∈ S)).card = 1)))
    (hn : ∀ p ∈ S', 0 ≤ p.1 ∧ 0 ≤ p.2) :
    ∀ a b : ℤ, a < 5 → b < 7 → (((((t+1:ℕ):ℤ) + a - b, 2*((t+1:ℕ):ℤ) - a) ∈ gen (t+1)) ↔ (a, b) ∈ S') := by
  intro a b ha hb
  by_cases h0 : 0 ≤ a ∧ 0 ≤ b
  · rw [corner_rule, h (a-2) (b-3) (by omega) (by omega)]
    have e : ∀ d ∈ knight,
        (((t:ℤ) + (a - (2 + d.2)) - (b - (3 + d.1 + d.2)), 2*(t:ℤ) - (a - (2 + d.2))) ∈ gen t ↔
         (a - (2 + d.2), b - (3 + d.1 + d.2)) ∈ S) := by
      intro d hd
      simp only [knight, Finset.mem_insert, Finset.mem_singleton] at hd
      apply h <;> rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
    rw [Finset.filter_congr e]
    exact (hc (a, b) (by simp only [Finset.mem_product, Finset.mem_Icc]; omega)).symm
  · exact ⟨fun h' => absurd (corner_out h') h0, fun h' => absurd (hn _ h') h0⟩

/-- The case `n = 2`, by running the corner box `a ≤ 4, b ≤ 6` for eight steps. -/
lemma small_case (v : ℤ × ℤ) (hv : (-2*((2:ℕ):ℤ) ≤ (v).1 ∧ (v).1 ≤ 2*((2:ℕ):ℤ) ∧ -2*((2:ℕ):ℤ) ≤ (v).2 ∧ (v).2 ≤ 2*((2:ℕ):ℤ) ∧ (v).1 + (v).2 ≤ 3*((2:ℕ):ℤ) ∧ (v).1 - (v).2 ≤ 3*((2:ℕ):ℤ) ∧ -(v).1 + (v).2 ≤ 3*((2:ℕ):ℤ) ∧ -(v).1 - (v).2 ≤ 3*((2:ℕ):ℤ))) :
    ((((4:ℕ):ℤ) + v.1, 2*((4:ℕ):ℤ) + v.2) ∈ gen 4 ↔ (((8:ℕ):ℤ) + v.1, 2*((8:ℕ):ℤ) + v.2) ∈ gen 8) := by
  have s0 : ∀ a b : ℤ, a < 5 → b < 7 →
      ((((0:ℕ):ℤ) + a - b, 2*((0:ℕ):ℤ) - a) ∈ gen 0 ↔ (a, b) ∈ ({(0, 0)} : Finset (ℤ × ℤ))) := by
    intro a b _ _
    simp only [gen, Finset.mem_singleton, Prod.mk.injEq]
    push_cast; omega
  have s1 := small_step 0 _ ({(0, 0), (0, 2), (1, 0), (1, 4), (2, 3), (3, 2), (3, 6), (4, 4), (4, 6)} : Finset (ℤ × ℤ)) s0 (by decide +kernel) (by decide)
  have s2 := small_step 1 _ ({(0, 0), (0, 4), (2, 0), (2, 3), (2, 5), (3, 3), (4, 6)} : Finset (ℤ × ℤ)) s1 (by decide +kernel) (by decide)
  have s3 := small_step 2 _ ({(0, 0), (0, 2), (0, 4), (0, 6), (1, 0), (2, 0), (2, 2), (2, 3), (3, 0), (3, 2), (3, 4), (4, 3), (4, 4), (4, 6)} : Finset (ℤ × ℤ)) s2 (by decide +kernel) (by decide)
  have s4 := small_step 3 _ ({(0, 0), (2, 3), (2, 5), (3, 3), (4, 0), (4, 3), (4, 5), (4, 6)} : Finset (ℤ × ℤ)) s3 (by decide +kernel) (by decide)
  have s5 := small_step 4 _ ({(0, 0), (0, 2), (1, 0), (1, 4), (2, 3), (3, 2), (3, 6), (4, 0), (4, 2), (4, 4), (4, 6)} : Finset (ℤ × ℤ)) s4 (by decide +kernel) (by decide)
  have s6 := small_step 5 _ ({(0, 0), (0, 4), (2, 0), (2, 3), (2, 5), (3, 3), (4, 0), (4, 6)} : Finset (ℤ × ℤ)) s5 (by decide +kernel) (by decide)
  have s7 := small_step 6 _ ({(0, 0), (0, 2), (0, 4), (0, 6), (1, 0), (2, 0), (2, 2), (2, 3), (3, 0), (3, 2), (3, 4), (4, 0), (4, 2), (4, 3), (4, 4), (4, 6)} : Finset (ℤ × ℤ)) s6 (by decide +kernel) (by decide)
  have s8 := small_step 7 _ ({(0, 0), (2, 3), (2, 5), (3, 3), (4, 3), (4, 5), (4, 6)} : Finset (ℤ × ℤ)) s7 (by decide +kernel) (by decide)
  obtain ⟨x, y⟩ := v
  simp only at hv
  have e4 := s4 (-y) (-(x+y)) (by omega) (by omega)
  have e8 := s8 (-y) (-(x+y)) (by omega) (by omega)
  have r : ∀ t : ℤ, (t + -y - -(x+y), 2*t - -y) = (t + x, 2*t + y) := by
    intro t; ext <;> simp <;> ring
  rw [r] at e4 e8
  refine e4.trans (Iff.trans ?_ e8.symm)
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a322051_R1_H1_R2.H2 := by
  intro h1 h2 n hn
  apply one_tip
  intro v hv
  by_cases h3 : 3 ≤ n
  · obtain ⟨x, y⟩ := v
    have h8 : 8 ≤ 2^n := by simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) h3
    have hs : 2^(n+1) = 2 * 2^n := by ring
    have hL : 3 * ((2^n + 2) / 3) ≤ 2^n + 2 := Nat.mul_div_le _ _
    have hL' : 2 * ((2^n + 2) / 3) < 2^n := by omega
    have hB : 3 * ((2^n + 2) / 3) < 2^(n+1) := by omega
    zify at hL' hB
    simp only at hv
    have e := box_law h1 h2 h3 (-y) (-(x+y)) (by push_cast at hv ⊢; omega) (by push_cast at hv ⊢; omega)
    have r : ∀ t : ℤ, (t + -y - -(x+y), 2*t - -y) = (t + x, 2*t + y) := by
      intro t; ext <;> simp <;> ring
    rw [r, r] at e
    exact e
  · obtain rfl : n = 2 := by omega
    exact small_case v hv

end OMA.R_oeis_a322051_R1_H1_R2_H2_R1
