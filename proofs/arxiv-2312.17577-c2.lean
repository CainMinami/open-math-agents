import OMAStatements.S_arxiv_2312_17577_c2
import Mathlib

namespace Ctrl

open OMA.S_arxiv_2312_17577_c2

variable {X U : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup U] [Module ℝ U]
  {A A' : X →ₗ[ℝ] X} {B B' : U →ₗ[ℝ] X}

lemma run_sub (h : List Bool) : ∀ (x y : X) (u v : List Bool → U),
    run A A' B B' (x - y) (u - v) h = run A A' B B' x u h - run A A' B B' y v h := by
  induction h with
  | nil => intro x y u v; rfl
  | cons w h ih =>
    intro x y u v
    simp only [run]
    rw [← ih]
    congr 1
    simp only [step, Pi.sub_apply, map_sub, smul_add, smul_sub]
    abel

lemma steers_sub {N : ℕ} {x y : X} {ξ η : List Bool → X} (h1 : Steers A A' B B' N x ξ)
    (h2 : Steers A A' B B' N y η) : Steers A A' B B' N (x - y) (ξ - η) := by
  obtain ⟨u, hu⟩ := h1; obtain ⟨v, hv⟩ := h2
  exact ⟨u - v, fun h hh => by rw [run_sub, hu h hh, hv h hh]; rfl⟩

lemma steers_zero {x : X} {ξ : List Bool → X} : Steers A A' B B' 0 x ξ ↔ x = ξ [] := by
  constructor
  · rintro ⟨u, hu⟩; exact hu [] rfl
  · intro h; refine ⟨0, fun l hl => ?_⟩
    rw [List.length_eq_zero_iff.1 hl]; exact h

lemma steers_succ {N : ℕ} {x : X} {ξ : List Bool → X} : Steers A A' B B' (N + 1) x ξ ↔
    ∃ v, ∀ w, Steers A A' B B' N (step A A' B B' x v w) (fun h => ξ (w :: h)) := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u [], fun w => ⟨fun h => u (w :: h), fun h hh => hu (w :: h) (by simp [hh])⟩⟩
  · rintro ⟨v, hv⟩
    choose u hu using hv
    refine ⟨fun l => match l with | [] => v | w :: h => u w h, fun l hl => ?_⟩
    match l, hl with
    | w :: h, hl => exact hu w h (by simpa using hl)

lemma two_iff (M : Submodule ℝ X) (p q : X) : (∀ w, p + sgn w • q ∈ M) ↔ p ∈ M ∧ q ∈ M := by
  constructor
  · intro h
    have h1 := h true; have h2 := h false
    simp only [sgn, if_true, one_smul, Bool.false_eq_true, if_false, neg_smul] at h1 h2
    constructor
    · have := M.smul_mem (1 / 2 : ℝ) (M.add_mem h1 h2)
      convert this using 1; module
    · have := M.smul_mem (1 / 2 : ℝ) (M.sub_mem h1 h2)
      convert this using 1; module
  · rintro ⟨h1, h2⟩ w; exact M.add_mem h1 (M.smul_mem _ h2)

lemma null_iff (N : ℕ) : ∀ x, Steers A A' B B' N x (fun _ => 0) ↔ x ∈ Null A A' B B' N := by
  induction N with
  | zero => intro x; rw [steers_zero]; simp [Null]
  | succ N ih =>
    intro x
    rw [steers_succ]
    simp only [ih, step, two_iff]
    simp [Null, Submodule.mem_map]

lemma steers_iff_sub {N : ℕ} {x y : X} {ξ : List Bool → X} (h : Steers A A' B B' N y ξ) :
    Steers A A' B B' N x ξ ↔ x - y ∈ Null A A' B B' N := by
  rw [← null_iff]
  constructor
  · intro h1
    have h2 := steers_sub h1 h
    rwa [sub_self] at h2
  · intro h1
    have h0 : Steers A A' B B' N (0 : X) (fun _ => 0) := (null_iff N 0).2 (Submodule.zero_mem _)
    have h2 := steers_sub h1 (steers_sub h0 h)
    have e1 : x - y - (0 - y) = x := by abel
    have e2 : (fun _ => 0 : List Bool → X) - ((fun _ => 0) - ξ) = ξ := by funext l; simp
    rwa [e1, e2] at h2

variable (A A' B B') in
/-- every terminal value can be reached from some state -/
def Solv (N : ℕ) : Prop := ∀ ξ, ∃ x, Steers A A' B B' N x ξ

lemma core (N : ℕ) (R : Set (X × X)) :
    (∀ ξ : List Bool → X, ∃ r ∈ R, ∀ w, Steers A A' B B' N (r.1 + sgn w • r.2) (fun h => ξ (w :: h))) ↔
    Solv A A' B B' N ∧ ∀ z : X × X, ∃ r ∈ R, z - r ∈ (Null A A' B B' N).prod (Null A A' B B' N) := by
  constructor
  · intro H
    refine ⟨fun ξ => ?_, fun z => ?_⟩
    · obtain ⟨r, -, hr⟩ := H (fun l => ξ l.tail)
      exact ⟨_, hr true⟩
    · obtain ⟨r, hrR, hr⟩ := H (fun l => match l with
        | [] => 0
        | w :: h => run A A' B B' (z.1 + sgn w • z.2) 0 h)
      refine ⟨r, hrR, ?_⟩
      have h1 : ∀ w, (r.1 - z.1) + sgn w • (r.2 - z.2) ∈ Null A A' B B' N := fun w => by
        have h2 : Steers A A' B B' N (z.1 + sgn w • z.2)
          (fun h => run A A' B B' (z.1 + sgn w • z.2) 0 h) := ⟨0, fun _ _ => rfl⟩
        have h3 := (steers_iff_sub h2).1 (hr w)
        convert h3 using 1; module
      have h4 := (two_iff _ _ _).1 h1
      have h5 := Submodule.neg_mem _ h4.1
      have h6 := Submodule.neg_mem _ h4.2
      rw [neg_sub] at h5 h6
      exact ⟨h5, h6⟩
  · rintro ⟨hS, hR⟩ ξ
    choose z hz using fun w => hS (fun h => ξ (w :: h))
    obtain ⟨r, hrR, h1, h2⟩ := hR ((1 / 2 : ℝ) • (z true + z false), (1 / 2 : ℝ) • (z true - z false))
    refine ⟨r, hrR, fun w => (steers_iff_sub (hz w)).2 ?_⟩
    have h3 := Submodule.neg_mem _ ((two_iff _ _ _).2 ⟨h1, h2⟩ w)
    convert h3 using 1
    cases w <;> simp [sgn] <;> module

lemma solv_succ (N : ℕ) : Solv A A' B B' (N + 1) ↔ Solv A A' B B' N ∧
    LinearMap.range ((A.coprod B).prod (A'.coprod B')) ⊔
      (Null A A' B B' N).prod (Null A A' B B' N) = ⊤ := by
  have h := core (A := A) (A' := A') (B := B) (B' := B') N
    (Set.range ((A.coprod B).prod (A'.coprod B')))
  have e1 : Solv A A' B B' (N + 1) ↔ ∀ ξ : List Bool → X,
      ∃ r ∈ Set.range ((A.coprod B).prod (A'.coprod B')),
      ∀ w, Steers A A' B B' N (r.1 + sgn w • r.2) (fun h => ξ (w :: h)) := by
    refine forall_congr' fun ξ => ?_
    simp only [steers_succ, Set.exists_range_iff, Prod.exists]
    rfl
  rw [e1, h, Submodule.eq_top_iff']
  refine and_congr_right fun _ => forall_congr' fun z => ?_
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨r, hr, hz⟩; exact ⟨r, hr, _, hz, by abel⟩
  · rintro ⟨r, hr, y, hy, rfl⟩; exact ⟨r, hr, by simpa using hy⟩

lemma solv_iff (N : ℕ) : Solv A A' B B' N ↔
    ∀ j < N, LinearMap.range ((A.coprod B).prod (A'.coprod B')) ⊔
      (Null A A' B B' j).prod (Null A A' B B' j) = ⊤ := by
  induction N with
  | zero => exact ⟨fun _ j hj => absurd hj (Nat.not_lt_zero _), fun _ ξ => ⟨ξ [], steers_zero.2 rfl⟩⟩
  | succ N ih =>
    rw [solv_succ, ih]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      exacts [h1 j h, h2]
    · intro h; exact ⟨fun j hj => h j (by omega), h N (by omega)⟩

lemma full_iff (N : ℕ) : (∀ x ξ, Steers A A' B B' (N + 1) x ξ) ↔
    LinearMap.range (B.prod B') ⊔ (Null A A' B B' N).prod (Null A A' B B' N) = ⊤ ∧
      ∀ j < N, LinearMap.range ((A.coprod B).prod (A'.coprod B')) ⊔
        (Null A A' B B' j).prod (Null A A' B B' j) = ⊤ := by
  have e1 : ∀ x, (∀ ξ, Steers A A' B B' (N + 1) x ξ) ↔ ∀ ξ : List Bool → X,
      ∃ r ∈ Set.range (fun v => (A x + B v, A' x + B' v)),
      ∀ w, Steers A A' B B' N (r.1 + sgn w • r.2) (fun h => ξ (w :: h)) := by
    intro x
    refine forall_congr' fun ξ => ?_
    simp only [steers_succ, Set.exists_range_iff]
    rfl
  simp only [e1, core]
  rw [← solv_iff]
  have e2 : ∀ x : X, (∀ z : X × X, ∃ r ∈ Set.range (fun v => (A x + B v, A' x + B' v)),
      z - r ∈ (Null A A' B B' N).prod (Null A A' B B' N)) ↔
      LinearMap.range (B.prod B') ⊔ (Null A A' B B' N).prod (Null A A' B B' N) = ⊤ := by
    intro x
    rw [Submodule.eq_top_iff']
    constructor
    · intro h z
      obtain ⟨_, ⟨v, rfl⟩, hv⟩ := h (z + (A x, A' x))
      rw [Submodule.mem_sup]
      refine ⟨_, ⟨v, rfl⟩, _, hv, ?_⟩
      ext <;> simp <;> abel
    · intro h z
      obtain ⟨_, ⟨v, rfl⟩, y, hy, hz⟩ := Submodule.mem_sup.1 (h (z - (A x, A' x)))
      refine ⟨_, ⟨v, rfl⟩, ?_⟩
      have : z - (A x + B v, A' x + B' v) = y := by
        have h1 : z = (B.prod B') v + y + (A x, A' x) := by rw [hz]; abel
        rw [h1]; ext <;> simp <;> abel
      rw [this]; exact hy
  simp only [e2]
  exact ⟨fun h => (h 0).symm, fun h _ => h.symm⟩

end Ctrl

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_17577_c2.main := by
  intro n m A A' B B' N
  exact ⟨Ctrl.null_iff N, Ctrl.full_iff N⟩
