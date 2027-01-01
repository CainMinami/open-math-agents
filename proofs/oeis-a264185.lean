import OMAStatements.S_oeis_a264185
import Mathlib
-- Credit: @ceejcake

open OMA.S_oeis_a264185 Fin Finset Equiv.Perm
def V (φ i j : ℕ) : Bool := j = i ∨ j = i+1 ∧ 1 ≤ (φ+3*i)%4 ∨ i = j+1 ∧ (φ+3*i)%4 ≤ 2 ∨ j = i+2 ∧ (φ+3*i)%4 ≤ 1 ∨ i = j+2 ∧ 2 ≤ (φ+3*i)%4
def k {n} (p : Fin n × Fin 4) : Fin 4 := .ofNat 4 (p.1 + p.2)
def g {n} (m : Fin 4) (r : Fin n) : Fin n × Fin 4 := (r, .ofNat 4 (m + 3*r))
@[simp] theorem a0 {n} (m) (r : Fin n) : (g m r).1 = r := rfl
@[simp] theorem a1 {n} (m) (r : Fin n) : k (g m r) = m := by simp [k, g, Fin.ext_iff]; omega
theorem a2 {n} (p : Fin n × Fin 4) : g (k p) p.1 = p := by simp [k, g, Prod.ext_iff, Fin.ext_iff]; omega
theorem a3 {n} {p q : Fin (n+1) × Fin 4} (h : validMove p q) : k q = k p := by simp [k, validMove, Fin.ext_iff] at *; omega
theorem a4 {n} (m) (i j : Fin (n+1)) : validMove (g m i) (g m j) ↔ V m i j := by simp [g, V, validMove]; omega
def f {n} (τ : Fin 4 → Equiv.Perm (Fin n)) : Equiv.Perm (Fin n × Fin 4) := ⟨fun p => g (k p) (τ (k p) p.1), fun p => g (k p) ((τ (k p)).symm p.1), fun p => by simp [a2], fun p => by simp [a2]⟩
def w (p : ℕ → Bool) : ℕ := ∑ i ∈ range 4, if p i then 2^i else 0
def μ (φ : ℕ) := w fun i => V φ (i+1) 2
abbrev State := ℕ × ℕ × ℕ
def T (s : State) (i j : ℕ) : Bool := if j = 0 then s.2.1.testBit i else if j = 1 then s.2.2.testBit i else V s.1 i j
-- Delete the first row and swap the chosen column into the deleted position.
def transition (s : State) (p : ℕ) : State :=
  ((s.1+3)%4, (if p = 1 then s.2.1 else s.2.2)/2, if p = 2 then s.2.1/2 else μ s.1)

def F : ℕ → State → ℕ
  | 0, _ => 1
  | n+1, s => ∑ p ∈ range (min 3 (n+1)), if T s 0 p then F n (transition s p) else 0
theorem W (p i) : (w p).testBit i = (decide (i < 4) && p i) := by
  simp only [w, sum_range_succ, range_zero, sum_empty]
  rcases i with _ | _ | _ | _ | i <;> cases p 0 <;> cases p 1 <;> cases p 2 <;> cases p 3 <;> simp [Nat.testBit_succ]
theorem M (φ i) : (μ φ).testBit i = V φ (i+1) 2 := by
  rw [μ, W]
  grind [V]
theorem D (n) : ∀ s, #{σ : Equiv.Perm (Fin n) | ∀ i : Fin n, T s i (σ i)} = F n s := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    rintro ⟨φ, A, B⟩
    have v i j : V φ (i+1) (j+1) = V ((φ+3)%4) i j := by grind [V]
    have o p : V φ 0 (p+3) = false := by simp [V]
    let G (p : ℕ) := if T (φ, A, B) 0 p then F n (transition (φ,A,B) p) else 0
    have e (p : Fin (n+1)) : #{e : Equiv.Perm (Fin n) | T (φ, A, B) 0 p ∧ ∀ i : Fin n, T (φ, A, B) (i+1) (Equiv.swap 0 p (e i).succ)} = G p := by
      have g (j : Fin n) : ((Equiv.swap 0 p j.succ : Fin (n+1)) : ℕ) = if j.val + 1 = p then 0 else j.val + 1 := by
        rw [Equiv.swap_apply_def]
        grind
      simp only [g, G]
      generalize p.val = p
      have k (l : p < 3) (i j) : T (φ, A, B) (i+1) (if j+1 = p then 0 else j+1) = T (transition (φ,A,B) p) i j := by
        interval_cases p <;> rcases j with _ | _ | j <;> simp [T, transition, Nat.testBit_succ, M, v]
      by_cases l : p < 3
      · simp only [k l]
        rw [← ih]
        by_cases q : T (φ, A, B) 0 p <;> simp [q]
      · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 l)
        simp [T, o]
    simp only [card_filter] at *
    rw [← decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
    simp only [forall_fin_succ, decomposeFin_symm_apply_zero, decomposeFin_symm_apply_succ, val_zero, val_succ, e]
    rw [sum_univ_eq_sum_range]
    refine (sum_subset (by simp) fun p _ h => ?_).symm
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ p by simp at *; omega)
    simp [G, T, o]
def I (m : ℕ) := (m, w (V m · 0), w (V m · 1))
theorem A (n) : a (n+1) = ∏ m : Fin 4, F (n+2) (I m) := by
  have q (m : Fin 4) : F (n+2) (I m) = #{τ : Equiv.Perm (Fin (n+2)) | ∀ i : Fin (n+2), V m i (τ i)} := by
    rw [← D]
    refine congrArg card (filter_congr fun τ _ => forall_congr' fun i => ?_)
    generalize i.val = i
    generalize (τ _).val = j
    rcases j with _ | _ | j <;> simp [T, I, W] <;> grind [V]
  simp only [a, q]
  rw [if_neg (by simp), ← Fintype.card_piFinset, Fintype.card_subtype]
  refine (card_bij (fun τ _ => f τ) (fun τ h => ?_) (fun τ _ τ' _ e => ?_) fun σ h => ?_).symm
  · simp only [mem_filter_univ, Fintype.mem_piFinset] at *
    intro p
    have := (a4 _ _ _).2 (h (k p) p.1)
    rwa [a2] at this
  · ext m r
    have := congrArg (fun σ => (σ (g m r)).1.val) e
    simpa [f] using this
  · simp only [mem_filter_univ] at h
    have b m r : σ (g m r) = g m (σ (g m r)).1 := by
      have := a2 (σ (g m r))
      rw [a3 (h _), a1] at this
      exact this.symm
    refine ⟨fun m => Equiv.ofBijective (fun r => (σ (g m r)).1)
      (Finite.injective_iff_bijective.mp (fun r t hrt => ?_)), ?_, ?_⟩
    · have hrt' := congrArg (g m) hrt
      rw [← b, ← b] at hrt'
      exact congrArg Prod.fst (σ.injective hrt')
    · simp only [mem_filter_univ, Fintype.mem_piFinset]
      intro m r
      simp only [Equiv.ofBijective_apply, ← a4]
      exact b m r ▸ h _
    · ext1 p
      have := b (k p) p.1
      rw [a2] at this
      simp [f, a2, ← this, Equiv.ofBijective_apply]

theorem OMA.solution : type_of% @OMA.S_oeis_a264185.main := by
  -- Closure under all three choices makes the four-step relation inductive.
  obtain ⟨R,init,step⟩ : ∃ R : Finset State, (∀ m : Fin 4, I m ∈ R) ∧
      ∀ s ∈ R, (∀ p ∈ range 3, transition s p ∈ R) ∧ F 9 s = 10 * F 5 s :=
    ⟨(fun R => R ∪ R.biUnion (fun s => (range 3).image (transition s)))^[4]
      (univ.image fun m : Fin 4 => I m), by decide +kernel⟩
  have h (n) : ∀ s ∈ R, F (n+9) s = 10 * F (n+5) s := by
    induction n with
    | zero => exact fun s hs => (step s hs).2
    | succ n ih =>
      intro s hs
      rw [F.eq_2 s, F.eq_2 s, mul_sum]
      apply sum_congr (by simp)
      intro p hp
      rw [ih _ ((step s hs).1 p (by simpa using hp))]
      split <;> simp
  have b n : a (n+5) = 10 * a (n+4) := by
    have g N (m : Fin 4) := h N (I m) (init m)
    simp only [A]
    induction n using Nat.strong_induction_on with | _ n ih =>
    rcases n with _ | _ | _ | _ | n
    iterate 4 decide +kernel
    have := ih n (by omega)
    simp only [g (n+1), g n, prod_mul_distrib, this]
    ring
  have v : a 0 = 0 ∧ a 1 = 8 ∧ a 2 = 81 ∧ a 3 = 720 ∧ a 4 = 7056 := ⟨rfl, by simp only [A]; decide +kernel⟩
  refine ⟨fun n h => by grind [b (n-5)], fun n h => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt h
    induction n with
    | zero => simp [v]
    | succ n ih => grind [b n]
  · intro X
    ext (_ | _ | _ | _ | _ | n) <;> simp [X, pow_succ, mul_add, mul_sub, ← mul_assoc, PowerSeries.coeff_X, v, -eq_intCast, ← map_ofNat PowerSeries.C]
    grind [b n]
