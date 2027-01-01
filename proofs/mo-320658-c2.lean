import OMAStatements.S_mo_320658_c2
import Mathlib.Init

open OMA.S_mo_320658_c2

private theorem allZero (n : Nat) (f : Nat → Int) (h : ∀ k, k < n → f k = 0) :
    sumN f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN, ih (fun k hk => h k (by omega)), h n (by omega), Int.add_zero]

private theorem oneTerm (n i : Nat) (f : Nat → Int) (hi : i < n)
    (h : ∀ k, k < n → k ≠ i → f k = 0) : sumN f n = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumN]
    by_cases e : n = i
    · subst i
      rw [allZero n f (fun k hk => h k (by omega) (by omega)), Int.zero_add]
    · rw [ih (by omega) (fun k hk => h k (by omega)), h n (by omega) e, Int.add_zero]

private theorem productPattern {n : Nat} {b : Nat → Nat} {A B : Arr}
    (ha : Pattern n b A) (hb : Pattern n b B) : Pattern n b (mulM n A B) := by
  constructor
  · intro i j hi hj hn
    apply Classical.byContradiction
    intro bad
    apply hn
    apply allZero
    intro k hk
    by_cases ea : A i k = 0
    · simp [ea]
    by_cases eb : B k j = 0
    · simp [eb]
    obtain ⟨p, q⟩ := ha.1 i k hi hk ea
    obtain ⟨r, s⟩ := hb.1 k j hk hj eb
    exact False.elim (bad ⟨p.trans r, Nat.le_trans q s⟩)
  · have diag (i : Nat) (hi : i < n) : mulM n A B i i = A i i * B i i := by
      refine oneTerm n i (fun k => A i k * B k i) hi ?_
      intro k hk hki
      by_cases ea : A i k = 0
      · simp [ea]
      by_cases eb : B k i = 0
      · simp [eb]
      have h₁ := (ha.1 i k hi hk ea).2
      have h₂ := (hb.1 k i hk hi eb).2
      omega
    intro i j hi hj hij
    rw [diag i hi, diag j hj, ha.2 i j hi hj hij, hb.2 i j hi hj hij]

theorem OMA.solution : type_of% @OMA.S_mo_320658_c2.main := by
  intro n b M A hm hg
  induction hg with
  | generator => exact hm
  | scalar a =>
    constructor
    · intro i j _ _ hn
      by_cases h : i = j
      · subst j
        exact ⟨rfl, Nat.le_refl _⟩
      · simp [h] at hn
    · intro i j _ _ _
      simp
  | @sum A B _ _ ha hb =>
    constructor
    · intro i j hi hj hn
      by_cases h : A i j = 0
      · exact hb.1 i j hi hj (by simpa [h] using hn)
      · exact ha.1 i j hi hj h
    · intro i j hi hj hij
      change A i i + B i i = A j j + B j j
      rw [ha.2 i j hi hj hij, hb.2 i j hi hj hij]
  | product _ _ ha hb => exact productPattern ha hb
