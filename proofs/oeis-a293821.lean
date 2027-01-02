import OMAStatements.S_oeis_a293821
import Mathlib

/-! Proof for OEIS A293821: Burnside's lemma for the rotation group `ℤ/4`. The identity fixes all
`C(N-1, 3) - 4 C(⌊N/2⌋, 3)` quadrilaterals of perimeter `N` (compositions of `N` into 4 parts, minus
those with a side `≥ N/2`; at most one side can be that long), the half-turn fixes the `N/2 - 1`
side sequences `(c, N/2 - c, c, N/2 - c)` when `N` is even, and the quarter-turns fix the square when
`4 ∣ N`. The closed form then follows by cases on `n mod 4`.
Credit: Sudharsan Rajendiran -/

namespace OMA.P293821
open OMA.S_oeis_a293821 Finset Classical

lemma mem_Q {n : ℕ} {v : Fin 4 → ℕ} :
    v ∈ Q n ↔ (∀ i, 0 < v i ∧ 2 * v i < n) ∧ ∑ i, v i = n := by
  simp only [Q, mem_filter, Fintype.mem_piFinset, mem_range]
  exact and_iff_right_of_imp fun h i => by have := h.1 i; omega

abbrev G := Multiplicative (Fin 4)

instance (n : ℕ) : MulAction G (Q n) where
  smul g x := ⟨fun i => x.1 (i + g.toAdd), by
    have h := mem_Q.1 x.2
    exact mem_Q.2 ⟨fun i => h.1 _, (Equiv.sum_comp (Equiv.addRight g.toAdd) x.1).trans h.2⟩⟩
  one_smul x := Subtype.ext <| funext fun i => congrArg x.1 (add_zero i)
  mul_smul g h x := Subtype.ext <| funext fun i => congrArg x.1 (add_assoc i _ _).symm

noncomputable def cls (n : ℕ) (v : Fin 4 → ℕ) : Finset (Fin 4 → ℕ) :=
  {w ∈ Q n | ∃ k : Fin 4, w = fun i => v (i + k)}

lemma a_eq (n : ℕ) : a n = Fintype.card (MulAction.orbitRel.Quotient G (Q n)) := by
  have h : a n = #(univ.image (cls n ∘ Subtype.val : Q n → _)) := by
    rw [← image_image, univ_eq_attach, attach_image_val]; rfl
  rw [h, ← Set.toFinset_range, Set.toFinset_card]
  refine Fintype.card_congr ((Quotient.congrRight fun x y => ?_).trans (Setoid.quotientKerEquivRange _)).symm
  constructor
  · rintro ⟨g, rfl⟩
    exact filter_congr fun w _ => (Equiv.addRight g.toAdd).exists_congr fun k => by
      simp [HSMul.hSMul, SMul.smul, add_assoc]
  · intro h
    have hx : x.1 ∈ cls n y.1 := (show cls n x.1 = cls n y.1 from h) ▸ mem_filter.2 ⟨x.2, 0, by simp⟩
    obtain ⟨k, hk⟩ := (mem_filter.1 hx).2
    exact ⟨.ofAdd k, Subtype.ext hk.symm⟩

lemma card_fix (n : ℕ) (k : Fin 4) : Fintype.card (MulAction.fixedBy (Q n) (.ofAdd k : G)) =
    #{v ∈ Q n | ∀ i, v (i + k) = v i} := by
  rw [← Set.toFinset_card]
  refine card_nbij (·.1) (fun x hx => mem_filter.2
      ⟨x.2, fun i => congrFun (congrArg Subtype.val (MulAction.mem_fixedBy.1 (Set.mem_toFinset.1 hx))) i⟩)
    Subtype.val_injective.injOn fun v hv => ?_
  obtain ⟨h, h'⟩ := mem_filter.1 hv
  exact ⟨⟨v, h⟩, Set.mem_toFinset.2 (MulAction.mem_fixedBy.2 (Subtype.ext (funext h'))), rfl⟩

lemma fix_odd (n : ℕ) (hn : 1 ≤ n) (k : Fin 4) (hk : k = 1 ∨ k = 3) :
    #{v ∈ Q n | ∀ i, v (i + k) = v i} = if 4 ∣ n then 1 else 0 := by
  have key : ∀ v ∈ {v ∈ Q n | ∀ i, v (i + k) = v i}, ∀ i, 4 * v i = n := by
    intro v hv i
    rw [mem_filter, mem_Q, Fin.sum_univ_four] at hv
    obtain ⟨⟨-, hs⟩, h⟩ := hv
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    rcases hk with rfl | rfl <;> simp at h0 h1 h2 <;> fin_cases i <;> simp <;> omega
  split_ifs with h4
  · refine card_eq_one.2 ⟨fun _ => n / 4, eq_singleton_iff_unique_mem.2
      ⟨mem_filter.2 ⟨mem_Q.2 ?_, fun _ => rfl⟩, fun v hv => funext fun i => by have := key v hv i; omega⟩⟩
    simp; omega
  · exact card_eq_zero.2 (eq_empty_of_forall_notMem fun v hv => h4 ⟨v 0, (key v hv 0).symm⟩)

lemma fix_two (n : ℕ) : #{v ∈ Q n | ∀ i, v (i + 2) = v i} = if 2 ∣ n then n / 2 - 1 else 0 := by
  have key : ∀ v : Fin 4 → ℕ, (∀ i, v (i + 2) = v i) ↔ v 2 = v 0 ∧ v 3 = v 1 := by
    intro v; simp [Fin.forall_fin_succ]; omega
  split_ifs with h2
  · obtain ⟨q, rfl⟩ := h2
    have : {v ∈ Q (2 * q) | ∀ i, v (i + 2) = v i} = (Ico 1 q).image fun c => ![c, q - c, c, q - c] := by
      ext v
      rw [mem_filter, mem_Q, mem_image, key, Fin.sum_univ_four]
      constructor
      · rintro ⟨⟨h, hs⟩, h2, h3⟩
        have := h 0; have := h 1
        refine ⟨v 0, mem_Ico.2 (by omega), funext fun i => ?_⟩
        fin_cases i <;> simp <;> omega
      · rintro ⟨c, hc, rfl⟩
        rw [mem_Ico] at hc
        refine ⟨⟨fun i => ?_, by simp; omega⟩, rfl, rfl⟩
        fin_cases i <;> simp <;> omega
    rw [this, card_image_of_injective _ fun c d h => congrFun h 0, Nat.card_Ico]
    omega
  · refine card_eq_zero.2 (eq_empty_of_forall_notMem fun v hv => h2 ⟨v 0 + v 1, ?_⟩)
    rw [mem_filter, mem_Q, Fin.sum_univ_four, key] at hv
    omega

def comp (n : ℕ) : Finset (Fin 4 → ℕ) := {v ∈ piAntidiag univ n | ∀ i, 0 < v i}

lemma mem_comp {n : ℕ} {v : Fin 4 → ℕ} : v ∈ comp n ↔ ∑ i, v i = n ∧ ∀ i, 0 < v i := by
  simp [comp]

lemma card_comp (n : ℕ) : #(comp n) = (n - 1).choose 3 := by
  rcases lt_or_ge n 4 with h | h
  · rw [card_eq_zero.2 (eq_empty_of_forall_notMem fun v hv => ?_), Nat.choose_eq_zero_of_lt (by omega)]
    simp [mem_comp, Fin.sum_univ_four, Fin.forall_fin_succ] at hv
    omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have e : #(comp (m + 4)) = #(piAntidiag (univ : Finset (Fin 4)) m) := by
      refine card_nbij' (· - 1) (· + 1) (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_)
        fun v _ => add_tsub_cancel_right v 1
      all_goals simp [mem_comp, Fin.sum_univ_four, Fin.forall_fin_succ] at hv ⊢
      · omega
      · omega
      · ext i; fin_cases i <;> simp <;> omega
    rw [e, ← map_sym_eq_piAntidiag, card_map, sym_univ, card_univ, Sym.card_sym_eq_choose,
      Fintype.card_fin, show 4 + m - 1 = m + 3 by omega]
    exact Nat.choose_symm_add

lemma card_E (n : ℕ) (k : Fin 4) : #{v ∈ comp n | n ≤ 2 * v k} = (n / 2).choose 3 := by
  have h0 : #{v ∈ comp n | n ≤ 2 * v 0} = (n / 2).choose 3 := by
    refine Eq.trans ?_ (card_comp (n / 2 + 1))
    refine card_nbij' (· - Pi.single 0 (n - n / 2 - 1)) (· + Pi.single 0 (n - n / 2 - 1))
      (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_) fun v _ => add_tsub_cancel_right v _
    all_goals simp [mem_comp, Fin.sum_univ_four, Fin.forall_fin_succ] at hv ⊢
    · omega
    · omega
    · ext i; fin_cases i <;> simp; omega
  rw [← h0]
  refine card_equiv ((Equiv.addRight k).symm.arrowCongr (.refl ℕ)) fun v => ?_
  show _ ↔ (fun i => v (Equiv.addRight k i)) ∈ _
  simp only [mem_filter, mem_comp]
  rw [Equiv.sum_comp (Equiv.addRight k) v, (Equiv.addRight k).forall_congr_right (q := (0 < v ·))]
  simp

lemma split (n : ℕ) : #(comp n) = #(Q n) + 4 * (n / 2).choose 3 := by
  have h := sum_congr rfl fun v (hv : v ∈ comp n) =>
    show 1 = (if v ∈ Q n then 1 else 0) + ∑ k, if n ≤ 2 * v k then 1 else 0 by
      simp [mem_comp, Fin.sum_univ_four, Fin.forall_fin_succ] at hv
      simp [mem_Q, Fin.forall_fin_succ, Fin.sum_univ_four, -sum_boole]
      split_ifs <;> omega
  rw [sum_add_distrib, sum_comm, ← card_eq_sum_ones] at h
  simp only [sum_boole, Nat.cast_id, filter_mem_eq_inter, card_E, sum_const] at h
  rwa [inter_eq_right.2 fun v hv => mem_comp.2 ⟨(mem_Q.1 hv).2, fun i => ((mem_Q.1 hv).1 i).1⟩] at h

lemma closed (N : ℕ) (hN : 4 ≤ N) : 4 * a N + 4 * (N / 2).choose 3 =
    (N - 1).choose 3 + (if 2 ∣ N then N / 2 - 1 else 0) + 2 * (if 4 ∣ N then 1 else 0) := by
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (Q N)
  rw [← Equiv.sum_comp Multiplicative.ofAdd, Fin.sum_univ_four, card_fix, card_fix, card_fix,
    card_fix, ← a_eq, fix_two, fix_odd _ (by omega) 1 (.inl rfl), fix_odd _ (by omega) 3 (.inr rfl),
    show Fintype.card G = 4 from rfl] at hb
  simp only [add_zero, implies_true, filter_true] at hb
  have h := split N
  rw [card_comp] at h
  omega

end OMA.P293821

open Complex in
theorem OMA.solution : type_of% @OMA.S_oeis_a293821.main := by
  intro n hn
  have hc := congrArg (Nat.cast : ℕ → ℂ) (OMA.P293821.closed (n + 1) (by omega))
  obtain ⟨p, r, hr, rfl⟩ : ∃ p r, r < 4 ∧ n = 4 * p + r := ⟨n / 4, n % 4, by omega, by omega⟩
  simp only [show (4 * p + r + 1) / 2 = 2 * p + (r + 1) / 2 by omega,
    show 2 ∣ 4 * p + r + 1 ↔ 2 ∣ r + 1 by omega, show 4 ∣ 4 * p + r + 1 ↔ 4 ∣ r + 1 by omega] at hc
  interval_cases r <;>
    simp [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, Nat.factorial,
      pow_mul, pow_succ, mul_assoc] at hc ⊢ <;>
    linear_combination hc / 4
