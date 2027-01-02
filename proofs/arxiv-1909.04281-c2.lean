import OMAStatements.S_arxiv_1909_04281_c2
import Mathlib

namespace ArxivKOtwo

/-- representability by `a` and `b` -/
def Rep (a b x : ℕ) : Prop := ∃ i j : ℕ, i * a + j * b = x

theorem mem_iff (a b x : ℕ) :
    x ∈ (AddSubmonoid.closure ({a, b} : Set ℕ) : Set ℕ) ↔ Rep a b x := by
  rw [SetLike.mem_coe, AddSubmonoid.mem_closure_pair]
  simp [Rep, smul_eq_mul]

theorem rep_add {a b x y : ℕ} (hx : Rep a b x) (hy : Rep a b y) : Rep a b (x + y) := by
  obtain ⟨i, j, rfl⟩ := hx
  obtain ⟨k, l, rfl⟩ := hy
  exact ⟨i + k, j + l, by ring⟩

theorem frob (a b : ℕ) (cop : Nat.Coprime a b) (ha : 1 < a) (hb : 1 < b) :
    IsGreatest (AddSubmonoid.closure ({a, b} : Set ℕ) : Set ℕ)ᶜ (a * b - a - b) :=
  frobeniusNumber_pair cop ha hb

theorem not_both (a b : ℕ) (cop : Nat.Coprime a b) (ha : 1 < a) (hb : 1 < b) (x : ℕ)
    (hx : x ≤ a * b - a - b) (h1 : Rep a b x) (h2 : Rep a b (a * b - a - b - x)) : False := by
  have := (frob a b cop ha hb).1
  apply this
  rw [mem_iff]
  have := rep_add h1 h2
  rwa [Nat.add_sub_cancel' hx] at this

theorem one_of (a b : ℕ) (cop : Nat.Coprime a b) (ha : 1 < a) (hb : 1 < b) (x : ℕ)
    (hx : x ≤ a * b - a - b) (hn : ¬ Rep a b x) : Rep a b (a * b - a - b - x) := by
  have hab : a + b ≤ a * b := Nat.add_le_mul ha hb
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 cop
  have ha0 : (0 : ℤ) < a := by exact_mod_cast (by omega : 0 < a)
  set j : ℤ := (x * v) % a with hj
  set q : ℤ := (x * v) / a with hq
  have hjq : j + a * q = x * v := Int.emod_add_mul_ediv _ _
  have hj0 : 0 ≤ j := Int.emod_nonneg _ (ne_of_gt ha0)
  have hja : j < a := Int.emod_lt_of_pos _ ha0
  set i : ℤ := x * u + q * b with hi
  have hxi : (x : ℤ) = i * a + j * b := by
    rw [hi]
    linear_combination (-(x : ℤ)) * huv - (b : ℤ) * hjq
  have hi0 : i < 0 := by
    by_contra hcon
    push Not at hcon
    apply hn
    refine ⟨i.toNat, j.toNat, ?_⟩
    have : ((i.toNat * a + j.toNat * b : ℕ) : ℤ) = x := by
      push_cast
      rw [Int.toNat_of_nonneg hcon, Int.toNat_of_nonneg hj0, hxi]
    exact_mod_cast this
  refine ⟨(-1 - i).toNat, (a - 1 - j).toNat, ?_⟩
  have e1 : ((a * b - a - b - x : ℕ) : ℤ) = a * b - a - b - x := by
    rw [Nat.cast_sub hx, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have : (((-1 - i).toNat * a + (a - 1 - j).toNat * b : ℕ) : ℤ) = ((a * b - a - b - x : ℕ) : ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega), e1, hxi]
    ring
  exact_mod_cast this

theorem core (a b : ℕ) (cop : Nat.Coprime a b) (ha : 1 < a) (hb : 1 < b) :
    2 * (AddSubmonoid.closure ({a, b} : Set ℕ) : Set ℕ)ᶜ.ncard = (a - 1) * (b - 1) ∧
    (OMA.S_arxiv_1909_04281_c2.PF (AddSubmonoid.closure ({a, b} : Set ℕ) : Set ℕ)).ncard = 1 := by
  classical
  have hab : a + b ≤ a * b := Nat.add_le_mul ha hb
  set S : Set ℕ := (AddSubmonoid.closure ({a, b} : Set ℕ) : Set ℕ) with hS
  set F := a * b - a - b with hF
  have hfr := frob a b cop ha hb
  have big : ∀ x, F < x → x ∈ S := by
    intro x hx
    by_contra h
    have := hfr.2 h
    omega
  have sym : ∀ x, x ≤ F → (x ∈ S ↔ F - x ∉ S) := by
    intro x hx
    rw [mem_iff, mem_iff]
    constructor
    · intro h1 h2
      exact not_both a b cop ha hb x hx h1 h2
    · intro h2
      by_contra h1
      exact h2 (one_of a b cop ha hb x hx h1)
  constructor
  · set T := Finset.range (F + 1)
    have hG : Sᶜ = ↑(T.filter (fun x => x ∉ S)) := by
      ext x
      simp only [Set.mem_compl_iff, Finset.coe_filter, Finset.mem_range, T, Set.mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨?_, h⟩
        by_contra h'
        exact h (big x (by omega))
      · exact fun h => h.2
    have hcard : (T.filter (fun x => x ∉ S)).card = (T.filter (fun x => x ∈ S)).card := by
      apply Finset.card_nbij' (fun x => F - x) (fun x => F - x)
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_range, T, Set.mem_ofPred_eq] at hx ⊢
        refine ⟨by omega, ?_⟩
        by_contra h
        have := (sym (F - x) (by omega)).1
        rw [Nat.sub_sub_self (by omega)] at this
        exact hx.2 (by_contra fun h' => h (by
          by_contra h''
          exact h' ((sym x (by omega)).2 h'')))
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_range, T, Set.mem_ofPred_eq] at hx ⊢
        refine ⟨by omega, ?_⟩
        exact (sym x (by omega)).1 hx.2
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_range, T, Set.mem_ofPred_eq] at hx
        simp only
        omega
      · intro x hx
        simp only [Finset.coe_filter, Finset.mem_range, T, Set.mem_ofPred_eq] at hx
        simp only
        omega
    have hsum := Finset.card_filter_add_card_filter_not (s := T) (fun x => x ∈ S)
    rw [hG, Set.ncard_coe_finset]
    rw [Finset.card_range] at hsum
    have h2 : (a - 1) * (b - 1) = F + 1 := by
      rw [hF, Nat.sub_sub]
      zify [hab, (by omega : 1 ≤ a), (by omega : 1 ≤ b)]
      ring
    omega
  · have : OMA.S_arxiv_1909_04281_c2.PF S = {F} := by
      ext x
      simp only [OMA.S_arxiv_1909_04281_c2.PF, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx, hall⟩
        have hxF : x ≤ F := hfr.2 hx
        have hc : F - x ∈ S := by
          by_contra h
          exact hx ((sym x hxF).2 h)
        by_contra hne
        have := hall (F - x) hc (by omega)
        rw [Nat.add_sub_cancel' hxF] at this
        exact hfr.1 this
      · rintro rfl
        refine ⟨hfr.1, fun s _ hs => big _ (by omega)⟩
    rw [this, Set.ncard_singleton]

end ArxivKOtwo

open Polynomial ArxivKOtwo in
theorem OMA.solution : type_of% @OMA.S_arxiv_1909_04281_c2.main := by
  intro f g N hfg n hn
  obtain ⟨h1, h2, hc⟩ := hfg n hn
  set A := f.eval (n : ℤ) with hA
  set B := g.eval (n : ℤ) with hB
  obtain ⟨a, ha⟩ : ∃ a : ℕ, A = a := ⟨A.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, B = b := ⟨B.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
  have ha1 : 1 < a := by omega
  have hb1 : 1 < b := by omega
  have cop : Nat.Coprime a b := by
    rw [ha, hb] at hc
    exact Nat.isCoprime_iff_coprime.1 hc
  have hab : a + b ≤ a * b := Nat.add_le_mul ha1 hb1
  have hP : OMA.S_arxiv_1909_04281_c2.P f g n = (AddSubmonoid.closure ({a, b} : Set ℕ) : Set ℕ) := by
    simp only [OMA.S_arxiv_1909_04281_c2.P, ← hA, ← hB, ha, hb, Int.toNat_natCast]
  obtain ⟨c1, c2⟩ := core a b cop ha1 hb1
  rw [hP]
  refine ⟨?_, ?_, c2⟩
  · have : ((f * g - f - g).eval (n : ℤ)).toNat = a * b - a - b := by
      simp only [eval_sub, eval_mul, ← hA, ← hB, ha, hb]
      have : ((a : ℤ) * b - a - b) = ((a * b - a - b : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by nlinarith)]
        push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [this]
    exact frob a b cop ha1 hb1
  · simp only [eval_sub, eval_mul, eval_one, ← hA, ← hB, ha, hb]
    have : ((2 * (AddSubmonoid.closure ({a, b} : Set ℕ) : Set ℕ)ᶜ.ncard : ℕ) : ℤ) =
        (((a - 1) * (b - 1) : ℕ) : ℤ) := by rw [c1]
    push_cast [Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_sub (by omega : 1 ≤ b)] at this
    exact this
