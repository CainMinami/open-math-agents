import OMAStatements.S_oeis_a094262_c2
import Mathlib

namespace OMA.P_oeis_a094262_c2

open OMA.S_oeis_a094262_c2 Polynomial

/-! Part 1: the former edition's proof (by @xor2k, proofs/oeis-a094262.lean on upstream main), copied. -/

theorem fwd_shift (k : ℕ) : ∀ (g : ℕ → ℤ) (m : ℕ), fwd k (fun x => g (x + 1)) m = fwd k g (m + 1) := by
  induction k with
  | zero => intro g m; rfl
  | succ k ih =>
    intro g m
    exact ih (fun x => g (x + 1) - g x) m

theorem fwd_succ' (k : ℕ) (g : ℕ → ℤ) (m : ℕ) : fwd (k + 1) g m = fwd k g (m + 1) - fwd k g m := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih => exact ih (fun x => g (x+1) - g x)

theorem fwd_up (k : ℕ) (g : ℕ → ℤ) (m : ℕ) : fwd k g (m + 1) = fwd k g m + fwd (k + 1) g m := by
  rw [fwd_succ']; ring

theorem fwd_const (k : ℕ) (c : ℤ) (m : ℕ) : fwd (k + 1) (fun _ => c) m = 0 := by
  induction k generalizing m with
  | zero => show c - c = 0; ring
  | succ k ih => rw [fwd_succ', ih, ih]; ring

theorem fwd_mul (a : ℤ) (k : ℕ) : ∀ (h : ℕ → ℤ) (m : ℕ),
    fwd (k + 1) (fun x => ((x : ℤ) + a) * h x) m =
      ((m : ℤ) + a) * fwd (k + 1) h m + ((k : ℤ) + 1) * fwd k h (m + 1) := by
  induction k with
  | zero =>
    intro h m
    simp [fwd]
    ring
  | succ k ih =>
    intro h m
    rw [fwd_succ' (k+1), ih, ih, fwd_succ' (k+1), fwd_succ' k h (m+1)]
    push_cast
    ring

theorem s2_zero_of_lt (n : ℕ) : ∀ k : ℕ, n < k → stirling2 n k = 0 := by
  induction n with
  | zero => rintro (_|k) hk <;> first | omega | rfl
  | succ n ih =>
    rintro (_|k) hk
    · omega
    rw [stirling2, ih _ (by omega), ih _ (by omega)]
    simp

theorem s2_self (n : ℕ) : stirling2 n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (n + 1) * stirling2 n (n + 1) + stirling2 n n = 1
    rw [ih, s2_zero_of_lt n (n + 1) (by omega)]; simp

theorem s2_one (n : ℕ) : stirling2 (n + 1) 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stirling2, ih]; simp [stirling2]

/-- d n i : the i-th forward difference of the n-th diagonal at 0. -/
def d (n i : ℕ) : ℤ := fwd i (diag n) 0

theorem diag_step (n m : ℕ) : diag (n + 1) (m + 1) - diag (n + 1) m = ((m : ℤ) + 2) * diag n (m + 1) := by
  unfold diag
  rw [show m + 1 + (n + 1) = (m + n + 1) + 1 by omega, stirling2]
  rw [show m + (n + 1) = m + n + 1 by omega, show m + 1 + n = m + n + 1 by omega]
  push_cast; ring

theorem d_rec3 (n j : ℕ) :
    d (n + 1) (j + 2) = ((j : ℤ) + 3) * d n (j + 2) + 2 * ((j : ℤ) + 2) * d n (j + 1) + ((j : ℤ) + 1) * d n j := by
  unfold d
  rw [fwd, funext (diag_step n), fwd_mul, fwd_shift, fwd_shift, fwd_up j _ 1, fwd_up j _ 0, fwd_up (j + 1) _ 0]
  push_cast; ring

theorem d_rec2 (n : ℕ) : d (n + 1) 1 = 2 * d n 1 + 2 * d n 0 := by
  unfold d
  show diag (n + 1) (0 + 1) - diag (n + 1) 0 = _
  rw [diag_step]
  show ((0 : ℕ) + 2 : ℤ) * diag n 1 = 2 * (diag n (0 + 1) - diag n 0) + 2 * diag n 0
  push_cast; ring

theorem d_zero (n : ℕ) : d (n + 1) 0 = 1 := by
  show ((stirling2 (0 + (n + 1)) (0 + 1) : ℕ) : ℤ) = 1
  simp [s2_one]

theorem d_one_row (i : ℕ) : d 1 (i + 1) = 0 := by
  unfold d
  rw [show diag 1 = fun _ => (1 : ℤ) from funext fun m => by
    unfold diag; rw [s2_self]; rfl]
  exact fwd_const i 1 0

theorem d_vanish (n : ℕ) : ∀ i : ℕ, 2 * n + 1 ≤ i → d (n + 1) i = 0 := by
  induction n with
  | zero => intro i hi; obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩; exact d_one_row j
  | succ n ih =>
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    rw [d_rec3, ih j (by omega), ih (j + 1) (by omega), ih (j + 2) (by omega)]; ring


theorem T_eq (n k : ℕ) : T (n + 1) k = if k = 0 then 0 else d (n + 1) (k - 1) := by
  unfold T
  by_cases h0 : k = 0
  · simp [h0]
  · by_cases h1 : k ≤ 2 * (n + 1) - 1
    · rw [if_pos ⟨by omega, h1⟩, if_neg h0]; rfl
    · rw [if_neg (by omega), if_neg h0, d_vanish n (k - 1) (by omega)]

theorem T_zero (n : ℕ) : T (n + 1) 0 = 0 := by rw [T_eq]; simp

theorem T_out (n k : ℕ) (h : 2 * n + 2 ≤ k) : T (n + 1) k = 0 := by
  unfold T; rw [if_neg (by omega)]

theorem T_rec3 (n k : ℕ) : T (n + 2) (k + 3) = ((k : ℤ) + 3) * T (n + 1) (k + 3) +
    2 * ((k : ℤ) + 2) * T (n + 1) (k + 2) + ((k : ℤ) + 1) * T (n + 1) (k + 1) := by
  rw [T_eq (n + 1), T_eq n, T_eq n, T_eq n]
  simp only [show k + 3 ≠ 0 by omega, show k + 2 ≠ 0 by omega, show k + 1 ≠ 0 by omega, if_false]
  rw [show k + 3 - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, d_rec3]

theorem T_rec2 (n : ℕ) : T (n + 2) 2 = 2 * T (n + 1) 2 + 2 * T (n + 1) 1 := by
  rw [T_eq (n + 1), T_eq n, T_eq n]; simp only [show (2 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 0 by omega, if_false]
  exact d_rec2 (n + 1)

theorem T_rec1 (n : ℕ) : T (n + 2) 1 = T (n + 1) 1 := by
  rw [T_eq (n + 1), T_eq n]; simp only [show (1 : ℕ) ≠ 0 by omega, if_false, Nat.sub_self, d_zero]

theorem coeff_P (n k : ℕ) : (P n).coeff k = C (T (n + 1) k) * X ^ (2 * n + 1 - k) := by
  unfold P u z
  rw [finsetSum_coeff]
  have : ∀ j ∈ Finset.Icc 1 (2 * n + 1),
      ((T (n + 1) j : Polynomial (Polynomial ℤ)) * (C X : Polynomial (Polynomial ℤ)) ^ (2 * n + 1 - j) * X ^ j).coeff k =
        if k = j then C (T (n + 1) j) * X ^ (2 * n + 1 - j) else 0 := by
    intro j _
    rw [← C_eq_intCast, ← C_eq_intCast, ← C_pow, ← C_mul, coeff_C_mul_X_pow, Int.cast_id]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_Icc] at h
    by_cases h0 : k = 0
    · subst h0; rw [T_zero]; simp
    · rw [T_out n k (by omega)]; simp

theorem key (t : ℤ) (e e' : ℕ) (h : t = 0 ∨ e = e') :
    (C t : Polynomial ℤ) * X ^ e = C t * X ^ e' := by
  rcases h with h | h
  · subst h; simp
  · rw [h]


theorem R_eq (p : Polynomial (Polynomial ℤ)) : R p = C (X ^ 2) * (X ^ 1 * derivative p) +
    C (2 * X) * (X ^ 2 * derivative p) + X ^ 3 * derivative p := by
  unfold R u z; simp only [map_mul, map_pow, map_ofNat]; ring

theorem exp_fix (n k j : ℕ) (t : ℤ) (ht : 2 * n + 1 < k → t = 0)
    (e : ℕ) (he : k ≤ 2 * n + 1 → 2 * n + 1 - k + j = e) :
    (C t : Polynomial ℤ) * X ^ (2 * n + 1 - k) * X ^ j = C t * X ^ e := by
  rw [mul_assoc, ← pow_add]
  apply key
  by_cases h : k ≤ 2 * n + 1
  · right; exact he h
  · left; exact ht (by omega)

theorem step (n : ℕ) : R (P n) = P (n + 1) := by
  refine Polynomial.ext fun K => ?_
  rw [R_eq]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow_mul']
  rcases K with _ | _ | _ | k
  · simp [coeff_P, T_zero]
  · simp only [show (1 : ℕ) ≤ 0 + 1 by omega, show ¬ (2 : ℕ) ≤ 0 + 1 by omega,
      show ¬ (3 : ℕ) ≤ 0 + 1 by omega, if_true, if_false, coeff_derivative, coeff_P]
    rw [show 0 + 1 - 1 = 0 by omega, show 2 * (n + 1) + 1 - (0 + 1) = 2 * n + 1 + 1 by omega,
      show 2 * n + 1 - (0 + 1) = 2 * n by omega, T_rec1]
    push_cast; ring
  · simp only [show (1 : ℕ) ≤ 0 + 1 + 1 by omega, show (2 : ℕ) ≤ 0 + 1 + 1 by omega,
      show ¬ (3 : ℕ) ≤ 0 + 1 + 1 by omega, if_true, if_false, coeff_derivative, coeff_P]
    rw [show 0 + 1 + 1 - 1 = 1 by omega, show 0 + 1 + 1 - 2 = 0 by omega,
      show 2 * (n + 1) + 1 - (0 + 1 + 1) = 2 * n + 1 by omega, show 2 * n + 1 - (0 + 1) = 2 * n by omega,
      show 1 + 1 = 2 by omega]
    have e1 := exp_fix n 2 2 (T (n + 1) 2) (fun h => T_out n 2 (by omega)) (2 * n + 1) (by omega)
    have hrec : (C (T (n + 2) 2) : Polynomial ℤ) = 2 * C (T (n + 1) 2) + 2 * C (T (n + 1) 1) := by
      rw [T_rec2]; simp only [map_add, map_mul, map_ofNat]
    linear_combination (2 : Polynomial ℤ) * e1 - X ^ (2 * n + 1) * hrec
  · simp only [show (1 : ℕ) ≤ k + 1 + 1 + 1 by omega, show (2 : ℕ) ≤ k + 1 + 1 + 1 by omega,
      show (3 : ℕ) ≤ k + 1 + 1 + 1 by omega, if_true, coeff_derivative, coeff_P]
    rw [show k + 1 + 1 + 1 - 1 = k + 2 by omega, show k + 1 + 1 + 1 - 2 = k + 1 by omega,
      show k + 1 + 1 + 1 - 3 = k by omega,
      show 2 * (n + 1) + 1 - (k + 1 + 1 + 1) = 2 * n - k by omega,
      show 2 * n + 1 - (k + 1) = 2 * n - k by omega]
    have e1 := exp_fix n (k + 2 + 1) 2 (T (n + 1) (k + 2 + 1)) (fun h => T_out n _ (by omega)) (2 * n - k)
      (by omega)
    have e2 := exp_fix n (k + 1 + 1) 1 (T (n + 1) (k + 1 + 1)) (fun h => T_out n _ (by omega)) (2 * n - k)
      (by omega)
    have hrec : (C (T (n + 2) (k + 3)) : Polynomial ℤ) = ((k : Polynomial ℤ) + 3) * C (T (n + 1) (k + 3)) +
        2 * ((k : Polynomial ℤ) + 2) * C (T (n + 1) (k + 2)) + ((k : Polynomial ℤ) + 1) * C (T (n + 1) (k + 1)) := by
      rw [T_rec3]; simp only [map_add, map_mul, map_ofNat, map_natCast, map_one]
    simp only [pow_one] at e2
    rw [show 2 * n + 1 - (k + 2 + 1) = 2 * n - (k + 2) by omega] at e1
    rw [show 2 * n + 1 - (k + 1 + 1) = 2 * n - (k + 1) by omega] at e2
    push_cast
    linear_combination ((k : Polynomial ℤ) + 3) * e1 + 2 * ((k : Polynomial ℤ) + 2) * e2 - X ^ (2 * n - k) * hrec

theorem P_zero_eq : P 0 = z := by
  unfold P
  rw [show 2 * 0 + 1 = 1 by omega, Finset.Icc_self, Finset.sum_singleton]
  have h : T (0 + 1) 1 = 1 := by decide
  rw [h]; simp


/-! Part 2: tree families. -/

section trees
open Classical Finset

noncomputable def Fam (n : ℕ) : Finset (Finset (Finset ℕ)) :=
  (Icc 1 n).powerset.powerset.filter (IsTreeFamily n)

theorem mem_Fam {n : ℕ} {H : Finset (Finset ℕ)} : H ∈ Fam n ↔ IsTreeFamily n H := by
  unfold Fam; rw [mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨fun X hX => mem_powerset.2 (h.2.1 X hX).2, h⟩⟩

theorem treeCount_eq (n k : ℕ) : treeCount n k = ((Fam n).filter (fun H => H.card = k)).card := by
  unfold treeCount
  rw [← Set.ncard_coe_finset]
  congr 1; ext H; simp [mem_Fam]

def cmp (X Y : Finset ℕ) : Prop := X ⊆ Y ∨ Y ⊆ X ∨ Disjoint X Y

theorem cmp_comm {X Y : Finset ℕ} (h : cmp X Y) : cmp Y X := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

theorem cmp_single (a : ℕ) (Y : Finset ℕ) : cmp {a} Y := by
  by_cases h : a ∈ Y
  · exact Or.inl (singleton_subset_iff.2 h)
  · exact Or.inr (Or.inr (disjoint_singleton_left.2 h))

theorem Icc_succ (n : ℕ) : insert (n + 1) (Icc 1 n) = Icc 1 (n + 1) := by
  ext x; simp; omega

noncomputable def ins (a : ℕ) (D : Finset ℕ) (H : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  H.image (fun X => if D ⊆ X then insert a X else X)

noncomputable def build (a : ℕ) (H : Finset (Finset ℕ)) (D : Finset ℕ) (fa fd : Bool) :
    Finset (Finset ℕ) :=
  (ins a D H ∪ (if fd then {D} else ∅)) ∪ (if fa then {{a}} else ∅)

noncomputable def restr (a : ℕ) (G : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (G.image (fun X => X.erase a)).filter (fun X => X.Nonempty)

noncomputable def Dof (n : ℕ) (G : Finset (Finset ℕ)) : Finset ℕ :=
  (Icc 1 n).filter (fun i => ∀ X ∈ G, n + 1 ∈ X → X ≠ {n + 1} → i ∈ X)

theorem mem_build {a : ℕ} {H : Finset (Finset ℕ)} {D Y : Finset ℕ} {fa fd : Bool} :
    Y ∈ build a H D fa fd ↔
      (∃ X ∈ H, (D ⊆ X ∧ Y = insert a X) ∨ (¬ D ⊆ X ∧ Y = X)) ∨ (fd = true ∧ Y = D) ∨
        (fa = true ∧ Y = {a}) := by
  unfold build ins
  simp only [mem_union, mem_image]
  rw [or_assoc]
  apply or_congr _ (or_congr _ _)
  · constructor
    · rintro ⟨X, hX, rfl⟩
      refine ⟨X, hX, ?_⟩
      by_cases h : D ⊆ X
      · exact Or.inl ⟨h, by rw [if_pos h]⟩
      · exact Or.inr ⟨h, by rw [if_neg h]⟩
    · rintro ⟨X, hX, (⟨h, rfl⟩ | ⟨h, rfl⟩)⟩
      · exact ⟨X, hX, by rw [if_pos h]⟩
      · exact ⟨_, hX, by rw [if_neg h]⟩
  · cases fd <;> simp
  · cases fa <;> simp

section fwd
variable {n : ℕ} {H : Finset (Finset ℕ)} {D : Finset ℕ}

theorem notin_of_fam (hH : IsTreeFamily n H) {X : Finset ℕ} (hX : X ∈ H) : n + 1 ∉ X := by
  intro h; have := mem_Icc.1 ((hH.2.1 X hX).2 h); omega

theorem build_sub (hH : IsTreeFamily n H) (hD : D ∈ H) {fa fd : Bool} {Y : Finset ℕ}
    (hY : Y ∈ build (n + 1) H D fa fd) : Y.Nonempty ∧ Y ⊆ Icc 1 (n + 1) := by
  have hsub : Icc 1 n ⊆ Icc 1 (n + 1) := Icc_subset_Icc_right (by omega)
  have htop : n + 1 ∈ Icc 1 (n + 1) := mem_Icc.2 ⟨by omega, le_rfl⟩
  rcases mem_build.1 hY with ⟨X, hX, (⟨_, rfl⟩ | ⟨_, rfl⟩)⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨insert_nonempty _ _, insert_subset htop ((hH.2.1 X hX).2.trans hsub)⟩
  · exact ⟨(hH.2.1 _ hX).1, (hH.2.1 _ hX).2.trans hsub⟩
  · exact ⟨(hH.2.1 _ hD).1, (hH.2.1 _ hD).2.trans hsub⟩
  · exact ⟨singleton_nonempty _, singleton_subset_iff.2 htop⟩

/-- the shapes of members of `build` other than the singleton -/
theorem cmp_shapes (hH : IsTreeFamily n H) (hD : D ∈ H) {X1 X2 : Finset ℕ} (h1 : X1 ∈ H)
    (h2 : X2 ∈ H) :
    (D ⊆ X1 → D ⊆ X2 → cmp (insert (n + 1) X1) (insert (n + 1) X2)) ∧
    (D ⊆ X1 → ¬ D ⊆ X2 → cmp (insert (n + 1) X1) X2) ∧
    (¬ D ⊆ X1 → ¬ D ⊆ X2 → cmp X1 X2) ∧
    (D ⊆ X1 → cmp D (insert (n + 1) X1)) ∧
    (¬ D ⊆ X1 → cmp D X1) := by
  have hc := hH.2.2 X1 h1 X2 h2
  have hDn := (hH.2.1 D hD).1
  refine ⟨fun d1 d2 => ?_, fun d1 d2 => ?_, fun _ _ => hc, fun d1 => Or.inl (d1.trans (subset_insert _ _)),
    fun _ => hH.2.2 D hD X1 h1⟩
  · rcases hc with h | h | h
    · exact Or.inl (insert_subset_insert _ h)
    · exact Or.inr (Or.inl (insert_subset_insert _ h))
    · exfalso
      obtain ⟨x, hx⟩ := hDn
      exact disjoint_left.1 h (d1 hx) (d2 hx)
  · rcases hc with h | h | h
    · exact absurd (d1.trans h) d2
    · exact Or.inr (Or.inl (h.trans (subset_insert _ _)))
    · refine Or.inr (Or.inr ?_)
      rw [disjoint_insert_left]
      exact ⟨notin_of_fam hH h2, h⟩

theorem build_cmp (hH : IsTreeFamily n H) (hD : D ∈ H) {fa fd : Bool} {Y1 Y2 : Finset ℕ}
    (hY1 : Y1 ∈ build (n + 1) H D fa fd) (hY2 : Y2 ∈ build (n + 1) H D fa fd) : cmp Y1 Y2 := by
  rcases mem_build.1 hY1 with ⟨X1, hX1, (⟨d1, rfl⟩ | ⟨d1, rfl⟩)⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · rcases mem_build.1 hY2 with ⟨X2, hX2, (⟨d2, rfl⟩ | ⟨d2, rfl⟩)⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (cmp_shapes hH hD hX1 hX2).1 d1 d2
    · exact (cmp_shapes hH hD hX1 hX2).2.1 d1 d2
    · obtain ⟨_, _, _, s4, _⟩ := cmp_shapes hH hD hX1 hX1
      exact cmp_comm (s4 d1)
    · exact cmp_comm (cmp_single _ _)
  · rcases mem_build.1 hY2 with ⟨X2, hX2, (⟨d2, rfl⟩ | ⟨d2, rfl⟩)⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact cmp_comm ((cmp_shapes hH hD hX2 hX1).2.1 d2 d1)
    · exact (cmp_shapes hH hD hX1 hX2).2.2.1 d1 d2
    · obtain ⟨_, _, _, _, s5⟩ := cmp_shapes hH hD hX1 hX1
      exact cmp_comm (s5 d1)
    · exact cmp_comm (cmp_single _ _)
  · rcases mem_build.1 hY2 with ⟨X2, hX2, (⟨d2, rfl⟩ | ⟨d2, rfl⟩)⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · obtain ⟨_, _, _, s4, _⟩ := cmp_shapes hH hD hX2 hX2
      exact s4 d2
    · obtain ⟨_, _, _, _, s5⟩ := cmp_shapes hH hD hX2 hX2
      exact s5 d2
    · exact Or.inl subset_rfl
    · exact cmp_comm (cmp_single _ _)
  · exact cmp_single _ _

theorem build_fam (hH : IsTreeFamily n H) (hD : D ∈ H) (fa fd : Bool) :
    IsTreeFamily (n + 1) (build (n + 1) H D fa fd) := by
  refine ⟨?_, fun Y hY => build_sub hH hD hY, fun Y1 h1 Y2 h2 => build_cmp hH hD h1 h2⟩
  rw [mem_build, ← Icc_succ]
  exact Or.inl ⟨_, hH.1, Or.inl ⟨(hH.2.1 D hD).2, rfl⟩⟩

theorem single_notin (hH : IsTreeFamily n H) (hD : D ∈ H) (fd : Bool) :
    ({n + 1} : Finset ℕ) ∉ ins (n + 1) D H ∪ (if fd then {D} else ∅) := by
  have key : ∀ X ∈ H, X ≠ {n + 1} := by
    intro X hX h; exact notin_of_fam hH hX (h ▸ mem_singleton_self _)
  intro h
  have h' : ({n + 1} : Finset ℕ) ∈ build (n + 1) H D false fd := by
    unfold build; simpa using h
  rcases mem_build.1 h' with ⟨X, hX, (⟨_, hXe⟩ | ⟨_, hXe⟩)⟩ | ⟨_, hXe⟩ | ⟨h0, _⟩
  · obtain ⟨x, hx⟩ := (hH.2.1 X hX).1
    have : x ∈ ({n + 1} : Finset ℕ) := hXe ▸ mem_insert_of_mem hx
    rw [mem_singleton] at this; subst this; exact notin_of_fam hH hX hx
  · exact key X hX hXe.symm
  · exact key D hD hXe.symm
  · exact Bool.false_ne_true h0

theorem D_notin_ins (hH : IsTreeFamily n H) (hD : D ∈ H) : D ∉ ins (n + 1) D H := by
  intro h
  have h' : D ∈ build (n + 1) H D false false := by unfold build; simpa using h
  rcases mem_build.1 h' with ⟨X, hX, (⟨_, hXe⟩ | ⟨d, hXe⟩)⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
  · exact notin_of_fam hH hD (hXe ▸ mem_insert_self _ _)
  · exact d (hXe ▸ subset_rfl)
  · exact Bool.false_ne_true h0
  · exact Bool.false_ne_true h0

theorem card_ins (hH : IsTreeFamily n H) : (ins (n + 1) D H).card = H.card := by
  unfold ins
  apply card_image_of_injOn
  intro X hX Y hY hXY
  simp only at hXY
  have nX := notin_of_fam hH hX
  have nY := notin_of_fam hH hY
  by_cases h1 : D ⊆ X <;> by_cases h2 : D ⊆ Y <;> simp only [h1, h2, if_true, if_false] at hXY
  · rw [← erase_insert nX, hXY, erase_insert nY]
  · exact absurd (hXY ▸ mem_insert_self _ _) nY
  · exact absurd (hXY ▸ mem_insert_self _ _) nX
  · exact hXY

theorem card_build (hH : IsTreeFamily n H) (hD : D ∈ H) (fa fd : Bool) :
    (build (n + 1) H D fa fd).card = H.card + (fa.toNat + fd.toNat) := by
  have h1 := single_notin hH hD fd
  have h2 := D_notin_ins hH hD
  have h3 := card_ins (D := D) hH
  unfold build
  cases fa <;> cases fd <;> (try simp only [if_true, if_false, union_empty, union_singleton, Bool.false_eq_true] at h1) <;>
    simp only [if_true, if_false, union_empty, union_singleton, Bool.false_eq_true]
  · simp [h3]
  · rw [card_insert_of_notMem h2, h3]; simp
  · rw [card_insert_of_notMem h1, h3]; simp
  · rw [card_insert_of_notMem h1, card_insert_of_notMem h2, h3]; simp only [Bool.toNat_true]

end fwd

end trees

section trees2
open Classical Finset

section back
variable {n : ℕ} {H : Finset (Finset ℕ)} {D : Finset ℕ}

theorem restr_build (hH : IsTreeFamily n H) (hD : D ∈ H) (fa fd : Bool) :
    restr (n + 1) (build (n + 1) H D fa fd) = H := by
  ext Y
  unfold restr
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨Z, hZ, rfl⟩, hne⟩
    rcases mem_build.1 hZ with ⟨X, hX, (⟨_, rfl⟩ | ⟨_, rfl⟩)⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [erase_insert (notin_of_fam hH hX)]; exact hX
    · rw [erase_eq_of_notMem (notin_of_fam hH hX)]; exact hX
    · rw [erase_eq_of_notMem (notin_of_fam hH hD)]; exact hD
    · simp at hne
  · intro hY
    have nY := notin_of_fam hH hY
    refine ⟨?_, (hH.2.1 Y hY).1⟩
    by_cases h : D ⊆ Y
    · exact ⟨insert (n + 1) Y, mem_build.2 (Or.inl ⟨Y, hY, Or.inl ⟨h, rfl⟩⟩), erase_insert nY⟩
    · exact ⟨Y, mem_build.2 (Or.inl ⟨Y, hY, Or.inr ⟨h, rfl⟩⟩), erase_eq_of_notMem nY⟩

theorem Dof_build (hH : IsTreeFamily n H) (hD : D ∈ H) (fa fd : Bool) :
    Dof n (build (n + 1) H D fa fd) = D := by
  ext i
  unfold Dof
  rw [mem_filter]
  constructor
  · rintro ⟨hi, h⟩
    have hm : insert (n + 1) D ∈ build (n + 1) H D fa fd :=
      mem_build.2 (Or.inl ⟨D, hD, Or.inl ⟨subset_rfl, rfl⟩⟩)
    have hne : insert (n + 1) D ≠ {n + 1} := by
      intro he
      obtain ⟨x, hx⟩ := (hH.2.1 D hD).1
      have : x ∈ ({n + 1} : Finset ℕ) := he ▸ mem_insert_of_mem hx
      rw [mem_singleton] at this; subst this; exact notin_of_fam hH hD hx
    have := h _ hm (mem_insert_self _ _) hne
    rw [mem_insert] at this
    rcases this with h' | h'
    · have := mem_Icc.1 hi; omega
    · exact h'
  · intro hi
    refine ⟨(hH.2.1 D hD).2 hi, fun Z hZ ha hne => ?_⟩
    rcases mem_build.1 hZ with ⟨X, hX, (⟨d, rfl⟩ | ⟨_, rfl⟩)⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact mem_insert_of_mem (d hi)
    · exact absurd ha (notin_of_fam hH hX)
    · exact absurd ha (notin_of_fam hH hD)
    · exact absurd rfl hne

theorem single_mem_build (hH : IsTreeFamily n H) (hD : D ∈ H) (fa fd : Bool) :
    ({n + 1} : Finset ℕ) ∈ build (n + 1) H D fa fd ↔ fa = true := by
  constructor
  · intro h
    by_contra hfa
    have h1 := single_notin hH hD fd
    unfold build at h
    rw [if_neg hfa, union_empty] at h
    exact h1 h
  · intro h; exact mem_build.2 (Or.inr (Or.inr ⟨h, rfl⟩))

theorem D_mem_build (hH : IsTreeFamily n H) (hD : D ∈ H) (fa fd : Bool) :
    D ∈ build (n + 1) H D fa fd ↔ fd = true := by
  constructor
  · intro h
    rcases mem_build.1 h with ⟨X, hX, (⟨_, hXe⟩ | ⟨d, hXe⟩)⟩ | ⟨h0, _⟩ | ⟨_, hXe⟩
    · exact absurd (hXe ▸ mem_insert_self _ _) (notin_of_fam hH hD)
    · exact absurd (hXe ▸ subset_rfl) d
    · exact h0
    · exact absurd (hXe ▸ mem_singleton_self _) (notin_of_fam hH hD)
  · intro h; exact mem_build.2 (Or.inr (Or.inl ⟨h, rfl⟩))

end back

section inv
variable {n : ℕ} {G : Finset (Finset ℕ)}

/-- the smallest member containing n + 1, other than {n + 1} -/
theorem exists_M (hn : 1 ≤ n) (hG : IsTreeFamily (n + 1) G) :
    ∃ M ∈ G, n + 1 ∈ M ∧ M ≠ {n + 1} ∧ ∀ X ∈ G, n + 1 ∈ X → X ≠ {n + 1} → M ⊆ X := by
  set C := G.filter (fun X => n + 1 ∈ X ∧ X ≠ {n + 1}) with hC
  have hCne : C.Nonempty := by
    refine ⟨Icc 1 (n + 1), mem_filter.2 ⟨hG.1, mem_Icc.2 ⟨by omega, le_rfl⟩, ?_⟩⟩
    intro he
    have : 1 ∈ Icc 1 (n + 1) := mem_Icc.2 ⟨le_rfl, by omega⟩
    rw [he, mem_singleton] at this; omega
  obtain ⟨M, hM, hmin⟩ := exists_min_image C card hCne
  rw [mem_filter] at hM
  refine ⟨M, hM.1, hM.2.1, hM.2.2, fun X hX ha hne => ?_⟩
  rcases hG.2.2 M hM.1 X hX with h | h | h
  · exact h
  · have := hmin X (mem_filter.2 ⟨hX, ha, hne⟩)
    rw [eq_of_subset_of_card_le h this]
  · exact absurd (disjoint_left.1 h hM.2.1) (not_not.2 ha)

theorem Icc_erase (n : ℕ) : (Icc 1 (n + 1)).erase (n + 1) = Icc 1 n := by
  ext x; simp only [mem_erase, mem_Icc]; omega

theorem Dof_eq (hG : IsTreeFamily (n + 1) G) {M : Finset ℕ} (hM : M ∈ G) (hMa : n + 1 ∈ M)
    (hMne : M ≠ {n + 1})
    (hmin : ∀ X ∈ G, n + 1 ∈ X → X ≠ {n + 1} → M ⊆ X) : Dof n G = M.erase (n + 1) := by
  ext i
  unfold Dof
  rw [mem_filter, mem_erase]
  constructor
  · rintro ⟨hi, h⟩
    exact ⟨by have := mem_Icc.1 hi; omega, h M hM hMa hMne⟩
  · rintro ⟨hne, hiM⟩
    refine ⟨?_, fun X hX ha hX1 => hmin X hX ha hX1 hiM⟩
    have := mem_Icc.1 ((hG.2.1 M hM).2 hiM)
    exact mem_Icc.2 ⟨this.1, by omega⟩

theorem restr_fam (hn : 1 ≤ n) (hG : IsTreeFamily (n + 1) G) : IsTreeFamily n (restr (n + 1) G) := by
  unfold restr
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_filter, mem_image]
    exact ⟨⟨_, hG.1, Icc_erase n⟩, ⟨1, mem_Icc.2 ⟨le_rfl, hn⟩⟩⟩
  · intro X hX
    rw [mem_filter, mem_image] at hX
    obtain ⟨⟨Z, hZ, rfl⟩, hne⟩ := hX
    exact ⟨hne, Icc_erase n ▸ erase_subset_erase _ (hG.2.1 Z hZ).2⟩
  · intro X hX Y hY
    rw [mem_filter, mem_image] at hX hY
    obtain ⟨⟨Z1, hZ1, rfl⟩, _⟩ := hX
    obtain ⟨⟨Z2, hZ2, rfl⟩, _⟩ := hY
    rcases hG.2.2 Z1 hZ1 Z2 hZ2 with h | h | h
    · exact Or.inl (erase_subset_erase _ h)
    · exact Or.inr (Or.inl (erase_subset_erase _ h))
    · exact Or.inr (Or.inr (h.mono (erase_subset _ _) (erase_subset _ _)))

theorem inv_facts (hn : 1 ≤ n) (hG : IsTreeFamily (n + 1) G) :
    Dof n G ∈ restr (n + 1) G ∧
    build (n + 1) (restr (n + 1) G) (Dof n G) (decide ({n + 1} ∈ G)) (decide (Dof n G ∈ G)) = G := by
  obtain ⟨M, hM, hMa, hMne, hmin⟩ := exists_M hn hG
  rw [Dof_eq hG hM hMa hMne hmin]
  set D := M.erase (n + 1) with hDdef
  have hMD : insert (n + 1) D = M := insert_erase hMa
  have hDne : D.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    rw [he] at hMD
    exact hMne hMD.symm
  have F1 : ∀ Y ∈ G, n + 1 ∉ Y → D ⊆ Y → Y = D := by
    intro Y hY ha hDY
    rcases hG.2.2 Y hY M hM with h | h | h
    · have := erase_subset_erase (n + 1) h
      rw [erase_eq_of_notMem ha] at this
      exact Subset.antisymm this hDY
    · exact absurd (h hMa) ha
    · obtain ⟨x, hx⟩ := hDne
      exact absurd (mem_of_mem_erase hx) (disjoint_left.1 h (hDY hx))
  have hDr : D ∈ restr (n + 1) G := by
    unfold restr; rw [mem_filter, mem_image]; exact ⟨⟨M, hM, rfl⟩, hDne⟩
  refine ⟨hDr, ?_⟩
  ext Y
  rw [mem_build]
  constructor
  · rintro (⟨X, hX, hXY⟩ | ⟨h0, rfl⟩ | ⟨h0, rfl⟩)
    · unfold restr at hX
      rw [mem_filter, mem_image] at hX
      obtain ⟨⟨Z, hZ, rfl⟩, hXne⟩ := hX
      rcases hXY with ⟨d, rfl⟩ | ⟨d, rfl⟩
      · by_cases ha : n + 1 ∈ Z
        · rw [insert_erase ha]; exact hZ
        · rw [erase_eq_of_notMem ha] at d ⊢
          rw [F1 Z hZ ha d, hMD]; exact hM
      · by_cases ha : n + 1 ∈ Z
        · have hZ1 : Z ≠ {n + 1} := by
            intro he; rw [he, erase_singleton] at hXne; exact not_nonempty_empty hXne
          exact absurd (erase_subset_erase _ (hmin Z hZ ha hZ1)) d
        · rw [erase_eq_of_notMem ha]; exact hZ
    · exact of_decide_eq_true h0
    · exact of_decide_eq_true h0
  · intro hY
    by_cases ha : n + 1 ∈ Y
    · by_cases h1 : Y = {n + 1}
      · subst h1; exact Or.inr (Or.inr ⟨decide_eq_true hY, rfl⟩)
      · have hMY := hmin Y hY ha h1
        have hDX : D ⊆ Y.erase (n + 1) := erase_subset_erase _ hMY
        refine Or.inl ⟨Y.erase (n + 1), ?_, Or.inl ⟨hDX, (insert_erase ha).symm⟩⟩
        unfold restr; rw [mem_filter, mem_image]
        exact ⟨⟨Y, hY, rfl⟩, hDne.mono hDX⟩
    · have hYr : Y ∈ restr (n + 1) G := by
        unfold restr; rw [mem_filter, mem_image]
        exact ⟨⟨Y, hY, erase_eq_of_notMem ha⟩, (hG.2.1 Y hY).1⟩
      by_cases hDY : D ⊆ Y
      · have := F1 Y hY ha hDY
        subst this
        exact Or.inr (Or.inl ⟨decide_eq_true hY, rfl⟩)
      · exact Or.inl ⟨Y, hYr, Or.inr ⟨hDY, rfl⟩⟩

end inv

end trees2

section count
open Classical Finset

variable {n : ℕ}

noncomputable def Dom (n k : ℕ) : Finset (Σ _ : Bool × Bool, Σ _ : Finset (Finset ℕ), Finset ℕ) :=
  (univ : Finset (Bool × Bool)).sigma (fun f =>
    ((Fam n).filter (fun H => H.card + (f.1.toNat + f.2.toNat) = k)).sigma (fun H => H))

theorem count_succ (hn : 1 ≤ n) (k : ℕ) : treeCount (n + 1) k = (Dom n k).card := by
  rw [treeCount_eq]; symm
  apply card_nbij' (fun x => build (n + 1) x.2.1 x.2.2 x.1.1 x.1.2)
    (fun G => ⟨(decide ({n + 1} ∈ G), decide (Dof n G ∈ G)), restr (n + 1) G, Dof n G⟩)
  · rintro ⟨⟨fa, fd⟩, H, D⟩ hx
    rw [mem_coe] at hx ⊢
    simp only [Dom, mem_sigma, mem_univ, true_and, mem_filter, mem_Fam] at hx
    rw [mem_filter, mem_Fam]
    exact ⟨build_fam hx.1.1 hx.2 fa fd, by rw [card_build hx.1.1 hx.2]; exact hx.1.2⟩
  · intro G hG
    rw [mem_coe, mem_filter, mem_Fam] at hG
    rw [mem_coe]
    have hR := restr_fam hn hG.1
    obtain ⟨hD, hb⟩ := inv_facts hn hG.1
    simp only [Dom, mem_sigma, mem_univ, true_and, mem_filter, mem_Fam]
    refine ⟨⟨hR, ?_⟩, hD⟩
    have := card_build hR hD (decide ({n + 1} ∈ G)) (decide (Dof n G ∈ G))
    rw [hb, hG.2] at this
    exact this.symm
  · rintro ⟨⟨fa, fd⟩, H, D⟩ hx
    rw [mem_coe] at hx
    simp only [Dom, mem_sigma, mem_univ, true_and, mem_filter, mem_Fam] at hx
    have hH := hx.1.1
    have hD := hx.2
    simp only
    have e1 : decide (({n + 1} : Finset ℕ) ∈ build (n + 1) H D fa fd) = fa := by
      have := single_mem_build hH hD fa fd
      cases fa <;> simpa using this
    have e2 : decide (D ∈ build (n + 1) H D fa fd) = fd := by
      have := D_mem_build hH hD fa fd
      cases fd <;> simpa using this
    rw [restr_build hH hD, Dof_build hH hD, e1, e2]
  · intro G hG
    rw [mem_coe, mem_filter, mem_Fam] at hG
    exact (inv_facts hn hG.1).2

theorem wsum (n c k : ℕ) :
    ∑ H ∈ (Fam n).filter (fun H => H.card + c = k), H.card = (k - c) * treeCount n (k - c) := by
  rw [treeCount_eq]
  by_cases h : c ≤ k
  · have : (Fam n).filter (fun H => H.card + c = k) = (Fam n).filter (fun H => H.card = k - c) :=
      filter_congr (fun H _ => by omega)
    rw [this, sum_const_nat (fun H hH => (mem_filter.1 hH).2), mul_comm]
  · have : (Fam n).filter (fun H => H.card + c = k) = ∅ :=
      filter_eq_empty_iff.2 (fun H _ => by omega)
    rw [this, sum_empty, show k - c = 0 by omega, zero_mul]

theorem count_rec (hn : 1 ≤ n) (k : ℕ) :
    treeCount (n + 1) k = k * treeCount n k + (k - 1) * treeCount n (k - 1) +
      (k - 1) * treeCount n (k - 1) + (k - 2) * treeCount n (k - 2) := by
  rw [count_succ hn, Dom, card_sigma]
  simp only [card_sigma]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.toNat_true, Bool.toNat_false, wsum]
  rw [show k - (1 + 1) = k - 2 by omega, show k - (0 + 0) = k by omega,
    show k - (1 + 0) = k - 1 by omega, show k - (0 + 1) = k - 1 by omega]
  ring

theorem Fam_one : Fam 1 = {{{1}}} := by
  ext H
  rw [mem_Fam, mem_singleton]
  constructor
  · rintro ⟨h1, h2, _⟩
    ext X
    rw [mem_singleton]
    constructor
    · intro hX
      obtain ⟨hne, hsub⟩ := h2 X hX
      rw [Icc_self] at hsub
      exact (subset_singleton_iff.1 hsub).resolve_left hne.ne_empty
    · rintro rfl; simpa using h1
  · rintro rfl
    refine ⟨by simp, ?_, ?_⟩
    · intro X hX; rw [mem_singleton] at hX; subst hX; simp
    · intro X hX Y hY; rw [mem_singleton] at hX hY; subst hX; subst hY; exact Or.inl subset_rfl

theorem count_one (k : ℕ) : treeCount 1 k = if k = 1 then 1 else 0 := by
  rw [treeCount_eq, Fam_one]
  by_cases h : k = 1
  · subst h; rw [if_pos rfl, filter_singleton, if_pos (by simp), card_singleton]
  · rw [if_neg h, filter_singleton, if_neg (by simpa [eq_comm] using h), card_empty]

end count

/-! Part 3: the tree counts equal T, and the original name's formula. -/

theorem count_eq_T (m k : ℕ) : (treeCount (m + 1) k : ℤ) = T (m + 1) k := by
  induction m generalizing k with
  | zero =>
    rw [count_one]
    unfold T
    by_cases h : k = 1
    · subst h; decide
    · rw [if_neg h, if_neg (by omega)]; rfl
  | succ m ih =>
    rw [count_rec (by omega)]
    rcases k with _ | _ | _ | k
    · simp only [zero_mul, Nat.zero_sub, add_zero, Nat.cast_zero]
      exact (T_zero (m + 1)).symm
    · simp only [zero_mul, add_zero, show 0 + 1 - 2 = 0 by omega,
        zero_add, one_mul]
      rw [ih, T_rec1]
    · simp only [show 0 + 1 + 1 - 1 = 1 by omega, show 0 + 1 + 1 - 2 = 0 by omega, zero_mul, add_zero]
      push_cast
      rw [ih, ih, T_rec2]; ring
    · simp only [show k + 1 + 1 + 1 - 1 = k + 2 by omega, show k + 1 + 1 + 1 - 2 = k + 1 by omega]
      push_cast
      rw [ih, ih, ih, T_rec3]; ring

theorem fwd_iter (k : ℕ) : ∀ (g : ℕ → ℤ) (m : ℕ), fwd k g m = (fwdDiff 1)^[k] g m := by
  induction k with
  | zero => intro g m; rfl
  | succ k ih => intro g m; rw [Function.iterate_succ_apply]; exact ih _ m

theorem newton (g : ℕ → ℤ) (m : ℕ) :
    g m = ∑ j ∈ Finset.range (m + 1), (m.choose j : ℤ) * fwd j g 0 := by
  have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) g m 0
  rw [smul_eq_mul, mul_one, zero_add] at h
  rw [h]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [fwd_iter, nsmul_eq_mul]

theorem stirling_part (p m : ℕ) :
    (stirling2 (m + 1 + (p + 1) - 1) (m + 1) : ℤ) =
      ∑ k ∈ Finset.Icc 1 (2 * (p + 1) - 1),
        (treeCount (p + 1) k : ℤ) * (Nat.choose (m + 1 - 1) (k - 1) : ℤ) := by
  have h1 : (stirling2 (m + 1 + (p + 1) - 1) (m + 1) : ℤ) = diag (p + 1) m := by
    unfold diag; rw [show m + 1 + (p + 1) - 1 = m + (p + 1) by omega]
  rw [h1, newton (diag (p + 1)) m, show m + 1 - 1 = m by omega,
    show 2 * (p + 1) - 1 = 2 * p + 1 by omega]
  simp only [count_eq_T]
  have h2 : ∑ k ∈ Finset.Icc 1 (2 * p + 1), T (p + 1) k * (m.choose (k - 1) : ℤ) =
      ∑ j ∈ Finset.range (2 * p + 1), (m.choose j : ℤ) * d (p + 1) j := by
    rw [show Finset.Icc 1 (2 * p + 1) = Finset.Ico 1 (2 * p + 2) by ext x; simp; omega,
      Finset.sum_Ico_eq_sum_range, show 2 * p + 2 - 1 = 2 * p + 1 by omega]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [T_eq, if_neg (by omega), show 1 + j - 1 = j by omega, mul_comm]
  rw [h2]
  have e1 : ∑ j ∈ Finset.range (m + 1), (m.choose j : ℤ) * fwd j (diag (p + 1)) 0 =
      ∑ j ∈ Finset.range (m + 2 * p + 2), (m.choose j : ℤ) * d (p + 1) j := by
    apply Finset.sum_subset
    · intro x; simp only [Finset.mem_range]; omega
    · intro x _ hx
      simp only [Finset.mem_range] at hx
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have e2 : ∑ j ∈ Finset.range (2 * p + 1), (m.choose j : ℤ) * d (p + 1) j =
      ∑ j ∈ Finset.range (m + 2 * p + 2), (m.choose j : ℤ) * d (p + 1) j := by
    apply Finset.sum_subset
    · intro x; simp only [Finset.mem_range]; omega
    · intro x _ hx
      simp only [Finset.mem_range] at hx
      rw [d_vanish p x (by omega)]; simp
  rw [e1, e2]

end OMA.P_oeis_a094262_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a094262_c2.main :=
  ⟨⟨OMA.P_oeis_a094262_c2.P_zero_eq, OMA.P_oeis_a094262_c2.step⟩,
    fun n k hn => by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact OMA.P_oeis_a094262_c2.count_eq_T m k,
    fun n N hn hN => by
      obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      exact OMA.P_oeis_a094262_c2.stirling_part p m⟩
