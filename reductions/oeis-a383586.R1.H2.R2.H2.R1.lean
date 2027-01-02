import OMAReductions.R_oeis_a383586_R1_H2_R2

/-!
# Four vessels, the high-depth tails

For a fixed sum S the diameter is the maximum, over the states of that sum,
of the minimum number of pours required to empty a vessel.

For each S in [1181,2876] a witness state resists seven moves. For each S in
[2877,6880] a witness resists eight. A separate construction covers every
S ≥ 215164 at depth ten. The remaining two bounds are on finite intervals.

A move on an unordered pair x,y sends it, up to permutation, to twice its
minimum and the absolute difference. Store one state per 16-bit field in
four integers. A marker at position 15 protects subtraction. Subtracting
the marker shifted down by 15 from itself selects the lower bits of all
fields with the marker set. This permits testing the six choices for every
state at once, even when the comparisons go in different directions.
-/
namespace OMA.R_oeis_a383586_R1_H2_R2_H2_R1
open OMA.S_oeis_a383586

def H1 : Prop := ∀ S : ℕ, 6880 < S → S ≤ 17496 → ¬ diameterAtMost S 9

def H2 : Prop := ∀ S : ℕ, 17496 < S → S < 215164 → ¬ diameterAtMost S 10

lemma perm_ce (d : ℕ) (a : State) (e : Equiv.Perm (Fin 4)) :
    canEmptyWithin d a → canEmptyWithin d (a ∘ e) := by
  have hz {a : State} (e : Equiv.Perm (Fin 4)) : hasZero a → hasZero (a ∘ e) := by
    rintro ⟨i, hi⟩; exact ⟨e.symm i, by simpa using hi⟩
  induction d generalizing a with
  | zero => exact hz e
  | succ d ih =>
    rintro (h | ⟨b, ⟨i, j, hij, hle, rfl⟩, hb⟩)
    · exact Or.inl (hz e h)
    · refine Or.inr ⟨_, ⟨e.symm i, e.symm j, fun h => hij (e.symm.injective h), by simpa using hle, rfl⟩, ?_⟩
      convert ih _ hb using 1
      ext k
      by_cases hkj : k = e.symm j
      · subst k; simp
      · have hne_j : e k ≠ j := fun h => hkj (by simpa using congrArg e.symm h)
        rw [Function.update_of_ne hkj, Function.comp_apply, Function.comp_apply, Function.update_of_ne hne_j]
        by_cases hki : k = e.symm i
        · subst k; simp
        · have hne_i : e k ≠ i := fun h => hki (by simpa using congrArg e.symm h)
          rw [Function.update_of_ne hki, Function.comp_apply, Function.update_of_ne hne_i]

lemma one_move_iff (a : State) : canEmptyWithin 1 a ↔
    hasZero a ∨ ∃ i j : Fin 4, i ≠ j ∧ a i = a j := by
  constructor
  · rintro (hz | ⟨b, ⟨i,j,hij,hle,rfl⟩, k, hk⟩)
    · exact Or.inl hz
    · by_cases hkj : k = j
      · subst k; simp only [Function.update_self] at hk; exact Or.inr ⟨i,j,hij,by omega⟩
      · rw [Function.update_of_ne hkj] at hk
        by_cases hki : k = i
        · subst k; simp only [Function.update_self] at hk; exact Or.inl ⟨i,by omega⟩
        · exact Or.inl ⟨k,by simpa only [Function.update_of_ne hki] using hk⟩
  · rintro (hz | ⟨i,j,hij,heq⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨_,⟨i,j,hij,heq.le,rfl⟩,j,by simp [heq]⟩

lemma canEmptyWithin_mono {d e : ℕ} {a : State} (hde : d ≤ e) (h : canEmptyWithin d a) :
    canEmptyWithin e a := by
  induction d generalizing e a with
  | zero =>
    cases e with
    | zero => exact h
    | succ e => exact Or.inl h
  | succ d ih =>
    cases e with
    | zero => omega
    | succ e =>
      rcases h with hz | ⟨b, hp, hb⟩
      · exact Or.inl hz
      · exact Or.inr ⟨b, hp, ih (by omega) hb⟩

lemma not_hasDiameter_of_not_diamAtMost {S d e : ℕ} (h : ¬ diameterAtMost S d) (hed : e ≤ d) :
    ¬ hasDiameter S e := by
  intro hd
  apply h
  intro a ha
  exact canEmptyWithin_mono hed (hd.1 a ha)

lemma not_can2_of {a : State}
    (hpos : ∀ i : Fin 4, 0 < a i)
    (hne : ∀ i j : Fin 4, i ≠ j → a i ≠ a j)
    (h2 : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → a i < a k → 2 * a i ≠ a j)
    (h3 : ∀ i j : Fin 4, i ≠ j → 3 * a i ≠ a j)
    (hsum : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → a i + a j ≠ a k) :
    ¬ canEmptyWithin 2 a := by
  rintro (⟨i, hi⟩ | ⟨b, ⟨i, j, hij, hle, rfl⟩, hb⟩)
  · exact (hpos i).ne' hi
  · rw [one_move_iff] at hb
    rcases hb with ⟨k, hk⟩ | ⟨u, v, huv, heq⟩
    · by_cases hkj : k = j
      · subst k; simp at hk; exact hne i j hij (by omega)
      · rw [Function.update_of_ne hkj] at hk
        by_cases hki : k = i
        · subst k; simp at hk; exact (hpos i).ne' (by omega)
        · rw [Function.update_of_ne hki] at hk; exact (hpos k).ne' hk
    · by_cases hui : u = i
      · subst u
        by_cases hvj : v = j
        · subst v; rw [Function.update_self, Function.update_of_ne hij, Function.update_self] at heq
          exact h3 i j hij (by omega)
        · rw [Function.update_of_ne hij, Function.update_self, Function.update_of_ne hvj,
              Function.update_of_ne huv.symm] at heq
          exact h2 i v j huv hij hvj (lt_of_le_of_ne hle (hne i j hij)) heq
      · by_cases huj : u = j
        · subst u
          by_cases hvi : v = i
          · subst v; rw [Function.update_self, Function.update_of_ne hij, Function.update_self] at heq
            exact h3 i j hij (by omega)
          · rw [Function.update_self, Function.update_of_ne (Ne.symm huv),
                Function.update_of_ne hvi] at heq
            exact hsum i v j (Ne.symm hvi) hij (Ne.symm huv) (by omega)
        · by_cases hvj : v = j
          · subst v; rw [Function.update_of_ne huj, Function.update_of_ne hui, Function.update_self] at heq
            exact hsum i u j (Ne.symm hui) hij huj (by omega)
          · by_cases hvi : v = i
            · subst v; rw [Function.update_of_ne huj, Function.update_of_ne hui,
                           Function.update_of_ne hij, Function.update_self] at heq
              exact h2 i u j (Ne.symm hui) hij huj (lt_of_le_of_ne hle (hne i j hij)) heq.symm
            · rw [Function.update_of_ne huj, Function.update_of_ne hui,
                  Function.update_of_ne hvj, Function.update_of_ne hvi] at heq
              exact hne u v huv heq

lemma perm_swap23 {d : ℕ} {x y A B : ℕ} :
    canEmptyWithin d ![x, y, A, B] ↔ canEmptyWithin d ![x, y, B, A] := by
  constructor
  · intro h
    have := perm_ce d ![x, y, A, B] (Equiv.swap 2 3) h
    convert this using 1; ext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  · intro h
    have := perm_ce d ![x, y, B, A] (Equiv.swap 2 3) h
    convert this using 1; ext i; fin_cases i <;> simp [Equiv.swap_apply_def]


set_option maxHeartbeats 9000000 in
set_option maxRecDepth 20000 in
lemma far10_pair (S : ℕ) (hS : 215164 ≤ S) : ¬ diameterAtMost S 10 := by
  let can2_2v (x y : ℕ) : Bool :=
    let a := min x y
    let b := max x y
    (a == 0) || (a == b) || (2 * a == b) || (3 * a == b)

  let dfs2 : ℕ → ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun x y => !(can2_2v x y))
      (fun _ rec x y =>
        let a := min x y
        let b := max x y
        !(can2_2v a b) && rec (2*a) (b-a) && rec (2*a) b && rec a (2*b))
  have ds0 (x y : ℕ) : dfs2 0 x y = !(can2_2v x y) := rfl
  have ds1 (k x y : ℕ) : dfs2 (k+1) x y =
      (let a := min x y
       let b := max x y
       !(can2_2v a b) && dfs2 k (2*a) (b-a) && dfs2 k (2*a) b && dfs2 k a (2*b)) := rfl
  have dfs2_comm (k x y : ℕ) : dfs2 k x y = dfs2 k y x := by
    cases k <;> simp [ds0, ds1, can2_2v, Nat.min_comm, Nat.max_comm]

  have not_can2_of_pair {x y A B : ℕ}
      (h2v : can2_2v x y = false)
      (hxA : 3 * x < A) (hyA : 3 * y < A)
      (hxyA : x + y < A)
      (hAB_gap : x < B - A ∧ y < B - A)
      (hAB_lt : A < B)
      (hB3A : B < 3 * A) :
      ¬ canEmptyWithin 2 ![x, y, A, B] := by
    have h2v' : ¬ (min x y = 0 ∨ min x y = max x y ∨ 2 * min x y = max x y ∨ 3 * min x y = max x y) := by
      simp only [can2_2v, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h2v
      omega
    have hx0 : 0 < x := by omega
    have hy0 : 0 < y := by omega
    have hxy : x ≠ y := by omega
    have h2xy : 2 * x ≠ y := by omega
    have h2yx : 2 * y ≠ x := by omega
    have h3xy : 3 * x ≠ y := by omega
    have h3yx : 3 * y ≠ x := by omega
    apply not_can2_of
    · intro i; fin_cases i <;> simp <;> omega
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
    · intro i j k hij hik hjk hlt; fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp at hij hik hjk hlt ⊢ <;> omega
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
    · intro i j k hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp at hij hik hjk ⊢ <;> omega

  have dfs2_mono (k : ℕ) : ∀ x y, dfs2 (k + 1) x y = true → dfs2 k x y = true := by
    induction k with
    | zero =>
      intro x y h
      simp only [ds0, ds1, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      have h0 := h.1.1.1
      unfold can2_2v at h0 ⊢
      rw [show min (min x y) (max x y) = min x y by omega,
          show max (min x y) (max x y) = max x y by omega] at h0
      exact h0
    | succ k ih =>
      intro x y h
      simp only [ds1 (k+1), Bool.and_eq_true] at h
      simp only [ds1 k, Bool.and_eq_true]
      exact ⟨⟨⟨h.1.1.1, ih _ _ h.1.1.2⟩, ih _ _ h.1.2⟩, ih _ _ h.2⟩

  have pair_step_exact (k : ℕ) : ∀ (x y A B t E U : ℕ),
      dfs2 k x y = true →
      x ≤ U → y ≤ U →
      t - E ≤ A → A ≤ t + E →
      2 * t - E ≤ B → B ≤ 2 * t + E →
      E ≤ U →
      4 * (2 ^ k * U) < t →
      ¬ canEmptyWithin (k + 2) ![x, y, A, B] := by
    induction k with
    | zero =>
      intro x y A B t E U hdfs hxU hyU hAl hAh hBl hBh hEU ht
      simp only [pow_zero, one_mul] at ht
      simp only [ds0, ds1, Bool.not_eq_true'] at hdfs
      apply not_can2_of_pair hdfs <;> omega
    | succ k ih =>
      intro x y A B t E U hdfs hxU hyU hAl hAh hBl hBh hEU ht
      have ht_step : 4 * (2 ^ k * (2 * U)) < t := by
        have : 2 ^ (k + 1) * U = 2 ^ k * (2 * U) := by rw [pow_succ]; ring
        omega
      have h1pow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have hUt : 4 * U < t := by nlinarith
      simp only [ds0, ds1, Bool.and_eq_true, Bool.not_eq_true'] at hdfs
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hdfs
      have h0' : ¬ (min x y = 0 ∨ min x y = max x y ∨ 2 * min x y = max x y ∨ 3 * min x y = max x y) := by
        simp only [can2_2v, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h0; omega
      rintro (⟨i, hi⟩ | ⟨b, ⟨i, j, hij, hle, rfl⟩, hb⟩)
      · fin_cases i <;> simp at hi <;> omega
      · fin_cases i <;> fin_cases j <;> first | contradiction | skip
        ·
          change x ≤ y at hle
          change canEmptyWithin (k + 2) (Function.update (Function.update ![x, y, A, B] 0 (2 * x)) 1 (y - x)) at hb
          have hne_eq : (![2 * x, y - x, A, B] : State) =
              Function.update (Function.update ![x, y, A, B] 0 (2 * x)) 1 (y - x) := by
            ext m; fin_cases m <;> rfl
          rw [← hne_eq] at hb
          have hd' : dfs2 k (2 * x) (y - x) = true := by simpa [min_eq_left hle, max_eq_right hle] using h1
          exact ih (2 * x) (y - x) A B t (2 * U) (2 * U) hd' (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (le_refl _) ht_step hb
        ·
          change canEmptyWithin (k + 2) (Function.update (Function.update ![x, y, A, B] 0 (2 * x)) 2 (A - x)) at hb
          have hne_eq : (![2 * x, y, A - x, B] : State) =
              Function.update (Function.update ![x, y, A, B] 0 (2 * x)) 2 (A - x) := by
            ext m; fin_cases m <;> rfl
          rw [← hne_eq] at hb
          have hd' : dfs2 k (2 * x) y = true := by
            by_cases hxy : x ≤ y
            · simpa [min_eq_left hxy, max_eq_right hxy] using h2
            · rw [dfs2_comm]; simpa [min_eq_right (le_of_not_ge hxy), max_eq_left (le_of_not_ge hxy)] using h3
          exact ih (2 * x) y (A - x) B t (2 * U) (2 * U) hd' (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (le_refl _) ht_step hb
        ·
          change canEmptyWithin (k + 2) (Function.update (Function.update ![x, y, A, B] 0 (2 * x)) 3 (B - x)) at hb
          have hne_eq : (![2 * x, y, A, B - x] : State) =
              Function.update (Function.update ![x, y, A, B] 0 (2 * x)) 3 (B - x) := by
            ext m; fin_cases m <;> rfl
          rw [← hne_eq] at hb
          have hd' : dfs2 k (2 * x) y = true := by
            by_cases hxy : x ≤ y
            · simpa [min_eq_left hxy, max_eq_right hxy] using h2
            · rw [dfs2_comm]; simpa [min_eq_right (le_of_not_ge hxy), max_eq_left (le_of_not_ge hxy)] using h3
          exact ih (2 * x) y A (B - x) t (2 * U) (2 * U) hd' (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (le_refl _) ht_step hb
        ·
          change y ≤ x at hle
          change canEmptyWithin (k + 2) (Function.update (Function.update ![x, y, A, B] 1 (2 * y)) 0 (x - y)) at hb
          have hne_eq : (![x - y, 2 * y, A, B] : State) =
              Function.update (Function.update ![x, y, A, B] 1 (2 * y)) 0 (x - y) := by
            ext m; fin_cases m <;> rfl
          rw [← hne_eq] at hb
          have hd' : dfs2 k (x - y) (2 * y) = true := by
            rw [dfs2_comm]; simpa [min_eq_right hle, max_eq_left hle] using h1
          exact ih (x - y) (2 * y) A B t (2 * U) (2 * U) hd' (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (le_refl _) ht_step hb
        ·
          change canEmptyWithin (k + 2) (Function.update (Function.update ![x, y, A, B] 1 (2 * y)) 2 (A - y)) at hb
          have hne_eq : (![x, 2 * y, A - y, B] : State) =
              Function.update (Function.update ![x, y, A, B] 1 (2 * y)) 2 (A - y) := by
            ext m; fin_cases m <;> rfl
          rw [← hne_eq] at hb
          have hd' : dfs2 k x (2 * y) = true := by
            by_cases hxy : x ≤ y
            · simpa [min_eq_left hxy, max_eq_right hxy] using h3
            · rw [dfs2_comm]; simpa [min_eq_right (le_of_not_ge hxy), max_eq_left (le_of_not_ge hxy)] using h2
          exact ih x (2 * y) (A - y) B t (2 * U) (2 * U) hd' (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (le_refl _) ht_step hb
        ·
          change canEmptyWithin (k + 2) (Function.update (Function.update ![x, y, A, B] 1 (2 * y)) 3 (B - y)) at hb
          have hne_eq : (![x, 2 * y, A, B - y] : State) =
              Function.update (Function.update ![x, y, A, B] 1 (2 * y)) 3 (B - y) := by
            ext m; fin_cases m <;> rfl
          rw [← hne_eq] at hb
          have hd' : dfs2 k x (2 * y) = true := by
            by_cases hxy : x ≤ y
            · simpa [min_eq_left hxy, max_eq_right hxy] using h3
            · rw [dfs2_comm]; simpa [min_eq_right (le_of_not_ge hxy), max_eq_left (le_of_not_ge hxy)] using h2
          exact ih x (2 * y) A (B - y) t (2 * U) (2 * U) hd' (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (le_refl _) ht_step hb
        ·
          change A ≤ x at hle; omega
        ·
          change A ≤ y at hle; omega
        ·
          change canEmptyWithin (k + 2) (Function.update (Function.update ![x, y, A, B] 2 (2 * A)) 3 (B - A)) at hb
          have hne_eq : (![x, y, 2 * A, B - A] : State) =
              Function.update (Function.update ![x, y, A, B] 2 (2 * A)) 3 (B - A) := by
            ext m; fin_cases m <;> rfl
          rw [← hne_eq, perm_swap23] at hb
          have hd_self : dfs2 k x y = true := by
            have h' : dfs2 (k + 1) x y = true := by
              simp only [ds0, ds1, Bool.and_eq_true, Bool.not_eq_true']
              exact ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
            exact dfs2_mono k x y h'
          exact ih x y (B - A) (2 * A) t (2 * U) (2 * U) hd_self (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (le_refl _) ht_step hb
        ·
          change B ≤ x at hle; omega
        ·
          change B ≤ y at hle; omega
        ·
          change B ≤ A at hle; omega

  have dfs2_51_70 : dfs2 8 51 70 = true := by unfold dfs2 can2_2v; decide +kernel
  intro hall
  let q := (S - 121) / 3
  let r := (S - 121) % 3
  have hr : r ≤ 2 := by omega
  have hsum : total ![51, 70, q, 2 * q + r] = S := by
    simp [total, Fin.sum_univ_four]; omega
  have hq : 4 * (2 ^ 8 * 70) < q := by omega
  have hfail := pair_step_exact 8 51 70 q (2 * q + r) q 2 70 dfs2_51_70
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hq
  exact hfail (hall _ hsum)

set_option maxHeartbeats 3200000 in
lemma all_moves {a b c d t : ℕ}
    (ab : ¬ canEmptyWithin t ![2 * min a b, a+b-2 * min a b, c, d])
    (ac : ¬ canEmptyWithin t ![2 * min a c, b, a+c-2 * min a c, d])
    (ad : ¬ canEmptyWithin t ![2 * min a d, b, c, a+d-2 * min a d])
    (bc : ¬ canEmptyWithin t ![a, 2 * min b c, b+c-2 * min b c, d])
    (bd : ¬ canEmptyWithin t ![a, 2 * min b d, c, b+d-2 * min b d])
    (cd : ¬ canEmptyWithin t ![a, b, 2 * min c d, c+d-2 * min c d]) :
    ¬ canEmptyWithin (t+1) ![a,b,c,d] := by
  intro h
  let A : State := ![a,b,c,d]
  have next : ∃ i j : Fin 4, i ≠ j ∧ A i ≤ A j ∧
      canEmptyWithin t (Function.update (Function.update A i (2*A i)) j (A j-A i)) := by
    rcases h with ⟨i,hi⟩|⟨B,⟨i,j,hij,le,rfl⟩,hb⟩
    · obtain ⟨j,hj⟩ : ∃ j : Fin 4, i ≠ j := by fin_cases i <;> decide
      change A i = 0 at hi
      have zero : hasZero (Function.update (Function.update A i (2*A i)) j (A j-A i)) := by
        exact ⟨i,by rw [Function.update_of_ne hj,Function.update_self,hi,mul_zero]⟩
      refine ⟨i,j,hj,by omega,?_⟩
      cases t with
      | zero => exact zero
      | succ _ => exact Or.inl zero
    · exact ⟨i,j,hij,le,hb⟩
  obtain ⟨i,j,hij,le,hb⟩ := next
  fin_cases i <;> fin_cases j <;> try exact hij rfl
  · change a ≤ b at le
    apply ab
    rw [min_eq_left le,show a+b-2 * a = b-a by omega]
    convert hb using 1
    funext l
    fin_cases l <;> rfl
  · change a ≤ c at le
    apply ac
    rw [min_eq_left le,show a+c-2 * a = c-a by omega]
    convert hb using 1
    funext l
    fin_cases l <;> rfl
  · change a ≤ d at le
    apply ad
    rw [min_eq_left le,show a+d-2 * a = d-a by omega]
    convert hb using 1
    funext l
    fin_cases l <;> rfl
  · change b ≤ a at le
    apply ab
    rw [min_eq_right le,show a+b-2 * b = a-b by omega]
    convert perm_ce t _ (Equiv.swap 1 0) hb using 1
    funext l
    fin_cases l <;> rfl
  · change b ≤ c at le
    apply bc
    rw [min_eq_left le,show b+c-2 * b = c-b by omega]
    convert hb using 1
    funext l
    fin_cases l <;> rfl
  · change b ≤ d at le
    apply bd
    rw [min_eq_left le,show b+d-2 * b = d-b by omega]
    convert hb using 1
    funext l
    fin_cases l <;> rfl
  · change c ≤ a at le
    apply ac
    rw [min_eq_right le,show a+c-2 * c = a-c by omega]
    convert perm_ce t _ (Equiv.swap 2 0) hb using 1
    funext l
    fin_cases l <;> rfl
  · change c ≤ b at le
    apply bc
    rw [min_eq_right le,show b+c-2 * c = b-c by omega]
    convert perm_ce t _ (Equiv.swap 2 1) hb using 1
    funext l
    fin_cases l <;> rfl
  · change c ≤ d at le
    apply cd
    rw [min_eq_left le,show c+d-2 * c = d-c by omega]
    convert hb using 1
    funext l
    fin_cases l <;> rfl
  · change d ≤ a at le
    apply ad
    rw [min_eq_right le,show a+d-2 * d = a-d by omega]
    convert perm_ce t _ (Equiv.swap 3 0) hb using 1
    funext l
    fin_cases l <;> rfl
  · change d ≤ b at le
    apply bd
    rw [min_eq_right le,show b+d-2 * d = b-d by omega]
    convert perm_ce t _ (Equiv.swap 3 1) hb using 1
    funext l
    fin_cases l <;> rfl
  · change d ≤ c at le
    apply cd
    rw [min_eq_right le,show c+d-2 * d = c-d by omega]
    convert perm_ce t _ (Equiv.swap 3 2) hb using 1
    funext l
    fin_cases l <;> rfl

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 24000 in
theorem range7 (S : ℕ) (h : 1181 ≤ S) (h' : S < 2877) :
    ¬ diameterAtMost S 7 := by
  let avoid (H x y : ℕ) : Bool := Nat.beq (Nat.land (Nat.land (H+x-y) (H+y-x)) H) 0
  let twice (H x y : ℕ) : ℕ :=
    let z := H+y-x
    let k := Nat.land z H
    let l := Nat.land z (k - (k >>> 15))
    2 * (y - l)
  let safe (H : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
    (fun a b c d =>    avoid H a 0 && avoid H b 0 && avoid H c 0 && avoid H d 0 &&
      avoid H a b && avoid H a c && avoid H a d &&
      avoid H b c && avoid H b d && avoid H c d)
    (fun _ rec a b c d =>
      let ab := twice H a b
      let ac := twice H a c
      let ad := twice H a d
      let bc := twice H b c
      let bd := twice H b d
      let cd := twice H c d
      rec ab (a+b-ab) c d &&
      rec ac b (a+c-ac) d &&
      rec ad b c (a+d-ad) &&
      rec a bc (b+c-bc) d &&
      rec a bd c (b+d-bd) &&
      rec a b cd (c+d-cd))

  have safe0 (H a b c d : ℕ) : safe H 0 a b c d =
      (avoid H a 0 && avoid H b 0 && avoid H c 0 && avoid H d 0 &&
      avoid H a b && avoid H a c && avoid H a d &&
      avoid H b c && avoid H b d && avoid H c d) := rfl
  have safeS (H n a b c d : ℕ) : safe H (n+1) a b c d = (
      let ab := twice H a b
      let ac := twice H a c
      let ad := twice H a d
      let bc := twice H b c
      let bd := twice H b d
      let cd := twice H c d
      safe H n ab (a+b-ab) c d &&
      safe H n ac b (a+c-ac) d &&
      safe H n ad b c (a+d-ad) &&
      safe H n a bc (b+c-bc) d &&
      safe H n a bd c (b+d-bd) &&
      safe H n a b cd (c+d-cd)) := rfl
  let enc : ℕ → (ℕ → ℕ) → ℕ :=
    Nat.rec (motive := fun _ => (ℕ → ℕ) → ℕ) (fun _ => 0)
      (fun _ rec f => f 0 + 65536 * rec (fun i => f (i+1)))
  have enc_succ (n : ℕ) (f : ℕ → ℕ) :
      enc (n+1) f = f 0 + 65536 * enc n (fun i => f (i+1)) := rfl
  have enc_null (f : ℕ → ℕ) : enc 0 f = 0 := rfl
  let high (n : ℕ) := enc n (fun _ => 32768)



  have enc_eq {n : ℕ} {f g : ℕ → ℕ} (e : ∀ i < n, f i = g i) : enc n f = enc n g := by
    induction n generalizing f g with
    | zero => rfl
    | succ n ih =>
      rw [enc_succ,enc_succ,e 0 (by omega),ih (g:=fun i => g (i+1)) (fun i hi => e (i+1) (by omega))]

  have enc_add (n : ℕ) (f g : ℕ → ℕ) :
      enc n f + enc n g = enc n (fun i => f i + g i) := by
    induction n generalizing f g with
    | zero => rfl
    | succ n ih =>
      change (f 0 + 65536 * enc n (fun i => f (i+1))) + (g 0 + 65536 * enc n (fun i => g (i+1))) =
        f 0 + g 0 + 65536 * enc n (fun i => f (i+1) + g (i+1))
      rw [←ih]
      omega

  have enc_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, g i ≤ f i) :
      enc n f - enc n g = enc n (fun i => f i - g i) := by
    have e : enc n f = enc n (fun i => f i - g i) + enc n g := by
      rw [enc_add]
      exact enc_eq (fun i hi => (Nat.sub_add_cancel (h i hi)).symm)
    rw [e,Nat.add_sub_cancel]

  have enc_mul (n k : ℕ) (f : ℕ → ℕ) : k * enc n f = enc n (fun i => k*f i) := by
    induction n generalizing f with
    | zero => simp [enc_null]
    | succ n ih =>
      change k * (f 0 + 65536 * enc n (fun i => f (i+1))) = k*f 0 + 65536 * enc n (fun i => k*f (i+1))
      rw [←ih]
      ring

  have enc_zero (n : ℕ) : enc n (fun _ => 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => change 0 + 65536 * enc n (fun _ => 0) = 0; rw [ih]

  have enc_vanish {n : ℕ} {f : ℕ → ℕ} (e : enc n f = 0) : ∀ i < n, f i = 0 := by
    induction n generalizing f with
    | zero => intro i hi; omega
    | succ n ih =>
      rw [enc_succ] at e
      rintro (_|i) hi
      · omega
      · exact ih (f:=fun i => f (i+1)) (by omega) i (by omega)

  have split_land {x y : ℕ} (a : x < 65536) (b : y < 65536) (u v : ℕ) :
      (x+65536*u) &&& (y+65536*v) = (x &&& y) + 65536 * (u &&& v) := by
    let z := (x+65536*u) &&& (y+65536*v)
    have low : z % 65536 = (x &&& y) := by
      change _ % 2^16 = _
      unfold z
      rw [Nat.and_mod_two_pow]
      norm_num
      rw [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b]
    have hi : z / 65536 = (u &&& v) := by
      have d (r : ℕ) : (z >>> r) = (((x+65536*u) >>> r) &&& ((y+65536*v) >>> r)) := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [z,Nat.testBit_shiftRight,Nat.testBit_land]
      have h := d 16
      simp only [Nat.shiftRight_eq_div_pow,show 2^16 = (65536 : ℕ) from rfl, Nat.add_mul_div_left _ _ (by decide : 0 < 65536),
        Nat.div_eq_of_lt a,Nat.div_eq_of_lt b,zero_add] at h
      exact h
    change z = _
    rw [←low,←hi,add_comm]
    exact (Nat.div_add_mod z 65536).symm

  have enc_and {n : ℕ} {f g : ℕ → ℕ} (a : ∀ i < n, f i < 65536) (b : ∀ i < n, g i < 65536) :
      (enc n f &&& enc n g) = enc n (fun i => f i &&& g i) := by
    induction n generalizing f g with
    | zero => simp [enc_null]
    | succ n ih =>
      change ((f 0 + 65536 * enc n (fun i => f (i+1))) &&& (g 0 + 65536 * enc n (fun i => g (i+1)))) =
        (f 0 &&& g 0) + 65536 * enc n (fun i => f (i+1) &&& g (i+1))
      rw [split_land (a 0 (by omega)) (b 0 (by omega)),
        ih (fun i hi => a (i+1) (by omega)) (fun i hi => b (i+1) (by omega))]

  have high_bit {x : ℕ} (a : x < 65536) :
      (x &&& 32768) = if 32768 ≤ x then 32768 else 0 := by
    change (x &&& 2^15) = _
    rw [Nat.and_two_pow]
    split
    · have h : x.testBit 15 = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h : x / 2^15 = 1 := by norm_num; omega
        rw [h]; decide
      rw [h]; rfl
    · rw [Nat.testBit_lt_two_pow (by norm_num; omega : x < 2^15)]
      rfl
  have guarded {n : ℕ} {f g : ℕ → ℕ} (a : ∀ i < n, f i < 32768) (b : ∀ i < n, g i < 32768) :
      high n + enc n f - enc n g = enc n (fun i => 32768 + f i - g i) := by
    unfold high
    rw [enc_add,enc_sub]
    exact fun i hi => by have := b i hi; omega

  have unequal {n : ℕ} {f g : ℕ → ℕ} (a : ∀ i < n, f i < 32768) (b : ∀ i < n, g i < 32768)
      (test : avoid (high n) (enc n f) (enc n g) = true) :
      ∀ i < n, f i ≠ g i := by
    have e : (((high n + enc n f - enc n g) &&& (high n + enc n g - enc n f)) &&& high n) = 0 :=
      Nat.eq_of_beq_eq_true test
    have v : ∀ i < n, 32768 + f i - g i < 65536 := fun i hi => by have := a i hi; omega
    have w : ∀ i < n, 32768 + g i - f i < 65536 := fun i hi => by have := b i hi; omega
    rw [guarded a b,guarded b a,enc_and v w] at e
    unfold high at e
    rw [enc_and (fun i hi => Nat.lt_of_le_of_lt Nat.and_le_left (v i hi)) (fun _ _ => by decide)] at e
    intro i hi eq
    have h := enc_vanish e i hi
    rw [eq,Nat.add_sub_cancel] at h
    exact (by decide : (32768 &&& 32768 &&& 32768 : ℕ) ≠ 0) h

  have scale_mark (n : ℕ) (u : ℕ → ℕ) :
      enc n (fun i => 32768*u i) >>> 15 = enc n u := by
    rw [←enc_mul,Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel_left _ (by decide : 0 < 32768)

  have twice_eq {n : ℕ} {f g : ℕ → ℕ} (a : ∀ i < n, f i < 32768) (b : ∀ i < n, g i < 32768) :
      twice (high n) (enc n f) (enc n g) = enc n (fun i => 2 * min (f i) (g i)) := by
    let z := fun i => 32768 + g i - f i
    let u := fun i => if f i ≤ g i then (1:ℕ) else 0
    have v : ∀ i < n, z i < 65536 := fun i hi => by have := b i hi; unfold z; omega
    have mask : (enc n z &&& high n) = enc n (fun i => 32768 * u i) := by
      unfold high
      rw [enc_and v (fun _ _ => by decide)]
      apply enc_eq
      intro i hi
      rw [high_bit (v i hi)]
      unfold z u
      split <;> split <;> omega
    have diff : enc n (fun i => 32768 * u i) - enc n u = enc n (fun i => 32767 * u i) := by
      rw [enc_sub (fun i _ => by omega : ∀ i < n, u i ≤ 32768*u i)]
      exact enc_eq (fun i hi => by omega)
    have cut : (enc n z &&& enc n (fun i => 32767*u i)) = enc n (fun i => g i - f i) := by
      have hu : ∀ i < n, 32767*u i < 65536 := by
        intro i _
        unfold u
        split <;> decide
      rw [enc_and v hu]
      apply enc_eq
      intro i hi
      have := a i hi
      have := b i hi
      unfold z u
      split
      · simp only [mul_one]
        rw [show (32767:ℕ) = 2^15-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        norm_num
        omega
      · simp
        omega
    unfold twice
    simp only [guarded b a]
    change 2 * (enc n g - (enc n z &&& ((enc n z &&& high n) - ((enc n z &&& high n) >>> 15)))) = _
    rw [mask,scale_mark,diff,cut,enc_sub (fun _ _ => Nat.sub_le _ _),enc_mul]
    exact enc_eq (fun i hi => by omega)

  have step_sum {n : ℕ} {f g : ℕ → ℕ} (a : ∀ i < n, f i < 32768) (b : ∀ i < n, g i < 32768) :
      enc n f + enc n g - twice (high n) (enc n f) (enc n g) =
        enc n (fun i => f i + g i - 2*min (f i) (g i)) := by
    rw [twice_eq a b,enc_add,enc_sub]
    intro i _
    omega


  have sound {n : ℕ} {A B C D : ℕ → ℕ} (size : ∀ i < n, A i + B i + C i + D i < 32768)
      (k : ℕ) (h : safe (high n) k (enc n A) (enc n B) (enc n C) (enc n D) = true) :
      ∀ i < n, ¬ canEmptyWithin (k+1) ![A i,B i,C i,D i] := by
    induction k generalizing A B C D with
    | zero =>
      rw [safe0] at h
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,ab⟩,ac⟩,ad⟩,bc⟩,bd⟩,cd⟩
      intro i hi fail
      have hz : ∀ j < n, (fun _ : ℕ => (0:ℕ)) j < 32768 := by intros; exact (by decide : (0:ℕ) < 32768)
      have hA : ∀ j < n, A j < 32768 := fun j hj => by have := size j hj; omega
      have hB : ∀ j < n, B j < 32768 := fun j hj => by have := size j hj; omega
      have hC : ∀ j < n, C j < 32768 := fun j hj => by have := size j hj; omega
      have hD : ∀ j < n, D j < 32768 := fun j hj => by have := size j hj; omega
      have na := unequal hA hz (by rw [enc_zero]; exact a) i hi
      have nb := unequal hB hz (by rw [enc_zero]; exact b) i hi
      have nc := unequal hC hz (by rw [enc_zero]; exact c) i hi
      have nd := unequal hD hz (by rw [enc_zero]; exact d) i hi
      have nab := unequal hA hB ab i hi
      have nac := unequal hA hC ac i hi
      have nad := unequal hA hD ad i hi
      have nbc := unequal hB hC bc i hi
      have nbd := unequal hB hD bd i hi
      have ncd := unequal hC hD cd i hi
      rcases (one_move_iff _).mp fail with ⟨j,hj⟩|⟨j,l,jl,eq⟩
      · fin_cases j <;> first | exact na hj | exact nb hj | exact nc hj | exact nd hj
      · fin_cases j <;> fin_cases l <;> first
        | exact jl rfl
        | exact nab eq | exact nac eq | exact nad eq | exact nbc eq | exact nbd eq | exact ncd eq
        | exact nab eq.symm | exact nac eq.symm | exact nad eq.symm | exact nbc eq.symm | exact nbd eq.symm | exact ncd eq.symm
    | succ k ih =>
      rw [safeS] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨ab,ac⟩,ad⟩,bc⟩,bd⟩,cd⟩ := h
      have hA : ∀ j < n, A j < 32768 := fun j hj => by have := size j hj; omega
      have hB : ∀ j < n, B j < 32768 := fun j hj => by have := size j hj; omega
      have hC : ∀ j < n, C j < 32768 := fun j hj => by have := size j hj; omega
      have hD : ∀ j < n, D j < 32768 := fun j hj => by have := size j hj; omega
      intro i hi
      apply all_moves
      · rw [step_sum hA hB, twice_eq hA hB] at ab
        exact ih (fun j hj => by have := size j hj; omega) ab i hi
      · rw [step_sum hA hC, twice_eq hA hC] at ac
        exact ih (fun j hj => by have := size j hj; omega) ac i hi
      · rw [step_sum hA hD, twice_eq hA hD] at ad
        exact ih (fun j hj => by have := size j hj; omega) ad i hi
      · rw [step_sum hB hC, twice_eq hB hC] at bc
        exact ih (fun j hj => by have := size j hj; omega) bc i hi
      · rw [step_sum hB hD, twice_eq hB hD] at bd
        exact ih (fun j hj => by have := size j hj; omega) bd i hi
      · rw [step_sum hC hD, twice_eq hC hD] at cd
        exact ih (fun j hj => by have := size j hj; omega) cd i hi

  let word (x i : ℕ) := (x >>> (16*i)) % 65536

  have words (n x : ℕ) (h : x >>> (16*n) = 0) : enc n (word x) = x := by
    induction n generalizing x with
    | zero =>
      have : x = 0 := by simpa using h
      rw [this]
      rfl
    | succ n ih =>
      have next : (fun i => word x (i+1)) = word (x >>> 16) := by
        funext i
        unfold word
        rw [show 16*(i+1) = 16+16*i by omega,Nat.shiftRight_add]
      rw [show 16*(n+1) = 16+16*n by omega,Nat.shiftRight_add] at h
      change word x 0 + 65536 * enc n (fun i => word x (i+1)) = x
      rw [next,ih _ h]
      simp only [word,mul_zero,Nat.shiftRight_eq_div_pow,pow_zero,Nat.div_one]
      rw [add_comm]
      exact Nat.div_add_mod x 65536
  let totals (lo n a b c d : ℕ) : Bool :=
    (a >>> (16*n) == 0) && (b >>> (16*n) == 0) &&
    (c >>> (16*n) == 0) && (d >>> (16*n) == 0) &&
    (List.range n).all fun i => word a i + word b i + word c i + word d i == lo+i

  have verifies {lo n a b c d k H : ℕ} (hH : H = high n) (limit : lo+n ≤ 32768)
      (ht : totals lo n a b c d = true)
      (hc : safe H k a b c d = true)
      {S : ℕ} (hs : lo ≤ S) (he : S < lo+n) : ¬ diameterAtMost S (k+1) := by
    simp only [totals,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ht
    obtain ⟨⟨⟨⟨ha,hb⟩,hd⟩,hf⟩,ht⟩ := ht
    have bound : ∀ i < n, word a i + word b i + word c i + word d i < 32768 :=
      fun i hi => by rw [ht i hi]; omega
    subst H
    have cond : safe (high n) k (enc n (word a)) (enc n (word b))
        (enc n (word c)) (enc n (word d)) = true := by rw [words n a ha,words n b hb,words n c hd,words n d hf]; exact hc
    intro hall
    have h : S-lo < n := by omega
    apply sound bound k cond (S-lo) h
    apply hall
    simp only [total,Fin.sum_univ_four]
    change word a (S-lo) + word b (S-lo) + word c (S-lo) + word d (S-lo) = S
    rw [ht (S-lo) h]
    omega
  have fork {H n a b c d : ℕ}
      (hab : safe H n (twice H a b) (a+b-twice H a b) c d = true)
      (hac : safe H n (twice H a c) b (a+c-twice H a c) d = true)
      (had : safe H n (twice H a d) b c (a+d-twice H a d) = true)
      (hbc : safe H n a (twice H b c) (b+c-twice H b c) d = true)
      (hbd : safe H n a (twice H b d) c (b+d-twice H b d) = true)
      (hcd : safe H n a b (twice H c d) (c+d-twice H c d) = true)
      : safe H (n+1) a b c d = true := by
    rw [safeS]
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨hab,hac⟩,had⟩,hbc⟩,hbd⟩,hcd⟩

  exact verifies (lo:=1181) (n:=1696) (k:=6) (a:=0x10001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010002000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010007000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000300010001000100010001000100010001000100010001000100010001000100020001000100010001000100010001000300010001000100050001000100010001000100010001000d0001000300010001000100010001) (b:=0x800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008100800080008000810080008100800082008000800080008000800081008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800081008000810081008100800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008200800080008000820080008000800080008000800080008000800081008000860080008100810081008000810080008100810080008000810080008000800085008000800080008000800080008000800080008000800080008000800080008400810082008100820081008100800082008000810080008100800080008000830080008100800081008000800080008100800080008000800080008000800082008000800080008000800080008000800080008000800080008000800080008100800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008100800080008000800080008100800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008100800080008000800080008000800081008000800080008000800080008000800080008000800080008000810080008100800080008000810080008000800081008000810080008100800080008000810080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000810080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800081008000810080008000800080008000800080008000800081008000810080008000800080008100800080008000800083008000800080008000800080008000800080008000800080008000800080008300800080008100810080008000800082008000800080008200800081008000820080008300800082008000800080008100800080008000810080008000800081008000800080008100800080008000800080008000800083008000810080008100800081008000810080008000800081008000800080008100800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008400800080008000860080008000820081008000800080008100800080008000800080008300800082008000840080008100800084008000840080008400810083008000830080008000800080008000810080008000810081008000820080008200800082008000810082008200810081008000810081008200800081008100810082008000800081008000810080008000800080008000800080008000800083008000800080008100800089008000810080008c0080008000800087008100850081008600810086008100890080008600800086008000850080008700840085008000a600810084008000840081008900800085008000840080009400850089008000840080008300870086008300830083008400820081008300830083008a00830089008100820081009100820081008100890084008100810081008500810081008000810081008000910082009100810081008100800081009100840091008200b50082008f0082008f0082008300800093008100b50082008e008d008e0083008f0081008f0082008d0080008e0083008d0080008c0082008c008100810081008c0081008d0080009b0083008b0083008b008100830080008b0081008c008a009a0081008b0081008b008a008a008a00810081008b0081008a0080008d0081008900890089008300880088008a008000880088008b008700880086008d0088009c00970087008700ab008900b70088009700860089008100aa008600af0086008900860089008900850085009400840083009300b8008600a7008400ad008700970092008200860085008300830083008300830091008300a6008100bb0083008300830083008300a400830082008200d700810083008000bb00a000a8008f0083009400bd009200a3009100a7008000d3008000a30081009e0080014e00900081008000a7008d00a1008f00ad008e00a00080009c00a0009f008000bd009e008d00a10092009e009f00a1008b008e00ef00a300b9008b0095008d00cd009c0095008b00b6008e009c008e00a7009b00f6008b009800980088008d0095009d00a7009a00cd009a009a00a600e3008a009a00a60102008900ca00a90059008b00f1008b00c7008a009100c800e3009a00c6008a0089009700c70098008f009900f40097004b00a6009b008f008f00a200ec0088) (c:=0x12201a30122012201220122012201220122012201b1012201b00122012401220122012401240122012201220122012201b0014801da01a301b101a301b1012201b101b001b0012201b0012201220122014801480148014801b0012401b001220148014801240124012401220124012201b10124012401220124012201220124012401220122012201220124012201220124012201220124012201220122012201220122012201220124012201220122012201240122012201220122012401240124012201a301480122014801480122012201220122012401b0012201b00124012401a301240122012401220124012401220122012201b60122012201220122012201220122012201220122012201220122012201220122012201220124012201220122012201a3012201240122012201220122012201a3012201220122012201b001a301220122012201220122014801a3012401da01a301df01b001df01b001b601df01b601b601df012401b601220124012401a301a3012401240124012401240122012401240124012201480122012201a301240124012401a301220122012401480124012201220122012401220124012401a301220122012201480122012201220122012201220122012201480122012201a301240124012201240124012201220148012201df01df01da012401b601b601da012201da012401b6012401b601b101da01da01b60124012401240228012201b101220124012401220124012201220122012201b00148014801220122012201b001b101b0012201b001220122012201b001b001b0014801b0014801b001b001b601b6032a01b101b1012401b001240124012401b60148014801b001b6012401b6012201da014801b1012201b10122012201220148014801b001b001b60122014801b10148012401b101da01a3014801b001df0124012401b0014801480148014801220148012201a3014801220148012201220122012201220122014801240124012401240124012401240148014801480148014801b0021a012401da021a01b6012202980124021902920296014802160148021401480214021402140148014801df01480122014801480211014801480148014801480122014801480122012201ef029601ef01b101b0014801b0014801b00148014801da0148026001b101b601b001b601df02af01b001df01b001df01b001df0148033801b602af01b602ae01ef014801a301da014801a3014801b101b001a301da01a30124014801240124012401a3014801a30148014801b001b10122014801240148012402100122014801a301a301480148014801480148014801480148012201a30122031801240124012401a301a302a101b001a301b101b101b001b601b001b0029801b601b601b6021d01b601b602aa0216033001220310012403900219032b021402600124012401480265021e01df012201f3021d014b021101d701ef021d014801df01df0255039801ef01ef02b7026001b101b00360014801ef014801480148032301df01df01da0251025102aa025101b601b601b601ef01ef01b60124012401da01220148012401a30122012201220148012201da012401a3012201480124014801240124012401b001240122012401220122014801480124012401220122012201240122012202510124012201220122012202a501a3012401240124012201220122012401b101240122023901b101220122023901b0029d01da023901b6029a01b60239021e01b601b6029901b10228022801240124012401a3012201220122012401220122012201220124012401a30148021e01df02b70148021d01df02b701df02b701de0343026001b101b001df01df01df02c701da01b101da01da02ab02ae033201df01da01b601df01df023001da023001b001b001240230023601b001b1021a01b601b601220122014801b001b001b1012401240122012201b001480122012401220216014801b001a301a3014801b101b001240124012401b002a0012401220122012201480124012401220122012201220124012401480122014801480210021a01a3012401220122012201a3021a021e021e01df01df0216021d021902970219029601b60216021902990124029401240297021402130124024201a3012201a3026a012401a30122012201220239021c014801480338021c01320299023d01d1023b0236033002340265023b01da036002550236023901b1022b023401b601b10260023001b6021c01b001b601b0022801b0022801b001b00154012301a8014b01660125014b012402270122012401240123012401220122012b0122012501a3014b01480124012401220122012401220124012201a30122012a0122021c01a3014801480148012201b0012201a30122021001a3021101b0021a01220122021b01220122021c012402210124021e0122014801220124012402940148021901a302950124021301240148021302160122021601480211012201480122014801240148012201480124024801240122012202c60122012201220123023902c101a3012201220122012201220221023e012201240122023402200122021a0148021901480122023d0122023d01ef01480148014801480148012401ef012402930211012301b6012401240124012202100234012201240236012202b0012202af01a303210228029f012201220211016301df0163026001df01480123012401df0211024f0148012302100122012202a40122012201df024201df023d012202200122023c01df0124014801240124022001df01240124012401240124012401220236012201220124021a0122012201220234012201220122021402380122023602c1012201240122012202360221023402340122012402aa021d0230021902aa021d023001ef01df01220230012202a7029f01df0122021d012202a20148022802a501df01da01df014801df0148029e021601480148014801480124012402140124012401240124012401240122014801220124012201220122012401220148022101240122012401ef0122012201df021401240124012201df012201df01df021a024a01da023d0122023d014801480124023c012401df012401220124023d012201480124012201220122012201240236012401240124012402430122023b0122023c0124021101240148021001b6021001630243023c0124023e012201b60122023d0122023001220245012201b60122023801b0023701b0023401b1023601b60122012201a3012401db021d021e0214012201b1021e0122021d01b1021c01b001d201b0021b01b001f70219012b0216022e01ef021a021301d301da021901da01d101b6021901b1021401b00260021102a901b001ef01b60213012401ef01b1012701240227012402a30210022301240125022801240124012501240228024301230122021e01cd021e0122021e0122012201a301240122021c0122012201df012201cd014801b6021901cd0219014801ac02190216014801b70216021601b6014b02130214014801f301b1021301b101b60148024d01b001a801b001dd01220247012201db012201db012401da012301ad01b601ad01220243012201a301a301a301a301a3012201a301b601b601b1012a01da012a01b601e301a801e201d301f3023d01f301f301a801b101d101d101d1023601cd0234021b01a301cf01a301b101a301a301b001cd01cd01da01da00d501b101b101b00122012201ff026001a301b101ff01b0012201b0017501c901df0124012e01250172012401f901a3017201a3012e01a3016f01a301f7012b012b022101880122012b0220012b021700f1021e016f0239012b0216021a01ea00f102340128021a016901e701ef012a0169012a0128016601d30127016901270138012700f1012501660124021301660125012400f101d601230122012201e3016301230122012301630124017301df0207016301220122012201de020401db020701d5011f01e2020301e2018d01d701db01da01d901de012301df0203020b018a00d501fd01d3017501d5018701da01ff01d2018701b601ff01d701fd01d301d301d30184025501f701b00171021e01f700d501f901cf00d501cd020301cf01f201f7016f024d01f1021801f1014e017e014e0125012501ef012401ee01a301c7012301fa0163016301ab01d201f701f7023901ed01f5016101f701f601f7013e0160015d016701e701f30197015b01c101e5015601e7015b01a3017f01e701bd0172015d0172015b015b01e301eb016001ea01e301da01ca015a011101eb01b801e10151017601df01b701d901e6016401e601e701e2015701e2018b01e301af00d501d600d500d500d5018501d701d701d7015601de01d101df0101017d017f016d01cf014801ae01470183020001a901d7015701d7016b01cb017901d701a80146014b01cd01a60167016b014101a50141016a01480179017d017b014801a30166013f01a5013e0163010101a3014b013f019f0170019f00f5019f013e014d0162019f013a019e013f0161013f019d01610145013f017001700142013f0197019701a5015c0169015c016f019701950137016f01750194015b0117019301940138014f01370143013701930148018f016201420136017f015601410155018d018b018d01670141018b01a0018d018d018a01750131) (d:=0x9990917099709960995099409930992099109900900098e08ff098c0989098a0989098609850986098509840983098208f3095a08c708fd08ee08fb08ec097a08ea08ea08e9097608e7097409730972094b094a0949094808df096a08dd096a0943094209650964096309640961096208d2095e095d095e095b095c095b095809570958095709560955095209530952094f0950094f094c094d094c094b094a094909480947094609430944094309420941093e093f093e093d093c093909380937093808b609100935090e090d093209310930092f092c089f092c089d0928092708a709250926092309240921092009210920091f088a091d091c091b091a0919091809170916091509140913091209110910090f090e090d090c0909090a090909080907088509050902090309020901090008ff087d08fd08fc08fb08fa086b087708f708f608f508f408f308cc087008ee0837086d0830085e082e085c0855082b08530852082808e2084f08e208df08de085e085d08db08da08d908d808d708d808d508d408d308d408ad08d208d1084f08cd08cc08cb084b08cb08ca08c708a208c508c608c508c408c108c208bf08be083e08be08bd08bc089508ba08b908b808b708b608b508b408b3088c08b108b0082e08ac08ab08ac08a908a808a908a8088108a607e807e707eb08a0080d080c07e7089e07e5089a080708980805080907df07de0801089208910890078b08900800088e088b088a088b0888088908880887088607f7085e085d08820881088007f107ef07ef087c07ed087a0879087807e907e807e7084e07e5084c07e307e207db07da066507dd07dc086807db08660865086407d1083e083d07d407cd085e07cb085e07a5083607cc085a07ca085808570856082f082e07c507c407bd0850082907bf0827084a07bc079207c8082207b907890843084207b5081c081b081a0819083e0817083c07ba081408390812083708360835083408330832080b082e082d082c082b082a08290828080308020801080007ff0796072b082007690728078b081e06a7081a072406aa06a507f2072307f0072307ee07210720071f07ea07e9075107e7080c07e507e4071a07e207e107e007df07de080307dc07db080007ff07310689072f076c076c07d3076a07d1076807cf07ce073b07cc06b30761075b07600759072f065e075c072c075a072a0758072807be05cd074e0654074c0653071107b7075b072307b4075807b2074807480754071c075207d007ab07ce07cd07cc074c07a6074a07a407a3073a073807c6079f07c2079d07c006d307c00799073d073c0796079507940793079207910790078f07b4073207b205bb07ae07ad07ac072c072b062c071c0728071907180718071107160715062c070d070c070b06a307090708061306a6058b079805a907940527069d058a06a00653078e078d07680649069006ce078a06b7068d075d069706ce06b70688075c06c406c3064b050806b006af05e6063c06ea06ea0539075006a8074e074d074c057006b306b206b6063e063d05e3063b06d506d406d30699069806d00761076006a907600739075c06dc075c075b075a07330758069f075406d40754072d0750072b074e074d074c06bf074a074b0748074907480721072007430742074307420741073e073f073e060e073a073b073a0739073805b406b5073307320731073207310730072d069f072b072c0614069b072907280610069805aa066c060c068e05a9068c060806220689068805a4068b061306120715071407130693071307120711070e070f070e070d070c07090708068806e2060b0649057006de06080645056b06430569064104db05be066c066c063c063b063a0551063d0665063b063a0568056404df063106350658062e062d05db063005d90658065706e205d505ce0653065105e7064a064906dc06db06b4064b064a064806d406d306d406d3064406ab06d006cd06ce05d906a6063d0649064806a20638063806c306c206c10634054306be06bf06be06bd069606b906b806b906b806b706b606b306b2068d06b2068b068a05c105b6062c06aa06ab06aa06a9062705af05aa05a905e705e605ae05a605a9052a05a70529060805a705a30522069605250694052005a205a20690056f060f068f060d0543068a060a068a068906880570058c065f065e046c0588066b0509056305ce05630568046c05680535055e05bf043805410560055c05e30563055e05db05df052f055e05d7057005db05d405d9056005d7055e05d505d4062b065e05d7063406170658063106580552065806540654065306520653065206450650064b05cd062306260649064806480648064506460643064405c2064206370640054505bd061706160615063a05ab063805b60636054705b3054405a405380630062f0535062d062c05310628052a0626052b062605ff06240621062004af05fa0528059d04aa061a052a061805f3052705230616052105ee0524061205eb061005e9060c05e7060c05e5060804e3060606060606046106040603060205ff04e90460057d05fd05fc05fb05fa05f904f904db05f605f305f404e104f405f104f805c904f705c705ec04d005ea04ce051b05c105c005bf05be05bd05e0051405de046e04ef05db054805d905d805d705d804e904c405d405d204bf05d2044305d00442054d03ce04c6044e05ca05c904d905850509058304860506059c05bf05be050204cf048f059605b904cc05b805b8043505b605b404f7049304f5049605b004b105ae049304ef05a9058405a705a604a904e905a305a205a105a0059f059e059f048a059d059c059904a2059905980597048405950594059304a0047b0590047b03ef058d058a058b058a04750489047504740584058203fb04870473048903f70483046f04af04be057a046b057803f203f904b805740478057203f1054a046903eb04b004b404ae054404ac054203eb0472053f053e053d053c055f055e046d055c055b055a0559055805570558053105560553055405530552054f05500529044f054b054c0549047d05490548048a045405430542054304850541048304820446041504840420053a041e051205110534041b0532047605300531052e0414052e0507052a052b052a0529052805250412052305220521052003ff05200405051e0403051a042c051804f3042a0483042804d303f303f8051003f50510047b050d03f2050c03fd050a03e305080473050603ef047603ee047403ef047103eb046a04fd04fc047a04f8043d03fd03fb040304f4046503f704f203f4046103f50460043b045e03f1045c041203f104db03f203d7041703eb03f1042f042803e80426042d044803e4044b03e6044a039903e7034d04460406043e03e004ce0402043f04c504ca03c504c8034703da03c504c404c103be04c104c004bd04be03b9039d04bb04bc03bf040f03bd04b803bb04b604b5043304b104b203b704b004af03f104ad04010485041603b203fd03b00480041703ad03af047c040603ac03ab0408047303ab03a9047403c7040903a604070401046e036504040409040203d0048e0367048c03ce048a03cc048603cb048403f703f003f504820360048003fe03fd03fb03fb03fa047903f703e403e103e7046b03bc046903de03af03e803ad03bc039b03510399039803e103d903b703b603b5034e03b80350036703df03b103dd03ce03db03da03cc03ae03ad039f039e049f03c503c403c4045004500369031003cb03bd036203bc044903ba03ed039e038304410431043e03eb043d035f03bd03e703bb042903b903e703b7035b04290427033503a7043104240332042203380455033003d90313041c0334031b0359044d03120419032a03d70354034c041303d30411041103d40367041003cd040e03f5040c043b040e03cb040d030d03c80409040904330352040704070406034003c304020403040003bf03fe039d033f030703ba03fa03f903f9033b0304033902ff033f03c103300301032e03750337033103340321032d03b3032902f802f0036f042e02f90330037f032b036d032602f203290369034602f0032102f00324032303220365029e02ef0342036502cf02ed041602e9031c0413031d02db031802e902e5035c029602e702c902e503880357038603b703b602e103b502e10335030303b202d203680367032402f702d102ce029502d802cf035f02cc02cb02cb037c035e034c034602d502c802ff035c02c702d1035002cf03570316031002cb02cb033e034f033c034f034e02c902c0033b02c002c702bf02a9034a037102b902c202be033d031c02c202e502c302b7033702b502b302b7033302b502e802b402ad03be02bc03bc03bb03ba02e802b602b602b502e002ad02b702ab034d02eb02e0030a02b303280298032902db026f02af02a702d302a502ed02ae02e202a102010320032902a702a602fe02e50320029d031f02e3032402d602cd02cf0320028702e20319029e030d02e10341029c03090311024f02c90283035a02a5030d02bd02d802a1030f027f030502d40303028b02d20292030202c302c202ff02fc02990292027902ce028d02cc02b80283024702fd02b402a1022502d602d8027c02c902f3027502f202a902f1028d02a0023b02b202a502ec029f02bd02a102bb028b0282022402a6030b02710264028402830272023c02e3)
    (H:=0x8000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000) (by unfold high enc; decide +kernel) (by decide) (by unfold totals word; decide +kernel) (by apply fork (n:=5) <;> apply fork (n:=4) <;> (unfold safe twice avoid; decide +kernel)) h h'

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 24000 in
theorem range8 (S : ℕ) (h : 2877 ≤ S) (h' : S < 6881) :
    ¬ diameterAtMost S 8 := by
  let avoid (H x y : ℕ) : Bool := Nat.beq (Nat.land (Nat.land (H+x-y) (H+y-x)) H) 0
  let twice (H x y : ℕ) : ℕ :=
    let z := H+y-x
    let k := Nat.land z H
    let l := Nat.land z (k - (k >>> 15))
    2 * (y - l)
  let safe (H : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
    (fun a b c d =>    avoid H a 0 && avoid H b 0 && avoid H c 0 && avoid H d 0 &&
      avoid H a b && avoid H a c && avoid H a d &&
      avoid H b c && avoid H b d && avoid H c d)
    (fun _ rec a b c d =>
      let ab := twice H a b
      let ac := twice H a c
      let ad := twice H a d
      let bc := twice H b c
      let bd := twice H b d
      let cd := twice H c d
      rec ab (a+b-ab) c d &&
      rec ac b (a+c-ac) d &&
      rec ad b c (a+d-ad) &&
      rec a bc (b+c-bc) d &&
      rec a bd c (b+d-bd) &&
      rec a b cd (c+d-cd))

  have safe0 (H a b c d : ℕ) : safe H 0 a b c d =
      (avoid H a 0 && avoid H b 0 && avoid H c 0 && avoid H d 0 &&
      avoid H a b && avoid H a c && avoid H a d &&
      avoid H b c && avoid H b d && avoid H c d) := rfl
  have safeS (H n a b c d : ℕ) : safe H (n+1) a b c d = (
      let ab := twice H a b
      let ac := twice H a c
      let ad := twice H a d
      let bc := twice H b c
      let bd := twice H b d
      let cd := twice H c d
      safe H n ab (a+b-ab) c d &&
      safe H n ac b (a+c-ac) d &&
      safe H n ad b c (a+d-ad) &&
      safe H n a bc (b+c-bc) d &&
      safe H n a bd c (b+d-bd) &&
      safe H n a b cd (c+d-cd)) := rfl
  let enc : ℕ → (ℕ → ℕ) → ℕ :=
    Nat.rec (motive := fun _ => (ℕ → ℕ) → ℕ) (fun _ => 0)
      (fun _ rec f => f 0 + 65536 * rec (fun i => f (i+1)))
  have enc_succ (n : ℕ) (f : ℕ → ℕ) :
      enc (n+1) f = f 0 + 65536 * enc n (fun i => f (i+1)) := rfl
  have enc_null (f : ℕ → ℕ) : enc 0 f = 0 := rfl
  let high (n : ℕ) := enc n (fun _ => 32768)



  have enc_eq {n : ℕ} {f g : ℕ → ℕ} (e : ∀ i < n, f i = g i) : enc n f = enc n g := by
    induction n generalizing f g with
    | zero => rfl
    | succ n ih =>
      rw [enc_succ,enc_succ,e 0 (by omega),ih (g:=fun i => g (i+1)) (fun i hi => e (i+1) (by omega))]

  have enc_add (n : ℕ) (f g : ℕ → ℕ) :
      enc n f + enc n g = enc n (fun i => f i + g i) := by
    induction n generalizing f g with
    | zero => rfl
    | succ n ih =>
      change (f 0 + 65536 * enc n (fun i => f (i+1))) + (g 0 + 65536 * enc n (fun i => g (i+1))) =
        f 0 + g 0 + 65536 * enc n (fun i => f (i+1) + g (i+1))
      rw [←ih]
      omega

  have enc_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, g i ≤ f i) :
      enc n f - enc n g = enc n (fun i => f i - g i) := by
    have e : enc n f = enc n (fun i => f i - g i) + enc n g := by
      rw [enc_add]
      exact enc_eq (fun i hi => (Nat.sub_add_cancel (h i hi)).symm)
    rw [e,Nat.add_sub_cancel]

  have enc_mul (n k : ℕ) (f : ℕ → ℕ) : k * enc n f = enc n (fun i => k*f i) := by
    induction n generalizing f with
    | zero => simp [enc_null]
    | succ n ih =>
      change k * (f 0 + 65536 * enc n (fun i => f (i+1))) = k*f 0 + 65536 * enc n (fun i => k*f (i+1))
      rw [←ih]
      ring

  have enc_zero (n : ℕ) : enc n (fun _ => 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => change 0 + 65536 * enc n (fun _ => 0) = 0; rw [ih]

  have enc_vanish {n : ℕ} {f : ℕ → ℕ} (e : enc n f = 0) : ∀ i < n, f i = 0 := by
    induction n generalizing f with
    | zero => intro i hi; omega
    | succ n ih =>
      rw [enc_succ] at e
      rintro (_|i) hi
      · omega
      · exact ih (f:=fun i => f (i+1)) (by omega) i (by omega)

  have split_land {x y : ℕ} (a : x < 65536) (b : y < 65536) (u v : ℕ) :
      (x+65536*u) &&& (y+65536*v) = (x &&& y) + 65536 * (u &&& v) := by
    let z := (x+65536*u) &&& (y+65536*v)
    have low : z % 65536 = (x &&& y) := by
      change _ % 2^16 = _
      unfold z
      rw [Nat.and_mod_two_pow]
      norm_num
      rw [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b]
    have hi : z / 65536 = (u &&& v) := by
      have d (r : ℕ) : (z >>> r) = (((x+65536*u) >>> r) &&& ((y+65536*v) >>> r)) := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [z,Nat.testBit_shiftRight,Nat.testBit_land]
      have h := d 16
      simp only [Nat.shiftRight_eq_div_pow,show 2^16 = (65536 : ℕ) from rfl, Nat.add_mul_div_left _ _ (by decide : 0 < 65536),
        Nat.div_eq_of_lt a,Nat.div_eq_of_lt b,zero_add] at h
      exact h
    change z = _
    rw [←low,←hi,add_comm]
    exact (Nat.div_add_mod z 65536).symm

  have enc_and {n : ℕ} {f g : ℕ → ℕ} (a : ∀ i < n, f i < 65536) (b : ∀ i < n, g i < 65536) :
      (enc n f &&& enc n g) = enc n (fun i => f i &&& g i) := by
    induction n generalizing f g with
    | zero => simp [enc_null]
    | succ n ih =>
      change ((f 0 + 65536 * enc n (fun i => f (i+1))) &&& (g 0 + 65536 * enc n (fun i => g (i+1)))) =
        (f 0 &&& g 0) + 65536 * enc n (fun i => f (i+1) &&& g (i+1))
      rw [split_land (a 0 (by omega)) (b 0 (by omega)),
        ih (fun i hi => a (i+1) (by omega)) (fun i hi => b (i+1) (by omega))]

  have high_bit {x : ℕ} (a : x < 65536) :
      (x &&& 32768) = if 32768 ≤ x then 32768 else 0 := by
    change (x &&& 2^15) = _
    rw [Nat.and_two_pow]
    split
    · have h : x.testBit 15 = true := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h : x / 2^15 = 1 := by norm_num; omega
        rw [h]; decide
      rw [h]; rfl
    · rw [Nat.testBit_lt_two_pow (by norm_num; omega : x < 2^15)]
      rfl
  have guarded {n : ℕ} {f g : ℕ → ℕ} (a : ∀ i < n, f i < 32768) (b : ∀ i < n, g i < 32768) :
      high n + enc n f - enc n g = enc n (fun i => 32768 + f i - g i) := by
    unfold high
    rw [enc_add,enc_sub]
    exact fun i hi => by have := b i hi; omega

  have unequal {n : ℕ} {f g : ℕ → ℕ} (a : ∀ i < n, f i < 32768) (b : ∀ i < n, g i < 32768)
      (test : avoid (high n) (enc n f) (enc n g) = true) :
      ∀ i < n, f i ≠ g i := by
    have e : (((high n + enc n f - enc n g) &&& (high n + enc n g - enc n f)) &&& high n) = 0 :=
      Nat.eq_of_beq_eq_true test
    have v : ∀ i < n, 32768 + f i - g i < 65536 := fun i hi => by have := a i hi; omega
    have w : ∀ i < n, 32768 + g i - f i < 65536 := fun i hi => by have := b i hi; omega
    rw [guarded a b,guarded b a,enc_and v w] at e
    unfold high at e
    rw [enc_and (fun i hi => Nat.lt_of_le_of_lt Nat.and_le_left (v i hi)) (fun _ _ => by decide)] at e
    intro i hi eq
    have h := enc_vanish e i hi
    rw [eq,Nat.add_sub_cancel] at h
    exact (by decide : (32768 &&& 32768 &&& 32768 : ℕ) ≠ 0) h

  have scale_mark (n : ℕ) (u : ℕ → ℕ) :
      enc n (fun i => 32768*u i) >>> 15 = enc n u := by
    rw [←enc_mul,Nat.shiftRight_eq_div_pow]
    exact Nat.mul_div_cancel_left _ (by decide : 0 < 32768)

  have twice_eq {n : ℕ} {f g : ℕ → ℕ} (a : ∀ i < n, f i < 32768) (b : ∀ i < n, g i < 32768) :
      twice (high n) (enc n f) (enc n g) = enc n (fun i => 2 * min (f i) (g i)) := by
    let z := fun i => 32768 + g i - f i
    let u := fun i => if f i ≤ g i then (1:ℕ) else 0
    have v : ∀ i < n, z i < 65536 := fun i hi => by have := b i hi; unfold z; omega
    have mask : (enc n z &&& high n) = enc n (fun i => 32768 * u i) := by
      unfold high
      rw [enc_and v (fun _ _ => by decide)]
      apply enc_eq
      intro i hi
      rw [high_bit (v i hi)]
      unfold z u
      split <;> split <;> omega
    have diff : enc n (fun i => 32768 * u i) - enc n u = enc n (fun i => 32767 * u i) := by
      rw [enc_sub (fun i _ => by omega : ∀ i < n, u i ≤ 32768*u i)]
      exact enc_eq (fun i hi => by omega)
    have cut : (enc n z &&& enc n (fun i => 32767*u i)) = enc n (fun i => g i - f i) := by
      have hu : ∀ i < n, 32767*u i < 65536 := by
        intro i _
        unfold u
        split <;> decide
      rw [enc_and v hu]
      apply enc_eq
      intro i hi
      have := a i hi
      have := b i hi
      unfold z u
      split
      · simp only [mul_one]
        rw [show (32767:ℕ) = 2^15-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
        norm_num
        omega
      · simp
        omega
    unfold twice
    simp only [guarded b a]
    change 2 * (enc n g - (enc n z &&& ((enc n z &&& high n) - ((enc n z &&& high n) >>> 15)))) = _
    rw [mask,scale_mark,diff,cut,enc_sub (fun _ _ => Nat.sub_le _ _),enc_mul]
    exact enc_eq (fun i hi => by omega)

  have step_sum {n : ℕ} {f g : ℕ → ℕ} (a : ∀ i < n, f i < 32768) (b : ∀ i < n, g i < 32768) :
      enc n f + enc n g - twice (high n) (enc n f) (enc n g) =
        enc n (fun i => f i + g i - 2*min (f i) (g i)) := by
    rw [twice_eq a b,enc_add,enc_sub]
    intro i _
    omega


  have sound {n : ℕ} {A B C D : ℕ → ℕ} (size : ∀ i < n, A i + B i + C i + D i < 32768)
      (k : ℕ) (h : safe (high n) k (enc n A) (enc n B) (enc n C) (enc n D) = true) :
      ∀ i < n, ¬ canEmptyWithin (k+1) ![A i,B i,C i,D i] := by
    induction k generalizing A B C D with
    | zero =>
      rw [safe0] at h
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,ab⟩,ac⟩,ad⟩,bc⟩,bd⟩,cd⟩
      intro i hi fail
      have hz : ∀ j < n, (fun _ : ℕ => (0:ℕ)) j < 32768 := by intros; exact (by decide : (0:ℕ) < 32768)
      have hA : ∀ j < n, A j < 32768 := fun j hj => by have := size j hj; omega
      have hB : ∀ j < n, B j < 32768 := fun j hj => by have := size j hj; omega
      have hC : ∀ j < n, C j < 32768 := fun j hj => by have := size j hj; omega
      have hD : ∀ j < n, D j < 32768 := fun j hj => by have := size j hj; omega
      have na := unequal hA hz (by rw [enc_zero]; exact a) i hi
      have nb := unequal hB hz (by rw [enc_zero]; exact b) i hi
      have nc := unequal hC hz (by rw [enc_zero]; exact c) i hi
      have nd := unequal hD hz (by rw [enc_zero]; exact d) i hi
      have nab := unequal hA hB ab i hi
      have nac := unequal hA hC ac i hi
      have nad := unequal hA hD ad i hi
      have nbc := unequal hB hC bc i hi
      have nbd := unequal hB hD bd i hi
      have ncd := unequal hC hD cd i hi
      rcases (one_move_iff _).mp fail with ⟨j,hj⟩|⟨j,l,jl,eq⟩
      · fin_cases j <;> first | exact na hj | exact nb hj | exact nc hj | exact nd hj
      · fin_cases j <;> fin_cases l <;> first
        | exact jl rfl
        | exact nab eq | exact nac eq | exact nad eq | exact nbc eq | exact nbd eq | exact ncd eq
        | exact nab eq.symm | exact nac eq.symm | exact nad eq.symm | exact nbc eq.symm | exact nbd eq.symm | exact ncd eq.symm
    | succ k ih =>
      rw [safeS] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨ab,ac⟩,ad⟩,bc⟩,bd⟩,cd⟩ := h
      have hA : ∀ j < n, A j < 32768 := fun j hj => by have := size j hj; omega
      have hB : ∀ j < n, B j < 32768 := fun j hj => by have := size j hj; omega
      have hC : ∀ j < n, C j < 32768 := fun j hj => by have := size j hj; omega
      have hD : ∀ j < n, D j < 32768 := fun j hj => by have := size j hj; omega
      intro i hi
      apply all_moves
      · rw [step_sum hA hB, twice_eq hA hB] at ab
        exact ih (fun j hj => by have := size j hj; omega) ab i hi
      · rw [step_sum hA hC, twice_eq hA hC] at ac
        exact ih (fun j hj => by have := size j hj; omega) ac i hi
      · rw [step_sum hA hD, twice_eq hA hD] at ad
        exact ih (fun j hj => by have := size j hj; omega) ad i hi
      · rw [step_sum hB hC, twice_eq hB hC] at bc
        exact ih (fun j hj => by have := size j hj; omega) bc i hi
      · rw [step_sum hB hD, twice_eq hB hD] at bd
        exact ih (fun j hj => by have := size j hj; omega) bd i hi
      · rw [step_sum hC hD, twice_eq hC hD] at cd
        exact ih (fun j hj => by have := size j hj; omega) cd i hi

  let word (x i : ℕ) := (x >>> (16*i)) % 65536

  have words (n x : ℕ) (h : x >>> (16*n) = 0) : enc n (word x) = x := by
    induction n generalizing x with
    | zero =>
      have : x = 0 := by simpa using h
      rw [this]
      rfl
    | succ n ih =>
      have next : (fun i => word x (i+1)) = word (x >>> 16) := by
        funext i
        unfold word
        rw [show 16*(i+1) = 16+16*i by omega,Nat.shiftRight_add]
      rw [show 16*(n+1) = 16+16*n by omega,Nat.shiftRight_add] at h
      change word x 0 + 65536 * enc n (fun i => word x (i+1)) = x
      rw [next,ih _ h]
      simp only [word,mul_zero,Nat.shiftRight_eq_div_pow,pow_zero,Nat.div_one]
      rw [add_comm]
      exact Nat.div_add_mod x 65536
  let totals (lo n a b c d : ℕ) : Bool :=
    (a >>> (16*n) == 0) && (b >>> (16*n) == 0) &&
    (c >>> (16*n) == 0) && (d >>> (16*n) == 0) &&
    (List.range n).all fun i => word a i + word b i + word c i + word d i == lo+i

  have verifies {lo n a b c d k H : ℕ} (hH : H = high n) (limit : lo+n ≤ 32768)
      (ht : totals lo n a b c d = true)
      (hc : safe H k a b c d = true)
      {S : ℕ} (hs : lo ≤ S) (he : S < lo+n) : ¬ diameterAtMost S (k+1) := by
    simp only [totals,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ht
    obtain ⟨⟨⟨⟨ha,hb⟩,hd⟩,hf⟩,ht⟩ := ht
    have bound : ∀ i < n, word a i + word b i + word c i + word d i < 32768 :=
      fun i hi => by rw [ht i hi]; omega
    subst H
    have cond : safe (high n) k (enc n (word a)) (enc n (word b))
        (enc n (word c)) (enc n (word d)) = true := by rw [words n a ha,words n b hb,words n c hd,words n d hf]; exact hc
    intro hall
    have h : S-lo < n := by omega
    apply sound bound k cond (S-lo) h
    apply hall
    simp only [total,Fin.sum_univ_four]
    change word a (S-lo) + word b (S-lo) + word c (S-lo) + word d (S-lo) = S
    rw [ht (S-lo) h]
    omega
  have fork {H n a b c d : ℕ}
      (hab : safe H n (twice H a b) (a+b-twice H a b) c d = true)
      (hac : safe H n (twice H a c) b (a+c-twice H a c) d = true)
      (had : safe H n (twice H a d) b c (a+d-twice H a d) = true)
      (hbc : safe H n a (twice H b c) (b+c-twice H b c) d = true)
      (hbd : safe H n a (twice H b d) c (b+d-twice H b d) = true)
      (hcd : safe H n a b (twice H c d) (c+d-twice H c d) = true)
      : safe H (n+1) a b c d = true := by
    rw [safeS]
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨hab,hac⟩,had⟩,hbc⟩,hbd⟩,hcd⟩

  exact verifies (lo:=2877) (n:=4004) (k:=7) (a:=0x10001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000700010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100040001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010003000100010001000100010002000100010001000100010001000100010001000300010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000400010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000700010001000100010001000100010001000100010001000100010002000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000200010001000100010001000100010003000100010001000200010001000100010001000100010003000100010001000100010001000100010001000100010003000100010001000100010001000100010001000200010001000100010001) (b:=0x10001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010101000100010001010100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001010100010001000100010001000100010101000101010001010100010101000101010001000100010001000100010001010100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010101000100010001010100010001000101010001000100010001000100010001000100010001000100010001000100010001000100010001020100010101000103010001000100010001000101010001010100010001000103010001000100010101000103010001000100010001000100010001010100010101000101010001000100010101000100010001010100010101010101010101010100010001000100010001000101010101000100010001010100010101000101010001010100010001000100010001000100010001000100010001000100010001000101010001010100010101000101010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000101010001000100010001000100010001030100010101000101010001000100010001000100010001000100010001000101010001000100010001000100010001000100010001000100010001000100010101000101010001000100010001000101010001010100010501000100010001000100010001000104010101020101010101010103010001030100010301000102010001030101010001010102010201020100010201010102010001020100010301010102010001020100010101000101010101010100010101000100010001040100010101000101010001010100010101000101010001010101010001000100010001000100010101000100010001000100010001000100010001000100010001000101010001000100010001000100010001000100010001000100010001030100010001000102010001000100010001000101010001010100010001000102010001010100010101000101010001010100010001000101010001000100010101000100010101010100010101000101010001000100010101000101010001000100010001000100010001000100010101000100010001000100010001000109010001000100010101000100010001070100010101000100010001000100010101000101010101010100010101000101010001010100010601000100010001000100010501000103010001020100010001000100010001000100010101000107010001060100010301000105010001010101010101000105010001030100010501000104010001050100010101000104010001010101010301000104010001050100010501000103010001040100010401000101010001010100010101000101010001010101010301000102010101030100010301010103010001030100010201020100010001030100010101000102010101020102010301020101010001020102010101010103010101010102010101000102010101010100010101010101010001010101010101010100010001020100010001000100010001000100010101000100010001010100010001000100010001000100010201000100010001000100010001000100010001000100010001000100010001000100010101000103010001010100010001000101010001000100010101000100010001020100010101000100010001010101010201000101010001010100010101000100010001030100010001000100010001000100010a0100010001000101010001010100010101000101010001000100010101000101010001000100010101000101010001070100010101000104010001010100010301000100010001090100010101000100010001010100010701000108010001030100010501000105010001000100010101000100010001090100010001000107010001070100010701010107010001060100010601000108010101010100010701010101010001040100010601010105010101010105010501050103010201050100010301010106010301050100010501030103010201040101010501030105010101040103010401030103010301030103010701020103010301030101010401020103010301040101010301020103010201020102010301030102010101020101010101010101010101020102010201020101010101020102010201000103010101010100010001010101010101020100010101010100010101000100010101000101010001000100010001000100010001000100010101000100010001000100010101000101010101000100010301000100010001000100010001000102010001000100010401000100010001000100010201000103010001010100010201000101010001020100010101000100010001010100010201000100010001010100010101000102010001010100010101000102010001000100010001000100010001000100010001010101010001010100010201000100010001000100010001000100010001000100010001000101010001000101010101010101010001000100010101000100010001000100010101000100010001000100010001000108010001000100010101000100010001030100010b0100010c010001000100010a0100010001000100010101010100010001000109010001050100010001000106010001000100010e010001080100010a010301090109010b0100010801000109010301070100010d010001030100010901000103010401090102010701020107010001040103010c010501070103010801030106010601020103010601010106010501050103010b010401050104010701010102010501070102010601040105010401020101010a01010104010301060101010401040106010101040101010101010101010101090102010301000105010001030100010501020103010201030103010301000108010101020101010401020103010201050101010301010103010101010101010701000101010001030101010101010103010001010100010101000101010001060100010001000102010001010100010301000100010001010100010001000106010001010100010101010101010101010100010101000100010001000100010401000100010001020101010101010101010001010100010001000100010001030100010001000101010001010100010001000100010001000100010001000103010001000100010001000101010001000100010001000101010001010100010101000101010001010100010001000101010001000100010101000100010001000100010001000100010001000100010101000100010001000100010101000100010001000100010101000100010001040100010001000102010001000101010301000102010001000100010101010102010001010100010301000100010001030100010301000102010001020100010101000100010001010101010101010101010001010100010101000101010001020101010101000102010001010100010101000101010001010100010101000100010001000102010101000101010001010100010101000100010101010100010a01000104010101090100010001000100010001000100010a01000102010001070100010001000104010001080100010101000100010001050100010001000110010001000100010c01000106010001030100010301000106010001000100010501000102010001040100010501000102010001000100010401000106010101010100010401010101010001040100010401000101010001040101010b0100010301010102010001040102010a01000104010201000100010c0102010101000103010001010100010201020102010001040101010101010101010101010101010c0100010001000101010101010100010101000102010001010101010a0100010601000102010001070100010a0100010501000103010001000100010801000100010001000100010901000104010001030100010701010108010101000101010501020106010201030101010301010101010101010102010701000101010201070100010701000106010401070100010601000103010001040101010601030107010101010100010001000100010001050101010201010101010101060101010401000105010001040100010501000104010201040101010401010104010101030101010201010103010001030101010401000100010001020100010201010102010001020100010101000102010001020100010101000101010001020101010001000101010001010100010101010102010101000100010001000101010001010100010001000101010001010100010001000101010001020100010001000100010001000100010001000100010001010100010001000100010001000100010001010102010001010100010001000102010001010100010c0100010501000102010001050100010501020105010201050101010501000119010101010100010101000101010101040102011001000106010001030101012401010101010101170101010001010125010001020100010f010101020100010201010102010001020101010101000102010001010100011301010104010301150100010d010101120101010d010001150100010001000105010001220100010f010301080102010601020105010301050101010f01030109010101070100010f01000106010101020102010f0103011201000105010001110101010a0100010f010101020102011f010201020102011d01010102010201020101010001010102010001020101011c0100010201000108010101060100010f010001000101010f010001000100010f0101010801000107010001000100010001010117010201190100010201020103010101010101010d010201050101010d010101010101010d010101060101011b01010104010101170100010d0101010801000105010201090100010b01000116010101040100011601010115010001160100010a010101060101010c010001050100010a01000109010001000100011601000101010001170100010a010001080100010801000108010101080100010701010101010001070100010601000107010001000100010601000104010001060105014d0100010501000105010201060101010501010105010101070100010301010106010001120102012a010301f7011001030101010f01030105010101110101010301020194010101020101010201010101010101000100010201000102010101020100010f0101010f01010102010001030101010f010001030101010c0101010c0101010101000101010101010100010001000143010001010103010001000100010001090100018e0101021801000100010001090100014101000141010101000100012b010c012e0100010b01080140010201080103013f0101010b0103010c0100010b0100011c0100010a0105010a010301090106014101060163010601220106011b0105013d0105011b0102010901030109010301a00102010a0105013c01020193010701080107012b0103013c01130107010b013b01030107011501060103013a0103018f010c013d01060170010501070106010601050105010101680105004f0115019b01060209010301040120010701040208015e01370117013701090115010b010301160103010c017f01030103010201890103020401020101010d010201020202010901120107011101010137010001010105017e01010101010d01ca0101037301110112013501620100010101150100013d010101170100010301fe010e0185011501fd0105013301000101010701fc011f022a010e0182011c01a3011500cf0132016701030133010301f90119015201100131010301be010301350103018e0103012f013701ad01040116010501030105012e011201030102017f010d010c0112012d0100012f010201ab01020103010101f5012b01be010300990103018301140189010b01f1010b01f1010901f1010901f1010201f1010101af010a014b01140256017d01780101014b01090254010a012b015501b4010d01700156012c01080251011300d30109012701000127010001ec012b01ec0110012b012501eb012401eb01050173012b01eb01150152013001e9015201eb010b01e90152024a012e012b010f01e9010500c901250105010601b4012801e2012301e401280257010500f3010201d0010501230123016f015801e2012b010b010c01b101070103016e0245014e01b401260161010d01e201210121010901e9010301e0012400ef012001e1014b019b0101) (c:=0x4350427042804270428042704280420043203df04280420042603df042703df04280421042603df042603df0427042c0427042004260420042604260426042d04360428042703df042704270422042103df03df042603df042103df042803df042703df03df03df042103df03df03df03df03df03df03df042003df03df03df03df03df0421042103df03df03df03df042203df04210420042003df03df03df042003df03df03df03df03df042003df042003df04200426042703df04260426042c0426042d04260426042204260422042804210428042704260420042604200426042204280420042103df04200420042703df042603df042003df042104210438042003df0420042604200420042004220427042103df042203df0422042103df03df04210420042003df042103df042003df042004200420042004210426042003df04200420042003df042003df042003df042003df042003df042003df03df03df042803df042103df042203df042003df042203df042003df042d03df04350421042004200421042003df03df03df0421042103df042003df03df042d042003df03df03df03df042d03df03df03df03df0422042c042d042c042c042c042d0421042204210428042c042204210427042104200420042d0421042c0426042003df03df03df042603df03df03df042803df03df03df042803df0426042704270426042603df04270426042603df03df03df0426042203df03df03df03df03df042603df03df03df042103df03df0428042004260426042604220469043a0427042603df03df03df042603df03df0442042103df03df03df03df046903df0469042004200420042103df053204210420042003df03df04410420053d03df054103df053f03df044103df03df03df03df03df055d03df04220421042203df049403df03df03df03df03df03df03df03df03df03df03df042603df03df03df0427042604360428046d0426043a043204380422043a042d056f04220422042c042103df042103df04210420042003df042003df04200420043604320426043503df03df0427042604350427042704270432042604320421043203df03df0421043203df03df03df03df03df042603df043503df042103df043203df043503df043203df042d0422042c0422042c042004350420042c0420042c042104320420042d03df042d03df042c0420042103df042d03df042c03df0428042004200421042c0420042c03df04280420042003df042c03df042c03df042c03df0426042c042d03df042603df042603df042c04260435042604270426042604270432042604280426042604220426042204220421042604220426042104220421042104200426042204210422042104200421042004260420042104200420042004220421042604200421042004200420042603df042204200420042004200421042003df04210420042103df042003df042003df04200420042004200420042004200422042003df042003df042003df042004200420042003df03df0420042003df03df042003df042203df04260421042103df04220420042004210422042004380421042104200422042004210435042004200420042004210420042004210420042204200420042003df043203df043c0420052f0427042d0427046d03df042603df0432043205340428043204260530042c04320426042704270494042204220420052d042704210420042c03df042003df03df03df03df042703df042103df042003df03df042103df03df03df03df0420054303df044203df0422042003df042004210420042003df042003df054103df054803df043c043204690438053e0432046903df04320428053c0428055d042604360426043204260435042c052f0422052f03df046d0420042d0420043503df043c042d042d03df042c0421042c0427043204210422042004210420042d0422042c0422042d042004210420042c042004210420042004200420042704200420043a042704360427042d0426042804210427042204260421042604200426042004260422042c0420042c042004200421042103df03df03df0420042003df03df042d03df042103df043503df03df03df03df03df042103df042003df03df03df042203df0420042003df03df03df03df04260420042603df042803df03df03df042703df042704260428042204260422042604270427042604280421043a0422053a042004380420054a0420054a042006a1042004200426073203df04220420042103df0422042006a0042005430421054303df04200420042103df042003df03df03df0421042004220421042203df042003df0420042003df03df0420042007680428042c043504350427068804350726046d042d042c042d042c0531042d06b0042c06a10427054e042804270426068c0427042703df06a1042106a003df052b0420046904260494042104940441042703df04940427072403df062603df053f03df062603df043c0421053c0420053d03df053b03df0548042003df03df043a03df03df03df043803df03df043a044103df03df03df044103df03df03df044104350441043803df0436049404360436042204420436044103df03df03df043503df042c042104410420043c0421043c0420043c0420043c042c03df03df043c03df03df03df042003df052a0420053003df043503df043803df043603df053403df043c03df04270427042204260435042d042c0426042c04260428042204280428042804270438042004270426043504270436043204320428042803df0428042704280422042703df03df03df042803df042203df042703df03df03df042603df03df03df03df03df03df0420052903df03df042103df03df043c03df042c04200422042004220421043c04210422042104210420042104200421042004380420042004200420042004280420042604260426042204270426042603df0427042604260420042204200422042104210421043203df042203df03df0420043a042004210422042004210421042103df03df042003df03df03df042004380469042804380427072a042604320426063b0426043a0428046d043204360435042d042c042d042c046d0422046d0494072e0421042d0421042c042007260420042c0428042c042d042d042c04280469064d042704270426042803df04270426042703df042103df0362042004220421048b0421042004210421042003df03df03df03df03df03df0469043503df04410436043504350435043504350442042d0432042c04320435043604350436043603df03df03df03df042c03df03df042c0432043204410428066103df06610421042703df03df03df03df04280469042003df042703df03df0427042003df042603df03df043803df03df03df03df03df03df0426042603df03df042603df03df042203df04210420042204210421042004210420042003df042603df04210422042103df042003df04210420042003df042003df042103df03df03df042003df04200420042003df03df0420042004200428042203df0420042603df042104200422042004200420042103df03df042003df03df0420042004200420042004210420042004200420042004210420042004210420042104200420042004270426042004200420042104210420042604200420042004220422042004200817042204210438043c042204200436042104200420042004380420042104210420042d0494042004200420043c0420042d03df0494042d042d03df046d043a0827046d046d042d046d042d06300438046d046d04940436046d042c04690428046d04260469042604690428046904220642049404940469046903df046903df058d03df04690427046904200469042004690421046d0427046d042604690620043c04210422042004220420044103df044203df044103df04410438044206320442044203df0438081204380438043808100436043603df044203df03df044103df03df03df043803df03df087c043c043c042d043c0436042d0441042c04270441042c043c0438042c0435042c042d043c042c043c042c042804200428043604320435043a0428042704280436042804270427043603df042803df043503df042604260432042604260432042c0428042604210427042604260421042c042c042c03df066303df03df042d043203df03df03df0432042c052f0428042803df03df03df03df042d042d03df042d03df043203df044203df054403df055c055d0442043c04420420044103df04410428042d04270428042704280528034704270652064d042604270426043a038f04210427042204260427024d04200346053604380543042604350494042104410421042204210421042004200542042204220421042103df04200420042004210420042004210442053d053c042004200420053b0420043c053c044103df07e703df053603df043503df066a04280435043806360665053804380436042604350536043504220436043204350435053504350432052f03e704320899043203eb062a07d6054807d6052b068c052b03620428054e052a047f03df03df0529078f0427076f0428042603df054303df03df044108890422036205370362042203df03df0362043503df03df0871063203620346045f0672036208810881087f087f03df03df036208bd068807bd087c07bf07bb045f03df044703df04450661087703df03df08b607bb066a0665066408b406650664066406620662036206b00362056f054d056f0362075703df086d03df065203df03df06520436066c054f0761056f03df043803df0670063a0432046d03df0636046d042d042c042d042c064c0422042104360670042204350420054b04200534046905320436042d0436046d042804350426043504320435042c04320432042d052a0741042c042c042c04320432054e053d0641053a054e054f064d054f064c054b063a0426063a04280641053d04270426042d0422042d04200427042604270527064c04260427042604260421042704220427042006380422063a058f073404200521043805200426042604260422042104220421042104200420042004410543042104200538053f042104200421042004200420042004200420042004410420072d0529052d0435043505280529052b053f0526062a0530053b043a052f053b0629052f04320528052d052d0665042d062a052b0620042c05a1042d072e052f042c0521075d052a0543042c0428042706290520042c042804270426052a04270426042604260426042604270422054204270422081a043c059d07200391043a053c0538042103df068b042003990420065d07d707d607d707d707d707d607d603a503e303e7066c07e7066a056e0758037307d6044206b0073b07df06b70767056f0346057b055403a303df07c303e3074507cf0579066506610770057b07bf0397056f07310760072f03a307c10665056903df03df03df035103df064d0661063307bb034b03df034b072a073503df07330346055d055c064d03df064c055d0647055c055c07b20767052f056f052d072d056f066a0665072906640347054f062006520642064206410432064c052807270630064c052703730665064c054b03a304280664064107bd063b0346055c034606480661063807970644034b055c038f0644034b0421034b04210620054f0791064105480548038f0421074b03470547063403470442063804200634062a0346068c024d063a063b07290688058d063a05200543053e0346044206320438063107310731063804cd062b063605360362056f0730043507e7072a067004410541062004410734062a062b066a0534062f0629066c04360569053d066b0435058f0531066a043c066a062602cf066503eb04380248042d062806280628062106640661054e043603a906200554054f03eb054b03f3054e054903a30347042803af054304cf054a064705480585062003af053f03e3053e03ef053d03e304c5066b053f03ef053a0574053d055d0638057d03df04aa042103a603df04c503df03e303df03e3058d03e3063104c504c5056f03df057907be03c1068803c1039104b107bf04b103df06ce03a303df03df047f07bf03a3064c056904a5049e053f039903a303a307b3063b049a067903a303c103a3049b049e03a3056f024803e303e303df064d03e3034b0652024d05340533024d054e062c063703df03df03df03df054f03df03df034b054b0494054b038f052f0548055d055c055c05440549049b064405360494079d0494049405310544055d0630052d055d046d052a053f0530053003470494055d04940393052a05280528048b04940528055d0489055d058d05270554053d054d0527052605420391038f0548053b038f06a0053505290347053705480620034b05260536053b05490631054905380587052106200535048b053205450532024d053405490549054e053003470549068b052f052f052f0547052f0531053f0693053b0541058d035105200770064605380670052a053e068705380679053d0541052b053705270589046d06a4046d0248053602cf052702cf046d05340527052605260527056f057f0469072e05310581072005810532057d0450057d0520057705210484075e057a044f034607570573034703460529056d052704500346058504c5039303af047f047f067904ca044d054a037304c5044a0686056505210443056e0579057b056d068b068503ab057404c50574057d0686056e05410568056f047f067d07780373037305390679046c0476056f03c1056d0778057d053c03c1055a056904a005670476057b0468057b06720471067004710569056904a00679047606690362057903a303a3055c055b075c066f046d046d0399066b0399066f053205690468055d0468055c046d055d052a055604690438053c0436046d055c046d055c046d024d046d0662046d066a058d024d046d024d024d054f052a0567054b0432054905490531055d04690553046d054b052b054f054a0549053d06a104690545053c055704270445044105570529054d0441054a055c0393054a05490427064b042605540541055d05370649053c024d055c0646054e064d05200556052a053e0534064405290494049406420438064c052006410545059305310640054902480436054a042005370435053c052105370441053a0441063a04200347058d0534034604420440044205210541046d0435054305410442053d053d053b0535052f0634053b043c053d042d057a05310531042c05370435052f0536047f052a068d0527045a0531042d05260364052b0432052f0532034b052f042c0530042d0467052904d9052b052d052a04850526052c042c05740428046c0527045306d50461029f02570427046c042202db0676045f052004b4044206770420029f044104cf046c057f04760447067203a70435045d056e057004b903a70373025606d504de02d20476043a054c0593045a054a0647067f056b04540454046c05c504c505790443056c067704b204aa024f0546055a046804c60362045006460256036202540351056f06540452045f06790362066f045004c1057b044d046d04aa046d063d046904a904520439043801a502c901a5054f04bc045f0452045f0351043601a50436034f024d01a5043401a5066903620445044a06460447063401a5038f0347024d0567043204310469055d05320443044105440442052d0427043104420346062a054d042c042c042c044004420441054b0441043c044705440347034b042c034b055704280554044206440428044104940254042104420420044204250641034604410438043f0436054e0420053d047c043a0422053c04200425042104400421053e042004350422053c042105360422053f0432043804320535043602c3052a043604350438043a05370438024d042d0431043c024d043c0531043c052f043c0499042d047a04320432042c042d0436052d042c042c0432066504320663042d05320426043204320529042805250427042c04280427042602c306210427042d048f0420042d042c04a0042005200346049f0428059204200621047c049b034605920420049b042006650420058f042202c90421054d0420049b054902460420058c06490486058f03470581047504810347058d0489049404730478047305870346048102c3047c0246047802c305790540048602c3056d02c30578063a057b047c053d047b047a02c30478047f053d02c3047202c304720634047802c3053f04aa053e056f0530025b047a047b043c057b047c047b03df04a406310428047c0651047b062a03df056d03df025103df024d046e056f042702cf04260527046d02630472046d054a059804260550046d02c9046e02c90472054e04690469046d024d03df02460469055d046d054a03df02c603df0469042d048e042c0256057e055d042c063c042c02c3055c063a047c0544047b03c303df0254055705840478034b054f03c7053f048f053e05830549053e02c603bf0634057b02c602c3054a053b054a03c30478034603c704a0047203a50450024d02c3053702c3047f024d0577042003bf047c053403c304430541024d0441053105300481043104760441057703bf024803bf047d046d045303bf0575053b01a5043c047c03bf025003bf047c052a047a0528056a0469056e043503eb0526045b059d05690434052604a505660248024f024805690432056905690477042c03910246055d046d0475056903d3055d046a055c0560049404470428055e047001a50560055f058104560248043f057f055d0486046e03df046d046d055604430485055d0557044103c7045f0556057a045d043c05540586043d058705510441025405480254024d02540445054f054f0485054d054d04350449054f054f047a054a0442054c0441054a0435054905480435053e05480439045205490545043905470432054504350438054405430435044f052d044f042d053f024d0543024d053e0478053f053d042c047a04350427053a0542024d043c042603df0539043a0475042703e70438042705360535042104260426052d042604360422045f0436042103df0435043504210526052b043502480432049b03df0427042602460432024d03df04a00432024f044204a00442024f055d024f049e024f049b049d024d03d305340279024d024d03bf024d054f0530024d04980486041f03bf049e03bf044e049b028c0399048103990277039104940393044305290248052d041b038f047a0432024802c304900421024604780527043203c7052704770520048d04450430043003d9047a0413024d0266038f041304410488047204420428048b047b0437047b02630397045d047704860428048602480485047d047d024804570393045b0470059204260456024d0476048b026b0482047e0435024d0421047d046804070421047b0486047d024601fd0246048202480399038f047804520477046e046e04810246046d0478044f0395047b0476046903ff034b0450047c0263047b047b0471026304720472047a0263047303ff046e0445046d046e046d046d0346026e0446038b046d0443044301a50442044104400469044104430440046704420441043f02b7044003f70443041702c3044303620385043c046404470460043a03f3043504610439045f04320382043f03ef047c0382043103800478026c0439045c03a30256042c02b4042d045d03df045c042d035f03df04360435027e043c0432043604070432045604690454043a0251042d04540435025104380251024d03e303df02510432024f04320251042d042c042c044f0427045c0426024f024f021d042c044b0427024d03c7024f0393044d034b024d038f044a0420044904890446042203dd0484029602480329026204430391036e02c90443039f03d9039302c90248028e047f0248039f02480440043f039f043c04420248047b024803470246044104b3034603d203990246039a043a039303d1039a043903c303650391036403910391043504350434038f04360432039a042703bf04320435043204350432042c035f04320284039103bf042d0432042d035b042c0347042d048f038f042d042d042703c502aa0427046702510344024603590373034d0426036501a50264042703db0426027e03df0364035103be037303db024f0209024f034b024f0326024f027f03500347034f027f048e03b9024803b9034b041c024803e7034f04750484037f03b603bb03b602750373047102ba03b302570477024804b902ff03cf024804770248037f0467034703af032403af03cb03af03ae03ae03ae0346032803ab040c02ff041003d70385047603aa040f04430350038203160335026e033503ab02ff036303a6026c03ab045d043d03a603c103e7027f03c1039703a3034b045803a203a3037c0467026a03a603c50362045904690347034f039b024d034602ab0401039f040002f3026703f0046f039b039b03fe039b03f8039a03dd039a0248039b02ea027703ff0370044c01f503bf0362044a036f01fd03e002ea036603fd039d03d703f8031703f5039704460397036d03fb032303f703c201a503f201a5032f01a503ef01a5031d0451040c043a03ee035001a5034f044703f501a50248026d025f026203f5043f0432043d03460406034601a5047f02b7045903e301a503a1043503eb03e703e50257035f0257035f02db035d02db035d034602b30431025502de045f03dd0313020c0355042c022102db030f02de0305030003de03e30379044704460251039803d903e602db0432042604310427031c042f031c03d703d7044302a9043f0351024f02590425033d038202f703d3031702f702a303db0317043b030703cd031103d7036102cf0497045302cf02d203ce043503100426035a043503cb02cf03910248032702cf041b042101f903c8035d042403c703c703c703b702c90336033702f203c4041503b303c3030602f302f303b9035502c903090417037a0416033f042803df02c3) (d:=0x15aa15b715b515b515b315b315b115b815a515f715ad15b415ad15f315aa15f115a715ad15a715ed15a515eb15a2159c15a015a6159f15a4159d159c159b159315891596159615dd159415931597159715d815d7158f15d5159215d3158915d1158815cf15ce15cd158a15cb15ca15c915c815c715c615c5158315c315c215c115c015bf157c157b15bc15bb15ba15b9157515b715741574157315b315b215b1156f15af15ae15ad15ac15ab156915a9156715a71565155e155c15a3155b155a15531558155015561555155815531556154f1555154d154d154d1552154b15501549154c1545154c154a158b1549154815401587153f1585154315831540153f1527153e157e153c1535153a153915381535152f1534157515311573152f152f1570156f152c152c152b156b152815691527156715251524152315221520151a151f155f151d151c151b155b15191559151715571515155515131553151115511550154f1505154d150a154b1507154915071547150315451503154314f4154114ea14fd14fd14fc14fa14fa153a1539153814f514f4153514f31533153214e314ef152f152e152d152c14dd152a15291528152714e314d814d614d614d514d414d214dd14db14db14d314ce14d714d714d014d514d514d414c614d114c514ca14cf150f150e150d14c5150b150a150914bf15071506150514bb150314bb14b914b814b814b714fd14b414b414b314f914f814f714af14b214f414f314f214f114f014a814ee14ed14ec14a914ea14e9149f14a6149f149e149d14a0145814861498149814de14dd14dc149414da14d91475149514d614d514d414d3144814d11446148e148d148c148a14cb137714871487148614c614c514621482136414c1135e14bf135e14bd145a14bb14ba14b914b814b7133814b514711471146f14b113fb14af14ae14ad14ac14ab14aa14a914a814a714a614a5145d14a314a214a11458145814471454140e1454143f1446143f1454143b144713041450144f1444144e148f144c148d144a144a144914891447148714451444142d1430143b142b1480147f1436143614261433143214311425143014231433142114731472142f141d146f146e146d146c146b14231469141214671424146514111463140c1461140d145f1410141a140f1418140d141814021416140914141407141113ff14101402144f1400144d13ff140a1408144913fa144713f9144513fb1402140113ff13f313fe13f1143d13f313fa13f9143913eb143713e9143513e7143313eb13e413e2142f13e7142d13e5142b13dd13e213d213e013de13de13dd13db13cf13da13d713d813d713da13d513d813d713d713d113d413cf13d313d113d113d013d013c913cc13cc13ca13ca13ca13c813c813c113c613c413c413c313c213bf13bf13b913be13bc13bc13bb13ba13b313f913b513b613b513b413b313b113b113f113ae13ae13ac13ed13ab13eb13a913e913a713a613a513a413a313a213a1139e139f13df139d13dd139b13db139913981397139613d613d51393139213d213d1138f13cf138b13cd13851389138813c91385138613851383138113821369137f137e137e137b137c137a1365137913781377137613741374137313711371136e136f136e136d13ad135913ab134d13681258135f1358135d131613a3135b13a1134d134c12491354134913541249134c13451350134e134d12df1350134f135012421347134c134c133f138b13491389138813871386133d13841341138213401380137f133c137d137c137b137a133812141377131313751331133213721330132e132e132d136d132b136b1208136911ff13671309131212da130a1203130e12d6135f130b131411ff131211dc1312130113101303130e12fe13061202130e1200134f12c0130c12fe130a12f4134912eb12f912f8134512f7130112f512f912ed12fd12fb12fc12fa12fa12ec12f612eb12f412e812f412f212f212e512f012ee12ee12ed12ec12eb12e312e912e812cd12df12cf12dd12d612dc12d912df12d812dc12d712db12d512da12d312d812d112d412c912d412c712d212d112cf12ce130f130e130d12cb12ca130a130912ba130712c4130512ae130313021301130012ff12bc12fd12bb12fb12fa12f912b512f712b512b412f412f312f212f112a912ae12a712ed12a312eb12ea12e912a012e7129e129e129b12a0129b129e129912971296129612931299127f1296117d1296127d12941169129211671290100e128e128d12860f7912cb12871288128612c71283128410031282115e127f115c12bf127d127c127a12bb127912b912b812b71274127412711271126f12b1126f12af126d126c12ac12ab126912680f1f125e1259124f124e125b0ff9124b0f59121112501250124e124e1148124b0fc7124a0fd4124d1125124a124a124a0fe312471246128d0fca12490fc91289113c124611fc123e11cf124111cd121f1238127f11c912350f37127b1033127911181277102f127512171231111512301112126f1112126d1103122a126a1269120d126712661265120b12631262120611fe125f125e125d11fa125b125a125911f6120111f411fc125411fc119d11fa11f9120c11eb11f611ea124b124a124911f2124711f9120311e2120211e511ff11e311fe11e111fc11df11ee123a123911db12371236123511f3123310e711f010df122f11d8122d11d3122b11d3122910d3122711c9122511dc11db11df11da11ca11d111d111d611cf11d411d111d611cf11ce11cd11cd11bb11d211ca11ca11ba11c711b711ba11b911c211c1120911bf11bf11bd11c211bc12031202120111b711ff11bb11fd11b411fb11fa11f911b111f711f611f511f411f311f211b010a611ef11ee11ab11ec11eb118d11e9119b11a611a311a411a111a11185119f119d119d119c119c119a119a11981198117f1196119511941193119211891190118911881187118a11841184118311c911801180117f118411811182117f117f117e117d116b11bd117911bb11ba1178115d117611741172117311711170116f11b011af116d11ad11ac11ab11691150111e115e114d115d0e59115c114f115a0f44115811431154110e114811431143114a114a1148114811061150110410dc0e41114d1140114b113f114a0e431148113b113e1139113711361136113910f70f121137113611361133117b11321132113011771134117511f01132112f112f10c3112d112d112b112a112a116a1169116811671166116510da110d116210ff11091109110811071106110510f7110b1105110a110310ff10fd10fd10fb10fa1150114f114e114d10ff114b114a10fc10f510f410e410fc0ec211430ec010ff10f8113f113e113d113c10f210b010f8113810ef1136113510ec10f2113210ea1130112f10d5112d112c112b112a1129112810e010df1125112410dc1122112110dd111f10dc10dc10d910d910d810d810d610d610d5111510cd111310d010ce10ce110f10cd110d10ca10ca10c9110910c7110710c411051104110310c1110110bf10be10bd10fd10fc10ba10b910b810af10b410f610b410ad10f310b010b010ad10ae10ad10ac10aa10eb10ea10a810e810e710a510a410a310a210a1109f109f109e109d109c109b109910991098109610961094109410931092108a108a108f108e108d108b108a108a108310881087108610831082108310820c8a107e107e10661061107a107b10641078107810771076105d107410721071107110630ffb106e106d106c104f106a105c10a90ff31059105810a5101610480c5a1013101210511010104f0e4b1042100c100b0fe3104010081048100a104a1004104a1006104810041044100210480e270fd40fd30ffd0ffc10850ffa10830ed410810ff610370ff4103c0ff2103a0ff010370fea102f0fe8102e0fea0e321015102f102d102e102b102c100a106b10071069100610671004100c10010e100fff0ffe106010060c2b1004100310020c291002100110570ff3105510540ff11052105110500ff6104e104d0baf0fee0fed0ffb0feb0ff00ff80fe30ff70ffb0fe00ff40fe30fe60ff10fe70fef0fed0fdd0fec0fdb0fea0fed0ff40feb0fdc0fdf0fdb0fd50fe60fe60fe40fd50fe20fe20fe10fd110270fdd10250fce10230fdb0fda0fcd0fd80fd70fca0fcf0fd20fd30fd70fd00fd00fcf0fd30fc70fc60fc510110d8c100f100e0fbf0fb9100b100a10090fb50fba0eb60fbc0fbb10031002100110000fb10fb00ffd0fae0ffb0fa70ff90f950ff70e910ff50e770e750f8f0f940f8d0fae0f8c0fed0f8a0fa20f9c0fa10f9f0f9f0f9d0e9c107b0f9b0d6f0d730f990f970f970f82102b0f990f910f960f900f8f11670f94106c0e7c0f790e6d0f890f790f190f8b0f690f890f870f870f860f860f850e620f810f800f800f7f0fc00f7e0f7d0f7c0f7a0f7a0f790f770f550e590e590f740f730f720e560f700f530e520f4c0fad0ba30fab0e530fa90f510fa70d1b0f5c0f4d0f4a0d4b0d1b0e470f460f470f560f460e440f440f560f410f440f400f3f0e3e0f3d0f3f0e410f860f3c0ad30f3a0f7d0d400b930e200b910e3b0cd80e3910000f3a0e130e360edd0f7f0f7e0e330bcb0f330be70f300f310f770e120f750f740f110ac70f2e0fec0e170fea0f2a0f6c0f6b0fe60f130f680f670ad30d120fe00ffb0ee10ccd0fdc0abd0abc0abd0abc0f5b0f5a0fd50a790cae0b780ab80b730b770ed10f510ee70f4f0ee70ccb0ab40f4b0f4a0a720b6c0cbc0cc00cc00a6f0cbd0cbd0cbc0cbd0cbc0fba0c6c0fb80dab0dcb0da90fb40bbf0f360aa70f340cc00f320f310cbd0ed80ca10dbd0baa0d9b0f2a0ed00f280c960ccb0ed20e960f230ccb0e930ed20ed20ed00ed00caf0ed80ed80ec20c870ed40ec00ed40da80ed20dbd0e870dbd0eb80ec00eb60e7e0ec20eb40ec20eb20eb40eb00eb80eb10eb00eb40db60b9e0eb20eb10eb00ea90ea80d8b0d9b0c960d9c0d870d850c860d830c850d850c950ea80c930ea40c8a0d8d0ea20ea20e9a0ea40e980ea40e9c0e9c0e9a0d990c730e980e960e960e950e990e920e960e900e960c7d0e920c790d230b7d0e900d8e0e760d8d0e860e850e840e870e870e850e850e840e840e830e820e600d5d0e7e0e7e0d650d5d0e7a0e7a0e780e780e770e760e750e740e730e720e500e700b620d650d600e570e560d620d600d5d0d480d600c5b0d540d480e480d520d450c560d4f0e4b0d540d4d0d4d0c140e4b0c4d0d4b0c550e480ccf0e450b420d410e420d4d0b100d420d280e3e0e410e410c3e0d460e390e3c0e3b0e3c0d370e390e390e380e370e360e350e330e370d160e300e340a3b0e180cb50b320ebf0e160d130d160e2c0e6d0bbf0e2a0eaf0e280be50a6f0a6f0a6d0a6c0a6b0a6b0a6a0e960e5a0e540bcf0a530bcf0cc80ae00ec10a600df00b840af60a530b770ac80cc00ee70cb00cd60e860e4b0a640e440ae00a570caa0bbf0bbf0ab10ca40a610e860caf0aeb0abc0aeb0e760a570bb30cad0e370e360e350ebe0e330bc30baf0bdb0a530ec10e2d0ebf0ae00ad30e290ad30ebf0ca80ca80bb60e230bb50ca30bb70ca20ca10a4a0a940ccb0c8a0ccb0aca0c870b8b0b8f0aca0b8e0ea90ca10bcf0b9c0bab0baa0baa0db80b9d0cc00ac00bb60b990cbd0e6d0b7d0b950c950e3a0db60b790b9b0a1e0b9f0e920c7c0e900b8e0b740b9c0a3a0b8e0e850c740e3f0b8a0e810dab0e7f0da90ba90c790a350b850c7d0c7c0e330da10a760e780c770b8a0e750d7a0b820d9a0b850b8e0e700b2a0f670b7a0b780a890b290c230b750c8e0c6a0c6e0e640d680b770d700b760a750a740b6c0ccd0b770b6b0c6a0e3c0c2f0a6d0d6709ad0a700b280d570c560b760d540a600b680b670b260c5b0b5f0b650b200d560c210c4d0b1d0d530bf20c550b1b0d480b190b5c0ead0b1b0d910d460f330d4f0b530b520b510b570b130b150c260d3e0dc30b520c170c210d810c230d750c1e0c210dc60e210d400db30c230c930c1a0b170c1a0bd80b400dab0c1f0d790c1e0d680c1d0d750c920ae90c170d620c1a0bda0c150bef0b180bcf0d6f0c9f0d2b0da10d6b0c830d690d630d670d610bb70d5f0b110c7b0c7a0bcd0d5f0bc2097d0d770ab20d750da60c8309770c810d550a630d8d0d520d510cad096f0d890ae00bc00c840c890be70d8b0d810d8109710ae60c860aa70d7c0d5b0d7a0c810c7c0d770bab0ecf0d340d330d370ac70d300dc70ac00ec30bdb0bdb0ec00bbf0ae00ad20d2b0d2a0d290d280bb70d260d250db70bb70c6d0bb50d6f0bcf0bb50b9f0b9f0b9e0bb50baf0c5a0ab20bbf0c6009560c5e0c5d0bbf0bab0b910abd0bbf0b8e0c7d0bbf0ba90bb70bb60d9d0c500b830c4e0d4d0bb60bb70bb60c510c480bb30b7d0c4f0b7b0b4a0baf0b7f0b970b850bab0bab0b8e0d3d0d3e0b830b910d3b0a2a0b930b9f0d7f0b8f0b7d0aa40d750b9c0b8b0b850b760a8d0b740b840b2a0b990a990b830c2b0b840b6f0b820e650b7e0b670b670b610b7e0d650b630a1f0b7b0b7a0b790b5f0b770b730b650a090b670b5f0b130d4a0b7e092c0a560b600a2a0b6f0b5a0a070b5e0a1b0b570b520b670b590b690aff0c2109e10c1f0e400b540db50b610db30c190b510b5d0b5c0b5c0b5a0b110af70c15094f0b4b0af3095a0af10b460af30c250af10b540af60b510be709120aed0c1e0d2609150af10d220d220b3f0af60b3f0c0f0d1d0ad90b9c0ccd0cac0bdb0bda09e10b900c090b100ce30b920c0709cd0aeb0b330c0b0ae10ad50ad30ade09c209c30c9e0ad20b840ad10ac809bd0ad50b010ad90ad10bc009bd08c60cc90cc80b0109c20bcb0bc20ac70c740ac608bd0ab50af60c6f0ad60ac60b8e0ac50bb50ab00bc30aae09b70bb709b70bb50abc0aba0b8209a80baa09b70cbd0aa40c790c780ac00abd08bd09a90bab0baa0c7c09a90c7a09a20ae00aa70ba70ab20ba50ab10b9f0aad0ae00ab20b9f0bcf0aca0bcf0b970aa70b950aa50b930db10b91099b0b8f09910a6d0dab0b8b0da90da80aa60aca0a890aa70bbf0aa70aa60abd0a900b830a960b7d0a9e0abd0a940a9c0a9c0aa709420b790a9a0aa40a850bb70b970b9b0a820ab10a8b0b970a8b0a7a0c410a8a0a8a0bab09850baa0a790a8d0a700a9509810a8e0d7b0a6c097f0a7809770aa40a6c0a980a810a8c097b0a950b290b2809790b82096d0a9809760a700a210a8309720a690d670b7a0a650b8e0a760b770a6f0a890a720b670a6d0b65096b0b840c5b0a150a6d0c590b5c0b5d0b5a0a7b0a5a0b2d0b630a550a560b540a580a570a570a5d0a62095c0a540b520a500b5f0a090a590a580b5c0a4f0b510a560a4e0b010a5808e90a590b190a4d0b500a560c0d0a4f0b470a490a450c2a0a450b480a430b450b010a470a910a430a400a420ae00a440a3d0b3c09e50b3e0af10a3d0b06088a0af70cb80cfd0b370ae90b3a0c7708e10af30a380a960b1408db0b340cab0b110a7f0ae009c70ad60aff08d80b9d0b150ae809d709cb0a880b970bce0ce5086a0a5d0c680ac70b0109eb09a80adb09eb08ed08b609c10ade0adc0ac409670a6c09b60ae809bc08b50a750a7e0cd709e009cd0abf0a570bc30ad108db0cc70bbf0cc90bcb09aa08c90ac70abc08a10bb708a90ac70a4d09990ac50aa70a640aa508d10aa70a610aba0ad10ad20d630c3e0d6109b90a430aa60ab10aa40bae0aca0d590ac80bab0cb00d550ac70d5308900b960ab20aa608b00aad08c00d4b0b620ba90ca209850abc0abb0a83098d09b80aa50aa7099d0aa409b80abd0ab00aa00b9a08b6098f0ab20ab10ab00a9a0a980a98098d0a900a9a0a8d09900b8b0b860aa40b8409770aa609780a8a08870aa20a880a340c6f0aa50a830aa40a7f0a9c087f0b790a7d0a860a7d0a86096d0a9a097c0a3c0a7a0a9409790a940a8d0a910a700a8f09710a8e0a780a8a096f0a8909730a8609650a740a6d0a72096e0a6c0bdd09760a690a690a650a6209630a620c4b0a6b0a650a5a0c470a5809610a5609620a5409f50a610a130a5a0a580a5e0a5c0a52095a0a5a0a590a52081e0a50081e0a53094c0a580a4b0a4a09520a5209530a510a4b0a4e0a4e0a4e0baf08510a4a0a4309dc0a4e0a400a4009c90a4a09490b2109c50a3e08d10a44084209e609c50b1908cb0a3e09c10a3c07f30a3a08ca0a360b8b0a3509050a3409b609090c090a3008c2080509c708bd0b0308c809d309c60aff08b909bb09b009cf09ca09cd08b90af709bc0b7909c00bf309c20b7508bf08f609b00b7108c70b6f08ba07f608b509b308f109b209b00b6709b209a908eb0b6309b40b6109b207ef09a90b5d08e1096b08e008aa08eb0bb709a0099e09dc089c099a099a0a35096507e109e7099407b7099307e30a2d089a0a2b0bb00a290bb90998089609dd0b2f09dc08da09930b8c098c099008b2085709d408a3098b0b2b09880b290982089f0989098809830b9d0a0f0ba50983088a097d089a0a090b1f0a07097c09b7095109b60b850861088109b2079d09af0b17087e079b095c088f095b0a1109f50b7b087a084209580a81087e0a04088d0938088a083c087f08850afe0a060790083c0afa0afd08760881087409f909440a7309f1091709460a0e09650b670af0087b0aee09310b62082c098e09ee0930087609e6096508670b59096508720874092109700921095f082209df0b5309dd0917092d093c09d9081d085b0bed0958091709d30b3909d10913086409130864081809210817095309990860092307e60812094d085b08da08140b340b280b32080f0947080d080e08ff094909e30b2c080f090508fb08050995081108fc0810080508d2091b0940080308f60bbd0804080007e009050b15091907de07ff08d608ed097b08ec08eb07fc091208ce07f607fb0910098408f007f507d408eb091007f307c4090707c107f209030aed07fb0aeb0af40ae908fa07ed07ee08b607ee07eb090508ed07e807e408bc07eb08f207e508f107e508fa07e407e608f607ee07e208f108d507df07e008ed07dd08f207dd08ed08e707db07dc08e908cd07ef08cb08ed07d90aca07d20ac807d7089c07d407d508e4089608d908e707d307ca0abd08ce08e2092907ce08cc088f08dd091a08ca08da07ca07ca08dd08d708d607ce08d408c308d6089708c008d4091508be08bd08d007ca07c408b80aa308ba084f090b08c208c20a9f08b40a970905083708b00a8d089e083d089c0a89077f0a87083a0a85083b08350a8808fd07a00a410a840a8309110a81077f079c0a7e082f0842089a090908230907087408280a130928083f09260a31092c08290928085307910a6f078b088d0926083908820a6909ee081f088f0a6708350785087a08e2078308310788080708600871087108b5082808810a520a27090e087d085b07fe0828085708700807081b083c08190a2108f8082c08170803086408020a410801080c07fd0a3d082708f20823081406e2085c08250a32080707f10a0307f707eb08450a27085707e9080d0864085307e907eb07f20a280a530a2607e90a2208b508da07ef081407ee07f707f707e20a1b07f507e7081008ae07e307e507f30854090e080307dc09e507db07da07e209e107e007df07d609dd07da084607de07ff07dd07db07db07da08ff09c007fc089f07d507fc07fb0a9707fb07fb07fb07c507f707f107f707c307f307f307f4096f07f1083407ec07fd096a07e608c9088f07ee07b807e007bf07ec082d07ed07b907e907b707ee088707de082a07a0088307e8088407a0099507dd07af087009b707e5095107e307ad082f07a707df08a3082b07d307d3097307ca07d207ce07e507d007a1079707a307c409a407cf079f07c409a007c0099f09a808110815099b07c0099c07be099707c107c107c0079607c3078907c209920992097b07b8079307bb098f0817098a084a078b08900989084a078807b8078b074c078907b207e4074c0911098507af095c0787083a084e08fe0781082807dd083208f9097a08a10742097708200975077d077d081c077f0778096f073d096d086e096d077306f1086b07d00816096708140770081807cb0810076d07e408360814083508120811076d076b076b080f0768076b0802073107db076607600765076107630768082b0760087f07fe06b80761075b075f0827075e0801075b06b707f607580757073107b108a90759070d092507f90934081a080407ed0751080709ce0905074d078d074c08d707910801081807a507f607870915091f091307b90911081d090f08c9080d07dd080c08c506ce079b09110799080c069d090e0766080206a406ce07410795078e079308a907d806a0087f079108e8069708fd06870832077008f9069208f7073306cd07bb078907a907880769078507850785078407ef07a5078407d5081e0686075306a106b5077f06fd06e107d6069f07b407bb08a107b90770080f07b40778089e077106b5066107730757073108110754067c077107c906af076f076d069306a008930761073707a9067b06a107c107b406ee08b807be084c06380762048e07fc088606d9062c0761075f06e7075e06c3075c0702075b08a9065a07fa07f506dc0682069d08c5072d07880699067e08cc05db07ee06fd06cb06a306f6071907970683074406640742067506c6076406d106e2092e0625092c076f092a06540928078306460614068e06c7077509210774065206bf091d087a07d70856085306b90653068c06510774060a077209110638070b06320614090c0776067a064306b50641084c065d084a065b07c6065b07c40659075e07010672079f07ba05f706af0636081506d0066f082907b6063607b007670741060306a406aa05f5061f083705a606a206d307a80632066406310661067f062c067d069d0681061a06ed061d0643082a07b1062c065306e3073006750677072d06e7068e067305e5062006750733068806230798060a05f20795079005e506090673061b06230605053f078c06da081406660788061d061607f10638061606070683068105db0694078506ac05d3070e05d506110635067a066107340733068406070778065a060706d7060a061f05cb05c30778)
    (H:=0x80008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000800080008000) (by unfold high enc; decide +kernel) (by decide) (by unfold totals word; decide +kernel) (by apply fork (n:=6) <;> apply fork (n:=5) <;> apply fork (n:=4) <;> (unfold safe twice avoid; decide +kernel)) h h'

theorem main : H1 → H2 → OMA.R_oeis_a383586_R1_H2_R2.H2 := by
  intro small middle S
  have large : 17496 < S → ¬ diameterAtMost S 10 := by
    intro lo
    by_cases h : S < 215164
    · exact middle S lo h
    · exact far10_pair S (by omega)
  have nine : 6880 < S → ¬ diameterAtMost S 9 := by
    intro lo
    by_cases h : 17496 < S
    · intro hd
      exact large h (fun a ha => canEmptyWithin_mono (by decide : 9 ≤ 10) (hd a ha))
    · exact small S lo (by omega)
  have eight : 2876 < S → ¬ diameterAtMost S 8 := by
    intro lo
    by_cases h : 6880 < S
    · intro hd
      exact nine h (fun a ha => canEmptyWithin_mono (by decide : 8 ≤ 9) (hd a ha))
    · exact range8 S (by omega) (by omega)
  refine ⟨?_,fun h => not_hasDiameter_of_not_diamAtMost (eight h) le_rfl,
    fun h => not_hasDiameter_of_not_diamAtMost (nine h) le_rfl,
    fun h => not_hasDiameter_of_not_diamAtMost (large h) le_rfl⟩
  intro h
  by_cases e : 2876 < S
  · exact not_hasDiameter_of_not_diamAtMost (eight e) (by decide)
  · exact not_hasDiameter_of_not_diamAtMost (range7 S (by omega) (by omega)) le_rfl

end OMA.R_oeis_a383586_R1_H2_R2_H2_R1
