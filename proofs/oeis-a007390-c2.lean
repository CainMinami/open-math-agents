import OMAStatements.S_oeis_a007390_c2

namespace OMA.P_oeis_a007390_c2

open OMA.S_oeis_a007390_c2

/-! ### Part 1: Barker's recurrence and generating function for `a` -/

private lemma lucas_rec (n : ℕ) : lucas (n + 2) = lucas (n + 1) + lucas n := by
  unfold lucas
  have h1 := Nat.fib_add_two (n := n)
  have h2 := Nat.fib_add_two (n := n + 1)
  rw [show n + 2 + 1 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega]
  rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega] at h2
  omega

private lemma a_rec (n : ℕ) (hn : 7 < n) :
    a n = a (n - 1) + 3 * a (n - 2) - 2 * a (n - 3) - 3 * a (n - 4) + a (n - 5) + a (n - 6) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
  simp only [show k + 8 - 1 = k + 7 by omega, show k + 8 - 2 = k + 6 by omega,
    show k + 8 - 3 = k + 5 by omega, show k + 8 - 4 = k + 4 by omega,
    show k + 8 - 5 = k + 3 by omega, show k + 8 - 6 = k + 2 by omega]
  have hL : lucas (k + 8) = lucas (k + 7) + 3 * lucas (k + 6) - 2 * lucas (k + 5) -
      3 * lucas (k + 4) + lucas (k + 3) + lucas (k + 2) := by
    have r2 := lucas_rec (k + 2)
    have r3 := lucas_rec (k + 3)
    have r4 := lucas_rec (k + 4)
    have r5 := lucas_rec (k + 5)
    have r6 := lucas_rec (k + 6)
    linarith
  have hB : b (k + 8) = b (k + 7) + 3 * b (k + 6) - 2 * b (k + 5) -
      3 * b (k + 4) + b (k + 3) + b (k + 2) := by
    unfold b
    have hpar : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hpar with hp | hp <;> simp [hp, show ¬(k + 8 = 1) by omega,
      show ¬(k + 7 = 1) by omega, show ¬(k + 6 = 1) by omega, show ¬(k + 5 = 1) by omega,
      show ¬(k + 4 = 1) by omega, show ¬(k + 3 = 1) by omega, show ¬(k + 2 = 1) by omega] <;> omega
  unfold a
  linarith

private lemma a_gf :
    let X : PowerSeries ℤ := PowerSeries.X
    (1 - X) ^ 2 * (1 + X) ^ 2 * (1 - X - X ^ 2) * PowerSeries.mk a =
      X ^ 4 * (4 + X - 2 * X ^ 2 - X ^ 3) := by
  intro X
  have hpoly : (1 - X) ^ 2 * (1 + X) ^ 2 * (1 - X - X ^ 2) =
      1 - X - 3 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 - X ^ 5 - X ^ 6 := by ring
  have hrhs : X ^ 4 * (4 + X - 2 * X ^ 2 - X ^ 3) =
      4 * X ^ 4 + X ^ 5 - 2 * X ^ 6 - X ^ 7 := by ring
  rw [hpoly, hrhs]
  ext n
  have hmk : ∀ k, PowerSeries.coeff k (PowerSeries.mk a) = a k := fun k => PowerSeries.coeff_mk k a
  have hX : ∀ (k : ℕ) (f : PowerSeries ℤ),
      PowerSeries.coeff n (X ^ k * f) = if k ≤ n then PowerSeries.coeff (n - k) f else 0 :=
    fun k f => PowerSeries.coeff_X_pow_mul' f k n
  have hc : ∀ (c : ℤ) (k : ℕ),
      PowerSeries.coeff n ((c : PowerSeries ℤ) * X ^ k) = if n = k then c else 0 := by
    intro c k
    rw [show (c : PowerSeries ℤ) = PowerSeries.C c from
      (map_intCast (PowerSeries.C : ℤ →+* PowerSeries ℤ) c).symm,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> ring
  have hmul : PowerSeries.coeff n
      ((1 - X - 3 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 - X ^ 5 - X ^ 6) * PowerSeries.mk a) =
      a n - (if 1 ≤ n then a (n - 1) else 0) -
        3 * (if 2 ≤ n then a (n - 2) else 0) +
        2 * (if 3 ≤ n then a (n - 3) else 0) +
        3 * (if 4 ≤ n then a (n - 4) else 0) -
        (if 5 ≤ n then a (n - 5) else 0) -
        (if 6 ≤ n then a (n - 6) else 0) := by
    have hexp : (1 - X - 3 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4 - X ^ 5 - X ^ 6) * PowerSeries.mk a =
        PowerSeries.mk a - X ^ 1 * PowerSeries.mk a -
          PowerSeries.C 3 * (X ^ 2 * PowerSeries.mk a) +
          PowerSeries.C 2 * (X ^ 3 * PowerSeries.mk a) +
          PowerSeries.C 3 * (X ^ 4 * PowerSeries.mk a) -
          X ^ 5 * PowerSeries.mk a - X ^ 6 * PowerSeries.mk a := by
      simp only [map_ofNat]; ring
    rw [hexp]
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul, hX, hmk]
  have hr : PowerSeries.coeff n (4 * X ^ 4 + X ^ 5 - 2 * X ^ 6 - X ^ 7) =
      (if n = 4 then 4 else 0) + (if n = 5 then 1 else 0) -
        (if n = 6 then 2 else 0) - (if n = 7 then 1 else 0) := by
    rw [show (4 * X ^ 4 + X ^ 5 - 2 * X ^ 6 - X ^ 7 : PowerSeries ℤ) =
          ((4 : ℤ) : PowerSeries ℤ) * X ^ 4 + ((1 : ℤ) : PowerSeries ℤ) * X ^ 5 -
            ((2 : ℤ) : PowerSeries ℤ) * X ^ 6 - ((1 : ℤ) : PowerSeries ℤ) * X ^ 7 by
          push_cast; ring]
    simp only [map_add, map_sub, hc]
  rw [hmul, hr]
  match n with
  | 0 => norm_num [a, lucas, b, Nat.fib]
  | 1 => norm_num [a, lucas, b, Nat.fib]
  | 2 => norm_num [a, lucas, b, Nat.fib]
  | 3 => norm_num [a, lucas, b, Nat.fib]
  | 4 => norm_num [a, lucas, b, Nat.fib]
  | 5 => norm_num [a, lucas, b, Nat.fib]
  | 6 => norm_num [a, lucas, b, Nat.fib]
  | 7 => norm_num [a, lucas, b, Nat.fib]
  | k + 8 =>
    have h := a_rec (k + 8) (by omega)
    simp only [show 1 ≤ k + 8 by omega, show 2 ≤ k + 8 by omega, show 3 ≤ k + 8 by omega,
      show 4 ≤ k + 8 by omega, show 5 ≤ k + 8 by omega, show 6 ≤ k + 8 by omega,
      show ¬(k + 8 = 4) by omega, show ¬(k + 8 = 5) by omega,
      show ¬(k + 8 = 6) by omega, show ¬(k + 8 = 7) by omega, ↓reduceIte]
    linarith

/-! ### Part 2: Path independent sets count = `F(n + 2)` -/

private def IsPathIndep (n : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ i : ℕ, (h : i + 1 < n) → ¬ (⟨i, by omega⟩ ∈ S ∧ ⟨i + 1, h⟩ ∈ S)

private instance (n : ℕ) (S : Finset (Fin n)) : Decidable (IsPathIndep n S) := by
  unfold IsPathIndep
  exact decidable_of_iff
    (∀ i : Fin n, (h : i.val + 1 < n) → ¬ (i ∈ S ∧ ⟨i.val + 1, h⟩ ∈ S))
    ⟨fun h i hi => h ⟨i, Nat.lt_of_succ_lt hi⟩ hi, fun h i hi => h i.val hi⟩

private def pathIndepSets (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (IsPathIndep n)

private def restrictFin {m n : ℕ} (h : m ≤ n) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m => (⟨i.val, by omega⟩ : Fin n) ∈ S

private def liftFin {m n : ℕ} (h : m ≤ n) (S : Finset (Fin m)) : Finset (Fin n) :=
  S.map ⟨fun i => ⟨i.val, by omega⟩, fun i j hij => Fin.ext (by simpa using congrArg Fin.val hij)⟩

private lemma mem_liftFin {m n : ℕ} (h : m ≤ n) (S : Finset (Fin m)) (x : Fin n) :
    x ∈ liftFin h S ↔ ∃ hx : x.val < m, (⟨x.val, hx⟩ : Fin m) ∈ S := by
  simp only [liftFin, Finset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i.isLt, hi⟩
  · rintro ⟨hx, hi⟩; exact ⟨⟨x.val, hx⟩, hi, rfl⟩

private lemma restrictFin_liftFin {m n : ℕ} (h : m ≤ n) (S : Finset (Fin m)) :
    restrictFin h (liftFin h S) = S := by
  ext i
  simp [restrictFin, mem_liftFin]

private lemma pathIndepSets_card (n : ℕ) : (pathIndepSets n).card = Nat.fib (n + 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      have : pathIndepSets 0 = {∅} := by
        ext S; simp [pathIndepSets, IsPathIndep, Finset.eq_empty_of_isEmpty]
      simp [this, Nat.fib]
    | 1 =>
      have hcard : (pathIndepSets 1).card = 2 := by decide
      simp [hcard, Nat.fib]
    | m + 2 =>
      let top : Fin (m + 2) := ⟨m + 1, by omega⟩
      let S0 := (pathIndepSets (m + 2)).filter fun S => top ∉ S
      let S1 := (pathIndepSets (m + 2)).filter fun S => top ∈ S
      have hpart : (pathIndepSets (m + 2)).card = S0.card + S1.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext S; simp [S0, S1]; tauto
        · rw [Finset.disjoint_left]; intro S h0 h1
          exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
      have hS0 : S0.card = (pathIndepSets (m + 1)).card := by
        refine Finset.card_bij (fun S _ => restrictFin (by omega) S) ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hP, _⟩
          have hP' := (Finset.mem_filter.mp hP).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
          simp only [restrictFin, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hP' i (by omega)
        · intro A hA B hB hEq
          have hAt := (Finset.mem_filter.mp hA).2
          have hBt := (Finset.mem_filter.mp hB).2
          ext x
          by_cases hx : x.val < m + 1
          · have := Finset.ext_iff.mp hEq ⟨x.val, hx⟩
            simpa [restrictFin] using this
          · have : x = top := Fin.ext (by dsimp [top]; omega)
            rw [this]; simp [hAt, hBt]
        · intro T hT
          have hT' := (Finset.mem_filter.mp hT).2
          refine ⟨liftFin (by omega) T, ?_, restrictFin_liftFin _ T⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · intro i hi ⟨ha, hb⟩
            rw [mem_liftFin] at ha hb
            exact hT' i hb.1 ⟨ha.2, hb.2⟩
          · rw [mem_liftFin]; rintro ⟨h, _⟩; dsimp [top] at h; omega
      have hS1 : S1.card = (pathIndepSets m).card := by
        refine Finset.card_bij (fun S _ => restrictFin (by omega) S) ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hP, _⟩
          have hP' := (Finset.mem_filter.mp hP).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
          simp only [restrictFin, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hP' i (by omega)
        · intro A hA B hB hEq
          have hAt := (Finset.mem_filter.mp hA).2
          have hBt := (Finset.mem_filter.mp hB).2
          have hAm : (⟨m, by omega⟩ : Fin (m + 2)) ∉ A := fun hm =>
            (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2 m (by omega) ⟨hm, hAt⟩
          have hBm : (⟨m, by omega⟩ : Fin (m + 2)) ∉ B := fun hm =>
            (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2 m (by omega) ⟨hm, hBt⟩
          ext x
          by_cases hx : x.val < m
          · have := Finset.ext_iff.mp hEq ⟨x.val, hx⟩
            simpa [restrictFin] using this
          · by_cases hx2 : x.val = m
            · have : x = ⟨m, by omega⟩ := Fin.ext hx2
              rw [this]; simp [hAm, hBm]
            · have : x = top := Fin.ext (by dsimp [top]; omega)
              rw [this]; simp [hAt, hBt]
        · intro T hT
          have hT' := (Finset.mem_filter.mp hT).2
          refine ⟨insert top (liftFin (by omega) T), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              Finset.mem_insert_self _ _⟩
            intro i hi ⟨ha, hb⟩
            rw [Finset.mem_insert, mem_liftFin] at ha hb
            rcases ha with ha | ⟨ha1, ha2⟩
            · have := congrArg Fin.val ha; dsimp [top] at this; omega
            · rcases hb with hb | ⟨hb1, hb2⟩
              · have := congrArg Fin.val hb; dsimp [top] at this
                change i < m at ha1; change i + 1 = m + 1 at this; omega
              · exact hT' i hb1 ⟨ha2, hb2⟩
          · ext i
            simp only [restrictFin, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, mem_liftFin]
            constructor
            · rintro (heq | ⟨_, hi⟩)
              · have := congrArg Fin.val heq; dsimp [top] at this; omega
              · exact hi
            · intro hi; right; exact ⟨i.isLt, hi⟩
      rw [hpart, hS0, hS1, ih (m + 1) (by omega), ih m (by omega)]
      have hfib := Nat.fib_add_two (n := m + 2)
      rw [show m + 1 + 2 = m + 3 by omega, show m + 2 + 1 = m + 3 by omega] at hfib ⊢
      rw [show m + 2 + 2 = m + 4 by omega] at hfib ⊢
      have hf2 := Nat.fib_add_two (n := m + 1)
      rw [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega] at hf2
      omega

/-! ### Part 3: Characterization of `cycleGraph n` adjacency and independent sets -/

private lemma mod_add_one {n a : ℕ} (ha : a < n) :
    (a + 1) % n = if a + 1 < n then a + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show a + 1 = n by omega, Nat.mod_self]

private lemma mod_sub_one {n a : ℕ} (ha : a < n) (hn : 1 ≤ n) :
    (a + n - 1) % n = if a = 0 then n - 1 else a - 1 := by
  split_ifs with h
  · subst h; simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
  · rw [show a + n - 1 = (a - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : a - 1 < n)]

private lemma mod_sub_mod {n a g : ℕ} (ha : a < n) (hg : g < n) :
    (a + n - g) % n = if g ≤ a then a - g else a + n - g := by
  split_ifs with h
  · rw [show a + n - g = (a - g) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : a - g < n)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma mod_add_mod {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a + b) % n = if a + b < n then a + b else a + b - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · conv_lhs => rw [show a + b = (a + b - n) + n by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a + b - n < n)]

private lemma cycleGraph_adj_iff {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u v ↔
      (u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hsub : ∀ x y : Fin (m + 3), (x - y : Fin (m + 3)).val =
      if y.val ≤ x.val then x.val - y.val else x.val + (m + 3) - y.val := fun x y => by
    rw [Fin.val_sub]; exact by
      have := mod_sub_mod x.isLt y.isLt
      rwa [show (m + 3 - y.val) + x.val = x.val + (m + 3) - y.val by omega]
  have hcadj : (SimpleGraph.cycleGraph (m + 3)).Adj u v ↔
      u ≠ v ∧ (u - v = 1 ∨ v - u = 1) := by
    have h : (SimpleGraph.cycleGraph (m + 1 + 2)).Adj u v ↔ u - v = 1 ∨ v - u = 1 :=
      SimpleGraph.cycleGraph_adj
    exact h.trans ⟨fun h1 => ⟨fun heq => by subst heq; simp at h1, h1⟩, fun h1 => h1.2⟩
  rw [hcadj]
  constructor
  · rintro ⟨_, h | h⟩
    · right
      have hv : (u - v : Fin (m + 3)).val = 1 := by
        rw [h, Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      rw [hsub, mod_add_one v.isLt] at *
      split_ifs at hv ⊢ <;> omega
    · left
      have hv : (v - u : Fin (m + 3)).val = 1 := by
        rw [h, Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      rw [hsub, mod_add_one u.isLt] at *
      split_ifs at hv ⊢ <;> omega
  · intro h
    refine ⟨?_, ?_⟩
    · intro heq; subst heq; rw [mod_add_one u.isLt] at h; split_ifs at h <;> omega
    · rcases h with h | h
      · right; apply Fin.ext; rw [hsub, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        rw [mod_add_one u.isLt] at h; split_ifs at h ⊢ <;> omega
      · left; apply Fin.ext; rw [hsub, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        rw [mod_add_one v.isLt] at h; split_ifs at h ⊢ <;> omega

private lemma isCycleIndep_iff_shift {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    IsCycleIndep n S ↔ ∀ i : Fin n, ¬ (i ∈ S ∧ (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∈ S) := by
  unfold IsCycleIndep
  constructor
  · intro h i ⟨hi, hnext⟩
    exact h i hi _ hnext ((cycleGraph_adj_iff hn i _).mpr (Or.inl rfl))
  · intro h u hu v hv hadj
    rcases (cycleGraph_adj_iff hn u v).mp hadj with h1 | h2
    · exact h u ⟨hu, by convert hv using 1; exact Fin.ext h1⟩
    · exact h v ⟨hv, by convert hu using 1; exact Fin.ext h2⟩

private lemma cycleIndepSets_card {n : ℕ} (hn : 3 ≤ n) :
    ((cycleIndepSets n).card : ℤ) = lucas n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  let top : Fin (m + 3) := ⟨m + 2, by omega⟩
  let S0 := (cycleIndepSets (m + 3)).filter fun S => top ∉ S
  let S1 := (cycleIndepSets (m + 3)).filter fun S => top ∈ S
  have hpart : (cycleIndepSets (m + 3)).card = S0.card + S1.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext S; simp [S0, S1]; tauto
    · rw [Finset.disjoint_left]; intro S h0 h1
      exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
  have hS0 : S0.card = (pathIndepSets (m + 2)).card := by
    refine Finset.card_bij (fun S _ => restrictFin (by omega) S) ?_ ?_ ?_
    · intro S hS
      have hC := (isCycleIndep_iff_shift (by omega) S).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ⟨ha, hb⟩ => ?_⟩
      simp only [restrictFin, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hC ⟨i, by omega⟩ ⟨ha, by convert hb using 1; apply Fin.ext; dsimp; exact Nat.mod_eq_of_lt (by omega)⟩
    · intro A hA B hB hEq
      have hAt := (Finset.mem_filter.mp hA).2
      have hBt := (Finset.mem_filter.mp hB).2
      ext x
      by_cases hx : x.val < m + 2
      · simpa [restrictFin] using Finset.ext_iff.mp hEq ⟨x.val, hx⟩
      · have : x = top := Fin.ext (by dsimp [top]; omega)
        rw [this]; simp [hAt, hBt]
    · intro T hT
      have hT' := (Finset.mem_filter.mp hT).2
      refine ⟨liftFin (by omega) T, ?_, restrictFin_liftFin _ T⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · refine (isCycleIndep_iff_shift (by omega) _).mpr fun i ⟨ha, hb⟩ => ?_
        rw [mem_liftFin] at ha hb
        have hlt : i.val + 1 < m + 2 := by
          have hai := ha.1
          by_contra hc
          have hmod := mod_add_one i.isLt
          have hbv := hb.1
          dsimp at hbv; rw [hmod] at hbv
          split_ifs at hbv <;> omega
        have hmod : (i.val + 1) % (m + 3) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        exact hT' i.val hlt ⟨ha.2, by convert hb.2 using 1; apply Fin.ext; dsimp; exact hmod.symm⟩
      · rw [mem_liftFin]; rintro ⟨h, _⟩; dsimp [top] at h; omega
  have hS1 : S1.card = (pathIndepSets m).card := by
    refine Finset.card_bij
      (fun S _ => Finset.univ.filter fun i : Fin m => (⟨i.val + 1, by omega⟩ : Fin (m + 3)) ∈ S) ?_ ?_ ?_
    · intro S hS
      have hC := (isCycleIndep_iff_shift (by omega) S).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ⟨ha, hb⟩ => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hC ⟨i + 1, by omega⟩ ⟨ha, by convert hb using 1; apply Fin.ext; dsimp; exact Nat.mod_eq_of_lt (by omega)⟩
    · intro A hA B hB hEq
      have hAt := (Finset.mem_filter.mp hA).2
      have hBt := (Finset.mem_filter.mp hB).2
      have hAC := (isCycleIndep_iff_shift (by omega) A).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
      have hBC := (isCycleIndep_iff_shift (by omega) B).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
      have hA0 : (⟨0, by omega⟩ : Fin (m + 3)) ∉ A := fun h0 =>
        hAC top ⟨hAt, by convert h0 using 1; apply Fin.ext; simp [top]⟩
      have hB0 : (⟨0, by omega⟩ : Fin (m + 3)) ∉ B := fun h0 =>
        hBC top ⟨hBt, by convert h0 using 1; apply Fin.ext; simp [top]⟩
      have hAm : (⟨m + 1, by omega⟩ : Fin (m + 3)) ∉ A := fun hm =>
        hAC ⟨m + 1, by omega⟩ ⟨hm, by convert hAt using 1; apply Fin.ext; dsimp [top]; exact Nat.mod_eq_of_lt (by omega)⟩
      have hBm : (⟨m + 1, by omega⟩ : Fin (m + 3)) ∉ B := fun hm =>
        hBC ⟨m + 1, by omega⟩ ⟨hm, by convert hBt using 1; apply Fin.ext; dsimp [top]; exact Nat.mod_eq_of_lt (by omega)⟩
      ext x
      by_cases hx0 : x.val = 0
      · have : x = ⟨0, by omega⟩ := Fin.ext hx0
        rw [this]; exact iff_of_false hA0 hB0
      · by_cases hxm : x.val ≤ m
        · have := Finset.ext_iff.mp hEq ⟨x.val - 1, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            show x.val - 1 + 1 = x.val by omega] at this
          exact this
        · by_cases hxm1 : x.val = m + 1
          · have : x = ⟨m + 1, by omega⟩ := Fin.ext hxm1; rw [this]; simp [hAm, hBm]
          · have : x = top := Fin.ext (by dsimp [top]; omega); rw [this]; simp [hAt, hBt]
    · intro T hT
      have hT' := (Finset.mem_filter.mp hT).2
      let lift1 : Finset (Fin (m + 3)) :=
        T.map ⟨fun i => ⟨i.val + 1, by omega⟩, by
          intro i j h; exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))⟩
      have hmem1 : ∀ x : Fin (m + 3), x ∈ lift1 ↔ 1 ≤ x.val ∧ ∃ hx : x.val - 1 < m, (⟨x.val - 1, hx⟩ : Fin m) ∈ T := by
        intro x; simp only [lift1, Finset.mem_map]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact ⟨Nat.succ_pos _, i.isLt, hi⟩
        · rintro ⟨h1, hx, hi⟩
          exact ⟨⟨x.val - 1, hx⟩, hi, Fin.ext (by change (x.val - 1) + 1 = x.val; omega)⟩
      refine ⟨insert top lift1, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Finset.mem_insert_self _ _⟩
        refine (isCycleIndep_iff_shift (by omega) _).mpr fun i ⟨ha, hb⟩ => ?_
        rw [Finset.mem_insert, hmem1] at ha hb
        rcases ha with ha | ⟨ha0, ha1, ha2⟩
        · have hia : i.val = m + 2 := congrArg Fin.val ha
          rcases hb with hb | ⟨hb0, _, _⟩
          · have := congrArg Fin.val hb; dsimp [top] at this; simp [hia] at this
          · simp [hia] at hb0
        · rcases hb with hb | ⟨hb0, hb1, hb2⟩
          · have hib : (i.val + 1) % (m + 3) = m + 2 := congrArg Fin.val hb
            rw [mod_add_one i.isLt] at hib
            split_ifs at hib; omega
          · have hlt : i.val < m := by
              change 1 ≤ (i.val + 1) % (m + 3) at hb0
              change (i.val + 1) % (m + 3) - 1 < m at hb1
              rw [mod_add_one i.isLt] at hb0 hb1; split_ifs at hb0 hb1 <;> omega
            have hmod : (i.val + 1) % (m + 3) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            exact hT' (i.val - 1) (by change 1 ≤ i.val at ha0; omega) ⟨ha2, by
              convert hb2 using 1; apply Fin.ext
              change i.val - 1 + 1 = (i.val + 1) % (m + 3) - 1
              rw [hmod]; omega⟩
      · ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hmem1]
        constructor
        · rintro (heq | ⟨_, _, hi⟩)
          · have := congrArg Fin.val heq; dsimp [top] at this; omega
          · exact hi
        · intro hi; right; exact ⟨Nat.succ_pos _, by change i.val < m; exact i.isLt, hi⟩
  rw [hpart, hS0, hS1, pathIndepSets_card (m + 2), pathIndepSets_card m]
  unfold lucas
  have hfib1 := Nat.fib_add_two (n := m + 2)
  have hfib2 := Nat.fib_add_two (n := m + 1)
  have hfib3 := Nat.fib_add_two (n := m)
  rw [show m + 2 + 2 = m + 4 by omega, show m + 2 + 1 = m + 3 by omega] at hfib1
  rw [show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega] at hfib2
  rw [show m + 3 + 1 = m + 4 by omega]
  omega

/-! ### Part 4: Maximum independent set size and count for `C_n` (`n ≥ 3`) -/

private def cycShift (n : ℕ) (i : Fin n) : Fin n :=
  if h : n = 0 then i else ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩

private def cycShiftEquiv {n : ℕ} (hn : 1 ≤ n) : Fin n ≃ Fin n where
  toFun i := ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  invFun i := ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  left_inv i := by
    have hi := i.isLt
    apply Fin.ext; dsimp
    rw [mod_add_one hi]
    split_ifs with h
    · rw [mod_sub_one h (by omega), if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]
    · rw [mod_sub_one (by omega : 0 < n) (by omega)]; simp; omega
  right_inv i := by
    have hi := i.isLt
    apply Fin.ext; dsimp
    rw [mod_sub_one hi (by omega)]
    split_ifs with h
    · rw [mod_add_one (by omega : n - 1 < n)]; split_ifs <;> omega
    · rw [mod_add_one (by omega : i.val - 1 < n)]; split_ifs <;> omega

private lemma cycleIndep_card_le {n : ℕ} (hn : 3 ≤ n) {S : Finset (Fin n)} (hS : IsCycleIndep n S) :
    S.card ≤ n / 2 := by
  have hC := (isCycleIndep_iff_shift hn S).mp hS
  let e := cycShiftEquiv (by omega : 1 ≤ n)
  have hdisj : Disjoint S (S.map e.toEmbedding) := by
    rw [Finset.disjoint_left]
    intro x hx hxe
    rcases Finset.mem_map.mp hxe with ⟨y, hy, rfl⟩
    exact hC y ⟨hy, hx⟩
  have hunion : (S ∪ S.map e.toEmbedding).card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (S ∪ S.map e.toEmbedding)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map] at hunion
  omega

private def evenSet (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val % 2 = 0

private def oddSet (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val % 2 = 1

private def shiftedOdd (n : ℕ) (g : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => ((i.val + n - g.val) % n) % 2 = 1

private lemma cycleIndep_max_even {m : ℕ} (hm : 2 ≤ m) :
    (cycleIndepSets (2 * m)).sup Finset.card = m ∧
    (cycleIndepOfCard (2 * m) m).card = 2 := by
  have hn : 3 ≤ 2 * m := by omega
  have hev_indep : IsCycleIndep (2 * m) (evenSet (2 * m)) := by
    rw [isCycleIndep_iff_shift hn]
    intro i ⟨h1, h2⟩
    simp only [evenSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [mod_add_one i.isLt] at h2; split_ifs at h2 <;> omega
  have hodd_indep : IsCycleIndep (2 * m) (oddSet (2 * m)) := by
    rw [isCycleIndep_iff_shift hn]
    intro i ⟨h1, h2⟩
    simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [mod_add_one i.isLt] at h2; split_ifs at h2; omega
  have hev_card : (evenSet (2 * m)).card = m := by
    have hcard_u : (Finset.univ : Finset (Fin m)).card = m := by simp
    conv_rhs => rw [← hcard_u]
    refine Finset.card_bij (fun (i : Fin (2 * m)) _ => (⟨i.val / 2, by omega⟩ : Fin m)) ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i hi j hj heq
      simp only [evenSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have := congrArg Fin.val heq; dsimp at this; apply Fin.ext; omega
    · intro j _
      exact ⟨⟨2 * j.val, by omega⟩, by simp only [evenSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
        Fin.ext (by dsimp; omega)⟩
  have hodd_card : (oddSet (2 * m)).card = m := by
    have hcard_u : (Finset.univ : Finset (Fin m)).card = m := by simp
    conv_rhs => rw [← hcard_u]
    refine Finset.card_bij (fun (i : Fin (2 * m)) _ => (⟨i.val / 2, by omega⟩ : Fin m)) ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i hi j hj heq
      simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have := congrArg Fin.val heq; dsimp at this; apply Fin.ext; omega
    · intro j _
      exact ⟨⟨2 * j.val + 1, by omega⟩, by simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
        Fin.ext (by dsimp; omega)⟩
  have hsup : (cycleIndepSets (2 * m)).sup Finset.card = m := by
    apply le_antisymm
    · exact Finset.sup_le fun S hS => by
        simpa [show (2 * m) / 2 = m by omega] using cycleIndep_card_le hn (Finset.mem_filter.mp hS).2
    · calc m = (evenSet (2 * m)).card := hev_card.symm
        _ ≤ _ := Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hev_indep⟩)
  have hset : cycleIndepOfCard (2 * m) m = {evenSet (2 * m), oddSet (2 * m)} := by
    ext S
    simp only [cycleIndepOfCard, cycleIndepSets, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hS, hcard⟩
      have hC := (isCycleIndep_iff_shift hn S).mp hS
      let e := cycShiftEquiv (by omega : 1 ≤ 2 * m)
      have hdisj : Disjoint S (S.map e.toEmbedding) := by
        rw [Finset.disjoint_left]; intro x hx hxe
        rcases Finset.mem_map.mp hxe with ⟨y, hy, rfl⟩; exact hC y ⟨hy, hx⟩
      have huniv : S ∪ S.map e.toEmbedding = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hcard, Fintype.card_fin]; omega
      have hstep : ∀ i : Fin (2 * m),
          ((⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) ∈ S ↔ i ∉ S) := by
        intro i
        constructor
        · intro h1 h0; exact hC i ⟨h0, h1⟩
        · intro h0
          have hmem : (⟨(i.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) ∈
              S ∪ S.map e.toEmbedding := by rw [huniv]; exact Finset.mem_univ _
          rcases Finset.mem_union.mp hmem with h1 | h1
          · exact h1
          · rcases Finset.mem_map.mp h1 with ⟨y, hy, hyEq⟩
            have : y = i := e.injective hyEq
            subst this; exact absurd hy h0
      have hpar : ∀ k : ℕ, (hk : k < 2 * m) →
          ((⟨k, hk⟩ : Fin (2 * m)) ∈ S ↔ (if k % 2 = 0 then (⟨0, by omega⟩ : Fin (2 * m)) ∈ S else (⟨0, by omega⟩ : Fin (2 * m)) ∉ S)) := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have h1 := hstep ⟨k, by omega⟩
          have hmod : (k + 1) % (2 * m) = k + 1 := Nat.mod_eq_of_lt hk
          have h1' : (⟨k + 1, hk⟩ : Fin (2 * m)) ∈ S ↔ (⟨k, by omega⟩ : Fin (2 * m)) ∉ S := by
            convert h1 using 2; exact Fin.ext hmod.symm
          rw [h1', ih (by omega)]
          by_cases he : k % 2 = 0
          · simp [he, show (k + 1) % 2 = 1 by omega]
          · simp [he, show (k + 1) % 2 = 0 by omega]
      by_cases h0 : (⟨0, by omega⟩ : Fin (2 * m)) ∈ S
      · left; ext i; simp only [evenSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hpar i.val i.isLt]; split_ifs with h <;> simp [h, h0]
      · right; ext i; simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hpar i.val i.isLt]; split_ifs with h <;> (simp [h, h0]; try omega)
    · rintro (rfl | rfl)
      · exact ⟨hev_indep, hev_card⟩
      · exact ⟨hodd_indep, hodd_card⟩
  have hne : evenSet (2 * m) ≠ oddSet (2 * m) := by
    intro h
    have := Finset.ext_iff.mp h ⟨0, by omega⟩
    simp [evenSet, oddSet] at this
  exact ⟨hsup, by rw [hset, Finset.card_pair hne]⟩

private lemma cycleIndep_max_odd {m : ℕ} (hm : 1 ≤ m) :
    (cycleIndepSets (2 * m + 1)).sup Finset.card = m ∧
    (cycleIndepOfCard (2 * m + 1) m).card = 2 * m + 1 := by
  have hn : 3 ≤ 2 * m + 1 := by omega
  have hso_indep : ∀ g : Fin (2 * m + 1), IsCycleIndep (2 * m + 1) (shiftedOdd (2 * m + 1) g) := by
    intro g
    rw [isCycleIndep_iff_shift hn]
    intro i ⟨h1, h2⟩
    simp only [shiftedOdd, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [mod_add_one i.isLt] at h2
    rw [mod_sub_mod i.isLt g.isLt] at h1
    split_ifs at h2 with ha
    · rw [mod_sub_mod ha g.isLt] at h2; split_ifs at h1 h2 <;> omega
    · rw [mod_sub_mod (by omega : 0 < 2 * m + 1) g.isLt] at h2; split_ifs at h1 h2 <;> omega
  have hso_card : ∀ g : Fin (2 * m + 1), (shiftedOdd (2 * m + 1) g).card = m := by
    intro g
    have hcard_u : (Finset.univ : Finset (Fin m)).card = m := by simp
    conv_rhs => rw [← hcard_u]
    refine Finset.card_bij
      (fun (i : Fin (2 * m + 1)) hi => (⟨((i.val + (2 * m + 1) - g.val) % (2 * m + 1)) / 2, by
        simp only [shiftedOdd, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hlt := Nat.mod_lt (i.val + (2 * m + 1) - g.val) (by omega : 0 < 2 * m + 1)
        omega⟩ : Fin m))
      ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i hi j hj heq
      simp only [shiftedOdd, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have := congrArg Fin.val heq; dsimp at this
      rw [mod_sub_mod i.isLt g.isLt] at hi this
      rw [mod_sub_mod j.isLt g.isLt] at hj this
      apply Fin.ext; split_ifs at hi hj this <;> omega
    · intro j _
      let i : Fin (2 * m + 1) := ⟨(g.val + (2 * j.val + 1)) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
      have hival : i.val = if g.val + (2 * j.val + 1) < 2 * m + 1 then g.val + (2 * j.val + 1)
          else g.val + (2 * j.val + 1) - (2 * m + 1) := mod_add_mod g.isLt (by omega)
      have hdiff : (i.val + (2 * m + 1) - g.val) % (2 * m + 1) = 2 * j.val + 1 := by
        rw [mod_sub_mod i.isLt g.isLt, hival]; split_ifs <;> omega
      refine ⟨i, ?_, Fin.ext (by dsimp; rw [hdiff]; omega)⟩
      simp only [shiftedOdd, Finset.mem_filter, Finset.mem_univ, true_and, hdiff]; omega
  have hsup : (cycleIndepSets (2 * m + 1)).sup Finset.card = m := by
    apply le_antisymm
    · exact Finset.sup_le fun S hS => by
        simpa [show (2 * m + 1) / 2 = m by omega] using cycleIndep_card_le hn (Finset.mem_filter.mp hS).2
    · calc m = (shiftedOdd (2 * m + 1) ⟨0, by omega⟩).card := (hso_card _).symm
        _ ≤ _ := Finset.le_sup (f := Finset.card)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hso_indep _⟩)
  have hcard : (cycleIndepOfCard (2 * m + 1) m).card = 2 * m + 1 := by
    have hbij : (cycleIndepOfCard (2 * m + 1) m).card = (Finset.univ : Finset (Fin (2 * m + 1))).card := by
      symm
      refine Finset.card_bij (fun g _ => shiftedOdd (2 * m + 1) g) ?_ ?_ ?_
      · intro g _; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hso_indep g⟩, hso_card g⟩
      · intro g1 _ g2 _ heq
        have hgap : ∀ g : Fin (2 * m + 1),
            ∀ x : Fin (2 * m + 1),
              (x ∉ shiftedOdd (2 * m + 1) g ∧
               (⟨(x.val + (2 * m + 1) - 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1)) ∉
                 shiftedOdd (2 * m + 1) g) ↔ x = g := by
          intro g x
          simp only [shiftedOdd, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [mod_sub_mod x.isLt g.isLt, mod_sub_one x.isLt (by omega)]
          constructor
          · rintro ⟨hx, hp⟩
            apply Fin.ext
            split_ifs at hx hp with hgx hx0
            · rw [mod_sub_mod (by omega : 2 * m + 1 - 1 < 2 * m + 1) g.isLt] at hp
              split_ifs at hp <;> omega
            · rw [mod_sub_mod (by omega : x.val - 1 < 2 * m + 1) g.isLt] at hp
              split_ifs at hp <;> omega
            · rw [mod_sub_mod (by omega : 2 * m + 1 - 1 < 2 * m + 1) g.isLt] at hp
              split_ifs at hp <;> omega
            · rw [mod_sub_mod (by omega : x.val - 1 < 2 * m + 1) g.isLt] at hp
              split_ifs at hp <;> omega
          · rintro rfl
            constructor
            · split_ifs <;> omega
            · split_ifs with h0
              · rw [mod_sub_mod (by omega : 2 * m + 1 - 1 < 2 * m + 1) x.isLt]; split_ifs <;> omega
              · rw [mod_sub_mod (by omega : x.val - 1 < 2 * m + 1) x.isLt]; split_ifs <;> omega
        have hg1 : g1 ∉ shiftedOdd (2 * m + 1) g2 ∧
            (⟨(g1.val + (2 * m + 1) - 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1)) ∉
              shiftedOdd (2 * m + 1) g2 := by
          rw [← heq]; exact (hgap g1 g1).mpr rfl
        exact (hgap g2 g1).mp hg1
      · intro S hS
        rcases Finset.mem_filter.mp hS with ⟨hI, hScard⟩
        have hC := (isCycleIndep_iff_shift hn S).mp (Finset.mem_filter.mp hI).2
        let e := cycShiftEquiv (by omega : 1 ≤ 2 * m + 1)
        have hdisj : Disjoint S (S.map e.toEmbedding) := by
          rw [Finset.disjoint_left]; intro x hx hxe
          rcases Finset.mem_map.mp hxe with ⟨y, hy, rfl⟩; exact hC y ⟨hy, hx⟩
        have hcomp_card : (Finset.univ \ (S ∪ S.map e.toEmbedding)).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hdisj,
            Finset.card_map, hScard, Finset.card_univ, Fintype.card_fin]
          omega
        rcases Finset.card_eq_one.mp hcomp_card with ⟨g, hg⟩
        have hmem_iff : ∀ x : Fin (2 * m + 1), x ≠ g →
            (x ∈ S ∨ (⟨(x.val + (2 * m + 1) - 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1)) ∈ S) := by
          intro x hne
          have hnot : x ∉ Finset.univ \ (S ∪ S.map e.toEmbedding) := by rw [hg]; simpa using hne
          have hmem : x ∈ S ∪ S.map e.toEmbedding := by
            by_contra hc; exact hnot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hc⟩)
          rcases Finset.mem_union.mp hmem with h1 | h1
          · exact Or.inl h1
          · right; rcases Finset.mem_map.mp h1 with ⟨y, hy, hyEq⟩
            have hy' : y = e.symm x := by
              have := congrArg e.symm hyEq; simpa using this
            have : y = ⟨(x.val + (2 * m + 1) - 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ := by
              rw [hy']; rfl
            rwa [← this]
        have hg_not : g ∉ S := by
          have h1 : g ∈ Finset.univ \ (S ∪ S.map e.toEmbedding) := by rw [hg]; simp
          exact fun h => (Finset.mem_sdiff.mp h1).2 (Finset.mem_union_left _ h)
        have hwalk : ∀ t : ℕ, (ht : t < 2 * m + 1) →
            ((⟨(g.val + t) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1)) ∈ S ↔ t % 2 = 1) := by
          intro t; induction t with
          | zero =>
            intro _; simp only [Nat.add_zero, Nat.mod_eq_of_lt g.isLt, Nat.zero_mod,
              show ¬(0 = 1) by omega, iff_false]
            exact hg_not
          | succ t ih =>
            intro ht
            let cur : Fin (2 * m + 1) := ⟨(g.val + (t + 1)) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
            let prev : Fin (2 * m + 1) := ⟨(g.val + t) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
            have hcur_v : cur.val = if g.val + (t + 1) < 2 * m + 1 then g.val + (t + 1)
                else g.val + (t + 1) - (2 * m + 1) := mod_add_mod g.isLt ht
            have hprev_v : prev.val = if g.val + t < 2 * m + 1 then g.val + t
                else g.val + t - (2 * m + 1) := mod_add_mod g.isLt (by omega)
            have hne : cur ≠ g := by
              intro heq; have := congrArg Fin.val heq; rw [hcur_v] at this; split_ifs at this <;> omega
            have hprev_eq : (⟨(cur.val + (2 * m + 1) - 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1)) = prev := by
              have hglt := g.isLt
              apply Fin.ext
              change (cur.val + (2 * m + 1) - 1) % (2 * m + 1) = prev.val
              rw [mod_sub_one cur.isLt (by omega), hcur_v, hprev_v]
              by_cases h1 : g.val + (t + 1) < 2 * m + 1
              · rw [if_pos h1, if_pos (by omega : g.val + t < 2 * m + 1), if_neg (by omega)]; omega
              · rw [if_neg h1]
                by_cases h2 : g.val + t < 2 * m + 1
                · rw [if_pos h2, if_pos (by omega)]; omega
                · rw [if_neg h2, if_neg (by omega)]; omega
            have hor : cur ∈ S ∨ prev ∈ S := by rw [← hprev_eq]; exact hmem_iff cur hne
            have hnot_both : ¬ (prev ∈ S ∧ cur ∈ S) := by
              have hnext := hC prev
              have : (⟨(prev.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1)) = cur := by
                apply Fin.ext; dsimp
                rw [mod_add_one prev.isLt, hprev_v, hcur_v]; split_ifs <;> omega
              rwa [this] at hnext
            have hcur_iff : cur ∈ S ↔ prev ∉ S := ⟨fun h hp => hnot_both ⟨hp, h⟩, fun hn => hor.resolve_right hn⟩
            have ih' := ih (by omega)
            change cur ∈ S ↔ (t + 1) % 2 = 1
            rw [hcur_iff, ih']
            omega
        refine ⟨g, Finset.mem_univ g, ?_⟩
        ext x
        simp only [shiftedOdd, Finset.mem_filter, Finset.mem_univ, true_and]
        let t := (x.val + (2 * m + 1) - g.val) % (2 * m + 1)
        have htv : t = if g.val ≤ x.val then x.val - g.val else x.val + (2 * m + 1) - g.val :=
          mod_sub_mod x.isLt g.isLt
        have hxt : (g.val + t) % (2 * m + 1) = x.val := by
          have htl : t < 2 * m + 1 := Nat.mod_lt _ (by omega)
          rw [mod_add_mod g.isLt htl, htv]; split_ifs <;> omega
        have hw := hwalk t (Nat.mod_lt _ (by omega))
        have : (⟨(g.val + t) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1)) = x := Fin.ext hxt
        rw [this] at hw
        exact hw.symm
    simpa [Fintype.card_fin] using hbij
  exact ⟨hsup, hcard⟩

private lemma strictIndepCount_eq_a (n : ℕ) (hn : 1 ≤ n) : (strictIndepCount n : ℤ) = a n := by
  match n with
  | 0 => omega
  | 1 =>
    have h : strictIndepCount 1 = 0 := by decide
    norm_num [h, a, lucas, b, Nat.fib]
  | 2 =>
    have h : strictIndepCount 2 = 0 := by decide
    norm_num [h, a, lucas, b, Nat.fib]
  | k + 3 =>
    have hn3 : 3 ≤ k + 3 := by omega
    have htot := cycleIndepSets_card hn3
    have hmax_info : (cycleIndepSets (k + 3)).sup Finset.card = (k + 3) / 2 ∧
        (cycleIndepOfCard (k + 3) ((k + 3) / 2)).card = if Even (k + 3) then 2 else k + 3 := by
      rcases Nat.even_or_odd (k + 3) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have h2m : k + 3 = 2 * m := by omega
        rw [h2m, if_pos (even_two_mul m), show (2 * m) / 2 = m by omega]
        exact cycleIndep_max_even (by omega)
      · rw [hm, if_neg (by rintro ⟨r, hr⟩; omega), show (2 * m + 1) / 2 = m by omega]
        exact cycleIndep_max_odd (by omega)
    rcases hmax_info with ⟨hsup, hmax_card⟩
    let alpha := (k + 3) / 2
    let strictS := (cycleIndepSets (k + 3)).filter fun S => S.Nonempty ∧ S.card < alpha
    let maxS := cycleIndepOfCard (k + 3) alpha
    have hemp_mem : (∅ : Finset (Fin (k + 3))) ∈ cycleIndepSets (k + 3) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h => absurd h (Finset.notMem_empty _)⟩
    have hpart : (cycleIndepSets (k + 3)).card = 1 + maxS.card + strictS.card := by
      have hd1 : Disjoint ({∅} : Finset (Finset (Fin (k + 3)))) maxS := by
        rw [Finset.disjoint_left]; intro S h1 h2
        rw [Finset.mem_singleton.mp h1] at h2
        have := (Finset.mem_filter.mp h2).2
        simp [alpha] at this; omega
      have hd2 : Disjoint ({∅} ∪ maxS) strictS := by
        rw [Finset.disjoint_left]; intro S h1 h2
        rcases Finset.mem_filter.mp h2 with ⟨_, hne, hlt⟩
        rcases Finset.mem_union.mp h1 with h1 | h1
        · exact hne.ne_empty (Finset.mem_singleton.mp h1)
        · have := (Finset.mem_filter.mp h1).2; omega
      have hu : ({∅} ∪ maxS) ∪ strictS = cycleIndepSets (k + 3) := by
        ext S
        simp only [Finset.mem_union, Finset.mem_singleton, maxS, cycleIndepOfCard, strictS,
          Finset.mem_filter]
        constructor
        · rintro ((rfl | ⟨hI, _⟩) | ⟨hI, _, _⟩)
          · exact hemp_mem
          · exact hI
          · exact hI
        · intro hI
          by_cases he : S = ∅
          · exact Or.inl (Or.inl he)
          · have hle : S.card ≤ alpha := cycleIndep_card_le hn3 (Finset.mem_filter.mp hI).2
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact Or.inr ⟨hI, Finset.nonempty_iff_ne_empty.mpr he, hlt⟩
            · exact Or.inl (Or.inr ⟨hI, heq⟩)
      rw [← hu, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_singleton]
    have hsc : strictIndepCount (k + 3) = strictS.card := by
      unfold strictIndepCount
      simp only [show ¬(k + 3 = 0) by omega, ↓reduceIte, hsup, alpha, strictS]
    have hb : b (k + 3) = 1 + (maxS.card : ℤ) := by
      rw [hmax_card]
      unfold b
      simp only [show ¬(k + 3 = 0) by omega, show ¬(k + 3 = 1) by omega, ↓reduceIte]
      by_cases he : (k + 3) % 2 = 0
      · have hEv : Even (k + 3) := Nat.even_iff.mpr he
        simp [he, hEv]
      · have hEv : ¬ Even (k + 3) := fun h => he (Nat.even_iff.mp h)
        simp [he, hEv]; ring
    rw [hsc]
    unfold a
    omega

end OMA.P_oeis_a007390_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a007390_c2.main := by
  have heq : (fun n : ℕ => (OMA.S_oeis_a007390_c2.strictIndepCount n : ℤ)) = OMA.S_oeis_a007390_c2.a := by
    ext n
    cases n with
    | zero => norm_num [OMA.S_oeis_a007390_c2.strictIndepCount, OMA.S_oeis_a007390_c2.a,
        OMA.S_oeis_a007390_c2.lucas, OMA.S_oeis_a007390_c2.b, Nat.fib]
    | succ k => exact OMA.P_oeis_a007390_c2.strictIndepCount_eq_a (k + 1) (by omega)
  refine ⟨OMA.P_oeis_a007390_c2.a_gf, OMA.P_oeis_a007390_c2.a_rec,
    fun n hn => OMA.P_oeis_a007390_c2.cycleIndepSets_card hn,
    fun n hn => ?_, OMA.P_oeis_a007390_c2.strictIndepCount_eq_a, ?_⟩
  · rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have h2m : n = 2 * m := by omega
      rw [h2m, if_pos (even_two_mul m), show (2 * m) / 2 = m by omega]
      exact OMA.P_oeis_a007390_c2.cycleIndep_max_even (by omega)
    · rw [hm, if_neg (by rintro ⟨r, hr⟩; omega), show (2 * m + 1) / 2 = m by omega]
      exact OMA.P_oeis_a007390_c2.cycleIndep_max_odd (by omega)
  · dsimp only
    refine ⟨by rw [heq]; exact OMA.P_oeis_a007390_c2.a_gf, fun n hn => ?_⟩
    simp only [show ∀ k, (OMA.S_oeis_a007390_c2.strictIndepCount k : ℤ) = OMA.S_oeis_a007390_c2.a k from
      congrFun heq]
    exact OMA.P_oeis_a007390_c2.a_rec n hn
