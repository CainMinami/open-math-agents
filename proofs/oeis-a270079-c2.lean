import OMAStatements.S_oeis_a270079_c2
import Mathlib

/-!
Every cell is described by its distance to the advancing diamond: the first two layers are ON,
behind them the interior is a checkerboard and the axes have a short transition of period four.
This is proved by induction with a finite kernel check and periodicity. Counting the ON cells
(origin, then each layer: its four axis cells and its quadrant cells) gives
a(n+4) = a(n) + 40 + 16*(n/2) for n >= 6, which yields the recurrence, and the generating
function follows from the recurrence and the first thirteen values.
-/

open OMA.S_oeis_a270079_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a270079_c2.main := by
  let F (x y l : ℕ) := decide (l = 1 ∨ l = 2 ∨
    (0 < x ∧ 0 < y ∧ 3 ≤ l ∧ (x+y)%2 = 0) ∨
    ((x = 0 ∨ y = 0) ∧ ((5 ≤ l ∧ l ≤ 6 ∧ ((x+y)%4 = 1 ∨ (x+y)%4 = 2)) ∨
      (7 ≤ l ∧ 0 < x+y ∧ (x+y)%2 = 0))))
  have sym (x y l : ℕ) : F x y l = F y x l := by
    unfold F
    rw [add_comm x y]
    congr 1
    apply propext
    tauto
  have per (x y l : ℕ) (hx : 0 < x) : F (x+4) y l = F x y l := by
    simp [F, hx, Nat.ne_of_gt hx,
      show (x+4+y)%4 = (x+y)%4 by omega, show (x+4+y)%2 = (x+y)%2 by omega]
  let N (x y l : ℕ) :=
    (if x = 0 then F 1 y (l-2) else F (x-1) y l).toNat + (F (x+1) y (l-2)).toNat
  let T (x y l : ℕ) :=
    Nat.testBit 62 ((F x y (l-1)).toNat + 2 * (N x y l + N y x l)) = F x y l
  have small : ∀ i j : Fin 6, ∀ k : Fin 10, 2 ≤ i.val+j.val+k.val →
      T i.val j.val k.val := by
    decide +kernel
  have bound (x y l : ℕ) (hx : x < 6) (hy : y < 6) (hl : 2 ≤ x+y+l) : T x y l := by
    by_cases h : l < 10
    · exact small ⟨x,hx⟩ ⟨y,hy⟩ ⟨l,h⟩ hl
    have eq (p q k : ℕ) (hk : k ≤ 2) : F p q (l-k) = F p q (9-k) := by
      simp [F, show l-k ≠ 1 by omega, show l-k ≠ 2 by omega, show 3 ≤ l-k by omega,
        show ¬l-k ≤ 6 by omega, show 7 ≤ l-k by omega, show 9-k ≠ 1 by omega,
        show 9-k ≠ 2 by omega, show 3 ≤ 9-k by omega, show ¬9-k ≤ 6 by omega,
        show 7 ≤ 9-k by omega]
    have e0 (p q : ℕ) : F p q l = F p q 9 := eq p q 0 (by decide)
    simp only [T, N, eq _ _ 1 (by decide), eq _ _ 2 (by decide), e0]
    exact small ⟨x,hx⟩ ⟨y,hy⟩ ⟨9,by decide⟩ (by simp)
  have reduce (x y l : ℕ) (hx : 2 ≤ x) : T x y l → T (x+4) y l := by
    have py (p k : ℕ) : F p (x+4) k = F p x k := by
      rw [sym, per _ _ _ (by omega), sym]
    simp only [T, N, show x+4-1 = x-1+4 by omega, show x+4+1 = x+1+4 by omega,
      show x ≠ 0 by omega, show x+4 ≠ 0 by omega, if_false, py, per x _ _ (by omega),
      per (x-1) _ _ (by omega), per (x+1) _ _ (by omega), imp_self]
  have swap (x y l : ℕ) : T x y l → T y x l := by
    unfold T
    rw [sym x y, sym x y l, add_comm (N x y l)]
    exact id
  have liftX (x y l : ℕ) (hl : 2 ≤ x+y+l)
      (base : ∀ i, i < 6 → 2 ≤ i+y+l → T i y l) : T x y l := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases h : x < 6
      · exact base x h hl
      rw [show x = x-4+4 by omega]
      exact reduce _ _ _ (by omega) (ih (x-4) (by omega) (by omega))
  have step (x y l : ℕ) (hl : 2 ≤ x+y+l) : T x y l := by
    apply liftX x y l hl
    intro i hi hu
    apply swap
    apply liftX y i l (by omega)
    exact fun j hj hj' => swap _ _ _ (bound i j l hi hj (by omega))
  have pair (t : ℕ) (x y : ℤ) :
      (F (x-1).natAbs y.natAbs (t+1-((x-1).natAbs+y.natAbs))).toNat +
      (F (x+1).natAbs y.natAbs (t+1-((x+1).natAbs+y.natAbs))).toNat =
      N x.natAbs y.natAbs (t+2-(x.natAbs+y.natAbs)) := by
    unfold N
    split
    · rw [show (x-1).natAbs = 1 by omega, show (x+1).natAbs = 1 by omega,
        show x.natAbs = 0 by omega, show t+1-(1+y.natAbs) = t+2-(0+y.natAbs)-2 by omega]
    · by_cases h : x < 0
      · rw [add_comm]
        congr 2 <;> congr 1 <;> omega
      · congr 2 <;> congr 1 <;> omega
  have grid (t : ℕ) (x y : ℤ) :
      state t x y = F x.natAbs y.natAbs (t+1-(x.natAbs+y.natAbs)) := by
    induction t generalizing x y with
    | zero =>
      rw [state]
      unfold F
      congr 1
      apply propext
      omega
    | succ t ih =>
      rw [state, rule, ih, ih, ih, ih, ih, pair,
        sym x.natAbs (y-1).natAbs, sym x.natAbs (y+1).natAbs,
        add_comm x.natAbs (y-1).natAbs, add_comm x.natAbs (y+1).natAbs, pair,
        add_comm y.natAbs x.natAbs,
        show t+1-(x.natAbs+y.natAbs) = t+2-(x.natAbs+y.natAbs)-1 by omega]
      exact step _ _ _ (by omega)
  have Fiff (x y l : ℕ) : F x y l = true ↔ (l = 1 ∨ l = 2 ∨
      (0 < x ∧ 0 < y ∧ 3 ≤ l ∧ (x+y)%2 = 0) ∨
      ((x = 0 ∨ y = 0) ∧ ((5 ≤ l ∧ l ≤ 6 ∧ ((x+y)%4 = 1 ∨ (x+y)%4 = 2)) ∨
        (7 ≤ l ∧ 0 < x+y ∧ (x+y)%2 = 0)))) := by
    unfold F
    exact decide_eq_true_iff
  have F0 (x y : ℕ) : F x y 0 = false := by
    apply Bool.eq_false_iff.2
    intro h
    have h' := (Fiff _ _ _).1 h
    omega
  let u (n x y : ℕ) : ℕ := if F x y (n+1-(x+y)) = true then 1 else 0
  have ut (n x y : ℕ) : (F x y (n+1-(x+y))).toNat = u n x y := by
    simp only [u]
    cases F x y (n+1-(x+y)) <;> rfl
  have term (n d i : ℕ) (hi : i ≤ d) :
      ((state n (i:ℤ) ((d:ℤ)+1-i)).toNat : ℤ) + (state n (-((d:ℤ)+1-i)) (i:ℤ)).toNat +
        (state n (-(i:ℤ)) (-((d:ℤ)+1-i))).toNat + (state n ((d:ℤ)+1-i) (-(i:ℤ))).toNat =
      4 * (u n i (d+1-i) : ℤ) := by
    have e1 : ((i:ℤ)).natAbs = i := by omega
    have e2 : ((d:ℤ)+1-i).natAbs = d+1-i := by omega
    have e3 : (-(i:ℤ)).natAbs = i := by omega
    have e4 : (-((d:ℤ)+1-i)).natAbs = d+1-i := by omega
    rw [grid, grid, grid, grid, e1, e2, e3, e4, sym (d+1-i) i, add_comm (d+1-i) i, ut]
    ring
  have cnt (n : ℕ) : a n = ((u n 0 0 + 4 * ∑ d ∈ Finset.range n,
      ∑ i ∈ Finset.range (d+1), u n i (d+1-i) : ℕ) : ℤ) := by
    have cz : ((u n 0 0 + 4 * ∑ d ∈ Finset.range n,
        ∑ i ∈ Finset.range (d+1), u n i (d+1-i) : ℕ) : ℤ) = (u n 0 0 : ℤ) +
        ∑ d ∈ Finset.range n, ∑ i ∈ Finset.range (d+1), 4 * (u n i (d+1-i) : ℤ) := by
      push_cast
      simp only [Finset.mul_sum]
    have g0 : state n 0 0 = F 0 0 (n+1-(0+0)) := grid n 0 0
    rw [cz, a, g0, ut]
    congr 1
    exact Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun i hi =>
      term n d i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))))
  let g (n k : ℕ) : ℕ := if (n-k = 1 ∨ n-k = 2 ∨ (5 ≤ n-k ∧ n-k ≤ 6 ∧ (k%4 = 0 ∨ k%4 = 1)) ∨
    (7 ≤ n-k ∧ k%2 = 1)) then 1 else 0
  let ψ (n s : ℕ) : ℕ := if (n-1-s = 1 ∨ n-1-s = 2 ∨ (3 ≤ n-1-s ∧ s%2 = 0)) then 1 else 0
  have uA (n k : ℕ) : u n (k+1) 0 = g n k := by
    simp only [u, g]
    exact if_congr ((Fiff _ _ _).trans (by omega)) rfl rfl
  have uQ (n k j : ℕ) : u n (k+1) (j+1) = ψ n (k+j) := by
    simp only [u, ψ]
    exact if_congr ((Fiff _ _ _).trans (by omega)) rfl rfl
  have us (n j : ℕ) : u n 0 (j+1) = u n (j+1) 0 := by
    simp only [u]
    rw [sym 0 (j+1), Nat.zero_add, Nat.add_zero]
  have inner (n d : ℕ) : ∑ i ∈ Finset.range (d+1), u n i (d+1-i) =
      d * ψ n (d-1) + g n d := by
    have e : ∀ k ∈ Finset.range d, u n (k+1) (d+1-(k+1)) = ψ n (d-1) := by
      intro k hk
      have hk' := Finset.mem_range.1 hk
      rw [show d+1-(k+1) = (d-k-1)+1 by omega, uQ, show k+(d-k-1) = d-1 by omega]
    rw [Finset.sum_range_succ', Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range,
      smul_eq_mul, Nat.sub_zero, us, uA]
  have sh (n : ℕ) : ∑ d ∈ Finset.range n, d * ψ n (d-1) =
      ∑ m ∈ Finset.range n, (m+1) * ψ n m := by
    cases n with
    | zero => simp
    | succ n' =>
      have z : ψ (n'+1) n' = 0 := by
        simp only [ψ]
        exact if_neg (by omega)
      rw [Finset.sum_range_succ', Finset.sum_range_succ _ n', z]
      simp only [Nat.add_sub_cancel, zero_mul, mul_zero, add_zero]
  let b (n : ℕ) : ℕ := u n 0 0 + 4 * ∑ k ∈ Finset.range n, g n k +
    4 * ∑ m ∈ Finset.range n, (m+1) * ψ n m
  have ab (n : ℕ) : a n = ((b n : ℕ) : ℤ) := by
    have h1 : ∑ d ∈ Finset.range n, ∑ i ∈ Finset.range (d+1), u n i (d+1-i) =
        ∑ k ∈ Finset.range n, g n k + ∑ m ∈ Finset.range n, (m+1) * ψ n m := by
      rw [← sh, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun d _ => (inner n d).trans (add_comm _ _))
    rw [cnt, h1]
    simp only [b]
    congr 1
    ring
  have u0 (n : ℕ) (hn : 2 ≤ n) : u n 0 0 = 0 := by
    simp only [u]
    refine if_neg ?_
    intro h
    have h' := (Fiff _ _ _).1 h
    omega
  have Aj (n : ℕ) (hn : 6 ≤ n) :
      ∑ k ∈ Finset.range (n+4), g (n+4) k = ∑ k ∈ Finset.range n, g n k + 2 := by
    have gk (k : ℕ) (hk : k < 4) : g (n+4) k = if k%2 = 1 then 1 else 0 := by
      simp only [g]
      exact if_congr (by omega) rfl rfl
    have g0 : g (n+4) 0 = 0 := (gk 0 (by omega)).trans (by decide)
    have g1 : g (n+4) (0+1) = 1 := (gk (0+1) (by omega)).trans (by decide)
    have g2 : g (n+4) (0+1+1) = 0 := (gk (0+1+1) (by omega)).trans (by decide)
    have g3 : g (n+4) (0+1+1+1) = 1 := (gk (0+1+1+1) (by omega)).trans (by decide)
    have gs (k : ℕ) : g (n+4) (k+1+1+1+1) = g n k := by
      simp only [g]
      exact if_congr (by omega) rfl rfl
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_range_succ', g0, g1, g2, g3, Finset.sum_congr rfl (fun k _ => gs k)]
  have W3 (n : ℕ) : ∑ m ∈ Finset.range (n+3), (m+1) * ψ (n+3) m =
      ∑ m ∈ Finset.range n, (if m%2 = 0 then m+1 else 0) + (2*n+3) := by
    have p1 : ψ (n+3) n = 1 := by
      simp only [ψ]
      exact if_pos (by omega)
    have p2 : ψ (n+3) (n+1) = 1 := by
      simp only [ψ]
      exact if_pos (by omega)
    have p3 : ψ (n+3) (n+2) = 0 := by
      simp only [ψ]
      exact if_neg (by omega)
    have p4 : ∀ m ∈ Finset.range n, (m+1) * ψ (n+3) m = if m%2 = 0 then m+1 else 0 := by
      intro m hm
      have hm' := Finset.mem_range.1 hm
      have q : ψ (n+3) m = if m%2 = 0 then 1 else 0 := by
        simp only [ψ]
        exact if_congr (by omega) rfl rfl
      rw [q, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, p1, p2, p3,
      Finset.sum_congr rfl p4]
    omega
  have Ej (n : ℕ) : ∑ m ∈ Finset.range (n+4), (if m%2 = 0 then m+1 else 0) =
      ∑ m ∈ Finset.range n, (if m%2 = 0 then m+1 else 0) + (2*n+4+2*(n%2)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]
    split_ifs <;> omega
  have Wj (n : ℕ) (hn : 3 ≤ n) : ∑ m ∈ Finset.range (n+4), (m+1) * ψ (n+4) m =
      ∑ m ∈ Finset.range n, (m+1) * ψ n m + (8 + 4*(n/2)) := by
    have h := W3 (n-3)
    have h' := W3 (n-3+4)
    rw [show n-3+3 = n by omega] at h
    rw [show n-3+4+3 = n+4 by omega] at h'
    rw [h', h, Ej (n-3)]
    omega
  have jump (n : ℕ) (hn : 6 ≤ n) : b (n+4) = b n + 40 + 16*(n/2) := by
    simp only [b]
    rw [u0 (n+4) (by omega), u0 n (by omega), Aj n hn, Wj n (by omega)]
    omega
  have recu (n : ℕ) (hn : 12 < n) :
      a n = a (n-1) + a (n-2) - a (n-3) + a (n-4) - a (n-5) - a (n-6) + a (n-7) := by
    have j1 := jump (n-4) (by omega)
    have j2 := jump (n-5) (by omega)
    have j3 := jump (n-6) (by omega)
    have j4 := jump (n-7) (by omega)
    rw [show n-4+4 = n by omega] at j1
    rw [show n-5+4 = n-1 by omega] at j2
    rw [show n-6+4 = n-2 by omega] at j3
    rw [show n-7+4 = n-3 by omega] at j4
    simp only [ab]
    omega
  refine ⟨recu, ?_⟩
  let A : PowerSeries ℤ := mk a
  have poly : A * ((1-X)^3 * (1+X)^2 * (1+X^2)) =
      A - A * X^1 - A * X^2 + A * X^3 - A * X^4 + A * X^5 + A * X^6 - A * X^7 := by
    ring
  rw [poly]
  have num (k : ℕ) [Nat.AtLeastTwo k] : (OfNat.ofNat k : PowerSeries ℤ) = C (OfNat.ofNat k : ℤ) :=
    (map_ofNat C k).symm
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_one, coeff_X,
    num 4, num 6, num 12, coeff_X_pow]
  simp only [coeff_mul_X_pow', A, coeff_mk]
  by_cases hn : 12 < n
  · simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega),
      if_pos (show 5 ≤ n by omega), if_pos (show 6 ≤ n by omega),
      if_pos (show 7 ≤ n by omega), if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega),
      if_neg (show n ≠ 6 by omega), if_neg (show n ≠ 7 by omega), if_neg (show n ≠ 8 by omega),
      if_neg (show n ≠ 9 by omega), if_neg (show n ≠ 10 by omega),
      if_neg (show n ≠ 12 by omega)]
    linear_combination recu n hn
  · have h : n ≤ 12 := by omega
    interval_cases n <;> simp only [ab] <;> decide +kernel
