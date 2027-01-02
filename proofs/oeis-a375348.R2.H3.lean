import OMAReductions.R_oeis_a375348_R2
import Mathlib

open Finset Filter Topology OMA.S_oeis_a375348
open OMA.R_oeis_a375348_R2

private def contributes (x : ℤ) : ℝ := if x = -1 then 0 else 1

private def score (x : ℤ) (d : ℕ) : ℝ :=
  (if x = d then 10 else 0) - contributes x

private def agree (x y : ℤ) : ℝ :=
  if x = -1 ∨ y = -1 then 0 else if x = y then 9 else -1

theorem modal_range (n : ℕ) : a n = -1 ∨ ∃ d ∈ range 10, a n = d := by
  unfold a
  split
  next h =>
    obtain ⟨d,hd⟩ := card_eq_one.mp h
    have m : d ∈ modes (digitsNZ n) := by simp [hd]
    exact Or.inr ⟨d,(mem_filter.mp m).1,by simp [hd]⟩
  next => exact .inl rfl

private def lag (N h : ℕ) : ℝ :=
  ∑ n ∈ range N, agree (a n) (a ((n+h)%N))

private def hits (N d : ℕ) : ℝ :=
  ((range N).filter fun n => a n = (d:ℤ)).card

private def good (N : ℕ) : ℝ :=
  ((range N).filter fun n => a n ≠ -1).card

private theorem rotate (f : ℕ → ℝ) (N t : ℕ) (per : ∀ x, f (x+N) = f x) :
    ∑ n ∈ range N, f (t+n) = ∑ n ∈ range N, f n := by
  have eq := sum_range_add f t N
  rw [Nat.add_comm t N, sum_range_add f N t] at eq
  simp_rw [show ∀ x, f (N+x) = f x by intro x; rw [Nat.add_comm, per]] at eq
  linarith

private theorem dot (m n : ℕ) :
    ∑ d ∈ range 10, score (a m) d * score (a n) d = 10 * agree (a m) (a n) := by
  rcases modal_range m with hm | ⟨x,hx,hm⟩
  · simp [hm, score, contributes, agree, show ∀ i : ℕ, (-1:ℤ) ≠ i by intro; omega]
  rcases modal_range n with hn | ⟨y,hy,hn⟩
  · simp [hn, score, contributes, agree, show ∀ i : ℕ, (-1:ℤ) ≠ i by intro; omega]
  have aux (d : ℕ) :
      score (a m) d * score (a n) d =
        (if x = d then (if y = d then 100 else 0) else 0) -
        (if x = d then 10 else 0) - (if y = d then 10 else 0) + (1:ℝ) := by
    simp [hm,hn,score,contributes,show (x:ℤ) ≠ -1 by omega,show (y:ℤ) ≠ -1 by omega]
    split_ifs <;> norm_num
  simp_rw [aux]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_ite_eq, sum_ite_eq, sum_ite_eq]
  simp [hx,hy,hm,hn,agree,show (x:ℤ) ≠ -1 by omega,show (y:ℤ) ≠ -1 by omega]
  split_ifs <;> first | norm_num; done | grind

private theorem total (N d : ℕ) :
    ∑ n ∈ range N, score (a n) d = 10*hits N d - good N := by
  have ca : 10*hits N d = ∑ n ∈ range N, if a n = (d:ℤ) then (10:ℝ) else 0 := by
    rw [← sum_filter]
    simp [hits, mul_comm]
  have cb : good N = ∑ n ∈ range N, contributes (a n) := by
    have eq : good N = ∑ _n ∈ (range N).filter (fun i => a i ≠ -1), (1:ℝ) := by simp [good]
    rw [eq,sum_filter]
    simp [contributes]
  simp only [score, sum_sub_distrib, ca, cb]

private theorem cyclic (N i j : ℕ) :
    ∑ n ∈ range N, agree (a ((i+n)%N)) (a ((j+n)%N)) = lag N (Nat.dist i j) := by
  have ordered (x y : ℕ) (xy : x ≤ y) :
      ∑ n ∈ range N, agree (a ((x+n)%N)) (a ((y+n)%N)) = lag N (Nat.dist x y) := by
    let f := fun n : ℕ => agree (a (n%N)) (a ((n+(y-x))%N))
    have per (n : ℕ) : f (n+N) = f n := by
      dsimp [f]
      rw [Nat.add_mod_right,show n+N+(y-x) = n+(y-x)+N by omega, Nat.add_mod_right]
    calc
      _ = ∑ n ∈ range N, f (x+n) := by
        apply sum_congr rfl
        intro n _
        dsimp [f]
        rw [show x+n+(y-x) = y+n by omega]
      _ = _ := by
        rw [rotate f N x per, lag]
        apply sum_congr rfl
        intro n hn
        dsimp [f]
        rw [Nat.mod_eq_of_lt (mem_range.mp hn),Nat.dist_eq_sub_of_le xy]
  rcases le_total i j with h | h
  · exact ordered i j h
  · rw [Nat.dist_comm,← ordered _ _ h]
    apply sum_congr rfl
    intro n _
    unfold agree
    simp only [or_comm,eq_comm]

private theorem norm_sum {N : ℕ} (f : ℕ → ℝ) :
    (∑ n ∈ range N, f n)^2 ≤ N * ∑ n ∈ range N, (f n)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ)) f

theorem OMA.solution : OMA.R_oeis_a375348_R2.H3 := by
  change ∀ N H d : ℕ, d < 10 →
    ((H:ℝ)*(10*hits N d - good N))^2 ≤
      10*N*(∑ i ∈ range H, ∑ j ∈ range H, lag N (Nat.dist i j))
  intro N H d hd
  let z := fun (n i r : ℕ) => score (a ((i+n)%N)) r
  have eq : (∑ n ∈ range N, ∑ i ∈ range H, z n i d) = H * (10*hits N d-good N) := by
    rw [sum_comm]
    have e (i : ℕ) : ∑ n ∈ range N, z n i d = 10*hits N d-good N := by
      let f := fun n : ℕ => score (a (n%N)) d
      change ∑ n ∈ range N, f (i+n) = _
      rw [rotate f N i (by intro n; simp [f]),← total]
      apply sum_congr rfl
      intro n hn
      simp [f,Nat.mod_eq_of_lt (mem_range.mp hn)]
    simp only [e,sum_const,card_range,nsmul_eq_mul]
  have energy (n : ℕ) :
      ∑ r ∈ range 10, (∑ i ∈ range H, z n i r)^2 =
      ∑ i ∈ range H, ∑ j ∈ range H, 10 * agree (a ((i+n)%N)) (a ((j+n)%N)) := by
    simp_rw [pow_two, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    exact sum_congr rfl fun j _ => dot _ _
  rw [← eq]
  apply (norm_sum _).trans
  calc
    _ ≤ (N:ℝ)*∑ n ∈ range N, ∑ r ∈ range 10, (∑ i ∈ range H, z n i r)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro n _
      exact single_le_sum (f := fun r => (∑ i ∈ range H, z n i r)^2)
        (fun _ _ => sq_nonneg _) (mem_range.mpr hd)
    _ = _ := by
      simp_rw [energy]
      rw [sum_comm, mul_assoc, mul_left_comm (10:ℝ)]
      congr 1
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro j _
      rw [← mul_sum, cyclic]
