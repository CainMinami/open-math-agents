import OMAStatements.S_oeis_a098169
import Mathlib
open OMA.S_oeis_a098169 Finset
open Filter Topology
open scoped Classical
namespace OMA.R_oeis_a098169_R1
def H1 : Prop :=
  ∀ i : ℕ, 0 < i →
    let P := Nat.nth Nat.Prime (i-1)
    min (idx i) (Nat.primeCounting (P^2)) = i +
      ((Ioc P (P^2)).filter fun q => q.Prime ∧
        ∀ t ∈ Ioo P q, t.Prime → ¬ (t + primorial P).Prime).card

def H2 : Prop :=
  ∀ M : ℝ, 0 < M → ∀ᶠ i : ℕ in atTop,
    M * (i:ℝ)^2 < Nat.primeCounting ((Nat.nth Nat.Prime (i-1))^2)

def H3 : Prop :=
  let misses := fun i : ℕ =>
    let P := Nat.nth Nat.Prime (i-1)
    ((Ioc P (P^2)).filter fun q => q.Prime ∧
        ∀ t ∈ Ioo P q, t.Prime → ¬ (t + primorial P).Prime).card
  Tendsto (fun n : ℕ => (∑ i ∈ Icc 1 n, (misses i:ℝ)) / ((n:ℝ)*(n+1)/2))
    atTop (𝓝 (Real.log (Real.pi/2)))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a098169.main := by
  intro he hpi h
  let g := fun i : ℕ =>
    let P := Nat.nth Nat.Prime (i-1)
    ((Ioc P (P^2)).filter fun q => q.Prime ∧
        ∀ t ∈ Ioo P q, t.Prime → ¬ (t + primorial P).Prime).card
  let L := Real.log (Real.pi/2)
  let T := fun n : ℕ => (n:ℝ)*(n+1)/2
  let S := fun n : ℕ => ∑ i ∈ Icc 1 n, ((i:ℝ)+g i)
  have hs (n : ℕ) : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext k
    simp only [mem_Icc,mem_insert]
    omega
  have htri (n : ℕ) : (∑ i ∈ Icc 1 n, (i:ℝ)) = T n := by
    induction n with
    | zero => simp [T]
    | succ n ih =>
      rw [hs,sum_insert (by simp),ih]
      unfold T
      push_cast
      ring
  have ht : Tendsto T atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    unfold T
    nlinarith
  have hg : Tendsto (fun n : ℕ => (∑ i ∈ Icc 1 n, (g i:ℝ)) / T n) atTop (𝓝 L) := h
  have hS : Tendsto (fun n => S n / T n) atTop (𝓝 (1+L)) := by
    refine (tendsto_const_nhds.add hg).congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    have hne : T n ≠ 0 := ne_of_gt hn
    unfold S
    rw [sum_add_distrib,htri,add_div,div_self hne]
  let M := |1+L|+1
  have hM : 0 < M := by unfold M;positivity
  have act : ∀ᶠ i : ℕ in atTop, idx i = i+g i := by
    filter_upwards [hS.eventually (gt_mem_nhds (show 1+L < M by
      unfold M;linarith [le_abs_self (1+L)])),hpi M hM,eventually_ge_atTop 1] with i hi hq hi'
    have hi1 : (1:ℝ) ≤ i := by exact_mod_cast hi'
    have hp : 0 < T i := by unfold T;positivity
    have hsq : T i ≤ (i:ℝ)^2 := by unfold T;nlinarith
    have hle : (i:ℝ)+g i ≤ S i :=
      Finset.single_le_sum (f:=fun j : ℕ => (j:ℝ)+g j)
        (fun _ _ => by positivity) (mem_Icc.mpr ⟨hi',le_rfl⟩)
    have hu := (div_lt_iff₀ hp).mp hi
    have hlt : (i:ℝ)+g i < Nat.primeCounting ((Nat.nth Nat.Prime (i-1))^2) :=
      hle.trans_lt ((hu.trans_le (mul_le_mul_of_nonneg_left hsq hM.le)).trans hq)
    have hlt' : i+g i < Nat.primeCounting ((Nat.nth Nat.Prime (i-1))^2) := by exact_mod_cast hlt
    have hx : min (idx i) (Nat.primeCounting ((Nat.nth Nat.Prime (i-1))^2)) = i+g i := he i hi'
    omega
  obtain ⟨N,hN⟩ := eventually_atTop.1 act
  let C := (a N:ℝ) - S N
  have hc (n : ℕ) (hn : N ≤ n) : (a n:ℝ) = S n+C := by
    induction n, hn using Nat.le_induction with
    | base => unfold C;ring
    | succ n hn ih =>
      have recA : a (n+1) = idx (n+1) + a n := by
        unfold a
        rw [hs,sum_insert (by simp)]
      rw [recA,Nat.cast_add,ih,hN (n+1) (by omega),Nat.cast_add]
      unfold S
      rw [hs,sum_insert (by simp)]
      ring
  have hlim : Tendsto (fun n => C / T n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have hl : Real.log (Real.exp 1 * Real.pi / 2) = 1+L+0 := by
    rw [mul_div_assoc,Real.log_mul (by positivity) (by positivity),Real.log_exp,add_zero]
  rw [hl]
  refine (hS.add hlim).congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [hc n hn,add_div]

end OMA.R_oeis_a098169_R1
