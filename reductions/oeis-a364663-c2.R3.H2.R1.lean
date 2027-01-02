import OMAReductions.R_oeis_a364663_c2_R3

-- Credit: @djinyus
-- Source: https://oeis.org/A364663
-- Uses the table and first-record setup of @knewberg's R3.

namespace OMA.R_oeis_a364663_c2_R3_H2_R1

open OMA.S_oeis_a364663_c2 Finset

/-- Only sporadic square lower bounds are requested. -/
def H1 : Prop :=
  ∀ r : ℕ → ℕ, (∀ h : ℕ, a (r h) = h ∧ ∀ i < r h, a i < h) →
    ∀ B : ℕ, ∃ n ≥ B, 4 * n ^ 2 ≤ r n

/-- Mean predecessor deficit on the records whose previous record
has already cleared the square threshold. No spacing test occurs here. -/
def H2 : Prop :=
  ∀ r : ℕ → ℕ, (∀ h : ℕ, a (r h) = h ∧ ∀ i < r h, a i < h) →
    let D := fun k : ℕ => if k ^ 2 ≤ r k then
      ((1 + (k - a (r (k+1) - 1)) + (k - a (r (k+1) - 2)) : ℕ) : ℝ) else 0
    ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ h ≥ B, (∑ k ∈ range h, D k) ≤ ε * (h:ℝ)^2

/-- At a safe record, the absolute value cannot reflect the query.
The loss in the product is at most k times the sum of the two deficits. -/
theorem local_cost (r : ℕ → ℕ) (hits : (∀ h : ℕ, a (r h) = h ∧ ∀ i < r h, a i < h))
    (k : ℕ) (safe : k^2 ≤ r k) :
    3*k^2 + 3*k + 1 + 3*r k ≤ 3*r (k+1) +
      3*k*(1 + (k - a (r (k+1) - 1)) + (k - a (r (k+1) - 2))) := by
  have grow : r k < r (k+1) := by
    by_contra! h
    rcases h.eq_or_lt with e | lt
    · have h₀ := (hits (k+1)).1
      rw [e,(hits k).1] at h₀
      omega
    · have := (hits k).2 _ lt
      have := (hits (k+1)).1
      omega
  let j := r (k+1) - 1
  have eq : r (k+1) = j+1 := by unfold j; omega
  let u := a j
  let v := a (j-1)
  have hu : u ≤ k := Nat.le_of_lt_succ ((hits (k+1)).2 j (by omega))
  have hv : v ≤ k := Nat.le_of_lt_succ ((hits (k+1)).2 (j-1) (by omega))
  have le : u*v ≤ j := by
    have := Nat.mul_le_mul hu hv
    rw [sq] at safe
    omega
  have query : a (j-u*v) = k := by
    have h := (hits (k+1)).1
    rw [eq, OMA.R_oeis_a364663_c2_R3.step j (by
      rw [Nat.dist_eq_sub_of_le_right le]
      omega), Nat.dist_eq_sub_of_le_right le] at h
    exact Nat.succ.inj h
  have earlier : r k ≤ j-u*v := by
    by_contra! h
    exact (ne_of_lt ((hits k).2 _ h)) query
  have prod : k^2 ≤ u*v + k*((k-u)+(k-v)) := by
    nlinarith only [Nat.sub_add_cancel hu, Nat.sub_add_cancel hv,
      congrArg (k * ·) (Nat.sub_add_cancel hu), congrArg (k * ·) (Nat.sub_add_cancel hv),
      Nat.mul_le_mul_left (k-u) hv, congrArg (· * v) (Nat.sub_add_cancel hu)]
  change 3*k^2 + 3*k + 1 + 3*r k ≤ 3*r (k+1) + 3*k*(1 + (k-u) + (k-v))
  have gap : r k + u*v ≤ j := by omega
  nlinarith only [gap,prod,eq]

theorem square {h N : ℕ} {S R : ℝ} (hN : 12 ≤ N) (hn : N ≤ h)
    (start : 4*(N:ℝ)^2 ≤ R) (small : 12*S ≤ (h:ℝ)^2)
    (energy : (h:ℝ)^3 ≤ (N:ℝ)^3 + 3*R + 3*h*S) :
    (h:ℝ)^2 ≤ R := by
  have hh : (12:ℝ) ≤ h := by exact_mod_cast hN.trans hn
  by_cases near : (h:ℝ) ≤ 2*N
  · nlinarith only [start,pow_le_pow_left₀ (Nat.cast_nonneg h) near 2]
  have far : (2*(N:ℝ))^3 ≤ (h:ℝ)^3 :=
    pow_le_pow_left₀ (by positivity) (le_of_not_ge near) 3
  nlinarith only [far,energy,mul_le_mul_of_nonneg_left small (Nat.cast_nonneg h),
    mul_le_mul_of_nonneg_right hh (sq_nonneg (h:ℝ)),sq_nonneg (h:ℝ)]

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_oeis_a364663_c2_R3.H2 := by
  intro seeds mean r hits d hd ld
  let D := fun k : ℕ => if k ^ 2 ≤ r k then
      ((1 + (k - a (r (k+1) - 1)) + (k - a (r (k+1) - 2)) : ℕ) : ℝ) else 0
  let S := fun h : ℕ => ∑ k ∈ range h, D k
  let cost := fun k : ℕ => ((3*k^2+3*k+1:ℕ):ℝ)
  let gap := fun k : ℕ => 3*((r (k+1):ℝ)-r k)
  let bill := fun k : ℕ => if gap k < (1-d)*cost k then cost k else 0
  let mass := fun h : ℕ => ∑ k ∈ range h, bill k
  have Dpos (k : ℕ) : 0 ≤ D k := by unfold D; split <;> positivity
  have Spos (h : ℕ) : 0 ≤ S h := sum_nonneg (fun k _ => Dpos k)
  have change_cost (k : ℕ) : ((k+1:ℕ):ℝ)^3 = (k:ℝ)^3 + cost k := by
    unfold cost
    push_cast
    ring
  have ms (k : ℕ) : mass (k+1) = mass k + bill k := sum_range_succ bill k
  have basic (h : ℕ) : mass h ≤ (h:ℝ)^3 := by
    induction h with
    | zero => simp [mass]
    | succ k ih =>
      rw [ms,change_cost]
      apply add_le_add ih
      unfold bill
      split
      · exact le_rfl
      · unfold cost; positivity
  obtain ⟨B,hB⟩ := mean r hits (d/12) (by positivity)
  obtain ⟨N,hn,seed⟩ := seeds r hits (max 12 B)
  have large (k : ℕ) (hk : N ≤ k) : 12*S k ≤ d*(k:ℝ)^2 := by
    have z : S k ≤ d/12*(k:ℝ)^2 := hB k (by omega)
    linarith
  have init (k : ℕ) (hk : k ≤ N) :
      (k:ℝ)^3 ≤ (N:ℝ)^3 + 3*r k + 3*k*S k ∧
      d*mass k ≤ d*(N:ℝ)^3 + 3*k*S k := by
    have le : (k:ℝ)^3 ≤ (N:ℝ)^3 := by exact_mod_cast Nat.pow_le_pow_left hk 3
    have pos := Spos k
    exact ⟨by linarith [show 0 ≤ (r k:ℝ) by positivity, show 0 ≤ 3*(k:ℝ)*S k by positivity],
      by linarith [mul_le_mul_of_nonneg_left ((basic k).trans le) hd.le,
        show 0 ≤ 3*(k:ℝ)*S k by positivity]⟩
  have bound (h : ℕ) :
      (h:ℝ)^3 ≤ (N:ℝ)^3 + 3*r h + 3*h*S h ∧
      d*mass h ≤ d*(N:ℝ)^3 + 3*h*S h := by
    induction h with
    | zero => exact init 0 (Nat.zero_le _)
    | succ k ih =>
      by_cases hk : k < N
      · exact init _ hk
      have mono : r N ≤ r k := by
        by_contra! e
        have := (hits N).2 _ e
        have := (hits k).1
        omega
      have start : 4*(N:ℝ)^2 ≤ (r k:ℝ) := by exact_mod_cast seed.trans mono
      have safe : k^2 ≤ r k := by
        have l := large k (by omega)
        have z : 12*S k ≤ (k:ℝ)^2 :=
          l.trans (mul_le_of_le_one_left (sq_nonneg _) ld)
        exact_mod_cast square (by omega : 12 ≤ N) (by omega : N ≤ k) start z ih.1
      have pay : cost k + 3*(r k:ℝ) ≤ 3*(r (k+1):ℝ) + 3*k*D k := by
        unfold D cost
        rw [if_pos safe]
        exact_mod_cast local_cost r hits k safe
      have loss : d*bill k ≤ 3*k*D k := by
        unfold bill gap
        split
        · rename_i short
          linarith only [short,pay]
        · rw [mul_zero]
          exact mul_nonneg (by positivity) (Dpos k)
      have next : S (k+1) = S k + D k := sum_range_succ D k
      rw [change_cost,ms,next,Nat.cast_succ]
      constructor
      · nlinarith only [ih.1,pay,Spos k,Dpos k]
      · nlinarith only [ih.2,loss,Spos k,Dpos k]
  refine ⟨2*(N:ℝ)^3,by positivity,?_⟩
  intro h
  change 2*mass h ≤ (1+d)*(h:ℝ)^3 + 2*(N:ℝ)^3
  have pos : 0 ≤ d*(h:ℝ)^3 := by positivity
  by_cases short : h ≤ N
  · have le : (h:ℝ)^3 ≤ (N:ℝ)^3 := by exact_mod_cast Nat.pow_le_pow_left short 3
    linarith only [basic h,le,pos,show 0 ≤ (h:ℝ)^3 by positivity]
  have scaled := mul_le_mul_of_nonneg_left (large h (by omega)) (Nat.cast_nonneg h)
  have half : 2*mass h ≤ (h:ℝ)^3 + 2*(N:ℝ)^3 := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [scaled,(bound h).2,pos]
  linarith only [half,pos]

end OMA.R_oeis_a364663_c2_R3_H2_R1
