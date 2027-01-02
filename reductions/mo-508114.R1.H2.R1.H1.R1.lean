import OMAReductions.R_mo_508114_R1_H2_R1
import Mathlib

/-!
# Separating the progression and prime-counting errors

Credit: @ckpxgfnksd-max
Source: https://mathoverflow.net/questions/508114
Statement by @JeremyDevs. The lemmas through lam_covers are from
@MonMothma1ABY's parent reduction #402630.

Expand both orientations before estimating the centering term.
For each shift the uncentered sum has one progression modulo 6p
for each prime p. The four expected main terms add to 12 M A.
Both orientations cover every interior prime, so the subtracted
quantity is at least twice the theta increment times A. We do not
need separate lower bounds in the two residue classes modulo 6.

Both one-sided estimates below remain open.
-/

namespace OMA.R_mo_508114_R1_H2_R1_H1_R1

open Finset ArithmeticFunction Chebyshev

private lemma prime_mod_six {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    p%6=1 ∨ p%6=5 := by
  have h2 := hp.eq_two_or_odd.resolve_left (by omega)
  have h3 : ¬ 3 ∣ p := fun hd => (by omega : 3 ≠ p)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd)
  omega

private lemma lam_union (S T : Finset ℕ) :
    ∑ i ∈ S ∪ T, Λ i ≤ (∑ i ∈ S, Λ i) + ∑ i ∈ T, Λ i := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => vonMangoldt_nonneg))

private lemma lam_image (s u a : ℕ) (g : ℕ → ℝ) :
    ∑ n ∈ (Ico s u).image (fun i => 6*i+a), g n =
      ∑ i ∈ Ico s u, g (6*i+a) := by
  apply sum_image
  intro i _ j _ h
  dsimp at h
  omega

/- Both orientations cover each interior prime, including the shift of the
   class 1 mod 6 at the right end. -/
private lemma lam_covers (s u b : ℕ) (hb : b=1 ∨ b=7) :
    θ (↑(6*u:ℕ)) - θ (↑(6*s+6:ℕ)) ≤
      ∑ i ∈ Ico s u, (Λ (6*i+5) + Λ (6*i+b)) := by
  let P := fun n : ℕ => (Icc 0 n).filter Nat.Prime
  have he (n : ℕ) : θ (n:ℝ) = ∑ p ∈ P n, Λ p := by
    rw [theta_eq_sum_Icc, Nat.floor_natCast]
    exact sum_congr rfl (fun p hp => (vonMangoldt_apply_prime (mem_filter.mp hp).2).symm)
  let S := fun d : ℕ => (Ico s u).image (fun i => 6*i+d)
  have hc : P (6*u) ⊆ (S 5 ∪ S b) ∪ P (6*s+6) := by
    intro p hp
    simp only [S,P,mem_filter,mem_Icc,mem_union,mem_image,mem_Ico] at hp ⊢
    by_cases h : p ≤ 6*s+6
    · exact Or.inr ⟨⟨Nat.zero_le _,h⟩,hp.2⟩
    left
    rcases prime_mod_six hp.2 (by omega) with h1|h5
    · right
      exact ⟨(p-b)/6,by omega,by omega⟩
    · left
      exact ⟨p/6,by omega,by omega⟩
  rw [he,he,sub_le_iff_le_add,sum_add_distrib]
  refine (sum_le_sum_of_subset_of_nonneg hc (fun _ _ _ => vonMangoldt_nonneg)).trans
    ((lam_union _ _).trans (add_le_add_left ?_ _))
  unfold S
  rw [← lam_image s u 5 (fun n => Λ n),← lam_image s u b (fun n => Λ n)]
  exact lam_union _ _


/-- An upper estimate for one uncentered progression sum. -/
def H1 : Prop :=
  ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    let S := (Icc 5 t).filter Nat.Prime
    let A := ∑ p ∈ S, Real.log p * (1/((p:ℝ)-1))
    let M := ((t^3-t^2:ℕ):ℝ)
    ∀ a b : ℕ, ((a = 5 ∧ (b = 1 ∨ b = 7)) ∨ (b = 5 ∧ (a = 1 ∨ a = 7))) →
      (∑ p ∈ S, Real.log p * ∑ i ∈ Ico (t^2) (t^3),
        (if p ∣ 6*i+a then (1:ℝ) else 0) * Λ (6*i+b)) ≤ 3*M*A + M/32

/-- A scalar lower estimate on the theta increment, with no shifted sums. -/
def H2 : Prop :=
  ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    let S := (Icc 5 t).filter Nat.Prime
    let A := ∑ p ∈ S, Real.log p * (1/((p:ℝ)-1))
    let M := ((t^3-t^2:ℕ):ℝ)
    A * (12*M - 2*(θ (↑(6*t^3:ℕ)) - θ (↑(6*t^2+6:ℕ)))) ≤ M/8

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_mo_508114_R1_H2_R1.H1 := by
  rintro ⟨s,prog⟩ ⟨u,thetaBound⟩
  refine ⟨max s u, ?_⟩
  intro t ht P R
  let S := (Icc 5 t).filter Nat.Prime
  let I := Ico (t^2) (t^3)
  let A := ∑ p ∈ S, Real.log p * (1/((p:ℝ)-1))
  let M := ((t^3-t^2:ℕ):ℝ)
  let T := θ (↑(6*t^3:ℕ)) - θ (↑(6*t^2+6:ℕ))
  let mass := fun b : ℕ => ∑ i ∈ I, Λ (6*i+b)
  let raw := fun a b : ℕ => ∑ p ∈ S, Real.log p * ∑ i ∈ I,
    (if p ∣ 6*i+a then (1:ℝ) else 0) * Λ (6*i+b)
  let corr := fun a b : ℕ => ∑ p ∈ S, Real.log p * ∑ i ∈ I,
    R p (6*i+a) * Λ (6*i+b)
  have expand (a b : ℕ) : corr a b = raw a b - A * mass b := by
    dsimp only [corr,raw,A,mass]
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    dsimp only [R]
    rw [mul_assoc, ← mul_sub]
    congr 1
    simp only [sub_mul, sum_sub_distrib, mul_sum]
  have bound (a b : ℕ)
      (hab : (a = 5 ∧ (b = 1 ∨ b = 7)) ∨ (b = 5 ∧ (a = 1 ∨ a = 7))) :
      corr a b ≤ 3*M*A + M/32 - A*mass b := by
    rw [expand]
    exact sub_le_sub (prog t (le_trans (le_max_left _ _) ht) a b hab) le_rfl
  have pos : 0 ≤ A := by
    apply sum_nonneg
    intro p hp
    have h5 : (5:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    exact mul_nonneg (Real.log_nonneg (by linarith)) (div_nonneg zero_le_one (by linarith))
  have cov (b : ℕ) (hb : b = 1 ∨ b = 7) : A*T ≤ A*(mass 5 + mass b) := by
    have h := lam_covers (t^2) (t^3) b hb
    rw [sum_add_distrib] at h
    exact mul_le_mul_of_nonneg_left h pos
  have defic : A*(12*M - 2*T) ≤ M/8 := thetaBound t (le_trans (le_max_right _ _) ht)
  calc
    _ = (corr 5 1 + corr 1 5) + (corr 5 7 + corr 7 5) := by
      dsimp only [corr,P]
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      rw [← mul_add, ← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib,
        ← sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ M/4 := by
      linarith only [bound 5 1 (by simp), bound 1 5 (by simp), bound 5 7 (by simp),
        bound 7 5 (by simp), cov 1 (by simp), cov 7 (by simp), defic]

end OMA.R_mo_508114_R1_H2_R1_H1_R1
