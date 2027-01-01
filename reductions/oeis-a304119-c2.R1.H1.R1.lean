import OMAReductions.R_oeis_a304119_c2_R1
import Mathlib

/-!
# A sparse finite test for the shortcut ratio

Source https://oeis.org/A304119 and the two bounds of @thatoneguy006.
Take a minimizer on the odd inputs coprime to 3. Each such input m
except 1 has a strictly worse odd predecessor coprime to 3, namely
(2^j m−1)/3 with j in {1,2,3,4} chosen from m mod 9.
For a minimizer this predecessor must exceed the cutoff.
This removes two residue classes altogether and truncates the others.

Above 2782 the extra margin on units covers a single odd step from a
multiple of 3. After a halving the only further odd inputs needed lie
in a single residue class beyond the original interval. The numerical
bound there is a sufficient condition. Smaller odd multiples of 3
are certified by exact integer calculations. The remaining tests use
three integers. Each update consumes one halving, optionally preceded
by a tripling. The last two entries compare the scaled denominator
and numerator directly and the update freezes at 1.
-/

namespace OMA.R_oeis_a304119_c2_R1_H1_R1
open OMA.S_oeis_a304119_c2 Finset

/-- Dynamics, upper bound, and the finite exceptional set for the margin. -/
def H1 : Prop :=
  ratio 1 = 1 ∧
  (∀ n : ℕ, 1 ≤ n → (∃ j, step^[j] n = 1) →
    0 < ratio n ∧ ratio n ≤ 1 ∧
    (1 < n → n%2 = 0 → ratio n = ratio (step n)) ∧
    (1 < n → n%2 = 1 → (3*(n:ℚ)+1) * ratio n = (3*(n:ℚ)) * ratio (step n))) ∧

  (∀ i : ℕ, i < 464 → (∃ j, step^[j] (6*i+3) = 1) →
    (1840049047529878113 / 2305843009213693952 : ℚ) ≤ ratio (6*i+3)) ∧
  let F := fun z : ℕ × ℕ × ℕ =>
    if z.1 = 1 then z else
    if z.1%2 = 0 then (z.1/2,2*z.2.1,z.2.2)
    else ((3*z.1+1)/2,2*z.2.1,3*z.2.2)
  let ok := fun n : ℕ =>
    let z := F^[512] (n,798089675,n*1000000000)
    z.1 = 1 ∧ z.2.1 ≤ z.2.2
  ∀ n : ℕ, 1 ≤ n → (∃ j, step^[j] n = 1) → ok n →
    (798089675 / 1000000000 : ℚ) ≤ ratio n

/-- Check the four progressions of possible minimizing inputs. -/
def H2 : Prop :=
  let F := fun z : ℕ × ℕ × ℕ =>
    if z.1 = 1 then z else
    if z.1%2 = 0 then (z.1/2,2*z.2.1,z.2.2)
    else ((3*z.1+1)/2,2*z.2.1,3*z.2.2)
  let ok := fun n : ℕ =>
    let z := F^[512] (n,798089675,n*1000000000)
    z.1 = 1 ∧ z.2.1 ≤ z.2.2
  (∀ i : Fin 466034, ok (25165837 + 18*i.val)) ∧
  (∀ i : Fin 466034, ok (25165831 + 18*i.val)) ∧
  (∀ i : Fin 1165084, ok (12582923 + 18*i.val)) ∧
  (∀ i : Fin 1514610, ok (6291457 + 18*i.val))

/-- Integer certificates for the remaining progression beyond the cutoff. -/
def H3 : Prop :=
  let F := fun z : ℕ × ℕ × ℕ =>
    if z.1 = 1 then z else
    if z.1%2 = 0 then (z.1/2,2*z.2.1,z.2.2)
    else ((3*z.1+1)/2,2*z.2.1,3*z.2.2)
  let ok := fun n : ℕ =>
    let z := F^[512] (n,798089675,n*1000000000)
    z.1 = 1 ∧ z.2.1 ≤ z.2.2
  ∀ i : Fin 932068, ok (33554435 + 18*i.val)

theorem one_step {n : ℕ} (hn : 1 < n) :
    (∃ j, step^[j] n = 1) ↔ ∃ j, step^[j] (step n) = 1 := by
  constructor
  · rintro ⟨j,hj⟩
    cases j with
    | zero => simp at hj; omega
    | succ j => exact ⟨j,by rwa [Function.iterate_succ_apply] at hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨j+1,by rw [Function.iterate_succ_apply,hj]⟩

theorem double (h : H1) {n : ℕ} (p : 1 ≤ n) (e : ∃ j, step^[j] n = 1) (a : ℕ) :
    (∃ j, step^[j] (2^a*n) = 1) ∧ ratio (2^a*n) = ratio n := by
  induction a with
  | zero => simp [e]
  | succ a ih =>
    rw [pow_succ',mul_assoc]
    have pos : 1 < 2*(2^a*n) := by
      have : 0 < 2^a*n := by positivity
      omega
    have st : step (2*(2^a*n)) = 2^a*n := by simp [step]
    have reach := (one_step pos).mpr (by rw [st]; exact ih.1)
    have r := (h.2.1 _ (by omega) reach).2.2.1 pos (by omega)
    exact ⟨reach,r.trans ((congrArg ratio st).trans ih.2)⟩

theorem preimage {n : ℕ} (lo : 1 < n) (hi : n ≤ 33554432)
    (odd : n%2 = 1) (unit : n%3 ≠ 0)
    (nt : ¬ (((n%9 = 1 ∨ n%9 = 4) ∧ 100663297 < 4*n) ∨
      (n%9 = 5 ∧ 100663297 < 8*n) ∨ (n%9 = 7 ∧ 100663297 < 16*n))) :
    ∃ m j : ℕ, 1 < m ∧ m ≤ 33554432 ∧ m%2 = 1 ∧ m%3 ≠ 0 ∧ 3*m+1 = 2^j*n := by
  by_cases t : n%9 = 2 ∨ n%9 = 8
  · refine ⟨(2*n-1)/3,1,?_⟩
    norm_num
    omega
  by_cases u : n%9 = 1 ∨ n%9 = 4
  · refine ⟨(4*n-1)/3,2,?_⟩
    norm_num
    omega
  by_cases v : n%9 = 5
  · refine ⟨(8*n-1)/3,3,?_⟩
    norm_num
    omega
  have last : n%9 = 7 := by
    have mod3 := Nat.mod_mod_of_dvd n (by decide : 3 ∣ 9)
    have key : n%9 = 0 ∨ n%9 = 3 ∨ n%9 = 6 ∨ n%9 = 7 := by omega
    rcases key with a|a|a|a
    · rw [a] at mod3; omega
    · rw [a] at mod3; omega
    · rw [a] at mod3; omega
    · exact a
  refine ⟨(16*n-1)/3,4,?_⟩
  norm_num
  omega

set_option maxHeartbeats 600000 in
theorem odd_bound (h : H1) (test : H2) {x : ℕ} (p : 1 ≤ x) (b : x ≤ 33554432)
    (o : x%2 = 1) (u : x%3 ≠ 0) (e : ∃ j, step^[j] x = 1) :
    (798089675 / 1000000000 : ℚ) ≤ ratio x := by
  classical
  let S := (Icc 1 33554432).filter fun n : ℕ => n%2 = 1 ∧ n%3 ≠ 0 ∧ ∃ j, step^[j] n = 1
  have mem : x ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨p,b⟩,o,u,e⟩
  obtain ⟨n,hn,minimal⟩ := S.exists_min_image ratio ⟨x,mem⟩
  refine le_trans ?_ (minimal x mem)
  obtain ⟨bn,on',un,en⟩ := mem_filter.mp hn
  obtain ⟨pn,up⟩ := mem_Icc.mp bn
  rcases pn.eq_or_lt with eq|gt
  · rw [← eq,h.1]
    norm_num
  by_cases t : (((n%9 = 1 ∨ n%9 = 4) ∧ 100663297 < 4*n) ∨
      (n%9 = 5 ∧ 100663297 < 8*n) ∨ (n%9 = 7 ∧ 100663297 < 16*n))
  · apply h.2.2.2 n pn en
    obtain ⟨a,b',c,d⟩ := test
    rcases t with ⟨o',u'⟩ | ⟨o',u'⟩ | ⟨o',u'⟩
    · rcases o' with h1|h4
      · let i : Fin 466034 := ⟨(n-25165837)/18,by omega⟩
        have eq : 25165837 + 18*i.val = n := by dsimp [i]; omega
        exact eq ▸ a i
      · let i : Fin 466034 := ⟨(n-25165831)/18,by omega⟩
        have eq : 25165831 + 18*i.val = n := by dsimp [i]; omega
        exact eq ▸ b' i
    · let i : Fin 1165084 := ⟨(n-12582923)/18,by omega⟩
      have eq : 12582923 + 18*i.val = n := by dsimp [i]; omega
      exact eq ▸ c i
    · let i : Fin 1514610 := ⟨(n-6291457)/18,by omega⟩
      have eq : 6291457 + 18*i.val = n := by dsimp [i]; omega
      exact eq ▸ d i
  obtain ⟨m,j,pm,bm,om,um,eq⟩ := preimage gt up on' un t
  have sm : step m = 2^j*n := by simp [step,om,eq]
  obtain ⟨em,rm⟩ := double h pn en j
  rw [← sm] at em rm
  have hit := (one_step pm).mpr em
  have r := h.2.1 m (by omega) hit
  have worse := r.2.2.2 pm om
  rw [rm] at worse
  have le := minimal m (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,bm⟩,om,um,hit⟩)
  exfalso
  nlinarith [r.1,mul_le_mul_of_nonneg_left le (show (0:ℚ) ≤ 3*(m:ℚ) by positivity)]

theorem units (h : H1) (test : H2) (extra : H3) {n : ℕ} (p : 1 ≤ n)
    (b : n ≤ 50331648) (alt : 33554432 < n → n%9 = 5)
    (u : n%3 ≠ 0) (e : ∃ j, step^[j] n = 1) :
    (798089675 / 1000000000 : ℚ) ≤ ratio n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ev : n%2 = 0
    · have lt : 1 < n := by omega
      have st : step n = n/2 := by simp [step,ev]
      rw [(h.2.1 n p e).2.2.1 lt ev]
      exact ih (step n) (by omega) (by omega) (by omega) (by omega) (by omega) ((one_step lt).mp e)
    rcases le_or_gt n 33554432 with small|big
    · exact odd_bound h test p small (by omega) u e
    · apply h.2.2.2 n p e
      let i : Fin 932068 := ⟨(n-33554435)/18,by omega⟩
      have eq : 33554435 + 18*i.val = n := by have := alt big; dsimp [i]; omega
      exact eq ▸ extra i

theorem main : H1 → H2 → H3 → OMA.R_oeis_a304119_c2_R1.H1 := by
  intro h test extra n p b e
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have info := h.2.1 n p e
    by_cases u : n%3 ≠ 0
    · have q := units h test extra p (by omega) (by omega) u e
      exact ⟨le_trans (by norm_num : (1840049047529878113 / 2305843009213693952 : ℚ) ≤ (798089675 / 1000000000 : ℚ)) q,info.2.1,fun _ => q⟩
    refine ⟨?_,info.2.1,fun v => (u v).elim⟩
    have lt : 1 < n := by omega
    by_cases ev : n%2 = 0
    · have st : step n = n/2 := by simp [step,ev]
      rw [info.2.2.1 lt ev]
      exact (ih (step n) (by omega) (by omega) (by omega) ((one_step lt).mp e)).1
    by_cases small : n ≤ 2782
    · have eq : n = 6*(n/6)+3 := by omega
      exact eq.symm ▸ (h.2.2.1 (n/6) (by omega) (by rw [← eq]; exact e))
    have sn : step n = 3*n+1 := by simp [step,ev]
    have ee := (one_step lt).mp e
    have ss : step (step n) = (3*n+1)/2 := by
      rw [sn,step,if_pos (by omega)]
    have lo := units h test extra (n := step (step n)) (by omega) (by omega)
      (by omega) (by omega) ((one_step (by omega : 1 < step n)).mp ee)
    rw [← (h.2.1 _ (by omega) ee).2.2.1 (by omega) (by omega)] at lo
    have eq := info.2.2.2 lt (by omega)
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 3*(n:ℚ)+1)
    rw [eq]
    have l : (2783:ℚ) ≤ n := by exact_mod_cast (by omega : 2783 ≤ n)
    exact le_trans (by linarith : (3*(n:ℚ)+1)*(1840049047529878113 / 2305843009213693952 : ℚ) ≤ 3*(n:ℚ)*(798089675 / 1000000000 : ℚ))
      (mul_le_mul_of_nonneg_left lo (by positivity))

end OMA.R_oeis_a304119_c2_R1_H1_R1
