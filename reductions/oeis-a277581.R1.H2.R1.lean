import OMAReductions.R_oeis_a277581_R1
import Mathlib

/-! Goldbach representations from polynomial squares on short intervals. -/

open Finset Polynomial

namespace OMA.R_oeis_a277581_R1_H2_R1

def H1 : Prop :=
  ∀ (A : Finset ℕ) (t : ℕ),
    0 < ((∑ i ∈ A, (X : ℕ[X]) ^ i)^2).coeff t ↔
      ∃ i ∈ A, ∃ j ∈ A, i + j = t

def H2 : Prop :=
  ∀ (n k c p q i j : ℕ), 0 < n → k^2 ≤ n →
    i ≤ (2*c+2)*k → j ≤ (2*c+2)*k →
    p+c*k = k^2+i → q+c*k = k^2+j →
    ⌈(((max p q - min p q : ℕ) ^ 2 : ℚ) / n)⌉₊ ≤ (2*c+2)^2

def H3 : Prop :=
  ∃ c : ℕ, ∀ k : ℕ,
    let A := (range ((2*c+2)*k + 1)).filter fun i => (k^2 + i - c*k).Prime
    ∀ r : ℕ, r ≤ 2*k → 2000 < k^2+r →
      0 < ((∑ i ∈ A, (X : ℕ[X]) ^ i)^2).coeff (2*(c*k+r))

/-- The window condition costs no strengthening of the original bound. -/
theorem converse (support : H1) (bound : OMA.R_oeis_a277581_R1.H2) : H3 := by
  obtain ⟨m,hm⟩ := bound
  let c := m+1
  refine ⟨c,?_⟩
  intro k A r hr hn
  let n := k^2+r
  obtain ⟨p,q,hp,hq,hs,hord,hceil⟩ := hm n hn
  rw [Nat.ceil_le,div_le_iff₀ (by exact_mod_cast (show 0 < n by unfold n; omega))] at hceil
  have hd : (q-p)^2 ≤ m*n := by exact_mod_cast hceil
  have hk : 1 ≤ k := by
    by_contra! he
    have : k = 0 := by omega
    subst k
    norm_num at hr hn
    omega
  have hnk : n ≤ 4*k^2 := by unfold n; nlinarith
  have hmc : 4*m ≤ c^2 := by
    unfold c
    rcases m with _ | m
    · decide
    · nlinarith
  have hgap : q-p ≤ c*k := by
    have hsq : (q-p)^2 ≤ (c*k)^2 :=
      calc
        _ ≤ m * (4*k^2) := hd.trans (Nat.mul_le_mul_left _ hnk)
        _ = 4*m*k^2 := by ring
        _ ≤ c^2*k^2 := Nat.mul_le_mul_right _ hmc
        _ = _ := (mul_pow c k 2).symm
    by_contra! hlt
    have he := (Nat.pow_le_pow_left (show c*k+1 ≤ q-p from hlt) 2).trans hsq
    rw [show (c*k+1)^2 = (c*k)^2 + 2*(c*k) + 1 by ring] at he
    omega
  have hwide : (2*c+2)*k = 2*(c*k)+2*k := by ring
  have hen : n = k^2+r := rfl
  have mem (a : ℕ) (hap : a.Prime) (ha : p ≤ a) (hb : a ≤ q) :
      a+c*k-k^2 ∈ A := by
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega),?_⟩
    rwa [show k^2+(a+c*k-k^2)-c*k = a by omega]
  exact (support _ _).mpr ⟨_,mem p hp le_rfl hord,_,mem q hq hord le_rfl,by omega⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a277581_R1.H2 := by
  rintro support gap ⟨c,cover⟩
  refine ⟨(2*c+2)^2,?_⟩
  intro n hn
  let k := Nat.sqrt n
  let r := n - k^2
  have hk : k^2 ≤ n := by rw [sq]; exact Nat.sqrt_le n
  have hnext : n < (k+1)^2 := by
    rw [sq]
    exact Nat.lt_succ_sqrt n
  have hr : r ≤ 2*k := by unfold r; nlinarith [Nat.sub_add_cancel hk]
  have he : k^2+r = n := Nat.add_sub_of_le hk
  obtain ⟨i,hi,j,hj,ht⟩ :=
    (support _ _).mp (cover k r hr (by omega))
  obtain ⟨hi,hpi⟩ := mem_filter.mp hi
  obtain ⟨hj,hpj⟩ := mem_filter.mp hj
  have hli := Nat.le_of_lt_succ (mem_range.mp hi)
  have hlj := Nat.le_of_lt_succ (mem_range.mp hj)
  let p := k^2 + i - c*k
  let q := k^2 + j - c*k
  have hp : p.Prime := hpi
  have hq : q.Prime := hpj
  have hpe : p+c*k = k^2+i := by unfold p; have := hpi.two_le; omega
  have hqe : q+c*k = k^2+j := by unfold q; have := hpj.two_le; omega
  refine ⟨min p q,max p q,?_,?_,by omega,min_le_max, gap n k c p q i j
    (by omega) hk hli hlj hpe hqe⟩
  · rcases le_total p q with h|h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  · rcases le_total p q with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]

end OMA.R_oeis_a277581_R1_H2_R1
