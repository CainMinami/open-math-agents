import OMAReductions.R_oeis_a246907_R1_H1_R1
import Mathlib

/-!
# Extracting a distinguished prime power in a putative odd cycle

Write m = n + σ(n) with σ(m) = 3n. Removing the complete 3-part
of m shows that 3 cannot divide m. Since m = s², some prime p
in s must supply a factor of 3 to σ(m), which forces p and its
exponent u in s to both be 1 modulo 3.

Write s = p^u t. The index n is determined by A = σ(p^(2u))/3
and B = σ(t²) as n = AB. Divisors of B scaled by A, together with
1, give a strict lower bound for σ(n). This tests the cofactor t
alone against p before any divisor sum involving A is needed.
-/

namespace OMA.R_oeis_a246907_R1_H1_R1_H1_R1
open ArithmeticFunction Finset OMA.R_oeis_a246907_R1_H1_R1

def H1 : Prop :=
  ∀ n m : ℕ, 2 ≤ n → m = n + sigma 1 n → sigma 1 m = 3*n → ¬3 ∣ m

def H2 : Prop :=
  ∀ s : ℕ, 0 < s → ¬3 ∣ s → 3 ∣ sigma 1 (s^2) →
    ∃ p u t : ℕ, p.Prime ∧ p%3 = 1 ∧ u%3=1 ∧ p.Coprime t ∧
      s = p^u * t ∧ 3 ∣ sigma 1 (p^(2*u))

def H3 : Prop :=
  ∀ p u t : ℕ, p.Prime → p%3 = 1 → u%3 = 1 → 0 < t → Odd t → ¬3 ∣ t → p.Coprime t →
    let A := sigma 1 (p^(2*u)) / 3
    let B := sigma 1 (t^2)
    (p+1)*(B + sigma 1 B) < 3*p*t^2 →
    A*B + sigma 1 (A*B) ≠ p^(2*u)*t^2

lemma strictSum (a b : ℕ) (ha : 1 < a) (hb : 0 < b) :
    a * sigma 1 b < sigma 1 (a*b) := by
  classical
  rw [sigma_one_apply,sigma_one_apply]
  let T := b.divisors.image (fun d => a*d)
  have hT : T ⊆ (a*b).divisors := by
    intro i hi
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left a (Nat.dvd_of_mem_divisors hd),by positivity⟩
  have h1 : 1 ∉ T := by
    intro h
    obtain ⟨d,_,eq⟩ := mem_image.mp h
    have := Nat.dvd_one.mp (show a ∣ 1 from ⟨d,eq.symm⟩)
    omega
  have sumT : ∑ i ∈ T, i = a * ∑ d ∈ b.divisors, d := by
    unfold T
    rw [sum_image,mul_sum]
    exact fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) e
  have hsub : insert 1 T ⊆ (a*b).divisors :=
    insert_subset (Nat.one_mem_divisors.mpr (by positivity)) hT
  have h := sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => d) hsub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert h1,sumT] at h
  omega

lemma factorBound (p u D : ℕ) (hp : p.Prime) (hu : u%3 = 1)
    (e : sigma 1 (p^(2*u)) = 3*D) :
    1 < D ∧ (p+1)*p^(2*u) ≤ 3*p*D := by
  have hpu : 2 ≤ p := hp.two_le
  have hle : p^2 ≤ p^(2*u) :=
    Nat.pow_le_pow_right hp.pos (by omega)
  have big : 4 ≤ p^(2*u) := le_trans (Nat.pow_le_pow_left hpu 2) hle
  have gt := self_lt_sigma (show 2 ≤ p^(2*u) by omega)
  refine ⟨by omega,?_⟩
  let t := p^(2*u-1)
  have eq : p*t = p^(2*u) := by
    dsimp [t]
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  have lt : t < p^(2*u) := by
    have ht : 0 < t := by dsimp [t]; positivity
    exact lt_of_lt_of_eq (by nlinarith : t < p*t) eq
  have pair := pair_le_sigma (n:=p^(2*u)) (by omega) (dvd_refl _)
    (show t ∣ p^(2*u) from ⟨p,eq.symm.trans (mul_comm _ _)⟩) lt.ne'
  nlinarith [Nat.mul_le_mul_left p pair,congrArg (p * ·) e]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a246907_R1_H1_R1.H1 := by
  intro avoid choose residual n hn _ _ _ ho hs _ _ he
  obtain ⟨s,hs⟩ := hs
  rw [← pow_two] at hs
  rw [hs] at ho he
  have hs0 : 0 < s := by
    by_contra! h
    rw [show s=0 by omega] at hs
    norm_num at hs
    omega
  have nd : ¬3 ∣ s := fun d => avoid n (s^2) hn hs.symm he (dvd_pow d (by decide))
  obtain ⟨p,u,t,hp,pr,ur,hc,hs',ha⟩ := choose s hs0 nd (by rw [he]; simp)
  have ht : 0 < t := Nat.pos_of_ne_zero (by
    intro e
    rw [hs',e,mul_zero] at hs0
    omega)
  have td : t ∣ s := ⟨p^u,hs'.trans (mul_comm _ _)⟩
  have ot : Odd t := by
    have hmod := Nat.odd_iff.mp ho
    rw [Nat.odd_iff]
    by_contra h
    have d : 2 ∣ t := by omega
    have d' := dvd_pow (d.trans td) (show 2 ≠ 0 by decide)
    omega
  have nt : ¬3 ∣ t := fun d => nd (d.trans td)
  have eq : s^2 = p^(2*u)*t^2 := by rw [hs',mul_pow,← pow_mul,mul_comm u]
  rw [eq] at hs he
  let A := sigma 1 (p^(2*u)) / 3
  let B := sigma 1 (t^2)
  have Ae : sigma 1 (p^(2*u)) = 3*A := (Nat.mul_div_cancel' ha).symm
  have Bp : 0 < B := by
    by_cases h : t = 1
    · simp [B,h]
    have h' : 2 ≤ t^2 := Nat.one_lt_pow (by decide) (by omega)
    exact lt_trans (by positivity) (self_lt_sigma h')
  obtain ⟨ag,lower⟩ := factorBound p u A hp ur Ae
  have ab : A * B = n := by
    rw [isMultiplicative_sigma.map_mul_of_coprime ((hc.pow_left (2*u)).pow_right 2),
      Ae,mul_assoc] at he
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) he
  have strong : A * (B + sigma 1 B) < p^(2*u)*t^2 := by
    have h := strictSum A B ag Bp
    rw [mul_add,ab,← hs]
    rw [ab] at h
    omega
  have test : (p+1)*(B + sigma 1 B) < 3*p*t^2 := by
    apply lt_of_mul_lt_mul_left _ (pow_nonneg (Nat.zero_le p) (2*u))
    calc
      _ = (p+1)*p^(2*u)*(B + sigma 1 B) := by ring
      _ ≤ 3*p*A*(B + sigma 1 B) := Nat.mul_le_mul_right _ lower
      _ = 3*p*(A*(B + sigma 1 B)) := by ring
      _ < 3*p*(p^(2*u)*t^2) := Nat.mul_lt_mul_of_pos_left strong (Nat.mul_pos (by decide) hp.pos)
      _ = _ := by ring
  exact residual p u t hp pr ur ht ot nt hc test (by change A*B + sigma 1 (A*B) = _; rw [ab,hs])

end OMA.R_oeis_a246907_R1_H1_R1_H1_R1

