import OMAStatements.S_oeis_a133857_c2
import Mathlib

open Finset OMA.S_oeis_a133857_c2

/-!
# Missing orders for the base-eighteen repunits

For prime lengths above 17, small prime divisors have multiplicative
order exactly the length and lie in two residue classes modulo eight.
Count distinct orders, so that multiple divisors of the same term
contribute only once. The cutoff varies with the order, excluding
the prime repunit itself. The criterion works in both directions.
-/

namespace OMA.R_oeis_a133857_c2_R2

open scoped Classical

/-- A deficit in the number of distinct orders on some interval above
every prescribed bound. -/
def H1 : Prop :=
  ∀ B : ℕ, 17 ≤ B → ∃ N : ℕ,
  let P := (Ioc B N).filter Nat.Prime
  let r := fun q : ℕ => orderOf (18 : ZMod q)
  let Q := (Icc 19 (repunit N).sqrt).filter fun q =>
    q.Prime ∧ (q%8=1 ∨ q%8=7) ∧ r q ∈ P ∧ 17*q^2 < 18^(r q)
  (Q.image r).card < P.card

/-- The order is forced, including the exclusion of the denominator prime. -/
def H2 : Prop :=
  ∀ p q : ℕ, 17 < p → p.Prime → q.Prime → q ∣ repunit p →
    18 < q ∧ orderOf (18 : ZMod q) = p

/-- Odd order forces two to be a quadratic residue. -/
def H3 : Prop :=
  ∀ q : ℕ, 2 < q → q.Prime → Odd (orderOf (18 : ZMod q)) →
    q%8=1 ∨ q%8=7

theorem rep_eq_sum (k : ℕ) : repunit k = ∑ i ∈ range k, 18^i := by
  have eq := geom_sum_mul_of_one_le (show 1 ≤ (18:ℕ) by decide) k
  unfold repunit
  rw [← eq]
  exact Nat.mul_div_cancel _ (by decide : 0 < 17)

theorem rep_mul (k : ℕ) : repunit k * 17 + 1 = 18^k := by
  rw [rep_eq_sum]
  have eq := geom_sum_mul_of_one_le (show 1 ≤ (18:ℕ) by decide) k
  change (∑ i ∈ range k, 18^i)*17 = 18^k-1 at eq
  have pos : 0 < (18:ℕ)^k := by positivity
  omega

theorem rep_mono : StrictMono repunit := by
  intro i j ij
  have h := Nat.pow_lt_pow_right (show 1 < (18:ℕ) by decide) ij
  have := rep_mul i
  have := rep_mul j
  omega

theorem prime_index {k : ℕ} (hk : 2 ≤ k) (hr : (repunit k).Prime) : k.Prime := by
  let d := k.minFac
  have dp : d.Prime := Nat.minFac_prime (by omega)
  have de : d ∣ k := Nat.minFac_dvd k
  have dv : repunit d ∣ repunit k := by
    apply Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 17)
    rw [show repunit d * 17 = 18^d-1 by have := rep_mul d; omega,
        show repunit k * 17 = 18^k-1 by have := rep_mul k; omega]
    exact Nat.pow_sub_one_dvd_pow_sub_one _ de
  rcases hr.eq_one_or_self_of_dvd _ dv with h | h
  · have : repunit 1 < repunit d := rep_mono dp.two_le
    rw [show repunit 1 = 1 by decide,h] at this
    omega
  · exact rep_mono.injective h ▸ dp

theorem hit_composite {q : ℕ} (hq : 18 < q) (qp : q.Prime)
    (h : 17*q^2 < 18^(orderOf (18 : ZMod q))) :
    ¬(repunit (orderOf (18 : ZMod q))).Prime := by
  let p := orderOf (18 : ZMod q)
  have power : (18 : ZMod q)^p = 1 := pow_orderOf_eq_one _
  have eq := rep_mul p
  have hz : (↑(repunit p * 17) : ZMod q) = 0 := by
    have hc := congrArg (fun x : ℕ => (x : ZMod q)) eq
    push_cast at hc ⊢
    rw [power] at hc
    exact add_right_cancel (hc.trans (zero_add 1).symm)
  have div := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have rd : q ∣ repunit p := (qp.dvd_mul.mp div).resolve_right (fun d => by
    have := Nat.le_of_dvd (by decide : 0 < 17) d
    omega)
  intro pr
  change 17*q^2 < 18^p at h
  change (repunit p).Prime at pr
  rcases pr.eq_one_or_self_of_dvd _ rd with he | he
  · omega
  · nlinarith

theorem criterion (factor : H2) (residue : H3) :
    H1 ↔ type_of% @OMA.S_oeis_a133857_c2.main := by
  rw [Set.infinite_iff_exists_gt]
  constructor
  · intro deficit b
    let B := max 17 b
    obtain ⟨N,below⟩ := deficit B (le_max_left _ _)
    let P := (Ioc B N).filter Nat.Prime
    let r := fun q : ℕ => orderOf (18 : ZMod q)
    let Q := (Icc 19 (repunit N).sqrt).filter fun q =>
      q.Prime ∧ (q%8=1 ∨ q%8=7) ∧ r q ∈ P ∧ 17*q^2 < 18^(r q)
    change (Q.image r).card < P.card at below
    have missing : ¬ P ⊆ Q.image r := fun sub => below.not_ge (card_le_card sub)
    obtain ⟨p,hp,miss⟩ := not_subset.mp missing
    obtain ⟨mem,pp⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ioc.mp mem
    dsimp [B] at lo
    refine ⟨p,?_,by omega⟩
    change (repunit p).Prime
    by_contra nc
    let q := (repunit p).minFac
    have big : 1 < repunit p := by
      rw [← show repunit 1 = 1 by decide]
      exact rep_mono (by omega)
    have qp : q.Prime := Nat.minFac_prime (by omega)
    have sq : q^2 ≤ repunit p := Nat.minFac_sq_le_self (by omega) nc
    obtain ⟨hq,order⟩ := factor p q (by omega) pp qp (Nat.minFac_dvd _)
    change r q = p at order
    have odd : Odd (r q) := order.symm ▸ pp.odd_of_ne_two (by omega)
    apply miss
    refine mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,?_⟩,qp,
      residue q (by omega) qp odd,order.symm ▸ hp,?_⟩,order⟩
    · exact Nat.le_sqrt.mpr (by rw [← pow_two]; exact sq.trans (rep_mono.monotone hi))
    · rw [order]
      have := rep_mul p
      omega
  · intro inf B hb
    obtain ⟨N,prime,gt⟩ := inf B
    refine ⟨N,?_⟩
    let P := (Ioc B N).filter Nat.Prime
    let r := fun q : ℕ => orderOf (18 : ZMod q)
    let Q := (Icc 19 (repunit N).sqrt).filter fun q =>
      q.Prime ∧ (q%8=1 ∨ q%8=7) ∧ r q ∈ P ∧ 17*q^2 < 18^(r q)
    change (Q.image r).card < P.card
    change (repunit N).Prime at prime
    have mem : N ∈ P := mem_filter.mpr ⟨mem_Ioc.mpr ⟨gt,le_rfl⟩,prime_index (by omega) prime⟩
    apply card_lt_card
    constructor
    · intro a ha
      obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
      exact (mem_filter.mp hq).2.2.2.1
    · intro all
      obtain ⟨q,hq,ord⟩ := mem_image.mp (all mem)
      obtain ⟨rng,qp,_,_,cut⟩ := mem_filter.mp hq
      have lower := (mem_Icc.mp rng).1
      exact hit_composite lower qp cut (show (repunit (r q)).Prime by rwa [ord])

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a133857_c2.main := by
  intro h factor residue
  exact (criterion factor residue).mp h

end OMA.R_oeis_a133857_c2_R2
