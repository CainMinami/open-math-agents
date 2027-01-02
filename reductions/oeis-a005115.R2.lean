import OMAStatements.S_oeis_a005115
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

-- Reduction oeis-a005115.R2 of A005115: Let i, i+d, i+2d, ..., i+(n-1)d be an n-term arithmetic progression of primes; choose the one which minimizes the last term; then
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
A sieve by least prime factor for the factorial bound in OEIS A005115.

The finite part, through27, is unconditional. It certifies seven progressions
using Lucas's test and uses each one for a block of lengths. The data sources
are given with the blocks. See also A. Granville, Prime Number Patterns,
section 2.1, https://dms.umontreal.ca/~andrew/PDF/PrimePattMonthly.1.pdf.

For larger n put N = n!. Work in a rectangle of positive steps and starting
values such that every term lies above the square root of N and at most N.
Sieve pairs by the least prime factor at each position.

* Up to n we count complete periods of units with primorial step.
* From n to the cube root of N, each new prime p costs at most a fraction
  n(9p-n)/(8p²) if the indicated first moment bound holds. Disjoint
  translates prove the bound whenever the primorial periods fit, in
  particular up to 3n/2. H2 covers the remaining primes in this stage.
  The complement of the fraction is (p-n)(8p-n)/(8p²). H1 controls the
  product of these factors using only scalar arithmetic.
* Past the cube root the only possible composites are semiprimes. Split
  the interval up to the square root into 4n bands. Count a loss by marking
  a position and the smaller prime of its factor pair. H3 bounds this sum
  with multiplicity, so each band retains at least 7/9 of its input.
  This gives a lower bound K (7/9)^(4n) on the final number of pairs.

H1, H2 and H3 are sufficient estimates left open by this reduction.
-/

namespace OMA.R_oeis_a005115_R2

open Finset

/-- A numerical Euler product bound. W is the product of the primes up to n,
Y is the cube root cutoff and K is the required population there. -/
def H1 : Prop :=
  ∀ n : ℕ, 28 ≤ n →
    let N := n.factorial
    let W := ∏ q ∈ (range (n+1)).filter Nat.Prime, q
    let Y := Nat.nthRoot 3 N
    let P := (Ico (n+1) (Y+1)).filter Nat.Prime
    let K := n^2 * (3^n + Y)
    K * (∏ p ∈ P, 8*p^2) ≤
      (N/2/W - ((N/4+2)/W + 1)) * W.totient * (N/(2*n)/W) *
        ∏ p ∈ P, (p-n)*(8*p-n)

/-- A first moment bound for divisibility by a single new prime, conditional
on avoiding smaller primes. Only the range beyond the translation lemma
is needed. A pair hit in several positions is counted with multiplicity. -/
def H2 : Prop :=
  ∀ n : ℕ, 28 ≤ n →
    let N := n.factorial
    let Y := Nat.nthRoot 3 N
    ∀ p : ℕ, 3*n < 2*p → p ≤ Y → p.Prime →
      N/2 < N/4+2 + (8*p+1) * (p * ∏ q ∈ (range p).filter Nat.Prime, q) →
      let B := Icc (N/4+2) (N/2) ×ˢ Icc 1 (N/(2*n))
      let S := B.filter fun b => ∀ k : Fin n, p ≤ Nat.minFac (b.1 + (k : ℕ)*b.2)
      n^2 * (3^n + Y) ≤ S.card →
        8*p^2 * (∑ i : Fin n, (S.filter fun b => p ∣ b.1 + (i : ℕ)*b.2).card) ≤
          n*(9*p-n)*S.card

/-- A first moment bound for marked semiprimes with smaller factor in one
geometric band. Only the unmarked positions are sieved in the numerator.
The size condition is the population guaranteed upon entering the band. -/
def H3 : Prop :=
  ∀ n : ℕ, 28 ≤ n →
    let N := n.factorial
    let K := n^2 * (3^n + Nat.nthRoot 3 N)
    let B := Icc (N/4+2) (N/2) ×ˢ Icc 1 (N/(2*n))
    let R := fun j : ℕ => Nat.nthRoot (24*n) (N^(8*n+j))
    ∀ j < 4*n,
      let S := B.filter fun b => ∀ k : Fin n, R j < Nat.minFac (b.1 + (k : ℕ)*b.2)
      K * 7^j ≤ S.card * 9^j →
      9 * (∑ i : Fin n,
        if (R j+1)^2 ≤ N/2 + (i : ℕ)*(N/(2*n)) then
          let T := B.filter fun b => ∀ k : Fin n, k ≠ i → R j < Nat.minFac (b.1 + (k : ℕ)*b.2)
          ∑ q ∈ (Ioc (R j) (R (j+1))).filter Nat.Prime, (T.filter fun b =>
            let x := b.1 + (i : ℕ)*b.2
            q ∣ x ∧ q ≤ x/q ∧ (x/q).Prime).card
        else 0) ≤ 2 * S.card

lemma wheel_pos (k : ℕ) : 0 < ∏ q ∈ (range k).filter Nat.Prime, q := by
  apply Finset.prod_pos
  exact fun q hq => (mem_filter.mp hq).2.pos

lemma rough_wheel {m k : ℕ} (hm : 2 ≤ m) :
    k ≤ m.minFac ↔ m.Coprime (∏ q ∈ (range k).filter Nat.Prime, q) := by
  constructor
  · intro h
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨hqk, hp⟩ := mem_filter.mp hq
    exact (hp.coprime_iff_not_dvd.mpr (fun hd =>
      (mem_range.mp hqk).not_ge (h.trans (Nat.minFac_le_of_dvd hp.two_le hd)))).symm
  · intro h
    by_contra! hlt
    have hp := Nat.minFac_prime (n := m) (by omega)
    have hd : m.minFac ∣ ∏ q ∈ (range k).filter Nat.Prime, q :=
      dvd_prod_of_mem (fun q => q) (mem_filter.mpr ⟨mem_range.mpr hlt, hp⟩)
    exact hp.coprime_iff_not_dvd.mp (h.of_dvd_right hd).symm (Nat.minFac_dvd _)

/-- Use only the complete periods of reduced residue classes contained
in the permitted interval. -/
lemma count_units (L U w : ℕ) (hw : 0 < w) :
    (U / w - (L / w + 1)) * w.totient ≤
      ((Icc L U).filter (fun a => a.Coprime w)).card := by
  let b := L / w + 1
  have hb : L < b*w := by
    have h1 := Nat.mod_add_div L w
    have h2 := Nat.mod_lt L hw
    dsimp only [b]
    rw [Nat.succ_mul, mul_comm (L / w)]
    omega
  change (U / w - b) * w.totient ≤ _
  have hcard : (U / w - b)*w.totient =
      (Ico b (U / w) ×ˢ (range w).filter (fun a => w.Coprime a)).card := by
    rw [card_product, Nat.card_Ico, Nat.totient_eq_card_coprime]
  rw [hcard]
  apply card_le_card_of_injOn (fun z => z.2 + z.1*w)
  · rintro ⟨k,r⟩ h
    obtain ⟨hk,hr⟩ := mem_product.mp h
    obtain ⟨hk,hu⟩ := mem_Ico.mp hk
    obtain ⟨hr,hc⟩ := mem_filter.mp hr
    have hkw : b*w ≤ k*w := Nat.mul_le_mul_right _ hk
    have hup := (Nat.mul_le_mul_right w (show k+1 ≤ U/w from hu)).trans
      (Nat.div_mul_le_self U w)
    rw [Nat.succ_mul] at hup
    have hrw : r < w := mem_range.mp hr
    change r+k*w ∈ _
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      (Nat.coprime_add_mul_right_left _ _ _).mpr hc.symm⟩
  · rintro ⟨k,r⟩ h ⟨l,s⟩ h' he
    have hr : r < w := mem_range.mp (mem_filter.mp (mem_product.mp h).2).1
    have hs : s < w := mem_range.mp (mem_filter.mp (mem_product.mp h').2).1
    change r+k*w = s+l*w at he
    have hrs := congrArg (· % w) he
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at hrs
    subst s
    have hkl := Nat.eq_of_mul_eq_mul_right hw (Nat.add_left_cancel he)
    subst l
    rfl

/-- Count a rectangular family of pairs avoiding every prime at most n. -/
lemma seed (n L U D : ℕ) (hl : 2 ≤ L) :
    let w := ∏ q ∈ (range (n+1)).filter Nat.Prime, q
    ((Icc L U).filter (fun a => a.Coprime w)).card * (D / w) ≤
      (((Icc L U) ×ˢ (Icc 1 D)).filter (fun z =>
        ∀ i : Fin n, n+1 ≤ Nat.minFac (z.1 + (i : ℕ) * z.2))).card := by
  intro w
  let A := (Icc L U).filter (fun a => a.Coprime w)
  have hw : 0 < w := wheel_pos _
  have he : A.card * (D / w) = (A ×ˢ Icc 1 (D / w)).card := by
    rw [card_product, Nat.card_Icc, Nat.add_sub_cancel]
  rw [he]
  apply card_le_card_of_injOn (fun z => (z.1, z.2 * w))
  · rintro ⟨a,k⟩ h
    obtain ⟨ha,hk⟩ := mem_product.mp h
    obtain ⟨ha, hcop⟩ := mem_filter.mp ha
    obtain ⟨hk, hk'⟩ := mem_Icc.mp hk
    refine mem_filter.mpr ⟨mem_product.mpr ⟨ha, mem_Icc.mpr ⟨Nat.mul_pos hk hw,
      (Nat.mul_le_mul_right w hk').trans (Nat.div_mul_le_self D w)⟩⟩, ?_⟩
    intro i
    change n+1 ≤ (a + (i : ℕ) * (k * w)).minFac
    have hal : L ≤ a := (mem_Icc.mp ha).1
    rw [rough_wheel (by omega), ← mul_assoc]
    exact (Nat.coprime_add_mul_right_left _ _ _).mpr hcop
  · rintro ⟨a,k⟩ _ ⟨b,l⟩ _ h
    obtain ⟨hab,hkl⟩ := Prod.mk.inj h
    exact Prod.ext hab (Nat.eq_of_mul_eq_mul_right hw hkl)

/-- Charging the union of the bad events separately to each marked position. -/
lemma union_charge {n : ℕ} (B T : Finset (ℕ × ℕ)) (E : Fin n → Finset (ℕ × ℕ))
    (v d : ℕ) (hc : ∀ z ∈ B, z ∈ T ∨ ∃ i, z ∈ E i)
    (hE : d * (∑ i, (E i).card) ≤ v * B.card) :
    d * B.card ≤ d * T.card + v * B.card := by
  classical
  have hsub : B ⊆ T ∪ univ.biUnion E := by
    intro z hz
    rcases hc z hz with ht|⟨i,hi⟩
    · exact mem_union_left _ ht
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 : d * (univ.biUnion E).card ≤ v * B.card :=
    (Nat.mul_le_mul_left _ card_biUnion_le).trans hE
  exact (Nat.mul_le_mul_left d h1).trans (by rw [mul_add]; omega)

lemma shift_unique {a b k l p W t : ℕ} (hp : p.Coprime W)
    (ha : p ∣ a+t) (hb : p ∣ b+t) (hk : k < p) (hl : l < p)
    (he : a + k*W = b + l*W) : k = l := by
  have aux : ∀ x y i j : ℕ, p ∣ x+t → p ∣ y+t → i < p →
      x + i*W = y + j*W → i ≤ j := by
    intro x y i j hx hy hi hxy
    by_contra! hij
    have hij' := Nat.mul_le_mul_right W hij.le
    have hx' : (i-j)*W = (y+t) - (x+t) := by
      rw [Nat.sub_mul]
      omega
    have hd := hp.dvd_of_dvd_mul_right (m := i-j) (hx' ▸ Nat.dvd_sub hy hx)
    have := Nat.le_of_dvd (by omega : 0 < i-j) hd
    omega
  exact le_antisymm (aux a b k l ha hb hk he) (aux b a l k hb ha hl he.symm)

/-- Away from the right edge, each marked hit gives p different candidates
by translating the first term by multiples of W. The images are disjoint. -/
lemma shift_bulk {p W U i : ℕ} {S : Finset (ℕ × ℕ)} (hp : p.Coprime W)
    (hf : ∀ z ∈ S, ∀ k : ℕ, z.1 + k*W ≤ U → (z.1 + k*W, z.2) ∈ S) :
    p * ((S.filter fun z => p ∣ z.1 + i*z.2).filter
      (fun z => z.1 + p*W ≤ U)).card ≤ S.card := by
  conv_lhs => lhs; rw [← card_range p]
  rw [← card_product]
  apply card_le_card_of_injOn (fun z => (z.2.1 + z.1*W, z.2.2))
  · rintro ⟨k,z⟩ h
    obtain ⟨hk,hz⟩ := mem_product.mp h
    obtain ⟨hz,hu⟩ := mem_filter.mp hz
    exact hf z (mem_filter.mp hz).1 k
      (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right W (mem_range.mp hk).le) _) hu)
  · rintro ⟨k,a,d⟩ h ⟨l,b,e⟩ h' he
    obtain ⟨he,rfl⟩ := Prod.mk.inj he
    obtain ⟨hk,ha⟩ := mem_product.mp h
    obtain ⟨hl,hb⟩ := mem_product.mp h'
    have hka := (mem_filter.mp (mem_filter.mp ha).1).2
    have hlb := (mem_filter.mp (mem_filter.mp hb).1).2
    have hkl : k = l := shift_unique (a := a) (b := b) (t := i*d) hp hka hlb (mem_range.mp hk) (mem_range.mp hl) he
    change a + k*W = b + l*W at he
    subst l
    have hab := Nat.add_right_cancel he
    subst b
    rfl

/-- The final interval of width pW has 8p disjoint translates into earlier
intervals, preserving both eligibility and the marked divisibility. -/
lemma shift_edge {p W L U i : ℕ} {S : Finset (ℕ × ℕ)}
    (hsize : L + (8*p+1)*(p*W) ≤ U)
    (hu : ∀ z ∈ S, z.1 ≤ U)
    (hb : ∀ z ∈ S, ∀ k : ℕ, L + k*W ≤ z.1 → (z.1 - k*W, z.2) ∈ S) :
    let H := S.filter fun z => p ∣ z.1 + i*z.2
    (8*p+1) * (H.filter (fun z => ¬ z.1 + p*W ≤ U)).card ≤ H.card := by
  intro H
  have hfit : ∀ (k a : ℕ), k < 8*p+1 → ¬ a + p*W ≤ U → L + k*(p*W) ≤ a := by
    intro k a hk ha
    have := Nat.mul_le_mul_right (p*W) (show k+1 ≤ 8*p+1 by omega)
    rw [Nat.succ_mul] at this
    omega
  rw [← card_range (8*p+1), ← card_product]
  apply card_le_card_of_injOn (fun z => (z.2.1 - z.1*(p*W), z.2.2))
  · rintro ⟨k, a, d⟩ h
    obtain ⟨hk,hz⟩ := mem_product.mp h
    obtain ⟨hz,ha⟩ := mem_filter.mp hz
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    have hf : L + k*(p*W) ≤ a := hfit k a (mem_range.mp hk) ha
    apply mem_filter.mpr
    constructor
    · change (a - k*(p*W), d) ∈ S
      rw [← mul_assoc] at hf ⊢
      exact hb (a,d) hz (k*p) hf
    · change p ∣ a - k*(p*W) + i*d
      have hd' : p ∣ k*(p*W) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      rw [show a - k*(p*W) + i*d = a + i*d - k*(p*W) by omega]
      exact Nat.dvd_sub hd hd'
  · rintro ⟨k,a,d⟩ h ⟨l,b,e⟩ h' he
    obtain ⟨he,rfl⟩ := Prod.mk.inj he
    obtain ⟨hk,ha⟩ := mem_product.mp h
    obtain ⟨hl,hb'⟩ := mem_product.mp h'
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    obtain ⟨hb',hb''⟩ := mem_filter.mp hb'
    change a - k*(p*W) = b - l*(p*W) at he
    have ua : a ≤ U := hu (a,d) (mem_filter.mp ha).1
    have ub : b ≤ U := hu (b,d) (mem_filter.mp hb').1
    have fa := hfit k a (mem_range.mp hk) ha'
    have fb := hfit l b (mem_range.mp hl) hb''
    change ¬ a + p*W ≤ U at ha'
    change ¬ b + p*W ≤ U at hb''
    have hkl : k = l := by
      rcases lt_trichotomy k l with hlt|heq|hlt
      · have := Nat.mul_le_mul_right (p*W) (show k+1 ≤ l from hlt)
        rw [Nat.succ_mul] at this
        omega
      · exact heq
      · have := Nat.mul_le_mul_right (p*W) (show l+1 ≤ k from hlt)
        rw [Nat.succ_mul] at this
        omega
    subst l
    have hab : a = b := by omega
    subst b
    rfl

lemma periodic_loss {n p L U D : ℕ} (hnp : n < p) (hp : p.Prime) (hl : 2 ≤ L)
    (hsize : L + (8*p+1) * (p * ∏ q ∈ (range p).filter Nat.Prime, q) ≤ U) :
    let S := ((Icc L U) ×ˢ (Icc 1 D)).filter fun z =>
      ∀ i : Fin n, p ≤ Nat.minFac (z.1 + (i : ℕ) * z.2)
    ∀ i : Fin n, 8*p^2 * (S.filter fun z => p ∣ z.1 + (i : ℕ) * z.2).card ≤
      (9*p - n) * S.card := by
  intro S i
  let W := ∏ q ∈ (range p).filter Nat.Prime, q
  have hcop : p.Coprime W := by
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨h, hq⟩ := mem_filter.mp hq
    exact (Nat.coprime_primes hp hq).mpr (ne_of_gt (mem_range.mp h))
  have hfor : ∀ z ∈ S, ∀ k, z.1 + k*W ≤ U → (z.1 + k*W,z.2) ∈ S := by
    rintro ⟨a,d⟩ hz k hle
    obtain ⟨hz,hf⟩ := mem_filter.mp hz
    obtain ⟨ha,hd⟩ := mem_product.mp hz
    have hal : L ≤ a := (mem_Icc.mp ha).1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨?_, hle⟩, hd⟩, ?_⟩
    · exact hal.trans (Nat.le_add_right _ _)
    intro j
    change p ≤ (a + k*W + (j : ℕ)*d).minFac
    rw [add_right_comm, rough_wheel (by omega)]
    exact (Nat.coprime_add_mul_right_left _ W _).mpr
      ((rough_wheel (m := a + (j : ℕ)*d) (by omega)).mp (hf j))
  have hback : ∀ z ∈ S, ∀ k, L + k*W ≤ z.1 → (z.1 - k*W,z.2) ∈ S := by
    rintro ⟨a,d⟩ hz k hle
    change L + k*W ≤ a at hle
    obtain ⟨hz,hf⟩ := mem_filter.mp hz
    obtain ⟨ha,hd⟩ := mem_product.mp hz
    have hau : a ≤ U := (mem_Icc.mp ha).2
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, hd⟩, ?_⟩
    · exact Nat.le_sub_of_add_le hle
    · exact (Nat.sub_le _ _).trans hau
    intro j
    change p ≤ (a - k*W + (j : ℕ)*d).minFac
    rw [rough_wheel (by omega)]
    apply (Nat.coprime_add_mul_right_left _ W k).mp
    rw [add_right_comm, Nat.sub_add_cancel (by omega)]
    exact (rough_wheel (m := a + (j : ℕ)*d) (by omega)).mp (hf j)
  have hup : ∀ z ∈ S, z.1 ≤ U := by
    intro z hz
    exact (mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).1).2
  let H := S.filter fun z => p ∣ z.1 + (i : ℕ)*z.2
  let G := H.filter fun z => z.1 + p*W ≤ U
  have h1 : p * G.card ≤ S.card := shift_bulk (i := i) hcop hfor
  have h2 : (8*p+1) * (H.filter (fun z => ¬ z.1 + p*W ≤ U)).card ≤ H.card :=
    shift_edge (i := i) hsize hup hback
  have h3 : G.card + (H.filter (fun z => ¬ z.1 + p*W ≤ U)).card = H.card :=
    card_filter_add_card_filter_not _
  have h4 : 8*p*H.card ≤ (8*p+1)*G.card := by
    linarith only [h2, congrArg (fun x => (8*p+1)*x) h3]
  change 8*p^2*H.card ≤ (9*p-n)*S.card
  calc
    _ = p * (8*p*H.card) := by ring
    _ ≤ p * ((8*p+1)*G.card) := Nat.mul_le_mul_left _ h4
    _ = (8*p+1)*(p*G.card) := by ring
    _ ≤ (9*p-n)*S.card := Nat.mul_le_mul (by omega) h1

lemma early_step {n p L U D : ℕ} (hnp : n < p)
    (hm : let S := ((Icc L U) ×ˢ (Icc 1 D)).filter fun z =>
          ∀ i : Fin n, p ≤ Nat.minFac (z.1 + (i : ℕ) * z.2)
          8*p^2 * (∑ i : Fin n, (S.filter fun z => p ∣ z.1 + (i : ℕ) * z.2).card) ≤
            n * (9*p - n) * S.card) :
    let S := fun t => ((Icc L U) ×ˢ (Icc 1 D)).filter fun z =>
      ∀ i : Fin n, t ≤ Nat.minFac (z.1 + (i : ℕ) * z.2)
    (p-n)*(8*p-n) * (S p).card ≤ 8*p^2 * (S (p+1)).card := by
  intro S
  let E := fun i : Fin n => (S p).filter fun z => p ∣ z.1 + (i : ℕ)*z.2
  have hc : ∀ z ∈ S p, z ∈ S (p+1) ∨ ∃ i, z ∈ E i := by
    intro z hz
    obtain ⟨hb, hf⟩ := mem_filter.mp hz
    by_cases h : ∀ i : Fin n, p+1 ≤ Nat.minFac (z.1 + (i : ℕ)*z.2)
    · exact Or.inl (mem_filter.mpr ⟨hb,h⟩)
    push Not at h
    obtain ⟨i,hi⟩ := h
    have he : Nat.minFac (z.1 + (i : ℕ)*z.2) = p := by have := hf i; omega
    exact Or.inr ⟨i, mem_filter.mpr ⟨hz, he ▸ Nat.minFac_dvd _⟩⟩
  have h := union_charge (S p) (S (p+1)) E (n*(9*p-n)) (8*p^2) hc hm
  have he : (p-n)*(8*p-n) + n*(9*p-n) = 8*p^2 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hnp.le
    rw [show p-n = k by omega, show 8*p-n = 7*p+k by omega,
        show 9*p-n = 8*p+k by omega, hk]
    ring
  have h' := congrArg (fun x => x * (S p).card) he
  rw [add_mul] at h'
  omega

/-- Keep the cost of every remaining sieve step on the left of the
invariant. Hence each use of a local estimate starts above its threshold. -/
lemma spend {a b K : ℕ} {M f g : ℕ → ℕ} (hab : a ≤ b)
    (hfg : ∀ p, a ≤ p → p < b → f p ≤ g p ∧ 0 < g p)
    (hstep : ∀ p, a ≤ p → p < b → K ≤ M p → f p * M p ≤ g p * M (p+1))
    (hcost : K * (∏ p ∈ Ico a b, g p) ≤ M a * ∏ p ∈ Ico a b, f p) :
    K ≤ M b := by
  have inv : ∀ j, a ≤ j → j ≤ b →
      K * (∏ p ∈ Ico j b, g p) ≤ M j * ∏ p ∈ Ico j b, f p := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => hcost
    | succ j hj ih =>
      intro hsucc
      have hjb : j < b := hsucc
      have h := ih hjb.le
      have h0 : K ≤ M j := by
        have h1 : (∏ p ∈ Ico j b, f p) ≤ ∏ p ∈ Ico j b, g p := by
          apply prod_le_prod'
          intro p hp
          obtain ⟨hjp,hpb⟩ := mem_Ico.mp hp
          exact (hfg p (hj.trans hjp) hpb).1
        have h2 : 0 < ∏ p ∈ Ico j b, g p := by
          apply prod_pos
          intro p hp
          obtain ⟨hjp,hpb⟩ := mem_Ico.mp hp
          exact (hfg p (hj.trans hjp) hpb).2
        exact Nat.le_of_mul_le_mul_right (h.trans (Nat.mul_le_mul_left _ h1)) h2
      have e : Ico j b = insert j (Ico (j+1) b) := (insert_Ico_succ_left_eq_Ico hjb).symm
      rw [e, prod_insert (by simp), prod_insert (by simp)] at h
      refine Nat.le_of_mul_le_mul_left ?_ (hfg j hj hjb).2
      rw [mul_left_comm]
      refine h.trans ?_
      rw [mul_left_comm (M j), ← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (hstep j hj hjb h0)
  simpa using inv b hab le_rfl

lemma first_sieve {n L U D Y K : ℕ} (hl : 2 ≤ L) (hy : n ≤ Y)
    (hcost : let W := ∏ q ∈ (range (n+1)).filter Nat.Prime, q
             let P := (Ico (n+1) (Y+1)).filter Nat.Prime
             K * (∏ p ∈ P, 8*p^2) ≤
               (U / W - (L / W + 1)) * W.totient * (D / W) *
               ∏ p ∈ P, (p-n)*(8*p-n))
    (hrest : ∀ p : ℕ, n < p → p ≤ Y → p.Prime →
      U < L + (8*p+1) * (p * ∏ q ∈ (range p).filter Nat.Prime, q) →
      let S := ((Icc L U) ×ˢ (Icc 1 D)).filter fun z =>
        ∀ i : Fin n, p ≤ Nat.minFac (z.1 + (i : ℕ) * z.2)
      K ≤ S.card →
        8*p^2 * (∑ i : Fin n, (S.filter fun z => p ∣ z.1 + (i : ℕ) * z.2).card) ≤
          n*(9*p-n)*S.card) :
    K ≤ (((Icc L U) ×ˢ (Icc 1 D)).filter (fun z =>
      ∀ i : Fin n, Y+1 ≤ Nat.minFac (z.1 + (i : ℕ) * z.2))).card := by
  let S := fun t => ((Icc L U) ×ˢ (Icc 1 D)).filter fun z =>
    ∀ i : Fin n, t ≤ Nat.minFac (z.1 + (i : ℕ) * z.2)
  let f := fun p : ℕ => if p.Prime then (p-n)*(8*p-n) else 1
  let g := fun p : ℕ => if p.Prime then 8*p^2 else 1
  refine spend (a := n+1) (b := Y+1) (M := fun p => (S p).card) (f := f) (g := g)
    (by omega) ?_ ?_ ?_
  · intro p hp _
    dsimp [f,g]
    split
    · have hpos : 0 < p := by omega
      constructor
      · exact (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)).trans
          (le_of_eq (by ring))
      · positivity
    · omega
  · intro p hnp hpy hcard
    dsimp [f,g]
    split
    next hp =>
      apply early_step (by omega)
      by_cases h : L + (8*p+1) * (p * ∏ q ∈ (range p).filter Nat.Prime, q) ≤ U
      · dsimp only
        rw [Finset.mul_sum]
        refine (sum_le_sum (fun i _ =>
          periodic_loss (D := D) (n := n) (by omega) hp hl h i)).trans ?_
        simp [mul_assoc]
      · exact hrest p (by omega) (by omega) hp (by omega) hcard
    next hp =>
      rw [one_mul, one_mul]
      apply card_le_card
      intro z hz
      obtain ⟨hz,hf⟩ := mem_filter.mp hz
      have ha := (mem_Icc.mp (mem_product.mp hz).1).1
      refine mem_filter.mpr ⟨hz, fun i => ?_⟩
      have hq := Nat.minFac_prime (n := z.1 + (i : ℕ)*z.2) (by omega)
      have ne : Nat.minFac (z.1 + (i : ℕ)*z.2) ≠ p := fun he => hp (he ▸ hq)
      have := hf i
      omega
  · dsimp only at hcost
    rw [prod_filter, prod_filter (s := Ico (n+1) (Y+1))] at hcost
    have h := (Nat.mul_le_mul_right (D / ∏ q ∈ (range (n+1)).filter Nat.Prime, q)
      (count_units L U _ (wheel_pos (n+1)))).trans (seed n L U D hl)
    exact hcost.trans (Nat.mul_le_mul_right _ h)

lemma box_bounds {n a d N : ℕ}
    (ha : a ∈ Icc (N / 4 + 2) (N / 2)) (hd : d ∈ Icc 1 (N / (2*n))) :
    0 < d ∧ a + (n-1)*d ≤ N ∧
      ∀ i : Fin n, 2 ≤ a + (i : ℕ)*d ∧ a + (i : ℕ)*d ≤ N ∧ N < (a + (i : ℕ)*d)^2 := by
  obtain ⟨hal, hau⟩ := mem_Icc.mp ha
  obtain ⟨hdl, hdu⟩ := mem_Icc.mp hd
  have h1 := (Nat.mul_le_mul_left (2*n) hdu).trans (Nat.mul_div_le N (2*n))
  rw [mul_assoc] at h1
  have hm := Nat.mul_le_mul_right d (Nat.sub_le n 1)
  refine ⟨hdl, by omega, fun i => ?_⟩
  have hi := Nat.mul_le_mul_right d i.isLt.le
  refine ⟨by omega, by omega, ?_⟩
  have h2 : N + 4 < 4*(a + (i : ℕ)*d) := by omega
  nlinarith [sq_nonneg (a + (i : ℕ)*d - 2 : ℤ)]

/-- A term lost between the cube root and the square root factors into
two primes. Mark the smaller one, with equality allowed for a square. -/
lemma cofactor {x N : ℕ} (hx : 2 ≤ x) (hu : x ≤ N) (hs : N < x^2)
    (h3 : N < x.minFac^3) (h2 : x.minFac^2 ≤ N) :
    x.minFac ≤ x / x.minFac ∧ (x / x.minFac).Prime := by
  let p := x.minFac
  let r := x / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have he : p*r = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hlt : p < x := by
    by_contra! h
    exact hs.not_ge ((Nat.pow_le_pow_left h 2).trans h2)
  have hr : 2 ≤ r := by
    by_contra! h
    have := Nat.mul_le_mul_left p (show r ≤ 1 by omega)
    omega
  have hdr : r ∣ x := ⟨p, by rw [mul_comm, he]⟩
  have hm : p ≤ r.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : r ≠ 1)).two_le ((Nat.minFac_dvd _).trans hdr)
  refine ⟨Nat.minFac_le_of_dvd hr hdr, ?_⟩
  change r.Prime
  by_contra hn
  have hsq := (Nat.pow_le_pow_left hm 2).trans (Nat.minFac_sq_le_self (by omega) hn)
  have hbad : p^3 ≤ N := calc
    _ = p * p^2 := by ring
    _ ≤ p * r := Nat.mul_le_mul_left _ hsq
    _ = x := he
    _ ≤ N := hu
  exact h3.not_ge hbad

lemma lower_cut {n N j : ℕ} (hn : 0 < n) (hN : 0 < N) :
    Nat.nthRoot 3 N ≤ Nat.nthRoot (24*n) (N^(8*n+j)) := by
  rw [Nat.le_nthRoot_iff (by omega)]
  have h : (Nat.nthRoot 3 N)^3 ≤ N := (Nat.le_nthRoot_iff (by decide)).mp le_rfl
  rw [show 24*n = 3*(8*n) by omega, pow_mul]
  exact (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right hN (by omega))

lemma upper_cut {n N j : ℕ} (hn : 0 < n) (hN : 0 < N) (hj : j ≤ 4*n) :
    Nat.nthRoot (24*n) (N^(8*n+j)) ≤ Nat.nthRoot 2 N := by
  rw [Nat.le_nthRoot_iff (by decide)]
  by_contra! h
  have hbad := Nat.pow_lt_pow_left h (show 12*n ≠ 0 by omega)
  rw [← pow_mul, show 2*(12*n) = 24*n by omega] at hbad
  have hle := (Nat.le_nthRoot_iff (n := 24*n) (b := N^(8*n+j)) (by omega)).mp le_rfl
  exact hbad.not_ge (hle.trans (Nat.pow_le_pow_right hN (by omega)))

lemma inactive_band {n N y : ℕ} {i : Fin n} {b : ℕ × ℕ} {q : ℕ}
    (hb : b ∈ Icc (N/4+2) (N/2) ×ˢ Icc 1 (N/(2*n)))
    (hq : y < q) (hle : q ≤ (b.1 + (i : ℕ)*b.2) / q) :
    (y+1)^2 ≤ N/2 + (i : ℕ)*(N/(2*n)) := by
  obtain ⟨ha,hd⟩ := mem_product.mp hb
  calc
    _ ≤ q^2 := Nat.pow_le_pow_left hq 2
    _ = q*q := sq q
    _ ≤ q*((b.1 + (i : ℕ)*b.2) / q) := Nat.mul_le_mul_left _ hle
    _ ≤ b.1 + (i : ℕ)*b.2 := Nat.mul_div_le _ _
    _ ≤ _ := Nat.add_le_add (mem_Icc.mp ha).2 (Nat.mul_le_mul_left _ (mem_Icc.mp hd).2)

lemma band_step {n N y z : ℕ}
    (hy : Nat.nthRoot 3 N ≤ y) (hz : z ≤ Nat.nthRoot 2 N)
    (hbound :
      let B := Icc (N/4+2) (N/2) ×ˢ Icc 1 (N/(2*n))
      let S := B.filter fun b => ∀ k : Fin n, y < Nat.minFac (b.1 + (k : ℕ)*b.2)
      9 * (∑ i : Fin n,
        if (y+1)^2 ≤ N/2 + (i : ℕ)*(N/(2*n)) then
          let T := B.filter fun b => ∀ k : Fin n, k ≠ i → y < Nat.minFac (b.1 + (k : ℕ)*b.2)
          ∑ q ∈ (Ioc y z).filter Nat.Prime, (T.filter fun b =>
            let x := b.1 + (i : ℕ)*b.2
            q ∣ x ∧ q ≤ x/q ∧ (x/q).Prime).card
        else 0) ≤ 2 * S.card) :
    let B := Icc (N/4+2) (N/2) ×ˢ Icc 1 (N/(2*n))
    let S := fun t => B.filter fun b => ∀ k : Fin n, t < Nat.minFac (b.1 + (k : ℕ)*b.2)
    7 * (S y).card ≤ 9 * (S z).card := by
  intro B S
  let T := fun i : Fin n => B.filter fun b =>
    ∀ k : Fin n, k ≠ i → y < Nat.minFac (b.1 + (k : ℕ)*b.2)
  let F := fun (i : Fin n) (q : ℕ) => (T i).filter fun b =>
    let x := b.1 + (i : ℕ)*b.2
    q ∣ x ∧ q ≤ x/q ∧ (x/q).Prime
  let E := fun i : Fin n => ((Ioc y z).filter Nat.Prime).biUnion (F i)
  have hc : ∀ b ∈ S y, b ∈ S z ∨ ∃ i, b ∈ E i := by
    intro b hb
    obtain ⟨hb,hf⟩ := mem_filter.mp hb
    by_cases h : ∀ k : Fin n, z < Nat.minFac (b.1 + (k : ℕ)*b.2)
    · exact Or.inl (mem_filter.mpr ⟨hb,h⟩)
    push Not at h
    obtain ⟨i,hi⟩ := h
    let x := b.1 + (i : ℕ)*b.2
    obtain ⟨ha,hd⟩ := mem_product.mp hb
    obtain ⟨hx,hu,hs⟩ := (box_bounds (n := n) (N := N) ha hd).2.2 i
    have hq : x.minFac.Prime := Nat.minFac_prime (by dsimp [x]; omega)
    have h3 : N < x.minFac^3 := (Nat.nthRoot_lt_iff (by decide)).mp (hy.trans_lt (hf i))
    have h2 : x.minFac^2 ≤ N := (Nat.le_nthRoot_iff (by decide)).mp (hi.trans hz)
    refine Or.inr ⟨i, mem_biUnion.mpr ⟨x.minFac,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hf i,hi⟩, hq⟩, ?_⟩⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb, fun k _ => hf k⟩,
      Nat.minFac_dvd _, cofactor hx hu hs h3 h2⟩
  have hE : 9 * (∑ i, (E i).card) ≤ 2 * (S y).card := by
    refine le_trans (Nat.mul_le_mul_left 9 ?_) hbound
    apply sum_le_sum
    intro i _
    by_cases hact : (y+1)^2 ≤ N/2 + (i : ℕ)*(N/(2*n))
    · rw [if_pos hact]
      exact card_biUnion_le
    have hempty : E i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro b hb
      obtain ⟨q,hq,hb⟩ := mem_biUnion.mp hb
      obtain ⟨ht,_,hqr,_⟩ := mem_filter.mp hb
      exact hact (inactive_band (i := i) (N := N) (mem_filter.mp ht).1
        (mem_Ioc.mp (mem_filter.mp hq).1).1 hqr)
    simp [hempty, hact]
  have h := union_charge (S y) (S z) E 2 9 hc hE
  omega

lemma last_sieve {n N K : ℕ} (hn : 0 < n) (hN : 0 < N)
    (hseed :
      let B := Icc (N/4+2) (N/2) ×ˢ Icc 1 (N/(2*n))
      K ≤ (B.filter fun b => ∀ k : Fin n,
        Nat.nthRoot 3 N + 1 ≤ Nat.minFac (b.1 + (k : ℕ)*b.2)).card)
    (hband :
      let B := Icc (N/4+2) (N/2) ×ˢ Icc 1 (N/(2*n))
      let R := fun j : ℕ => Nat.nthRoot (24*n) (N^(8*n+j))
      ∀ j < 4*n,
        let S := B.filter fun b => ∀ k : Fin n, R j < Nat.minFac (b.1 + (k : ℕ)*b.2)
        K * 7^j ≤ S.card * 9^j →
        9 * (∑ i : Fin n,
          if (R j+1)^2 ≤ N/2 + (i : ℕ)*(N/(2*n)) then
            let T := B.filter fun b => ∀ k : Fin n, k ≠ i → R j < Nat.minFac (b.1 + (k : ℕ)*b.2)
            ∑ q ∈ (Ioc (R j) (R (j+1))).filter Nat.Prime, (T.filter fun b =>
              let x := b.1 + (i : ℕ)*b.2
              q ∣ x ∧ q ≤ x/q ∧ (x/q).Prime).card
          else 0) ≤ 2 * S.card) :
    let B := Icc (N/4+2) (N/2) ×ˢ Icc 1 (N/(2*n))
    K * 7^(4*n) ≤ (B.filter fun b => ∀ k : Fin n,
      (b.1 + (k : ℕ)*b.2).Prime).card * 9^(4*n) := by
  intro B
  let R := fun j : ℕ => Nat.nthRoot (24*n) (N^(8*n+j))
  let S := fun j => B.filter fun b => ∀ k : Fin n, R j < Nat.minFac (b.1 + (k : ℕ)*b.2)
  have hinv : ∀ j, j ≤ 4*n → K * 7^j ≤ (S j).card * 9^j := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [pow_zero,pow_zero,mul_one,mul_one]
      refine hseed.trans (card_le_card ?_)
      intro b h
      obtain ⟨hb,hf⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨hb, fun i => ?_⟩
      have h3 : N < (b.1 + (i : ℕ)*b.2).minFac^3 :=
        (Nat.nthRoot_lt_iff (by decide)).mp (hf i)
      apply (Nat.nthRoot_lt_iff (by omega : 24*n ≠ 0)).mpr
      rw [add_zero, show 24*n = 3*(8*n) by omega, pow_mul _ 3 (8*n)]
      exact Nat.pow_lt_pow_left h3 (by omega : 8*n ≠ 0)
    | succ j ih =>
      intro hj
      have hh := ih (by omega)
      have he : 7 * (S j).card ≤ 9 * (S (j+1)).card :=
        band_step (y := R j) (z := R (j+1)) (N := N)
          (lower_cut hn hN) (upper_cut hn hN hj) (hband j hj hh)
      rw [pow_succ,pow_succ,← mul_assoc]
      refine (Nat.mul_le_mul_right _ hh).trans ?_
      calc
        _ = 7 * (S j).card * 9^j := by ring
        _ ≤ 9 * (S (j+1)).card * 9^j := Nat.mul_le_mul_right _ he
        _ = _ := by ring
  refine (hinv (4*n) le_rfl).trans (Nat.mul_le_mul_right _ (card_le_card ?_))
  intro b hb
  obtain ⟨hb,hf⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨hb, fun k => ?_⟩
  obtain ⟨ha,hd⟩ := mem_product.mp hb
  obtain ⟨hx,hu,_⟩ := (box_bounds (n := n) (N := N) ha hd).2.2 k
  by_contra hn'
  have hs := (Nat.minFac_sq_le_self (by omega) hn').trans hu
  have he := Nat.pow_le_pow_left hs (12*n)
  rw [← pow_mul, show 2*(12*n) = 24*n by omega] at he
  have ht := (Nat.nthRoot_lt_iff (by omega : 24*n ≠ 0)).mp (hf k)
  rw [show 8*n+4*n = 12*n by omega] at ht
  exact ht.not_ge he

lemma cube_factorial {n : ℕ} (hn : 28 ≤ n) : n ≤ Nat.nthRoot 3 n.factorial := by
  rw [Nat.le_nthRoot_iff (by decide)]
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    have h1 : (n+1)^2 ≤ n^3 := by
      nlinarith [show 0 ≤ (n-4)*n^2 by positivity, Nat.mul_le_mul_right (n^2) hn]
    rw [show (n+1)^3 = (n+1)*(n+1)^2 by ring]
    exact Nat.mul_le_mul_left _ (h1.trans ih)

lemma factorial_room {n : ℕ} (hn : 28 ≤ n) :
    19*n^2*8^n + 16 ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have hs : (n+1)*8 ≤ n^2 := by nlinarith
    have hh : 19*(n+1)^2*8^(n+1) ≤ (n+1)*(19*n^2*8^n) := by
      calc
        _ = (n+1)*(19*((n+1)*8)*8^n) := by rw [pow_succ]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs))
    rw [Nat.factorial_succ]
    refine le_trans ?_ (Nat.mul_le_mul_left _ ih)
    rw [mul_add]
    exact Nat.add_le_add hh (by omega)

/-- There is room for the preceding disjoint translates at every prime up
to 3n/2. The explicit size test often works even farther. -/
lemma room_for_shifts {n p : ℕ} (hn : 28 ≤ n) (hp : p.Prime) (h : 2*p ≤ 3*n) :
    n.factorial/4 + 2 + (8*p+1)*(p*∏ q ∈ (range p).filter Nat.Prime, q) ≤
      n.factorial/2 := by
  have hW : 4 * (∏ q ∈ (range p).filter Nat.Prime, q) ≤ 8^n := by
    have hpp : 0 < p := hp.pos
    have h1 : (∏ q ∈ (range p).filter Nat.Prime, q) ≤ 4^(p-1) := by
      cases p with
      | zero => omega
      | succ m => exact primorial_le_four_pow m
    calc
      _ ≤ 4 * 4^(p-1) := Nat.mul_le_mul_left 4 h1
      _ = 4^p := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hpp]
      _ = 2^(2*p) := by rw [pow_mul]; norm_num
      _ ≤ 2^(3*n) := Nat.pow_le_pow_right (by decide) h
      _ = 8^n := by rw [pow_mul]; norm_num
  have h2 : (8*p+1)*p ≤ 19*n^2 := by
    nlinarith [Nat.pow_le_pow_left h 2]
  have he := Nat.mul_le_mul h2 hW
  rw [show (8*p+1)*p*(4*(∏ q ∈ (range p).filter Nat.Prime, q)) =
    4*((8*p+1)*(p*∏ q ∈ (range p).filter Nat.Prime, q)) by ring] at he
  have := factorial_room hn
  omega

/-- Under the estimates, the sifted box gives a quantitative lower bound,
in particular a nonempty set of progressions ending at most at n!. -/
lemma large_cases (h₁ : H1) (h₂ : H2) (h₃ : H3) {n : ℕ} (hn : 28 ≤ n) :
    ∃ a d : ℕ, 0 < d ∧ a + (n - 1) * d ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * d).Prime := by
  let N := n.factorial
  let Y := Nat.nthRoot 3 N
  let K := n^2 * (3^n + Y)
  let B := Icc (N/4+2) (N/2) ×ˢ Icc 1 (N/(2*n))
  have hseed : K ≤ (B.filter (fun b => ∀ i : Fin n,
      Y+1 ≤ Nat.minFac (b.1 + (i : ℕ)*b.2))).card := by
    refine first_sieve (n := n) (L := N/4+2) (U := N/2) (D := N/(2*n))
      (by omega) (cube_factorial hn) (h₁ n hn) ?_
    intro p _ hpy hp hshort
    have ht : 3*n < 2*p := lt_of_not_ge fun h =>
      hshort.not_ge (room_for_shifts hn hp h)
    exact h₂ n hn p ht hpy hp hshort
  have hn' : 0 < n := by omega
  have hnF : 0 < N := Nat.factorial_pos _
  have hcard := last_sieve (n := n) (N := N) (K := K) hn' hnF hseed (h₃ n hn)
  let A := B.filter fun b => ∀ i : Fin n, (b.1 + (i : ℕ)*b.2).Prime
  have hK : 0 < K := by unfold K; positivity
  have hpos : 0 < A.card * 9^(4*n) := lt_of_lt_of_le (Nat.mul_pos hK (by positivity)) hcard
  have hA : 0 < A.card := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, zero_mul] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨⟨a,d⟩,hb⟩ := card_pos.mp hA
  obtain ⟨hb,hap⟩ := mem_filter.mp hb
  obtain ⟨ha,hd⟩ := mem_product.mp hb
  obtain ⟨hd',hu,_⟩ := box_bounds (N := N) (n := n) ha hd
  exact ⟨a,d,hd',hu.trans (Nat.le_succ _),hap⟩

lemma from_block {n lo hi a d : ℕ} (hlo : lo ≤ n) (hhi : n ≤ hi)
    (hd : 0 < d) (hb : a + (lo - 1) * d ≤ lo.factorial + 1)
    (hstep : d ≤ lo.factorial) (hlo2 : 2 ≤ lo)
    (hp : ∀ i : Fin hi, (a + (i : ℕ) * d).Prime) :
    ∃ x y : ℕ, 0 < y ∧ x + (n - 1) * y ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (x + (i : ℕ) * y).Prime := by
  refine ⟨a, d, hd, ?_, fun i => hp ⟨i.val, lt_of_lt_of_le i.isLt hhi⟩⟩
  clear hhi hp
  induction n, hlo using Nat.le_induction with
  | base => exact hb
  | succ n hn ih =>
    have hdn : d ≤ n.factorial := hstep.trans (Nat.factorial_le hn)
    have hb' : d ≤ n * n.factorial :=
      hdn.trans (Nat.le_mul_of_pos_left _ (by omega))
    rw [Nat.factorial_succ, Nat.succ_mul, Nat.succ_sub_one]
    rw [show n * d = (n - 1) * d + d from by
        rw [← Nat.succ_mul, show (n - 1).succ = n by omega]]
    omega

lemma factors_cons {r : ℕ} {s : List ℕ} (hr : r.Prime)
    (hs : ∀ x ∈ s, Nat.Prime x) : ∀ x ∈ r :: s, Nat.Prime x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hr
  · exact hs _ hx

lemma factors_nil : ∀ x ∈ ([] : List ℕ), Nat.Prime x := by simp

lemma mem_factors {s : List ℕ} {q : ℕ} (hq : q.Prime) (hs : ∀ x ∈ s, Nat.Prime x)
    (hd : q ∣ s.prod) : q ∈ s := by
  induction s with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons r s ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with hr | ht
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hs r (by simp))).mp hr))
    · exact List.mem_cons_of_mem _ (ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)) ht)

/-- Lucas test with an explicitly factored multiple of p-1.
The recursion evaluates powers modulo p one exponent bit at a time. -/
lemma certify (p a k : ℕ) {s : List ℕ} (hs : ∀ x ∈ s, Nat.Prime x)
    (hb : 1 < p ∧ p < 2^64 ∧ p - 1 ∣ s.prod ^ k) :
    let f : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ prev e => (a ^ (e % 2) * (prev (e / 2)) ^ 2) % p)
    f 64 (p-1) = 1 ∧ s.all (fun q => f 64 ((p-1)/q) % p != 1) = true → p.Prime := by
  intro f test
  obtain ⟨hp, hsize, hfac⟩ := hb
  have hpow : ∀ m e : ℕ, e < 2^m → (f m e : ZMod p) = (a : ZMod p) ^ e := by
    intro m
    induction m with
    | zero =>
      intro e he
      rw [pow_zero] at he
      have : e = 0 := by omega
      subst e
      change ((1 : ℕ) : ZMod p) = _
      simp
    | succ m ih =>
      intro e he
      have half : e / 2 < 2^m := by
        rw [pow_succ] at he
        omega
      change (((a ^ (e % 2) * (f m (e / 2)) ^ 2) % p : ℕ) : ZMod p) = _
      rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ih _ half,
        ← pow_mul, ← pow_add, mul_comm (e / 2), Nat.mod_add_div]
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow 64 (p-1) (by omega), test.1, Nat.cast_one]
  · intro q hq hd heq
    have hm := mem_factors hq hs (hq.dvd_of_dvd_pow (dvd_trans hd hfac))
    have hn := List.all_eq_true.mp test.2 q hm
    have hh : (p - 1) / q < 2^64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    rw [← hpow 64 _ hh, ← Nat.cast_one (R := ZMod p)] at heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hp] at hv
    simp [hv] at hn

/- AP data for lengths 3 to 19 from Andrew Granville, Prime Number Patterns,
section 2.1. The 27-term AP was found by Rob Gahan with PrimeGrid in 2019,
https://www.primegrid.com/download/AP27-81292139.pdf. We need no minimality. -/
lemma block3 : ∀ i : Fin 3, (3 + (i : ℕ) * 2).Prime := by
  have c3 : Nat.Prime 3 := by norm_num
  have c5 : Nat.Prime 5 := by norm_num
  have c7 : Nat.Prime 7 := by norm_num
  intro i
  fin_cases i
  · exact c3
  · exact c5
  · exact c7

lemma block5 : ∀ i : Fin 5, (5 + (i : ℕ) * 6).Prime := by
  have c5 : Nat.Prime 5 := by norm_num
  have c11 : Nat.Prime 11 := by norm_num
  have c17 : Nat.Prime 17 := by norm_num
  have c23 : Nat.Prime 23 := by norm_num
  have c29 : Nat.Prime 29 := by norm_num
  intro i
  fin_cases i
  · exact c5
  · exact c11
  · exact c17
  · exact c23
  · exact c29

lemma block6 : ∀ i : Fin 6, (7 + (i : ℕ) * 30).Prime := by
  have c7 : Nat.Prime 7 := by norm_num
  have c37 : Nat.Prime 37 := by norm_num
  have c67 : Nat.Prime 67 := by norm_num
  have c97 : Nat.Prime 97 := by norm_num
  have c127 : Nat.Prime 127 := by norm_num
  have c157 : Nat.Prime 157 := by norm_num
  intro i
  fin_cases i
  · exact c7
  · exact c37
  · exact c67
  · exact c97
  · exact c127
  · exact c157

lemma block10 : ∀ i : Fin 10, (199 + (i : ℕ) * 210).Prime := by
  have c199 : Nat.Prime 199 := by norm_num
  have c409 : Nat.Prime 409 := by norm_num
  have c619 : Nat.Prime 619 := by norm_num
  have c829 : Nat.Prime 829 := by norm_num
  have c1039 : Nat.Prime 1039 := by norm_num
  have c1249 : Nat.Prime 1249 := by norm_num
  have c1459 : Nat.Prime 1459 := by norm_num
  have c2 : Nat.Prime 2 := by norm_num
  have c3 : Nat.Prime 3 := by norm_num
  have c139 : Nat.Prime 139 := by norm_num
  have c1669 : Nat.Prime 1669 :=
    certify 1669 2 2
      (factors_cons c2 (factors_cons c3 (factors_cons c139 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c313 : Nat.Prime 313 := by norm_num
  have c1879 : Nat.Prime 1879 :=
    certify 1879 6 1
      (factors_cons c2 (factors_cons c3 (factors_cons c313 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c29 : Nat.Prime 29 := by norm_num
  have c2089 : Nat.Prime 2089 :=
    certify 2089 7 3
      (factors_cons c2 (factors_cons c3 (factors_cons c29 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  intro i
  fin_cases i
  · exact c199
  · exact c409
  · exact c619
  · exact c829
  · exact c1039
  · exact c1249
  · exact c1459
  · exact c1669
  · exact c1879
  · exact c2089

set_option maxHeartbeats 3000000 in
lemma block13 : ∀ i : Fin 13, (4943 + (i : ℕ) * 60060).Prime := by
  have c2 : Nat.Prime 2 := by norm_num
  have c7 : Nat.Prime 7 := by norm_num
  have c353 : Nat.Prime 353 := by norm_num
  have c4943 : Nat.Prime 4943 :=
    certify 4943 7 1
      (factors_cons c2 (factors_cons c7 (factors_cons c353 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c11 : Nat.Prime 11 := by norm_num
  have c211 : Nat.Prime 211 := by norm_num
  have c4643 : Nat.Prime 4643 :=
    certify 4643 5 1
      (factors_cons c2 (factors_cons c11 (factors_cons c211 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c65003 : Nat.Prime 65003 :=
    certify 65003 5 1
      (factors_cons c2 (factors_cons c7 (factors_cons c4643 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c29 : Nat.Prime 29 := by norm_num
  have c8933 : Nat.Prime 8933 :=
    certify 8933 2 2
      (factors_cons c2 (factors_cons c7 (factors_cons c11 (factors_cons c29 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c125063 : Nat.Prime 125063 :=
    certify 125063 5 1
      (factors_cons c2 (factors_cons c7 (factors_cons c8933 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c59 : Nat.Prime 59 := by norm_num
  have c1889 : Nat.Prime 1889 :=
    certify 1889 3 5
      (factors_cons c2 (factors_cons c59 factors_nil))
      (by decide +kernel) (by decide +kernel)
  have c185123 : Nat.Prime 185123 :=
    certify 185123 2 2
      (factors_cons c2 (factors_cons c7 (factors_cons c1889 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c83 : Nat.Prime 83 := by norm_num
  have c245183 : Nat.Prime 245183 :=
    certify 245183 5 1
      (factors_cons c2 (factors_cons c7 (factors_cons c83 (factors_cons c211 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c991 : Nat.Prime 991 := by norm_num
  have c21803 : Nat.Prime 21803 :=
    certify 21803 2 1
      (factors_cons c2 (factors_cons c11 (factors_cons c991 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c305243 : Nat.Prime 305243 :=
    certify 305243 2 1
      (factors_cons c2 (factors_cons c7 (factors_cons c21803 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c97 : Nat.Prime 97 := by norm_num
  have c269 : Nat.Prime 269 := by norm_num
  have c365303 : Nat.Prime 365303 :=
    certify 365303 5 1
      (factors_cons c2 (factors_cons c7 (factors_cons c97 (factors_cons c269 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c23 : Nat.Prime 23 := by norm_num
  have c1321 : Nat.Prime 1321 := by norm_num
  have c425363 : Nat.Prime 425363 :=
    certify 425363 2 1
      (factors_cons c2 (factors_cons c7 (factors_cons c23 (factors_cons c1321 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c197 : Nat.Prime 197 := by norm_num
  have c34673 : Nat.Prime 34673 :=
    certify 34673 3 4
      (factors_cons c2 (factors_cons c11 (factors_cons c197 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c485423 : Nat.Prime 485423 :=
    certify 485423 5 1
      (factors_cons c2 (factors_cons c7 (factors_cons c34673 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c47 : Nat.Prime 47 := by norm_num
  have c829 : Nat.Prime 829 := by norm_num
  have c545483 : Nat.Prime 545483 :=
    certify 545483 2 1
      (factors_cons c2 (factors_cons c7 (factors_cons c47 (factors_cons c829 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c37 : Nat.Prime 37 := by norm_num
  have c167 : Nat.Prime 167 := by norm_num
  have c605543 : Nat.Prime 605543 :=
    certify 605543 5 2
      (factors_cons c2 (factors_cons c7 (factors_cons c37 (factors_cons c167 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c3 : Nat.Prime 3 := by norm_num
  have c5 : Nat.Prime 5 := by norm_num
  have c2161 : Nat.Prime 2161 :=
    certify 2161 23 4
      (factors_cons c2 (factors_cons c3 (factors_cons c5 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c47543 : Nat.Prime 47543 :=
    certify 47543 5 1
      (factors_cons c2 (factors_cons c11 (factors_cons c2161 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c665603 : Nat.Prime 665603 :=
    certify 665603 2 1
      (factors_cons c2 (factors_cons c7 (factors_cons c47543 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c17 : Nat.Prime 17 := by norm_num
  have c127 : Nat.Prime 127 := by norm_num
  have c3049 : Nat.Prime 3049 :=
    certify 3049 11 3
      (factors_cons c2 (factors_cons c3 (factors_cons c127 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c725663 : Nat.Prime 725663 :=
    certify 725663 7 1
      (factors_cons c2 (factors_cons c7 (factors_cons c17 (factors_cons c3049 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  intro i
  fin_cases i
  · exact c4943
  · exact c65003
  · exact c125063
  · exact c185123
  · exact c245183
  · exact c305243
  · exact c365303
  · exact c425363
  · exact c485423
  · exact c545483
  · exact c605543
  · exact c665603
  · exact c725663

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma block19 : ∀ i : Fin 19, (8297644387 + (i : ℕ) * 4180566390).Prime := by
  have c2 : Nat.Prime 2 := by norm_num
  have c3 : Nat.Prime 3 := by norm_num
  have c5 : Nat.Prime 5 := by norm_num
  have c401 : Nat.Prime 401 := by norm_num
  have c11 : Nat.Prime 11 := by norm_num
  have c653 : Nat.Prime 653 := by norm_num
  have c3919 : Nat.Prime 3919 :=
    certify 3919 3 1
      (factors_cons c2 (factors_cons c3 (factors_cons c653 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c344873 : Nat.Prime 344873 :=
    certify 344873 3 3
      (factors_cons c2 (factors_cons c11 (factors_cons c3919 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c1382940731 : Nat.Prime 1382940731 :=
    certify 1382940731 2 1
      (factors_cons c2
       (factors_cons c5 (factors_cons c401 (factors_cons c344873 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c8297644387 : Nat.Prime 8297644387 :=
    certify 8297644387 2 1
      (factors_cons c2 (factors_cons c3 (factors_cons c1382940731 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c10891 : Nat.Prime 10891 :=
    certify 10891 2 2
      (factors_cons c2 (factors_cons c3 (factors_cons c5 (factors_cons c11 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c13 : Nat.Prime 13 := by norm_num
  have c17 : Nat.Prime 17 := by norm_num
  have c15913 : Nat.Prime 15913 :=
    certify 15913 5 3
      (factors_cons c2 (factors_cons c3 (factors_cons c13 (factors_cons c17 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c12478210777 : Nat.Prime 12478210777 :=
    certify 12478210777 10 3
      (factors_cons c2
       (factors_cons c3 (factors_cons c10891 (factors_cons c15913 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c557 : Nat.Prime 557 := by norm_num
  have c7 : Nat.Prime 7 := by norm_num
  have c4984673 : Nat.Prime 4984673 :=
    certify 4984673 3 5
      (factors_cons c2 (factors_cons c7 (factors_cons c11 (factors_cons c17 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c16658777167 : Nat.Prime 16658777167 :=
    certify 16658777167 3 1
      (factors_cons c2
       (factors_cons c3 (factors_cons c557 (factors_cons c4984673 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c109 : Nat.Prime 109 := by norm_num
  have c461 : Nat.Prime 461 := by norm_num
  have c401993 : Nat.Prime 401993 :=
    certify 401993 3 3
      (factors_cons c2 (factors_cons c109 (factors_cons c461 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c803987 : Nat.Prime 803987 :=
    certify 803987 2 1
      (factors_cons c2 (factors_cons c401993 factors_nil))
      (by decide +kernel) (by decide +kernel)
  have c48239221 : Nat.Prime 48239221 :=
    certify 48239221 11 2
      (factors_cons c2 (factors_cons c3 (factors_cons c5 (factors_cons c803987 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c289435327 : Nat.Prime 289435327 :=
    certify 289435327 6 1
      (factors_cons c2 (factors_cons c3 (factors_cons c48239221 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c1736611963 : Nat.Prime 1736611963 :=
    certify 1736611963 2 1
      (factors_cons c2 (factors_cons c3 (factors_cons c289435327 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c20839343557 : Nat.Prime 20839343557 :=
    certify 20839343557 2 2
      (factors_cons c2 (factors_cons c3 (factors_cons c1736611963 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c41 : Nat.Prime 41 := by norm_num
  have c307 : Nat.Prime 307 := by norm_num
  have c409 : Nat.Prime 409 := by norm_num
  have c110431 : Nat.Prime 110431 :=
    certify 110431 3 3
      (factors_cons c2 (factors_cons c3 (factors_cons c5 (factors_cons c409 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c25019909947 : Nat.Prime 25019909947 :=
    certify 25019909947 2 2
      (factors_cons c2 (factors_cons c3
       (factors_cons c41 (factors_cons c307 (factors_cons c110431 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c107 : Nat.Prime 107 := by norm_num
  have c29 : Nat.Prime 29 := by norm_num
  have c1307 : Nat.Prime 1307 := by norm_num
  have c5685451 : Nat.Prime 5685451 :=
    certify 5685451 3 2
      (factors_cons c2
       (factors_cons c3 (factors_cons c5 (factors_cons c29 (factors_cons c1307 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c29200476337 : Nat.Prime 29200476337 :=
    certify 29200476337 5 4
      (factors_cons c2
       (factors_cons c3 (factors_cons c107 (factors_cons c5685451 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c131 : Nat.Prime 131 := by norm_num
  have c83 : Nat.Prime 83 := by norm_num
  have c530869 : Nat.Prime 530869 :=
    certify 530869 2 2
      (factors_cons c2
       (factors_cons c3 (factors_cons c13 (factors_cons c41 (factors_cons c83 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c5563507121 : Nat.Prime 5563507121 :=
    certify 5563507121 3 4
      (factors_cons c2
       (factors_cons c5 (factors_cons c131 (factors_cons c530869 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c33381042727 : Nat.Prime 33381042727 :=
    certify 33381042727 5 1
      (factors_cons c2 (factors_cons c3 (factors_cons c5563507121 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c1531 : Nat.Prime 1531 :=
    certify 1531 2 2
      (factors_cons c2 (factors_cons c3 (factors_cons c5 (factors_cons c17 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c631 : Nat.Prime 631 := by norm_num
  have c37861 : Nat.Prime 37861 :=
    certify 37861 2 2
      (factors_cons c2 (factors_cons c3 (factors_cons c5 (factors_cons c631 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c227167 : Nat.Prime 227167 :=
    certify 227167 3 1
      (factors_cons c2 (factors_cons c3 (factors_cons c37861 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c37561609117 : Nat.Prime 37561609117 :=
    certify 37561609117 2 3
      (factors_cons c2
       (factors_cons c3 (factors_cons c1531 (factors_cons c227167 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c239 : Nat.Prime 239 := by norm_num
  have c127 : Nat.Prime 127 := by norm_num
  have c191 : Nat.Prime 191 := by norm_num
  have c57301 : Nat.Prime 57301 :=
    certify 57301 6 2
      (factors_cons c2 (factors_cons c3 (factors_cons c5 (factors_cons c191 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c29108909 : Nat.Prime 29108909 :=
    certify 29108909 2 2
      (factors_cons c2 (factors_cons c127 (factors_cons c57301 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c41742175507 : Nat.Prime 41742175507 :=
    certify 41742175507 2 1
      (factors_cons c2
       (factors_cons c3 (factors_cons c239 (factors_cons c29108909 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c23 : Nat.Prime 23 := by norm_num
  have c89 : Nat.Prime 89 := by norm_num
  have c79 : Nat.Prime 79 := by norm_num
  have c32233 : Nat.Prime 32233 :=
    certify 32233 5 3
      (factors_cons c2 (factors_cons c3 (factors_cons c17 (factors_cons c79 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c45922741897 : Nat.Prime 45922741897 :=
    certify 45922741897 5 3
      (factors_cons c2 (factors_cons c3 (factors_cons c23
       (factors_cons c29 (factors_cons c89 (factors_cons c32233 factors_nil))))))
      (by decide +kernel) (by decide +kernel)
  have c149 : Nat.Prime 149 := by norm_num
  have c139 : Nat.Prime 139 := by norm_num
  have c18681323 : Nat.Prime 18681323 :=
    certify 18681323 2 1
      (factors_cons c2
       (factors_cons c11 (factors_cons c41 (factors_cons c139 (factors_cons c149 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c50103308287 : Nat.Prime 50103308287 :=
    certify 50103308287 3 2
      (factors_cons c2
       (factors_cons c3 (factors_cons c149 (factors_cons c18681323 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c37 : Nat.Prime 37 := by norm_num
  have c8101 : Nat.Prime 8101 :=
    certify 8101 6 4
      (factors_cons c2 (factors_cons c3 (factors_cons c5 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c178223 : Nat.Prime 178223 :=
    certify 178223 5 1
      (factors_cons c2 (factors_cons c11 (factors_cons c8101 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c122260979 : Nat.Prime 122260979 :=
    certify 122260979 2 3
      (factors_cons c2 (factors_cons c7 (factors_cons c178223 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c54283874677 : Nat.Prime 54283874677 :=
    certify 54283874677 2 2
      (factors_cons c2
       (factors_cons c3 (factors_cons c37 (factors_cons c122260979 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c47 : Nat.Prime 47 := by norm_num
  have c67 : Nat.Prime 67 := by norm_num
  have c151 : Nat.Prime 151 := by norm_num
  have c65837 : Nat.Prime 65837 :=
    certify 65837 2 2
      (factors_cons c2 (factors_cons c109 (factors_cons c151 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c58464441067 : Nat.Prime 58464441067 :=
    certify 58464441067 2 2
      (factors_cons c2 (factors_cons c3
       (factors_cons c47 (factors_cons c67 (factors_cons c65837 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c751 : Nat.Prime 751 := by norm_num
  have c19 : Nat.Prime 19 := by norm_num
  have c103 : Nat.Prime 103 := by norm_num
  have c289637 : Nat.Prime 289637 :=
    certify 289637 2 2
      (factors_cons c2 (factors_cons c19 (factors_cons c37 (factors_cons c103 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c62645007457 : Nat.Prime 62645007457 :=
    certify 62645007457 5 5
      (factors_cons c2
       (factors_cons c3 (factors_cons c751 (factors_cons c289637 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c251 : Nat.Prime 251 := by norm_num
  have c59 : Nat.Prime 59 := by norm_num
  have c261017 : Nat.Prime 261017 :=
    certify 261017 3 3
      (factors_cons c2 (factors_cons c7 (factors_cons c59 (factors_cons c79 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c44372891 : Nat.Prime 44372891 :=
    certify 44372891 2 1
      (factors_cons c2
       (factors_cons c5 (factors_cons c17 (factors_cons c261017 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c66825573847 : Nat.Prime 66825573847 :=
    certify 66825573847 3 1
      (factors_cons c2
       (factors_cons c3 (factors_cons c251 (factors_cons c44372891 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c347 : Nat.Prime 347 := by norm_num
  have c7723 : Nat.Prime 7723 :=
    certify 7723 3 3
      (factors_cons c2 (factors_cons c3 (factors_cons c11 (factors_cons c13 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c5359763 : Nat.Prime 5359763 :=
    certify 5359763 2 1
      (factors_cons c2 (factors_cons c347 (factors_cons c7723 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c5917178353 : Nat.Prime 5917178353 :=
    certify 5917178353 5 4
      (factors_cons c2
       (factors_cons c3 (factors_cons c23 (factors_cons c5359763 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c71006140237 : Nat.Prime 71006140237 :=
    certify 71006140237 2 2
      (factors_cons c2 (factors_cons c3 (factors_cons c5917178353 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c1493 : Nat.Prime 1493 := by norm_num
  have c157 : Nat.Prime 157 := by norm_num
  have c310861 : Nat.Prime 310861 :=
    certify 310861 6 2
      (factors_cons c2
       (factors_cons c3 (factors_cons c5 (factors_cons c11 (factors_cons c157 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c75186706627 : Nat.Prime 75186706627 :=
    certify 75186706627 3 4
      (factors_cons c2
       (factors_cons c3 (factors_cons c1493 (factors_cons c310861 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c2029 : Nat.Prime 2029 :=
    certify 2029 2 2
      (factors_cons c2 (factors_cons c3 (factors_cons c13 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c19403 : Nat.Prime 19403 :=
    certify 19403 2 1
      (factors_cons c2 (factors_cons c89 (factors_cons c109 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c3306969709 : Nat.Prime 3306969709 :=
    certify 3306969709 2 2
      (factors_cons c2 (factors_cons c3
       (factors_cons c7 (factors_cons c2029 (factors_cons c19403 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c79367273017 : Nat.Prime 79367273017 :=
    certify 79367273017 5 3
      (factors_cons c2 (factors_cons c3 (factors_cons c3306969709 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c449 : Nat.Prime 449 := by norm_num
  have c24247 : Nat.Prime 24247 :=
    certify 24247 3 3
      (factors_cons c2 (factors_cons c3 (factors_cons c449 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c293 : Nat.Prime 293 := by norm_num
  have c287141 : Nat.Prime 287141 :=
    certify 287141 2 2
      (factors_cons c2 (factors_cons c5 (factors_cons c7 (factors_cons c293 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c574283 : Nat.Prime 574283 :=
    certify 574283 2 1
      (factors_cons c2 (factors_cons c287141 factors_nil))
      (by decide +kernel) (by decide +kernel)
  have c83547839407 : Nat.Prime 83547839407 :=
    certify 83547839407 6 1
      (factors_cons c2
       (factors_cons c3 (factors_cons c24247 (factors_cons c574283 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  intro i
  fin_cases i
  · exact c8297644387
  · exact c12478210777
  · exact c16658777167
  · exact c20839343557
  · exact c25019909947
  · exact c29200476337
  · exact c33381042727
  · exact c37561609117
  · exact c41742175507
  · exact c45922741897
  · exact c50103308287
  · exact c54283874677
  · exact c58464441067
  · exact c62645007457
  · exact c66825573847
  · exact c71006140237
  · exact c75186706627
  · exact c79367273017
  · exact c83547839407

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
lemma block27 : ∀ i : Fin 27, (224584605939537911 + (i : ℕ) * 18135696597948930).Prime := by
  have c2 : Nat.Prime 2 := by norm_num
  have c5 : Nat.Prime 5 := by norm_num
  have c11 : Nat.Prime 11 := by norm_num
  have c29 : Nat.Prime 29 := by norm_num
  have c3 : Nat.Prime 3 := by norm_num
  have c79 : Nat.Prime 79 := by norm_num
  have c2371 : Nat.Prime 2371 :=
    certify 2371 2 1
      (factors_cons c2 (factors_cons c3 (factors_cons c5 (factors_cons c79 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c5569 : Nat.Prime 5569 :=
    certify 5569 13 6
      (factors_cons c2 (factors_cons c3 (factors_cons c29 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c23 : Nat.Prime 23 := by norm_num
  have c37 : Nat.Prime 37 := by norm_num
  have c5107 : Nat.Prime 5107 :=
    certify 5107 2 1
      (factors_cons c2 (factors_cons c3 (factors_cons c23 (factors_cons c37 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c30643 : Nat.Prime 30643 :=
    certify 30643 2 1
      (factors_cons c2 (factors_cons c3 (factors_cons c5107 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c29693250859 : Nat.Prime 29693250859 :=
    certify 29693250859 2 1
      (factors_cons c2 (factors_cons c3
       (factors_cons c29 (factors_cons c5569 (factors_cons c30643 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c224584605939537911 : Nat.Prime 224584605939537911 :=
    certify 224584605939537911 7 1
      (factors_cons c2 (factors_cons c5 (factors_cons c11
       (factors_cons c29 (factors_cons c2371 (factors_cons c29693250859 factors_nil))))))
      (by decide +kernel) (by decide +kernel)
  have c59 : Nat.Prime 59 := by norm_num
  have c89 : Nat.Prime 89 := by norm_num
  have c73 : Nat.Prime 73 := by norm_num
  have c463 : Nat.Prime 463 := by norm_num
  have c439 : Nat.Prime 439 := by norm_num
  have c51803 : Nat.Prime 51803 :=
    certify 51803 2 1
      (factors_cons c2 (factors_cons c59 (factors_cons c439 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c310819 : Nat.Prime 310819 :=
    certify 310819 2 1
      (factors_cons c2 (factors_cons c3 (factors_cons c51803 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c105053713811 : Nat.Prime 105053713811 :=
    certify 105053713811 2 1
      (factors_cons c2 (factors_cons c5
       (factors_cons c73 (factors_cons c463 (factors_cons c310819 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c242720302537486841 : Nat.Prime 242720302537486841 :=
    certify 242720302537486841 3 3
      (factors_cons c2 (factors_cons c5 (factors_cons c11
       (factors_cons c59 (factors_cons c89 (factors_cons c105053713811 factors_nil))))))
      (by decide +kernel) (by decide +kernel)
  have c599 : Nat.Prime 599 := by norm_num
  have c4793 : Nat.Prime 4793 :=
    certify 4793 3 3
      (factors_cons c2 (factors_cons c599 factors_nil))
      (by decide +kernel) (by decide +kernel)
  have c67 : Nat.Prime 67 := by norm_num
  have c6701 : Nat.Prime 6701 :=
    certify 6701 2 2
      (factors_cons c2 (factors_cons c5 (factors_cons c67 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c19 : Nat.Prime 19 := by norm_num
  have c97151 : Nat.Prime 97151 :=
    certify 97151 13 2
      (factors_cons c2 (factors_cons c5 (factors_cons c29 (factors_cons c67 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c1943021 : Nat.Prime 1943021 :=
    certify 1943021 2 2
      (factors_cons c2 (factors_cons c5 (factors_cons c97151 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c73834799 : Nat.Prime 73834799 :=
    certify 73834799 11 1
      (factors_cons c2 (factors_cons c19 (factors_cons c1943021 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c260855999135435771 : Nat.Prime 260855999135435771 :=
    certify 260855999135435771 2 1
      (factors_cons c2 (factors_cons c5 (factors_cons c11
       (factors_cons c4793 (factors_cons c6701 (factors_cons c73834799 factors_nil))))))
      (by decide +kernel) (by decide +kernel)
  have c7 : Nat.Prime 7 := by norm_num
  have c127 : Nat.Prime 127 := by norm_num
  have c19559 : Nat.Prime 19559 :=
    certify 19559 13 1
      (factors_cons c2 (factors_cons c7 (factors_cons c11 (factors_cons c127 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c39119 : Nat.Prime 39119 :=
    certify 39119 11 1
      (factors_cons c2 (factors_cons c19559 factors_nil))
      (by decide +kernel) (by decide +kernel)
  have c6483519883 : Nat.Prime 6483519883 :=
    certify 6483519883 2 3
      (factors_cons c2
       (factors_cons c3 (factors_cons c7 (factors_cons c89 (factors_cons c439 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c278991695733384701 : Nat.Prime 278991695733384701 :=
    certify 278991695733384701 2 2
      (factors_cons c2 (factors_cons c5
       (factors_cons c11 (factors_cons c39119 (factors_cons c6483519883 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c17 : Nat.Prime 17 := by norm_num
  have c7481 : Nat.Prime 7481 :=
    certify 7481 6 3
      (factors_cons c2 (factors_cons c5 (factors_cons c11 (factors_cons c17 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c389 : Nat.Prime 389 := by norm_num
  have c2243 : Nat.Prime 2243 :=
    certify 2243 2 1
      (factors_cons c2 (factors_cons c19 (factors_cons c59 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c1492021171 : Nat.Prime 1492021171 :=
    certify 1492021171 11 2
      (factors_cons c2 (factors_cons c3 (factors_cons c5
       (factors_cons c19 (factors_cons c389 (factors_cons c2243 factors_nil))))))
      (by decide +kernel) (by decide +kernel)
  have c32824465763 : Nat.Prime 32824465763 :=
    certify 32824465763 2 1
      (factors_cons c2 (factors_cons c11 (factors_cons c1492021171 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c297127392331333631 : Nat.Prime 297127392331333631 :=
    certify 297127392331333631 7 2
      (factors_cons c2 (factors_cons c5
       (factors_cons c11 (factors_cons c7481 (factors_cons c32824465763 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c13 : Nat.Prime 13 := by norm_num
  have c9127 : Nat.Prime 9127 :=
    certify 9127 3 3
      (factors_cons c2 (factors_cons c3 (factors_cons c13 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c109 : Nat.Prime 109 := by norm_num
  have c383 : Nat.Prime 383 := by norm_num
  have c4597 : Nat.Prime 4597 :=
    certify 4597 5 2
      (factors_cons c2 (factors_cons c3 (factors_cons c383 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c51109447 : Nat.Prime 51109447 :=
    certify 51109447 5 1
      (factors_cons c2 (factors_cons c3
       (factors_cons c17 (factors_cons c109 (factors_cons c4597 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c306656683 : Nat.Prime 306656683 :=
    certify 306656683 5 1
      (factors_cons c2 (factors_cons c3 (factors_cons c51109447 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c1226626733 : Nat.Prime 1226626733 :=
    certify 1226626733 2 2
      (factors_cons c2 (factors_cons c306656683 factors_nil))
      (by decide +kernel) (by decide +kernel)
  have c315263088929282561 : Nat.Prime 315263088929282561 :=
    certify 315263088929282561 6 9
      (factors_cons c2 (factors_cons c5
       (factors_cons c11 (factors_cons c9127 (factors_cons c1226626733 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c47 : Nat.Prime 47 := by norm_num
  have c2069 : Nat.Prime 2069 :=
    certify 2069 2 2
      (factors_cons c2 (factors_cons c11 (factors_cons c47 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c37243 : Nat.Prime 37243 :=
    certify 37243 2 2
      (factors_cons c2 (factors_cons c3 (factors_cons c2069 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c337 : Nat.Prime 337 := by norm_num
  have c251 : Nat.Prime 251 := by norm_num
  have c422183 : Nat.Prime 422183 :=
    certify 422183 5 2
      (factors_cons c2 (factors_cons c29 (factors_cons c251 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c81381683813 : Nat.Prime 81381683813 :=
    certify 81381683813 3 2
      (factors_cons c2 (factors_cons c11
       (factors_cons c13 (factors_cons c337 (factors_cons c422183 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c333398785527231491 : Nat.Prime 333398785527231491 :=
    certify 333398785527231491 2 1
      (factors_cons c2 (factors_cons c5
       (factors_cons c11 (factors_cons c37243 (factors_cons c81381683813 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c223 : Nat.Prime 223 := by norm_num
  have c449 : Nat.Prime 449 := by norm_num
  have c3593 : Nat.Prime 3593 :=
    certify 3593 3 3
      (factors_cons c2 (factors_cons c449 factors_nil))
      (by decide +kernel) (by decide +kernel)
  have c433 : Nat.Prime 433 := by norm_num
  have c1999 : Nat.Prime 1999 :=
    certify 1999 3 3
      (factors_cons c2 (factors_cons c3 (factors_cons c37 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c83094433 : Nat.Prime 83094433 :=
    certify 83094433 5 5
      (factors_cons c2 (factors_cons c3 (factors_cons c433 (factors_cons c1999 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c7165399146457 : Nat.Prime 7165399146457 :=
    certify 7165399146457 7 3
      (factors_cons c2
       (factors_cons c3 (factors_cons c3593 (factors_cons c83094433 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c351534482125180421 : Nat.Prime 351534482125180421 :=
    certify 351534482125180421 3 2
      (factors_cons c2 (factors_cons c5
       (factors_cons c11 (factors_cons c223 (factors_cons c7165399146457 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c41 : Nat.Prime 41 := by norm_num
  have c601 : Nat.Prime 601 := by norm_num
  have c1559 : Nat.Prime 1559 :=
    certify 1559 19 1
      (factors_cons c2 (factors_cons c19 (factors_cons c41 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c547 : Nat.Prime 547 := by norm_num
  have c1777 : Nat.Prime 1777 :=
    certify 1777 5 4
      (factors_cons c2 (factors_cons c3 (factors_cons c37 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c17496343 : Nat.Prime 17496343 :=
    certify 17496343 5 2
      (factors_cons c2 (factors_cons c3 (factors_cons c547 (factors_cons c1777 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c369670178723129351 : Nat.Prime 369670178723129351 :=
    certify 369670178723129351 7 2
      (factors_cons c2 (factors_cons c5 (factors_cons c11 (factors_cons c41
       (factors_cons c601 (factors_cons c1559 (factors_cons c17496343 factors_nil)))))))
      (by decide +kernel) (by decide +kernel)
  have c271 : Nat.Prime 271 := by norm_num
  have c179 : Nat.Prime 179 := by norm_num
  have c14321 : Nat.Prime 14321 :=
    certify 14321 3 4
      (factors_cons c2 (factors_cons c5 (factors_cons c179 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c1460743 : Nat.Prime 1460743 :=
    certify 1460743 3 1
      (factors_cons c2 (factors_cons c3 (factors_cons c17 (factors_cons c14321 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c131 : Nat.Prime 131 := by norm_num
  have c607 : Nat.Prime 607 := by norm_num
  have c1113239 : Nat.Prime 1113239 :=
    certify 1113239 7 1
      (factors_cons c2 (factors_cons c7 (factors_cons c131 (factors_cons c607 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c2226479 : Nat.Prime 2226479 :=
    certify 2226479 13 1
      (factors_cons c2 (factors_cons c1113239 factors_nil))
      (by decide +kernel) (by decide +kernel)
  have c387805875321078281 : Nat.Prime 387805875321078281 :=
    certify 387805875321078281 3 3
      (factors_cons c2 (factors_cons c5 (factors_cons c11
       (factors_cons c271 (factors_cons c1460743 (factors_cons c2226479 factors_nil))))))
      (by decide +kernel) (by decide +kernel)
  have c151 : Nat.Prime 151 := by norm_num
  have c3643 : Nat.Prime 3643 :=
    certify 3643 2 1
      (factors_cons c2 (factors_cons c3 (factors_cons c607 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c145721 : Nat.Prime 145721 :=
    certify 145721 3 3
      (factors_cons c2 (factors_cons c5 (factors_cons c3643 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c1093 : Nat.Prime 1093 := by norm_num
  have c4373 : Nat.Prime 4373 :=
    certify 4373 2 2
      (factors_cons c2 (factors_cons c1093 factors_nil))
      (by decide +kernel) (by decide +kernel)
  have c104953 : Nat.Prime 104953 :=
    certify 104953 5 3
      (factors_cons c2 (factors_cons c3 (factors_cons c4373 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c3568403 : Nat.Prime 3568403 :=
    certify 3568403 2 1
      (factors_cons c2 (factors_cons c17 (factors_cons c104953 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c405941571919027211 : Nat.Prime 405941571919027211 :=
    certify 405941571919027211 2 1
      (factors_cons c2 (factors_cons c5 (factors_cons c11 (factors_cons c47
       (factors_cons c151 (factors_cons c145721 (factors_cons c3568403 factors_nil)))))))
      (by decide +kernel) (by decide +kernel)
  have c31 : Nat.Prime 31 := by norm_num
  have c107 : Nat.Prime 107 := by norm_num
  have c59707 : Nat.Prime 59707 :=
    certify 59707 3 2
      (factors_cons c2 (factors_cons c3 (factors_cons c31 (factors_cons c107 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c2149453 : Nat.Prime 2149453 :=
    certify 2149453 5 2
      (factors_cons c2 (factors_cons c3 (factors_cons c59707 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c478081336261 : Nat.Prime 478081336261 :=
    certify 478081336261 2 2
      (factors_cons c2 (factors_cons c3 (factors_cons c5
       (factors_cons c11 (factors_cons c337 (factors_cons c2149453 factors_nil))))))
      (by decide +kernel) (by decide +kernel)
  have c22947904140529 : Nat.Prime 22947904140529 :=
    certify 22947904140529 41 4
      (factors_cons c2 (factors_cons c3 (factors_cons c478081336261 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c1927623947804437 : Nat.Prime 1927623947804437 :=
    certify 1927623947804437 14 2
      (factors_cons c2
       (factors_cons c3 (factors_cons c7 (factors_cons c22947904140529 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c424077268516976141 : Nat.Prime 424077268516976141 :=
    certify 424077268516976141 10 2
      (factors_cons c2
       (factors_cons c5 (factors_cons c11 (factors_cons c1927623947804437 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c1433 : Nat.Prime 1433 := by norm_num
  have c1733 : Nat.Prime 1733 :=
    certify 1733 2 2
      (factors_cons c2 (factors_cons c433 factors_nil))
      (by decide +kernel) (by decide +kernel)
  have c10399 : Nat.Prime 10399 :=
    certify 10399 6 1
      (factors_cons c2 (factors_cons c3 (factors_cons c1733 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c1539053 : Nat.Prime 1539053 :=
    certify 1539053 2 2
      (factors_cons c2 (factors_cons c37 (factors_cons c10399 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c3232011301 : Nat.Prime 3232011301 :=
    certify 3232011301 2 2
      (factors_cons c2 (factors_cons c3
       (factors_cons c5 (factors_cons c7 (factors_cons c1539053 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c64840610720663 : Nat.Prime 64840610720663 :=
    certify 64840610720663 5 1
      (factors_cons c2
       (factors_cons c7 (factors_cons c1433 (factors_cons c3232011301 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c129681221441327 : Nat.Prime 129681221441327 :=
    certify 129681221441327 5 1
      (factors_cons c2 (factors_cons c64840610720663 factors_nil))
      (by decide +kernel) (by decide +kernel)
  have c442212965114925071 : Nat.Prime 442212965114925071 :=
    certify 442212965114925071 7 1
      (factors_cons c2 (factors_cons c5
       (factors_cons c11 (factors_cons c31 (factors_cons c129681221441327 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c3067 : Nat.Prime 3067 :=
    certify 3067 2 1
      (factors_cons c2 (factors_cons c3 (factors_cons c7 (factors_cons c73 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c12269 : Nat.Prime 12269 :=
    certify 12269 2 2
      (factors_cons c2 (factors_cons c3067 factors_nil))
      (by decide +kernel) (by decide +kernel)
  have c409 : Nat.Prime 409 := by norm_num
  have c53171 : Nat.Prime 53171 :=
    certify 53171 2 1
      (factors_cons c2 (factors_cons c5 (factors_cons c13 (factors_cons c409 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c94750723 : Nat.Prime 94750723 :=
    certify 94750723 3 4
      (factors_cons c2 (factors_cons c3 (factors_cons c11 (factors_cons c53171 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c20924939168767 : Nat.Prime 20924939168767 :=
    certify 20924939168767 3 2
      (factors_cons c2
       (factors_cons c3 (factors_cons c12269 (factors_cons c94750723 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c460348661712874001 : Nat.Prime 460348661712874001 :=
    certify 460348661712874001 12 4
      (factors_cons c2
       (factors_cons c5 (factors_cons c11 (factors_cons c20924939168767 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c181 : Nat.Prime 181 := by norm_num
  have c2953 : Nat.Prime 2953 :=
    certify 2953 13 3
      (factors_cons c2 (factors_cons c3 (factors_cons c41 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c149 : Nat.Prime 149 := by norm_num
  have c7451 : Nat.Prime 7451 :=
    certify 7451 2 2
      (factors_cons c2 (factors_cons c5 (factors_cons c149 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c1092241 : Nat.Prime 1092241 :=
    certify 1092241 11 4
      (factors_cons c2
       (factors_cons c3 (factors_cons c5 (factors_cons c37 (factors_cons c41 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c478484358310822931 : Nat.Prime 478484358310822931 :=
    certify 478484358310822931 6 1
      (factors_cons c2 (factors_cons c5 (factors_cons c11 (factors_cons c181
       (factors_cons c2953 (factors_cons c7451 (factors_cons c1092241 factors_nil)))))))
      (by decide +kernel) (by decide +kernel)
  have c277 : Nat.Prime 277 := by norm_num
  have c57731 : Nat.Prime 57731 :=
    certify 57731 2 1
      (factors_cons c2 (factors_cons c5 (factors_cons c23 (factors_cons c251 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c139 : Nat.Prime 139 := by norm_num
  have c12832759 : Nat.Prime 12832759 :=
    certify 12832759 3 2
      (factors_cons c2
       (factors_cons c3 (factors_cons c23 (factors_cons c139 (factors_cons c223 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c496620054908771861 : Nat.Prime 496620054908771861 :=
    certify 496620054908771861 2 2
      (factors_cons c2 (factors_cons c5 (factors_cons c11
       (factors_cons c277 (factors_cons c57731 (factors_cons c12832759 factors_nil))))))
      (by decide +kernel) (by decide +kernel)
  have c43 : Nat.Prime 43 := by norm_num
  have c77659 : Nat.Prime 77659 :=
    certify 77659 2 2
      (factors_cons c2 (factors_cons c3 (factors_cons c7 (factors_cons c43 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c773 : Nat.Prime 773 := by norm_num
  have c499 : Nat.Prime 499 := by norm_num
  have c7795379 : Nat.Prime 7795379 :=
    certify 7795379 2 1
      (factors_cons c2 (factors_cons c73 (factors_cons c107 (factors_cons c499 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c60258279671 : Nat.Prime 60258279671 :=
    certify 60258279671 13 1
      (factors_cons c2
       (factors_cons c5 (factors_cons c773 (factors_cons c7795379 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c514755751506720791 : Nat.Prime 514755751506720791 :=
    certify 514755751506720791 7 1
      (factors_cons c2 (factors_cons c5
       (factors_cons c11 (factors_cons c77659 (factors_cons c60258279671 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c443 : Nat.Prime 443 := by norm_num
  have c8861 : Nat.Prime 8861 :=
    certify 8861 2 2
      (factors_cons c2 (factors_cons c5 (factors_cons c443 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c157 : Nat.Prime 157 := by norm_num
  have c263 : Nat.Prime 263 := by norm_num
  have c1289 : Nat.Prime 1289 := by norm_num
  have c136679486233 : Nat.Prime 136679486233 :=
    certify 136679486233 5 3
      (factors_cons c2 (factors_cons c3 (factors_cons c107
       (factors_cons c157 (factors_cons c263 (factors_cons c1289 factors_nil))))))
      (by decide +kernel) (by decide +kernel)
  have c532891448104669721 : Nat.Prime 532891448104669721 :=
    certify 532891448104669721 3 3
      (factors_cons c2 (factors_cons c5
       (factors_cons c11 (factors_cons c8861 (factors_cons c136679486233 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c1181 : Nat.Prime 1181 := by norm_num
  have c5653 : Nat.Prime 5653 :=
    certify 5653 5 2
      (factors_cons c2 (factors_cons c3 (factors_cons c157 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c401 : Nat.Prime 401 := by norm_num
  have c3209 : Nat.Prime 3209 :=
    certify 3209 3 3
      (factors_cons c2 (factors_cons c401 factors_nil))
      (by decide +kernel) (by decide +kernel)
  have c8336983 : Nat.Prime 8336983 :=
    certify 8336983 3 1
      (factors_cons c2 (factors_cons c3 (factors_cons c433 (factors_cons c3209 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c1001867535822943 : Nat.Prime 1001867535822943 :=
    certify 1001867535822943 3 2
      (factors_cons c2 (factors_cons c3
       (factors_cons c1181 (factors_cons c5653 (factors_cons c8336983 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c551027144702618651 : Nat.Prime 551027144702618651 :=
    certify 551027144702618651 2 2
      (factors_cons c2
       (factors_cons c5 (factors_cons c11 (factors_cons c1001867535822943 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c241 : Nat.Prime 241 := by norm_num
  have c1409 : Nat.Prime 1409 := by norm_num
  have c28523797 : Nat.Prime 28523797 :=
    certify 28523797 2 2
      (factors_cons c2
       (factors_cons c3 (factors_cons c7 (factors_cons c241 (factors_cons c1409 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c2566571254061 : Nat.Prime 2566571254061 :=
    certify 2566571254061 2 2
      (factors_cons c2 (factors_cons c5
       (factors_cons c11 (factors_cons c409 (factors_cons c28523797 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c2587103824093489 : Nat.Prime 2587103824093489 :=
    certify 2587103824093489 11 4
      (factors_cons c2
       (factors_cons c3 (factors_cons c7 (factors_cons c2566571254061 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c569162841300567581 : Nat.Prime 569162841300567581 :=
    certify 569162841300567581 3 2
      (factors_cons c2
       (factors_cons c5 (factors_cons c11 (factors_cons c2587103824093489 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c257 : Nat.Prime 257 := by norm_num
  have c2237 : Nat.Prime 2237 :=
    certify 2237 2 2
      (factors_cons c2 (factors_cons c13 (factors_cons c43 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c2299637 : Nat.Prime 2299637 :=
    certify 2299637 2 2
      (factors_cons c2 (factors_cons c257 (factors_cons c2237 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c191 : Nat.Prime 191 := by norm_num
  have c487 : Nat.Prime 487 := by norm_num
  have c14510653 : Nat.Prime 14510653 :=
    certify 14510653 2 2
      (factors_cons c2
       (factors_cons c3 (factors_cons c13 (factors_cons c191 (factors_cons c487 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c58042613 : Nat.Prime 58042613 :=
    certify 58042613 2 2
      (factors_cons c2 (factors_cons c14510653 factors_nil))
      (by decide +kernel) (by decide +kernel)
  have c5339077617259241 : Nat.Prime 5339077617259241 :=
    certify 5339077617259241 3 3
      (factors_cons c2
       (factors_cons c5 (factors_cons c2299637 (factors_cons c58042613 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c587298537898516511 : Nat.Prime 587298537898516511 :=
    certify 587298537898516511 11 1
      (factors_cons c2
       (factors_cons c5 (factors_cons c11 (factors_cons c5339077617259241 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c83 : Nat.Prime 83 := by norm_num
  have c2685217 : Nat.Prime 2685217 :=
    certify 2685217 5 5
      (factors_cons c2 (factors_cons c3 (factors_cons c83 (factors_cons c337 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c919 : Nat.Prime 919 := by norm_num
  have c20219 : Nat.Prime 20219 :=
    certify 20219 2 1
      (factors_cons c2 (factors_cons c11 (factors_cons c919 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c5823073 : Nat.Prime 5823073 :=
    certify 5823073 5 5
      (factors_cons c2 (factors_cons c3 (factors_cons c20219 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c128107607 : Nat.Prime 128107607 :=
    certify 128107607 10 1
      (factors_cons c2 (factors_cons c11 (factors_cons c5823073 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c605434234496465441 : Nat.Prime 605434234496465441 :=
    certify 605434234496465441 3 5
      (factors_cons c2 (factors_cons c5
       (factors_cons c11 (factors_cons c2685217 (factors_cons c128107607 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c619 : Nat.Prime 619 := by norm_num
  have c97 : Nat.Prime 97 := by norm_num
  have c1553 : Nat.Prime 1553 :=
    certify 1553 3 4
      (factors_cons c2 (factors_cons c97 factors_nil))
      (by decide +kernel) (by decide +kernel)
  have c1861 : Nat.Prime 1861 :=
    certify 1861 2 2
      (factors_cons c2 (factors_cons c3 (factors_cons c5 (factors_cons c31 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c163 : Nat.Prime 163 := by norm_num
  have c3168721 : Nat.Prime 3168721 :=
    certify 3168721 7 5
      (factors_cons c2 (factors_cons c3 (factors_cons c5 (factors_cons c163 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c623569931094414371 : Nat.Prime 623569931094414371 :=
    certify 623569931094414371 6 1
      (factors_cons c2 (factors_cons c5 (factors_cons c11 (factors_cons c619
       (factors_cons c1553 (factors_cons c1861 (factors_cons c3168721 factors_nil)))))))
      (by decide +kernel) (by decide +kernel)
  have c53 : Nat.Prime 53 := by norm_num
  have c4931 : Nat.Prime 4931 :=
    certify 4931 6 1
      (factors_cons c2 (factors_cons c5 (factors_cons c17 (factors_cons c29 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c229 : Nat.Prime 229 := by norm_num
  have c3271 : Nat.Prime 3271 :=
    certify 3271 3 1
      (factors_cons c2 (factors_cons c3 (factors_cons c5 (factors_cons c109 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c2232195821 : Nat.Prime 2232195821 :=
    certify 2232195821 2 2
      (factors_cons c2 (factors_cons c5
       (factors_cons c149 (factors_cons c229 (factors_cons c3271 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c641705627692363301 : Nat.Prime 641705627692363301 :=
    certify 641705627692363301 2 2
      (factors_cons c2 (factors_cons c5 (factors_cons c11
       (factors_cons c53 (factors_cons c4931 (factors_cons c2232195821 factors_nil))))))
      (by decide +kernel) (by decide +kernel)
  have c1723 : Nat.Prime 1723 :=
    certify 1723 3 1
      (factors_cons c2 (factors_cons c3 (factors_cons c7 (factors_cons c41 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c71 : Nat.Prime 71 := by norm_num
  have c455537 : Nat.Prime 455537 :=
    certify 455537 3 4
      (factors_cons c2 (factors_cons c71 (factors_cons c401 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c7237 : Nat.Prime 7237 :=
    certify 7237 2 3
      (factors_cons c2 (factors_cons c3 (factors_cons c67 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c28949 : Nat.Prime 28949 :=
    certify 28949 2 2
      (factors_cons c2 (factors_cons c7237 factors_nil))
      (by decide +kernel) (by decide +kernel)
  have c1273757 : Nat.Prime 1273757 :=
    certify 1273757 2 2
      (factors_cons c2 (factors_cons c11 (factors_cons c28949 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c7642543 : Nat.Prime 7642543 :=
    certify 7642543 3 1
      (factors_cons c2 (factors_cons c3 (factors_cons c1273757 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c659841324290312231 : Nat.Prime 659841324290312231 :=
    certify 659841324290312231 7 1
      (factors_cons c2 (factors_cons c5 (factors_cons c11
       (factors_cons c1723 (factors_cons c455537 (factors_cons c7642543 factors_nil))))))
      (by decide +kernel) (by decide +kernel)
  have c7919 : Nat.Prime 7919 :=
    certify 7919 7 1
      (factors_cons c2 (factors_cons c37 (factors_cons c107 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c307 : Nat.Prime 307 := by norm_num
  have c168851 : Nat.Prime 168851 :=
    certify 168851 6 2
      (factors_cons c2 (factors_cons c5 (factors_cons c11 (factors_cons c307 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c3039319 : Nat.Prime 3039319 :=
    certify 3039319 15 2
      (factors_cons c2 (factors_cons c3 (factors_cons c168851 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c194577202381 : Nat.Prime 194577202381 :=
    certify 194577202381 2 2
      (factors_cons c2 (factors_cons c3 (factors_cons c5
       (factors_cons c11 (factors_cons c97 (factors_cons c3039319 factors_nil))))))
      (by decide +kernel) (by decide +kernel)
  have c677977020888261161 : Nat.Prime 677977020888261161 :=
    certify 677977020888261161 6 3
      (factors_cons c2 (factors_cons c5
       (factors_cons c11 (factors_cons c7919 (factors_cons c194577202381 factors_nil)))))
      (by decide +kernel) (by decide +kernel)
  have c421 : Nat.Prime 421 := by norm_num
  have c211 : Nat.Prime 211 := by norm_num
  have c43889 : Nat.Prime 43889 :=
    certify 43889 3 4
      (factors_cons c2 (factors_cons c13 (factors_cons c211 factors_nil)))
      (by decide +kernel) (by decide +kernel)
  have c103 : Nat.Prime 103 := by norm_num
  have c375127 : Nat.Prime 375127 :=
    certify 375127 6 1
      (factors_cons c2 (factors_cons c3 (factors_cons c103 (factors_cons c607 factors_nil))))
      (by decide +kernel) (by decide +kernel)
  have c696112717486210091 : Nat.Prime 696112717486210091 :=
    certify 696112717486210091 2 2
      (factors_cons c2 (factors_cons c5 (factors_cons c11 (factors_cons c83
       (factors_cons c421 (factors_cons c43889 (factors_cons c375127 factors_nil)))))))
      (by decide +kernel) (by decide +kernel)
  intro i
  fin_cases i
  · exact c224584605939537911
  · exact c242720302537486841
  · exact c260855999135435771
  · exact c278991695733384701
  · exact c297127392331333631
  · exact c315263088929282561
  · exact c333398785527231491
  · exact c351534482125180421
  · exact c369670178723129351
  · exact c387805875321078281
  · exact c405941571919027211
  · exact c424077268516976141
  · exact c442212965114925071
  · exact c460348661712874001
  · exact c478484358310822931
  · exact c496620054908771861
  · exact c514755751506720791
  · exact c532891448104669721
  · exact c551027144702618651
  · exact c569162841300567581
  · exact c587298537898516511
  · exact c605434234496465441
  · exact c623569931094414371
  · exact c641705627692363301
  · exact c659841324290312231
  · exact c677977020888261161
  · exact c696112717486210091

lemma through27 {n : ℕ} (hn : 3 ≤ n) (htop : n ≤ 27) :
    ∃ a d : ℕ, 0 < d ∧ a + (n - 1) * d ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * d).Prime := by
  by_cases h3 : n ≤ 3
  · exact from_block (lo := 3) (by omega) h3 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide) block3
  by_cases h5 : n ≤ 5
  · exact from_block (lo := 4) (by omega) h5 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide) block5
  by_cases h6 : n ≤ 6
  · exact from_block (lo := 6) (by omega) h6 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide) block6
  by_cases h10 : n ≤ 10
  · exact from_block (lo := 7) (by omega) h10 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide) block10
  by_cases h13 : n ≤ 13
  · exact from_block (lo := 11) (by omega) h13 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide) block13
  by_cases h19 : n ≤ 19
  · exact from_block (lo := 14) (by omega) h19 (by decide) (by decide +kernel)
        (by decide +kernel) (by decide) block19
  exact from_block (lo := 20) (by omega) htop (by decide) (by decide +kernel)
      (by decide +kernel) (by decide) block27

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a005115.main := by
  intro h₁ h₂ h₃ n hn
  by_cases hs : n ≤ 27
  · exact through27 hn hs
  · exact large_cases h₁ h₂ h₃ (by omega)

end OMA.R_oeis_a005115_R2
