import OMAReductions.R_oeis_a064709_R3
import Mathlib

-- Reduction oeis-a064709.R3.H1.R1 of step oeis-a064709.R3.H1
-- Credit: @bentrd
-- Source: https://oeis.org/A064709
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/285304
-- Parent reduction by @mikkolaaks0. We use its smooth, isolated and other_power.

/-!
# Orienting the even seven-term core

The first question concerns just seven positions. The second asks only
about the remaining leftmost entry. Between them we exclude a root with
exactly one factor of 2 using the order of 3 modulo 73. We restrict
every prime at the two immediate neighbours modulo 24, and extract the
odd power required at distance four. The small cores are handled here.
-/
namespace OMA.R_oeis_a064709_R3_H1_R1
open OMA.R_oeis_a064709_R3

/-- The seven central positions force a square and exclude the right extension. -/
def H1 : Prop :=
  ∀ q : ℕ, 384 < q → 2 ∣ q →
    (∀ i : ℕ, i < 7 → (6*q-3+i).primeFactors.card=2) →
    q%35=1 ∧ (∃ t : ℕ, 2 ∣ t ∧ q=t^2) ∧ (6*q+4).primeFactors.card ≠ 2

/-- The leftmost entry of a surviving nine-term candidate. -/
def H2 : Prop :=
  ∀ t : ℕ, 19 < t → 4 ∣ t → t^2%35=1 →
    (∀ i : ℕ, i < 7 → (6*t^2-3+i).primeFactors.card=2) →
    (∀ p : ℕ, p.Prime → p ∣ 6*t^2-1 → p=5 ∨ p%24=19 ∨ p%24=23) →
    (∀ p : ℕ, p.Prime → p ∣ 6*t^2+1 → p%24=1 ∨ p%24=7) →
    (∃ p k : ℕ, p.Prime ∧ p%24=23 ∧ Odd k ∧ 3*t^2/2-1=p^k) →
    (6*t^2-5).primeFactors.card ≠ 2

theorem smooth_eq {n : ℕ} (hn : 0 < n)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → p=2 ∨ p=3) :
    ∃ a b : ℕ, n=2^a*3^b := by
  refine ⟨n.factorization 2,n.factorization 3,?_⟩
  have he := Nat.prod_primeFactors_pow_factorization hn.ne'
  have sub : n.primeFactors ⊆ ({2,3} : Finset ℕ) := by
    intro x hx
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hx
    simpa using hs x hp hd
  have ht := Finset.prod_subset sub
    (f := fun p => p^n.factorization p) (by
      intro x _ h
      have hx : x ∉ n.factorization.support := by simpa using h
      rw [Finsupp.notMem_support_iff.mp hx,pow_zero])
  simpa using he.trans ht

private theorem factor6 {x : ℕ} (hx : 0 < x)
    (hs : ∀ p : ℕ, p.Prime → p ∣ x → p=2 ∨ p=3) :
    (6*x).primeFactors.card = 2 := by
  have hu : (6*x).primeFactors = {2,3} := by
    rw [Nat.primeFactors_mul (by decide) hx.ne', show Nat.primeFactors 6 = {2,3} by decide +kernel]
    apply Finset.union_eq_left.mpr
    intro p hp
    obtain ⟨a,b,_⟩ := Nat.mem_primeFactors.mp hp
    simpa using hs p a b
  rw [hu];decide

private theorem square_plus {n : ℕ} (hn : 2304 < n) (h2 : 2 ∣ n)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → p=2 ∨ p=3) (y : ℕ) :
    n+1 ≠ y^2 := by
  intro he
  have ho : y%2=1 := by
    by_contra ht
    have : 2 ∣ y^2 := dvd_pow (by omega : 2 ∣ y) (by decide)
    omega
  obtain ⟨t,rfl⟩ := Nat.odd_iff.mpr ho
  have eq : n = 4*(t*(t+1)) := by nlinarith
  have ht : 9 < t := by by_contra! h;nlinarith
  refine isolated t ht (factor6 (by omega) ?_) (factor6 (by omega) ?_)
  · intro p hp hd
    exact hs p hp (eq.symm ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _)
  · intro p hp hd
    exact hs p hp (eq.symm ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
theorem tiny : ∀ a : Fin 9, ∀ b : Fin 6, let q := 2^a.val*3^b.val
    9 < q → q ≤ 384 → 2 ∣ q →
    (∀ i : Fin 7, i.val ≠ 3 → (6*q-3+i.val).primeFactors.card=2) →
    ((6*q-4).primeFactors.card ≠ 2 ∧ (6*q+5).primeFactors.card ≠ 2) ∨
    ((6*q+4).primeFactors.card ≠ 2 ∧ (6*q-5).primeFactors.card ≠ 2) := by
  decide +kernel

private theorem smooth_part {q x : ℕ}
    (hs : ∀ p : ℕ, p.Prime → p ∣ q → p=2 ∨ p=3)
    (hx : x ∣ 6*q) : ∀ p : ℕ, p.Prime → p ∣ x → p=2 ∨ p=3 := by
  intro p hp hd
  rcases hp.dvd_mul.mp (dvd_trans hd hx) with h|h
  · rcases hp.dvd_mul.mp (show p ∣ 2*3 from h) with h|h
    · have := (Nat.dvd_prime Nat.prime_two).mp h
      have := hp.two_le
      omega
    · have := (Nat.dvd_prime Nat.prime_three).mp h
      have := hp.two_le
      omega
  · exact hs p hp h

private theorem sq24 {x : ℕ} (h2 : ¬2 ∣ x) (h3 : ¬3 ∣ x) : x^2 ≡ 1 [MOD 24] := by
  have H : ∀ a : Fin 24, ¬2 ∣ a.val → ¬3 ∣ a.val → a.val^2%24=1 := by decide
  unfold Nat.ModEq
  rw [Nat.pow_mod]
  exact H ⟨x%24,by omega⟩ (by dsimp;omega) (by dsimp;omega)

private theorem side {c n : ℕ} (hn : 0 < n)
    (hc : (c=5 ∧ n%24=23) ∨ (c=7 ∧ n%24=1))
    (hd : c ∣ n) (hw : n.primeFactors.card=2)
    (hs : c=7 → ∀ y : ℕ, n ≠ y^2)
    {p : ℕ} (hp : p.Prime) (hdp : p ∣ n) (hne : c ≠ p) :
    (c=5 ∧ (p%24=19 ∨ p%24=23)) ∨ (c=7 ∧ (p%24=1 ∨ p%24=7)) := by
  have hcp : c.Prime := by rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have hset : n.primeFactors = {c,p} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      simp only [Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨hcp,hd,hn.ne'⟩
      · exact Nat.mem_primeFactors.mpr ⟨hp,hdp,hn.ne'⟩
    · rw [hw,Finset.card_pair hne]
  have eq := Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [hset,Finset.prod_insert (by simpa using hne : c ∉ ({p} : Finset ℕ)),
    Finset.prod_singleton] at eq
  let i := n.factorization c
  let j := n.factorization p
  change n=c^i*p^j at eq
  have red (x k : ℕ) (h : x ∣ n) : x^k ≡ x^(k%2) [MOD 24] := by
    have hh := sq24 (x:=x) (fun d => by have := dvd_trans d h;omega)
      (fun d => by have := dvd_trans d h;omega)
    have H := (hh.pow (k/2)).mul_left (x^(k%2))
    rwa [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one] at H
  have hm := (red c i hd).mul (red p j hdp)
  rw [←eq] at hm
  unfold Nat.ModEq at hm
  rcases (show i%2=0 ∨ i%2=1 by omega) with hi|hi <;>
    rcases (show j%2=0 ∨ j%2=1 by omega) with hj|hj <;>
    simp only [hi,hj,pow_zero,pow_one,one_mul,mul_one] at hm
  · exfalso
    apply hs (by omega) (c^(i/2)*p^(j/2))
    rw [eq,mul_pow,←pow_mul,←pow_mul,show i/2*2=i by omega,show j/2*2=j by omega]
  · omega
  · omega
  · rw [Nat.mul_mod] at hm
    rcases hc with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rw [h] at hm
    · have H : ∀ a : Fin 24, 23=5*a.val%24 → a.val=19 := by decide
      exact .inl ⟨rfl,.inl (H ⟨p%24,by omega⟩ hm)⟩
    · have H : ∀ a : Fin 24, 1=7*a.val%24 → a.val=7 := by decide
      exact .inr ⟨rfl,.inr (H ⟨p%24,by omega⟩ hm)⟩

set_option maxHeartbeats 1500000 in
/-- The order of 3 modulo 73 aligns with its order modulo 35.
If t has exactly one factor of 2, this forces an impossible power of 73. -/
theorem four_root {q t : ℕ} (hq : 384 < q) (hc : q%35=1) (ht : 2 ∣ t) (eq : q=t^2)
    (hs : ∀ p : ℕ, p.Prime → p ∣ q → p=2 ∨ p=3)
    (hw : (6*q+3).primeFactors.card=2) : 4 ∣ t := by
  obtain ⟨u,hu⟩ := ht
  by_contra h4
  have odd : ¬2 ∣ u := by omega
  have he : q=4*u^2 := by rw [eq,hu,mul_pow];norm_num
  have up : u ∣ q := by rw [he];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  obtain ⟨j,hj⟩ : ∃ j : ℕ, u=3^j := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (by intro h;rw [h] at he;norm_num at he;omega) ?_⟩
    intro p hp hd
    exact (hs p hp (dvd_trans hd up)).resolve_left (by rintro rfl;contradiction)
  rw [hj,←pow_mul] at he
  have h3 : 3 ≤ j*2 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<3) (by omega : j*2 ≤ 2)
    omega
  have hd : 27 ∣ q := by rw [he];exact dvd_mul_of_dvd_right (pow_dvd_pow 3 h3) _
  have red (m : ℕ) (H : 3^12 ≡ 1 [MOD m]) :
      q ≡ 4*3^(j*2%12) [MOD m] := by
    have H' := (H.pow (j*2/12)).mul_left (3^(j*2%12))
    rw [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one] at H'
    rw [he]; exact H'.mul_left 4
  have tab : ∀ i : Fin 12, 4*3^i.val%35=1 → i.val=2 := by decide
  have hr : j*2%12=2 := tab ⟨j*2%12,by omega⟩ (Eq.trans (red 35 (by decide)).symm hc)
  have rm := red 73 (by decide)
  rw [hr] at rm
  have h73 : 73 ∣ 2*q+1 := by clear * - rm; unfold Nat.ModEq at rm; omega
  rw [show 6*q+3=3*(2*q+1) by omega] at hw
  obtain ⟨p,k,hp,hk⟩ := other_power Nat.prime_three (by omega : ¬3 ∣ 2*q+1) hw
  rw [hk] at h73
  have hp' := (Nat.dvd_prime hp).mp ((show Nat.Prime 73 by decide).dvd_of_dvd_pow h73)
  rw [show p=73 by omega] at hk
  have hk3 := ((show 73^3 ≡ 1 [MOD 27] by decide).pow (k/3)).mul_left (73^(k%3))
  rw [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one,← hk] at hk3
  have hk' : k%3=0 := by
    unfold Nat.ModEq at hk3
    clear * - hd hk3
    have := Nat.mod_lt k (by decide : 0<3)
    interval_cases h : k%3 <;> omega
  have hbad := ((show 73^3 ≡ 1 [MOD 1801] by decide).pow (k/3))
  rw [←pow_mul,show 3*(k/3)=k by omega,one_pow,← hk] at hbad
  have bad : 1801 ∣ 2*q := by clear * - hbad;unfold Nat.ModEq at hbad;omega
  have prime : Nat.Prime 1801 := by decide +kernel
  have := hs 1801 prime ((prime.dvd_mul.mp bad).resolve_left (by decide))
  omega

theorem left_power {q : ℕ} (hq : 384 < q) (h16 : 16 ∣ q)
    (hw : (6*q-4).primeFactors.card=2) :
    ∃ p k : ℕ, p.Prime ∧ p%24=23 ∧ Odd k ∧ 3*q/2-1=p^k := by
  let z := 3*q/2-1
  have hz : z%24=23 := by unfold z;omega
  rw [show 6*q-4=4*z by unfold z;omega,Nat.primeFactors_mul (by decide) (by omega),
    show Nat.primeFactors 4=Nat.primeFactors 2 by decide +kernel,
    ← Nat.primeFactors_mul (by decide) (by omega)] at hw
  obtain ⟨p,k,hp,hk⟩ := other_power Nat.prime_two (by omega : ¬2 ∣ z) hw
  have kp : k ≠ 0 := by intro h;rw [h,pow_zero] at hk;omega
  have hd : p ∣ z := by rw [hk];exact dvd_pow_self p kp
  have hh := sq24 (x:=p) (fun d => by have := dvd_trans d hd;omega)
    (fun d => by have := dvd_trans d hd;omega)
  have H := (hh.pow (k/2)).mul_left (p^(k%2))
  rw [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one,←hk] at H
  unfold Nat.ModEq at H
  rcases (show k%2=0 ∨ k%2=1 by omega) with e|e
  · rw [e,pow_zero] at H;omega
  · rw [e,pow_one] at H
    exact ⟨p,k,hp,by omega,Nat.odd_iff.mpr e,hk⟩

set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → OMA.R_oeis_a064709_R3.H1 := by
  intro h1 h2 q hq hs hq2 _ _ w
  by_cases sm : q ≤ 384
  · obtain ⟨a,b,eq⟩ := smooth_eq (by omega : 0<q) hs
    have ha : a < 9 := by
      by_contra! h
      have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) h)
        (Nat.one_le_pow b 3 (by decide))
      omega
    have hb : b < 6 := by
      by_contra! h
      have := Nat.mul_le_mul (Nat.one_le_pow a 2 (by decide))
        (Nat.pow_le_pow_right (by decide : 0<3) h)
      omega
    have hw := tiny ⟨a,ha⟩ ⟨b,hb⟩
    dsimp only at hw
    rw [←eq] at hw
    exact (hw hq sm hq2 (fun i hi => w i.val i.isLt hi)).imp_right Or.inl
  have large : 384 < q := by omega
  have hall (i : ℕ) (hi : i<7) : (6*q-3+i).primeFactors.card=2 := by
    by_cases h : i=3
    · rw [show 6*q-3+i=6*q by omega];exact factor6 (by omega) hs
    · exact w i hi h
  obtain ⟨hc,⟨t,ht,eq⟩,hr⟩ := h1 q large hq2 hall
  by_cases bad : (6*q-4).primeFactors.card ≠ 2
  · exact Or.inr (Or.inr ⟨bad,hr⟩)
  refine Or.inr (Or.inl ⟨hr,?_⟩)
  have he := w 6 (by decide) (by decide)
  rw [show 6*q-3+6=6*q+3 by omega] at he
  have ht4 := four_root large hc ht eq hs he
  have h16 : 16 ∣ q := by rw [eq];exact pow_dvd_pow_of_dvd ht4 2
  have ht19 : 19 < t := by by_contra! h;nlinarith
  have hh := h2 t ht19 ht4
  rw [←eq] at hh
  refine hh hc hall ?_ ?_ (left_power large h16 (not_ne_iff.mp bad))
  · intro p hp hd
    by_cases e : p=5
    · exact Or.inl e
    have hl := w 2 (by decide) (by decide)
    rw [show 6*q-3+2=6*q-1 by omega] at hl
    have H := side (c:=5) (by omega : 0<6*q-1) (.inl ⟨rfl,by omega⟩)
      (by omega) hl (by intro h;contradiction) hp hd (Ne.symm e)
    omega
  · intro p hp hd
    by_cases e : p=7
    · omega
    have hu := w 4 (by decide) (by decide)
    rw [show 6*q-3+4=6*q+1 by omega] at hu
    have sq := square_plus (by omega : 2304 < 6*q) (by omega)
      (smooth_part hs (dvd_refl _))
    have H := side (c:=7) (by omega : 0<6*q+1) (.inr ⟨rfl,by omega⟩)
      (by omega) hu (fun _ => sq) hp hd (Ne.symm e)
    omega
end OMA.R_oeis_a064709_R3_H1_R1
