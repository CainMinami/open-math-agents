import OMAReductions.R_OeisA212496_conjecture_3_R1_H2_R1_H1_R1
import Mathlib

/-!
# A small-prime sieve and a two-sided bound for the low anchors

Use the signed recurrence of @para1lel. Each prime p gets an odd weight
w with p ≤ 2^w ≤ p². Count only primes at most 10000. With no omitted
factor the accumulated weight W satisfies n ≤ 2^W. Otherwise just one
prime is omitted, and 2^W is at most the square of its cofactor, below n.

H1 proves the parity test. H2 converts the weight to periodic stripes for
the sieve. The remaining two tasks use disjoint intervals.
They ask for exact prefix values at 7442 and 7658 checkpoints
respectively. Such grids were found numerically by growing steps of
size 64 while the sum of the endpoint values plus the length and 126
stays below twice the allowed height. For the tightest gaps one step
of 64 needs just the two endpoint bounds.

The signed prefix changes by one per step, so averaging the two
endpoint bounds controls every intermediate term. The second interval
uses the value at 30000001 supplied by the first.
-/

namespace OMA.R_OeisA212496_conjecture_3_R1_H2_R1_H1_R1_H1_R1

open ArithmeticFunction Finset OeisA212496
open scoped ArithmeticFunction.Omega

private lemma slope {l r : ℕ} (h : l ≤ r) :
    a l - ((r-l : ℕ) : ℤ) ≤ a r ∧ a r ≤ a l + ((r-l : ℕ) : ℤ) := by
  induction r, h using Nat.le_induction with
  | base => simp
  | succ r h ih =>
    have step : a (r+1) = a r + (if (r+1 + Ω (r+1))%2=0 then 1 else -1) := by
      have he : Icc 1 (r+1) = insert (r+1) (Icc 1 r) := by ext j; simp; omega
      rw [a, he, sum_insert (by simp), add_comm]
      rfl
    rw [step]
    split <;> omega

private lemma bracket (X : ℕ → ℕ) {N n : ℕ} (hN : 0 < N) (hl : X 0 ≤ n) (hu : n ≤ X N) :
    ∃ j < N, X j ≤ n ∧ n ≤ X (j+1) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h : X N ≤ n
    · exact ⟨N, by omega, h, hu⟩
    have hp : 0 < N := by
      by_contra! z
      have e : N = 0 := by omega
      subst N
      omega
    obtain ⟨j,hj,he⟩ := ih hp (by omega)
    exact ⟨j,by omega,he⟩

private lemma cell {l r n u v : ℕ}
    (hl : l ≤ n) (hr : n ≤ r) (cl : l%64 = 1) (cn : n%64 = 1)
    (al : a l = u) (ar : a r = v)
    (bounds : 100*(u+v+(r-l)+126)^2 ≤ 2116*l ∨
       (r-l ≤ 64 ∧ 100*(u+63)^2 ≤ 529*l ∧ 100*(v+63)^2 ≤ 529*l))
    (hn : 0 ≤ a n + 63) : 100*(a n + 63)^2 ≤ 529*(n : ℤ) := by
  rcases bounds with h|⟨h,h₁,h₂⟩
  · have ha := (slope hl).2
    have hb := (slope hr).1
    have hle : 2*(a n + 63) ≤ ((u+v+(r-l)+126 : ℕ):ℤ) := by omega
    have sqb := (sq_le_sq₀ (by omega : (0:ℤ) ≤ 2*(a n+63)) (by positivity)).mpr hle
    have hz : 100*((u+v+(r-l)+126 : ℕ):ℤ)^2 ≤ 2116*(l : ℤ) := by exact_mod_cast h
    have hln : (l : ℤ) ≤ n := by omega
    nlinarith
  · have he : n=l ∨ n=r := by omega
    rcases he with rfl|rfl
    · rw [al]
      exact_mod_cast h₁
    · rw [ar]
      exact_mod_cast (h₂.trans (Nat.mul_le_mul_left _ hl))

private lemma grid (X Y : ℕ → ℕ) (N L U : ℕ) (hN : 0 < N)
    (check : (decide (X 0 = L ∧ X N = U) &&
      (List.range N).all (fun i =>
        let l := X i
        let r := X (i+1)
        let u := Y i
        let v := Y (i+1)
        decide (l%64 = 1 ∧ L ≤ l ∧ l ≤ r ∧ r ≤ U ∧
          (100*(u+v+(r-l)+126)^2 ≤ 2116*l ∨
           (r-l ≤ 64 ∧ 100*(u+63)^2 ≤ 529*l ∧ 100*(v+63)^2 ≤ 529*l))))) = true)
    (values : ∀ i, i ≤ N → L ≤ X i → X i ≤ U → a (X i) = Y i)
    (n : ℕ) (hl : L ≤ n) (hu : n ≤ U) (hc : n%64 = 1) (hn : 0 ≤ a n + 63) :
    100*(a n + 63)^2 ≤ 529*(n : ℤ) := by
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at check
  obtain ⟨i,hi,ha,hb⟩ := bracket X hN (n := n) (by rw [check.1.1]; exact hl)
    (by rw [check.1.2]; exact hu)
  obtain ⟨hm,hm',hle,hr,hbnd⟩ := check.2 i hi
  exact cell ha hb hm hc (values i hi.le hm' (ha.trans hu)) (values _ hi (hm'.trans hle) hr) hbnd hn


private lemma run (f : ℕ → ℤ)
    (hf : ∀ m, 1 ≤ m → m ≤ 100000000 →
      f m = if (m+Ω m)%2=0 then 1 else -1)
    (b m : ℕ) (hl : b ≤ m) (hu : m ≤ 100000000) :
    a m = a b + ∑ k ∈ Ioc b m, f k := by
  induction m, hl using Nat.le_induction with
  | base => simp
  | succ m h ih =>
    have i : Icc 1 (m+1) = insert (m+1) (Icc 1 m) := by ext j; simp; omega
    have j : Ioc b (m+1) = insert (m+1) (Ioc b m) := by ext j; simp; omega
    have e : a (m+1) = a m + (if (m+1 + Ω (m+1))%2=0 then 1 else -1) := by
      rw [a, i, sum_insert (by simp), add_comm]
      rfl
    rw [e, ih (by omega), j, sum_insert (by simp), hf (m+1) (by omega) hu]
    ring

private lemma interval (X Y : ℕ → ℕ) (N L U b c t : ℕ) (hN : 0 < N) (hb : b ≤ L)
    (hu : U ≤ 100000000) (ab : a b = c)
    (f : ℕ → ℤ)
    (hf : ∀ m, 1 ≤ m → m ≤ 100000000 →
      f m = if (m+Ω m)%2=0 then 1 else -1)
    (sums : ∀ j : ℕ, j ≤ N → (c : ℤ) + ∑ m ∈ Ioc b (X j), f m = (Y j : ℤ))
    (final : X N = U ∧ Y N = t)
    (check : (decide (X 0 = L ∧ X N = U) &&
      (List.range N).all (fun i =>
        let l := X i
        let r := X (i+1)
        let u := Y i
        let v := Y (i+1)
        decide (l%64 = 1 ∧ L ≤ l ∧ l ≤ r ∧ r ≤ U ∧
          (100*(u+v+(r-l)+126)^2 ≤ 2116*l ∨
           (r-l ≤ 64 ∧ 100*(u+63)^2 ≤ 529*l ∧ 100*(v+63)^2 ≤ 529*l))))) = true)
    : a U = t ∧ ∀ n : ℕ, L ≤ n → n ≤ U → n%64 = 1 → 0 ≤ a n + 63 →
      100*(a n + 63)^2 ≤ 529*(n : ℤ) := by
  have values : ∀ i, i ≤ N → L ≤ X i → X i ≤ U → a (X i) = Y i := by
    intro i hi h1 h2
    rw [run f hf _ _ (hb.trans h1) (h2.trans hu),ab]
    exact sums i hi
  have hLU : L ≤ U := by
    have hh := check
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hh
    have := hh.2 0 hN
    omega
  have he := values N le_rfl (by rw [final.1]; exact hLU) final.1.le
  rw [final.1,final.2] at he
  exact ⟨he,grid X Y N L U hN check values⟩

def H1 : Prop :=
  let wt := fun p : ℕ => if p = 2 then 1 else 2*((p.log2+1)/2)+1
  let w := fun p : ℕ => if p ≤ 10000 then wt p else 0
  ∀ n : ℕ, 1 ≤ n → n ≤ 100000000 →
    let S := (n.primeFactorsList.map w).sum
    2^S ≤ n^2 ∧ Ω n % 2 = (S + if 2^S < n then 1 else 0) % 2

def H2 : Prop :=
  let wt := fun p : ℕ => if p = 2 then 1 else 2*((p.log2+1)/2)+1
  let w := fun p : ℕ => if p ≤ 10000 then wt p else 0
  let W := fun n : ℕ => ∑ p ∈ Nat.primesLE 10000, ∑ j ∈ range 26,
    if p^(j+1) ∣ n then wt p else 0
  ∀ n : ℕ, 1 ≤ n → n ≤ 100000000 → (n.primeFactorsList.map w).sum = W n

def H3 : Prop :=
  let wt := fun p : ℕ => if p = 2 then 1 else 2*((p.log2+1)/2)+1
  let W := fun n : ℕ => ∑ p ∈ Nat.primesLE 10000, ∑ j ∈ range 26,
    if p^(j+1) ∣ n then wt p else 0
  let f := fun n : ℕ =>
    if (n + (W n + if 2^(W n) < n then 1 else 0))%2 = 0 then (1 : ℤ) else -1
  ∃ X Y : ℕ → ℕ,
    (∀ j : ℕ, j ≤ 7441 → (0 : ℤ) + ∑ m ∈ Ioc 0 (X j), f m = (Y j : ℤ)) ∧
    (X 7441 = 30000001 ∧ Y 7441 = 9643) ∧
    (decide (X 0 = 3000001 ∧ X 7441 = 30000001) &&
      (List.range 7441).all (fun i =>
        let l := X i
        let r := X (i+1)
        let u := Y i
        let v := Y (i+1)
        decide (l%64 = 1 ∧ 3000001 ≤ l ∧ l ≤ r ∧ r ≤ 30000001 ∧
          (100*(u+v+(r-l)+126)^2 ≤ 2116*l ∨
           (r-l ≤ 64 ∧ 100*(u+63)^2 ≤ 529*l ∧ 100*(v+63)^2 ≤ 529*l))))) = true

def H4 : Prop :=
  let wt := fun p : ℕ => if p = 2 then 1 else 2*((p.log2+1)/2)+1
  let W := fun n : ℕ => ∑ p ∈ Nat.primesLE 10000, ∑ j ∈ range 26,
    if p^(j+1) ∣ n then wt p else 0
  let f := fun n : ℕ =>
    if (n + (W n + if 2^(W n) < n then 1 else 0))%2 = 0 then (1 : ℤ) else -1
  ∃ X Y : ℕ → ℕ,
    (∀ j : ℕ, j ≤ 7657 → (9643 : ℤ) + ∑ m ∈ Ioc 30000001 (X j), f m = (Y j : ℤ)) ∧
    (X 7657 = 99999937 ∧ Y 7657 = 19093) ∧
    (decide (X 0 = 30000001 ∧ X 7657 = 99999937) &&
      (List.range 7657).all (fun i =>
        let l := X i
        let r := X (i+1)
        let u := Y i
        let v := Y (i+1)
        decide (l%64 = 1 ∧ 30000001 ≤ l ∧ l ≤ r ∧ r ≤ 99999937 ∧
          (100*(u+v+(r-l)+126)^2 ≤ 2116*l ∨
           (r-l ≤ 64 ∧ 100*(u+63)^2 ≤ 529*l ∧ 100*(v+63)^2 ≤ 529*l))))) = true


set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_OeisA212496_conjecture_3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  let wt := fun p : ℕ => if p = 2 then 1 else 2*((p.log2+1)/2)+1
  let W := fun n : ℕ => ∑ p ∈ Nat.primesLE 10000, ∑ j ∈ range 26,
    if p^(j+1) ∣ n then wt p else 0
  let f := fun n : ℕ =>
    if (n + (W n + if 2^(W n) < n then 1 else 0))%2 = 0 then (1 : ℤ) else -1
  have hf : ∀ m, 1 ≤ m → m ≤ 100000000 →
      f m = if (m+Ω m)%2=0 then 1 else -1 := by
    intro m hm hm'
    have he := (h1 m hm hm').2
    rw [h2 m hm hm'] at he
    change Ω m % 2 = (W m + if 2^(W m) < m then 1 else 0)%2 at he
    dsimp only [f]
    have heq : (m + (W m + if 2^(W m) < m then 1 else 0))%2 = (m+Ω m)%2 := by omega
    rw [heq]
  obtain ⟨X,Y,s0,e0,c0⟩ := h3
  have seg0 := interval X Y 7441 3000001 30000001 0 0 9643 (by decide)
    (by decide) (by decide) (by simp [a]) f hf s0 e0 c0
  obtain ⟨X',Y',s1,e1,c1⟩ := h4
  have seg1 := interval X' Y' 7657 30000001 99999937 30000001 9643 19093
    (by decide) (by decide) (by decide) seg0.1 f hf s1 e1 c1
  intro i hi
  let n := 3000001+64*i
  change n ≤ 100000000 at hi
  have hn : 3000001 ≤ n ∧ n ≤ 99999937 ∧ n%64=1 := by dsimp [n] at hi ⊢; omega
  have ha : 0 ≤ a n + 63 → 100*(a n + 63)^2 ≤ 529*(n : ℤ) := by
    by_cases h : n ≤ 30000001
    · exact seg0.2 n hn.1 h hn.2.2
    exact seg1.2 n (by omega) hn.2.1 hn.2.2
  rw [OMA.R_OeisA212496_conjecture_3_R1_H2_R1_H1_R1.signed_eq n] at ha
  exact ha

end OMA.R_OeisA212496_conjecture_3_R1_H2_R1_H1_R1_H1_R1
