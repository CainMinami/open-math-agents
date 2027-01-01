import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H1_R1_H2_R1_H2_R1

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1 of step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @SeokhunEom

/-!
The interior square cofactors have four possibilities. The first two
hypotheses control stretches without 529 and consecutive visits to 529.
The remaining growth condition concerns only the short first-return
relation on primes. In particular it has no divisor sums or variable D.

The initial stretch costs at most a fixed factor of 2^(11*2584). Sample
at least L/2583 - 3 returns, using an enlarged exponent to absorb both
that initial factor and the difference in lengths.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/- No long stretch using only the three smaller cofactors. -/
def H1 : Prop :=
  ∀ c s p : ℕ → ℕ,
    (∀ i < 2583, (p i).Prime ∧ p i % 12 = 1 ∧
      ((c i = 25 ∧ s i = 31) ∨ (c i = 121 ∧ s i = 133) ∨ (c i = 289 ∧ s i = 307))) →
    (∀ i, i+1 < 2583 → c (i+1)*p (i+1)+1 = s i*(p i+1)) → False

/- A first return to 529 takes between two and twenty-two steps. -/
def H2 : Prop :=
  ∀ (d : ℕ) (c s p : ℕ → ℕ), 0 < d → c 0 = 529 → s 0 = 553 → c d = 529 →
    (∀ i ≤ d, (p i).Prime ∧ p i % 12 = 1) →
    (∀ i, 0 < i → i < d →
      (c i = 25 ∧ s i = 31) ∨ (c i = 121 ∧ s i = 133) ∨ (c i = 289 ∧ s i = 307)) →
    (∀ i, i < d → c (i+1)*p (i+1)+1 = s i*(p i+1)) → 2 ≤ d ∧ d ≤ 22

/- Growth for the explicit first-return relation on primes. -/
def H3 : Prop :=
  ∀ E : ℕ, ∃ T : ℕ, ∀ n ≥ T, ∀ P : ℕ → ℕ,
    (∀ k < n, ∃ d : ℕ, 2 ≤ d ∧ d ≤ 22 ∧ ∃ c s p : ℕ → ℕ,
      c 0 = 529 ∧ s 0 = 553 ∧ c d = 529 ∧ p 0 = P k ∧ p d = P (k+1) ∧
      (∀ i ≤ d, (p i).Prime ∧ p i % 12 = 1) ∧
      (∀ i, 0 < i → i < d →
        (c i = 25 ∧ s i = 31) ∨ (c i = 121 ∧ s i = 133) ∨ (c i = 289 ∧ s i = 307)) ∧
      (∀ i, i < d → c (i+1)*p (i+1)+1 = s i*(p i+1))) →
    2^(E*n) ≤ P 0

variable {c p : ℕ → ℕ} {L i j t : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/963aad8589832858a3dd3d7156857536303e47b8/proofs/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R1.H1.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @SeokhunEom
lemma square_sum {p : ℕ} (hp : p.Prime) : σ 1 (p*p) = p^2+p+1 := by
  rw [← sq, sigma_one_apply_prime_pow hp]
  norm_num [Finset.sum_range_succ]
  ring

lemma classify {a : ℕ} (l : 1 < a) (u : a ≤ 600) (h : IsSquare a) (o : a % 2 = 1) :
    (a % 12 = 1 ∨ a % 12 = 9) ∧ (σ 1 a % 6 = 1 ∨ σ 1 a % 6 = 3) ∧
    (a % 12 = 1 → σ 1 a % 6 = 1 →
     (a = 25 ∧ σ 1 a = 31) ∨ (a = 121 ∧ σ 1 a = 133) ∨ (a = 289 ∧ σ 1 a = 307) ∨ (a = 529 ∧ σ 1 a = 553)) := by
  obtain ⟨r,rfl⟩ := h
  have w : r ≤ 24 := by nlinarith
  have e : r % 2 = 1 := by
    by_contra! t
    rw [Nat.mul_mod, show r % 2 = 0 by omega] at o
    simp at o
  have z : 2 ≤ r := by nlinarith
  have t : r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 ∨ r = 13 ∨ r = 15 ∨ r = 17 ∨
      r = 19 ∨ r = 21 ∨ r = 23 := by omega
  rcases t with h|h|h|h|h|h|h|h|h|h|h <;> subst r
  all_goals try
    rw [square_sum (by decide)]
    norm_num
  · rw [show (9:ℕ)*9 = 3^4 by decide, sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    norm_num [Finset.sum_range_succ]
  · rw [show (15:ℕ)*15 = 3*3*(5*5) by decide,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3*3) (5*5)),
      square_sum (by decide : Nat.Prime 3), square_sum (by decide : Nat.Prime 5)]
    norm_num
  rw [show (21:ℕ)*21 = 3*3*(7*7) by decide,
    isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3*3) (7*7)),
    square_sum (by decide : Nat.Prime 3), square_sum (by decide : Nat.Prime 7)]
  norm_num

lemma residue {b p q s : ℕ} (h : b*q+1 = s*(p+1)) (u : p%12 = 1) (v : q%12 = 1) :
    (b+1)%12 = (s*2)%12 := by
  have hp : p ≡ 1 [MOD 12] := u
  have hq : q ≡ 1 [MOD 12] := v
  have w := (hq.mul_left b).add_right 1
  rw [h, mul_one] at w
  exact w.symm.trans ((hp.add_right 1).mul_left s)

lemma inside (h : ∀ k<L, 1<c k ∧ c k≤600 ∧ IsSquare (c k) ∧ (p k).Prime ∧ p k % 12 = 1)
    (g : ∀ k, k+1<L → c (k+1)*p (k+1)+1=σ 1 (c k)*(p k+1))
    (a : 2 ≤ i) (b : i+1<L) :
    (c i = 25 ∧ σ 1 (c i) = 31) ∨ (c i = 121 ∧ σ 1 (c i) = 133) ∨ (c i = 289 ∧ σ 1 (c i) = 307) ∨ (c i = 529 ∧ σ 1 (c i) = 553) := by
  have r (k : ℕ) (e : k+1<L) : (c (k+1)+1)%12 = (σ 1 (c k)*2)%12 :=
    residue (g k e) (h k (by omega)).2.2.2.2 (h (k+1) e).2.2.2.2
  have o (k : ℕ) (e : 1 ≤ k) (d : k < L) : c k % 2 = 1 := by
    have y := r (k-1) (by omega)
    rw [Nat.sub_add_cancel e] at y
    omega
  have f (k : ℕ) (e : 1 ≤ k) (d : k < L) :=
    classify (h k d).1 (h k d).2.1 (h k d).2.2.1 (o k e d)
  have u := (f (i-1) (by omega) (by omega)).2.1
  have v := (f (i+1) (by omega) b).1
  have x := r (i-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at x
  have y := r i b
  have z := f i (by omega) (by omega)
  have w := z.2.1
  apply z.2.2 <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/963aad8589832858a3dd3d7156857536303e47b8/proofs/oeis-a069931.lean#L1300-L1311 (via LTS Wiki)
private theorem sum_divisors_le_mul_self (n : ℕ) : n.divisors.sum id ≤ n * n := by
  have contained : n.divisors ⊆ Icc 1 n := by
    intro d hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
      Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2)
        (Nat.mem_divisors.mp hd).1⟩
  calc
    n.divisors.sum id ≤ n.divisors.sum (fun _ => n) :=
      sum_le_sum fun d hd => (mem_Icc.mp (contained hd)).2
    _ = n.divisors.card * n := by simp
    _ ≤ (Icc 1 n).card * n := Nat.mul_le_mul_right n (card_le_card contained)
    _ = n * n := by simp [Nat.card_Icc]

lemma price (h : ∀ k<L, 1<c k ∧ c k≤600 ∧ IsSquare (c k) ∧ (p k).Prime ∧ p k % 12 = 1)
    (g : ∀ k, k+1<L → c (k+1)*p (k+1)+1=σ 1 (c k)*(p k+1)) (b : i<L) :
    p i ≤ 2^(11*i) * (c 0*p 0) := by
  have step (k) (e : k+1<L) :
      c (k+1)*p (k+1) ≤ 2^11 * (c k*p k) := by
    have j := h k (by omega)
    have u : σ 1 (c k) ≤ 600*c k := by
      rw [sigma_one_apply]
      exact (sum_divisors_le_mul_self _).trans (Nat.mul_le_mul_right _ j.2.1)
    have v : p k+1 ≤ 2*p k := by have := j.2.2.2.1.two_le; omega
    calc
      _ ≤ σ 1 (c k)*(p k+1) := (Nat.le_succ _).trans_eq (g k e)
      _ ≤ 600*c k*(2*p k) := Nat.mul_le_mul u v
      _ = 1200*(c k*p k) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have u (k) (e : k<L) : c k*p k ≤ 2^(11*k)*(c 0*p 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine (step k e).trans ?_
      rw [Nat.mul_succ, pow_add, mul_comm (2^(11*k)), mul_assoc]
      exact Nat.mul_le_mul_left _ (ih (by omega))
  exact (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt (h i b).1)).trans (u i b)

lemma three (h : ∀ k<L, 1<c k ∧ c k≤600 ∧ IsSquare (c k) ∧ (p k).Prime ∧ p k % 12 = 1)
    (g : ∀ k, k+1<L → c (k+1)*p (k+1)+1=σ 1 (c k)*(p k+1))
    (a : 2 ≤ i) (b : i+1 < L) (e : c i ≠ 529) :
    (c i = 25 ∧ σ 1 (c i) = 31) ∨ (c i = 121 ∧ σ 1 (c i) = 133) ∨ (c i = 289 ∧ σ 1 (c i) = 307) := by
  have w := inside h g a b
  tauto

lemma hits (f : H1) (h : ∀ k<L, 1<c k ∧ c k≤600 ∧ IsSquare (c k) ∧ (p k).Prime ∧ p k % 12 = 1)
    (g : ∀ k, k+1<L → c (k+1)*p (k+1)+1=σ 1 (c k)*(p k+1))
    (a : 2 ≤ t) (b : t+2583 < L) :
    ∃ j, t ≤ j ∧ j < t+2583 ∧ c j = 529 := by
  by_contra! w
  refine f (fun i => c (t+i)) (fun i => σ 1 (c (t+i))) (fun i => p (t+i)) ?_ ?_
  · intro i r
    have u := (h (t+i) (by omega)).2.2.2
    exact ⟨u.1,u.2,three h g (by omega) (by omega) (w (t+i) (by omega) (by omega))⟩
  intro i r
  exact g (t+i) (by omega)

lemma first (h : ∀ t, 2 ≤ t → t+2583 < L → ∃ j, t ≤ j ∧ j < t+2583 ∧ c j = 529) :
    ∃ f : ℕ → ℕ, ∀ t, t ≤ f t ∧ f t < t+2583 ∧
      (2 ≤ t → t+2583 < L → c (f t) = 529 ∧ ∀ j, t ≤ j → j < f t → c j ≠ 529) := by
  classical
  refine Classical.axiomOfChoice (β := fun _ : ℕ => ℕ)
    (r := fun t y => t ≤ y ∧ y < t+2583 ∧
      (2 ≤ t → t+2583 < L → c y = 529 ∧ ∀ j, t ≤ j → j < y → c j ≠ 529)) ?_
  intro t
  by_cases e : 2 ≤ t ∧ t+2583 < L
  · have v := h t e.1 e.2
    obtain ⟨a,b,d⟩ := Nat.find_spec v
    refine ⟨Nat.find v,a,b,fun _ _ => ⟨d,?_⟩⟩
    intro j r w s
    exact Nat.find_min v w ⟨r,lt_trans w b,s⟩
  exact ⟨t,le_rfl,by omega,fun a b => (e ⟨a,b⟩).elim⟩

lemma select {n : ℕ} (b : 2583*n+2585 < L) (f : ℕ → ℕ)
    (u : ∀ t, t ≤ f t ∧ f t < t+2583 ∧
      (2 ≤ t → t+2583 < L → c (f t) = 529 ∧ ∀ j, t ≤ j → j < f t → c j ≠ 529)) :
    ∃ r : ℕ → ℕ, r 0 ≤ 2584 ∧
      (∀ k ≤ n, 2 ≤ r k ∧ r k+1 < L ∧ c (r k) = 529) ∧
      (∀ k < n, r k < r (k+1) ∧ ∀ j, r k < j → j < r (k+1) → c j ≠ 529) := by
  let r : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ) (f 2) (fun _ y => f (y+1))
  have z (k) : 2 ≤ r k ∧ r k ≤ 2583*k+2584 := by
    induction k with
    | zero =>
      have a := u 2
      change 2 ≤ f 2 ∧ f 2 ≤ 2583*0+2584
      omega
    | succ k ih =>
      have a := u (r k+1)
      change 2 ≤ f (r k+1) ∧ f (r k+1) ≤ 2583*(k+1)+2584
      omega
  have q (k) (a : k < n) := (u (r k+1)).2.2 (by have := z k; omega)
      (by have := z k; omega)
  refine ⟨r,(z 0).2,?_,?_⟩
  · intro k a
    refine ⟨(z k).1,by have := z k; omega,?_⟩
    cases k with
    | zero => exact ((u 2).2.2 le_rfl (by omega)).1
    | succ k => exact (q k a).1
  intro k a
  exact ⟨(u (r k+1)).1,(q k a).2⟩

lemma jump (f : H2) (h : ∀ k<L, 1<c k ∧ c k≤600 ∧ IsSquare (c k) ∧ (p k).Prime ∧ p k % 12 = 1)
    (g : ∀ k, k+1<L → c (k+1)*p (k+1)+1=σ 1 (c k)*(p k+1))
    (u : 2 ≤ i) (v : j+1 < L) (e : i < j) (a : c i = 529) (b : c j = 529)
    (m : ∀ t, i < t → t < j → c t ≠ 529) :
    ∃ d : ℕ, 2 ≤ d ∧ d ≤ 22 ∧ ∃ c s q : ℕ → ℕ,
      c 0 = 529 ∧ s 0 = 553 ∧ c d = 529 ∧ q 0 = p i ∧ q d = p j ∧
      (∀ t ≤ d, (q t).Prime ∧ q t % 12 = 1) ∧
      (∀ t, 0 < t → t < d →
        (c t = 25 ∧ s t = 31) ∨ (c t = 121 ∧ s t = 133) ∨ (c t = 289 ∧ s t = 307)) ∧
      (∀ t, t < d → c (t+1)*q (t+1)+1 = s t*(q t+1)) := by
  let d := j-i
  have y : i+d = j := Nat.add_sub_of_le e.le
  have z := inside h g u (by omega)
  have w : σ 1 (c i) = 553 := by omega
  have j' : c (i+d) = 529 := by rw [y,b]
  have s (t) (r : t ≤ d) : (p (i+t)).Prime ∧ p (i+t)%12 = 1 :=
    (h (i+t) (by omega)).2.2.2
  have k (t) (r : 0 < t) (o : t < d) :=
    three h g (by omega : 2 ≤ i+t) (by omega) (m (i+t) (by omega) (by omega))
  have l (t) (r : t < d) := g (i+t) (by omega)
  have x := f d (fun t => c (i+t)) (fun t => σ 1 (c (i+t))) (fun t => p (i+t))
    (by omega) a w j' s k l
  exact ⟨d,x.1,x.2,(fun t => c (i+t)),(fun t => σ 1 (c (i+t))),(fun t => p (i+t)),
    a,w,j',rfl,congrArg p y,s,k,l⟩

lemma sample_cost {L n E : ℕ} (u : 1 ≤ n) (v : L < 2583*(n+4)) :
    11*2584 + E*L ≤ (30000+13000*E)*n := by
  have w : L ≤ 13000*n := by omega
  rw [add_mul, mul_assoc 13000, mul_left_comm 13000 E n]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ w)

lemma pay {n E x y : ℕ} (u : 1 ≤ n) (v : L < 2583*(n+4))
    (a : i ≤ 2584) (b : 2^((30000+13000*E)*n) ≤ y)
    (w : y ≤ 2^(11*i)*x) : 2^(E*L) ≤ x := by
  have e : 11*i + E*L ≤ (30000+13000*E)*n :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 11 a) _).trans (sample_cost u v)
  have r : 2^(11*i + E*L) ≤ 2^(11*i)*x :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) e).trans (b.trans w)
  rw [pow_add] at r
  exact Nat.le_of_mul_le_mul_left r (by positivity)

theorem main : H1 → H2 → H3 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ D E _ u
  obtain ⟨T,F⟩ := h₃ (30000+13000*E)
  refine ⟨2583*(T+5),?_⟩
  intro L a c p w g
  have h (k) (v : k < L) :
      1<c k ∧ c k≤600 ∧ IsSquare (c k) ∧ (p k).Prime ∧ p k % 12 = 1 := by
    obtain ⟨t,b,d,r,q,_⟩ := w k v
    exact ⟨t,b.trans u,d,r,q⟩
  let n := L/2583-3
  have b : T ≤ n := by omega
  have e : 1 ≤ n := by omega
  obtain ⟨f,y⟩ := first (fun _ => hits h₁ h g)
  obtain ⟨r,z,i,j⟩ := select (by omega : 2583*n+2585 < L) f y
  have v := i 0 (Nat.zero_le n)
  refine pay e (by omega) z (F n b (fun k => p (r k)) ?_) (price h g (by omega))
  intro k t
  obtain ⟨l,_,x⟩ := i k t.le
  obtain ⟨_,m,s⟩ := i (k+1) t
  exact jump h₂ h g l m (j k t).1 x s (j k t).2

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
