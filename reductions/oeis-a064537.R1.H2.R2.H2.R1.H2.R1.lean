import OMAReductions.R_oeis_a064537_R1_H2_R2_H2_R1

-- Credit: @PythonProgrammer77
-- A064537 by Klaus Strassburger, https://oeis.org/A064537
-- Uses the return map from R1 and Zihanbubu's recovery lemma.
namespace OMA.R_oeis_a064537_R1_H2_R2_H2_R1_H2_R1

open Finset

/- Unconditional results include the exact two-block intersection, a
growth obstruction for any infinite orbit, and sharp uniform escape by
index 21 for 1 ≤ b ≤ 119574218. For the last result Lean checks a
ternary covering tree on all scalar starts below 3^16, together with an
explicit rational real parameter surviving the first 21 tests.
The two counting bounds for unbounded scales remain open. -/

/- The inverse on the image of the two nonzero branches is explicit.
A point surviving two blocks of k steps must pass both tests at the
midpoint. The backward test uses only base 5, the forward one base 3. -/
theorem midpoint (f g : ℕ → ℕ)
    (hf : ∀ x, f x = if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)
    (hg : ∀ y, g y = 3*(y/5)+(if y%5 = 0 then 1 else 2))
    {x : ℕ} (k : ℕ) (h : ∀ i < k, f^[i] x % 3 ≠ 0) :
    g^[k] (f^[k] x) = x ∧
    3^k * f^[k] x ≤ 5^k * x ∧
    ∀ i < k, g^[i] (f^[k] x) % 5 = 0 ∨ g^[i] (f^[k] x) % 5 = 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨back,sz,good⟩ := ih (fun i hi => h i (by omega))
    let u := f^[k] x
    have hu : u % 3 ≠ 0 := h k (by omega)
    have hm : g (f u) = u ∧ 3*f u ≤ 5*u ∧ (f u % 5 = 0 ∨ f u % 5 = 3) := by
      rw [hg,hf]
      split_ifs <;> omega
    rw [Function.iterate_succ_apply' f, Function.iterate_succ_apply g]
    rw [show g (f (f^[k] x)) = f^[k] x from hm.1]
    refine ⟨back,?_,?_⟩
    · calc
        _ = 3^k * (3*f u) := by rw [pow_succ,mul_assoc]
        _ ≤ 3^k * (5*u) := Nat.mul_le_mul_left _ hm.2.1
        _ = 5 * (3^k * u) := by ring
        _ ≤ 5 * (5^k*x) := Nat.mul_le_mul_left _ sz
        _ = 5^(k+1)*x := by ring
    · intro i hi
      cases i with
      | zero => exact hm.2.2
      | succ i =>
        rw [Function.iterate_succ_apply g, show g (f (f^[k] x)) = f^[k] x from hm.1]
        exact good i (by omega)

theorem two_blocks (f g : ℕ → ℕ)
    (hf : ∀ x, f x = if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)
    (hg : ∀ y, g y = 3*(y/5)+(if y%5 = 0 then 1 else 2)) (k : ℕ) :
    ((range (3^k)).filter (fun x => ∀ i < 2*k, f^[i] x % 3 ≠ 0)).card ≤
    ((range (5^k)).filter (fun y => ∀ i < k,
      (g^[i] y % 5 = 0 ∨ g^[i] y % 5 = 3) ∧ f^[i] y % 3 ≠ 0)).card := by
  apply card_le_card_of_injOn (f^[k])
  · intro x hx
    obtain ⟨xb,xs⟩ := mem_filter.mp hx
    obtain ⟨_,sz,good⟩ := midpoint f g hf hg (x := x) k (fun i hi => xs i (by omega))
    refine mem_filter.mpr ⟨mem_range.mpr ?_,fun i hi => ⟨good i hi,?_⟩⟩
    · have hh := lt_of_le_of_lt sz (Nat.mul_lt_mul_of_pos_left (mem_range.mp xb)
        (by positivity : 0 < 5^k))
      rw [mul_comm (5^k)] at hh
      exact Nat.lt_of_mul_lt_mul_left hh
    · rw [← Function.iterate_add_apply]
      exact xs _ (by omega)
  · intro x hx y hy he
    have bx := (midpoint f g hf hg (x := x) k
      (fun i hi => (mem_filter.mp hx).2 i (by omega))).1
    have by' := (midpoint f g hf hg (x := y) k
      (fun i hi => (mem_filter.mp hy).2 i (by omega))).1
    exact bx.symm.trans ((congrArg (g^[k]) he).trans by')
theorem backwards (f g : ℕ → ℕ)
    (hf : ∀ x, f x = if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)
    (hg : ∀ y, g y = 3*(y/5)+(if y%5 = 0 then 1 else 2))
    {y : ℕ} (A k : ℕ) (hy : y < A*5^k)
    (h : ∀ i < k, g^[i] y % 5 = 0 ∨ g^[i] y % 5 = 3) :
    g^[k] y < A*3^k ∧ f^[k] (g^[k] y) = y ∧
    ∀ i < k, f^[i] (g^[k] y) % 3 ≠ 0 := by
  induction k generalizing A y with
  | zero => simpa using hy
  | succ k ih =>
    have a : y%5 = 0 ∨ y%5 = 3 := h 0 (by omega)
    have good : f (g y) = y ∧ g y%3 ≠ 0 ∧ g y < A*3*5^k := by
      rw [pow_succ,← mul_assoc] at hy
      rw [mul_right_comm A]
      rw [hf,hg]
      split_ifs <;> omega
    obtain ⟨b,e,ok⟩ := ih (A*3) good.2.2 (fun i hi => by
      simpa only [Function.iterate_succ_apply] using h (i+1) (by omega))
    rw [Function.iterate_succ_apply g, Function.iterate_succ_apply' f,e]
    refine ⟨?_,good.1,?_⟩
    · rw [mul_assoc, ← pow_succ'] at b; exact b
    · intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
      · exact ok i hlt
      · rw [e]; exact good.2.1

/-- Each midpoint counted by the two tests comes from a unique
two-block survivor. In particular there is no loss in the count. -/
theorem exact_intersection (f g : ℕ → ℕ)
    (hf : ∀ x, f x = if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)
    (hg : ∀ y, g y = 3*(y/5)+(if y%5 = 0 then 1 else 2)) (k : ℕ) :
    ((range (3^k)).filter (fun x => ∀ i < 2*k, f^[i] x % 3 ≠ 0)).card =
    ((range (5^k)).filter (fun y => ∀ i < k,
      (g^[i] y % 5 = 0 ∨ g^[i] y % 5 = 3) ∧ f^[i] y % 3 ≠ 0)).card := by
  refine le_antisymm (two_blocks f g hf hg k) ?_
  apply card_le_card_of_injOn (g^[k])
  · intro y hy
    obtain ⟨yb,ys⟩ := mem_filter.mp hy
    obtain ⟨b,e,ok⟩ := backwards f g hf hg (y := y) 1 k
      (by simpa using mem_range.mp yb) (fun i hi => (ys i hi).1)
    refine mem_filter.mpr ⟨mem_range.mpr (by simpa using b),?_⟩
    intro i hi
    by_cases h : i < k
    · exact ok i h
    · rw [show i = i-k+k by omega, Function.iterate_add_apply,e]
      exact (ys (i-k) (by omega)).2
  · intro y hy z hz he
    have ey := (backwards f g hf hg (y := y) 1 k
      (by simpa using mem_range.mp (mem_filter.mp hy).1)
      (fun i hi => ((mem_filter.mp hy).2 i hi).1)).2.1
    have ez := (backwards f g hf hg (y := z) 1 k
      (by simpa using mem_range.mp (mem_filter.mp hz).1)
      (fun i hi => ((mem_filter.mp hz).2 i hi).1)).2.1
    exact ey.symm.trans ((congrArg (f^[k]) he).trans ez)

/-- A single infinite survivor forces at least k distinct survivors
of *every* finite test on [0,3^k), once k exceeds twice the seed. -/
theorem many (f : ℕ → ℕ)
    (hf : ∀ x, f x = if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)
    (x : ℕ) (hx : ∀ i, f^[i] x % 3 ≠ 0) (k t : ℕ) (hk : 2*x < k) :
    k ≤ ((range (3^k)).filter (fun n => ∀ i < t, f^[i] n % 3 ≠ 0)).card := by
  let w := fun i : ℕ => f^[i] x
  have hw (i : ℕ) : w i < w (i+1) ∧ w (i+1) ≤ 2*w i := by
    have hi : w i % 3 ≠ 0 := hx i
    have hn : w (i+1) % 3 ≠ 0 := hx (i+1)
    have eq : w (i+1) = f (w i) := Function.iterate_succ_apply' f i x
    rw [hf] at eq
    split at eq <;> omega
  have mono : StrictMono w := strictMono_nat_of_lt_succ (fun i => (hw i).1)
  have up (j : ℕ) : w j ≤ x*2^j := by
    induction j with
    | zero => simp [w]
    | succ j ih =>
      calc
        _ ≤ 2*w j := (hw j).2
        _ ≤ 2*(x*2^j) := Nat.mul_le_mul_left _ ih
        _ = x*2^(j+1) := by ring
  have bin (j : ℕ) : j*2^j ≤ 2*3^j := by
    induction j with
    | zero => decide
    | succ j ih =>
      have hs : 2^j ≤ (3:ℕ)^j := Nat.pow_le_pow_left (by decide) j
      rw [pow_succ, pow_succ]
      linarith only [ih,hs]
  have wsmall : w k < 3^k := by
    have u := Nat.mul_lt_mul_of_pos_right hk (by positivity : 0 < 2^k)
    linarith only [u,bin k,up k]
  refine le_trans (card_range k).ge ?_
  apply card_le_card_of_injOn w
  · intro i hi
    refine mem_filter.mpr ⟨mem_range.mpr ((mono (mem_range.mp hi)).trans wsmall),?_⟩
    intro j _
    unfold w
    rw [← Function.iterate_add_apply]
    exact hx _
  · exact mono.injective.injOn

/-- A repeated block of t identical nonzero branches forces initial
separation by a multiple of 3^t. This includes overlapping blocks. -/
theorem separation (f : ℕ → ℕ)
    (hf : ∀ x, f x = if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)
    (a b t : ℕ) (hab : a < b)
    (h : ∀ i < t, f^[i] a % 3 = f^[i] b % 3) : 3^t ∣ b-a := by
  induction t generalizing a b with
  | zero => simp
  | succ t ih =>
    have same : a%3 = b%3 := h 0 (by omega)
    have d : f a < f b ∧ 3*(f b-f a) = 5*(b-a) := by
      rw [hf,hf]; split_ifs <;> omega
    have p := ih (f a) (f b) d.1 (fun i hi => by
      simpa only [Function.iterate_succ_apply] using h (i+1) (by omega))
    have h' : 3^(t+1) ∣ 5*(b-a) := by
      rw [← d.2, pow_succ']
      exact Nat.mul_dvd_mul_left 3 p
    exact ((by decide : Nat.Coprime 3 5).pow_left (t+1)).dvd_of_dvd_mul_left h'

/- For x=3q+1 or 3q+2, putting K=10^18 gives
   4 floor((3K+2)x/3)+1 = (4K+1)x + f(x).
Each update below contains its input only once. The certificate checks
the upper bound at every step before taking the remainder. -/
private theorem fast_step (f : ℕ → ℕ)
    (hf : ∀ x, f x = if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)
    (x : ℕ) (hn : x%3 ≠ 0) (hb : x < 1000000000000000000) :
    (4*(3000000000000000002*x/3)+1)%4000000000000000001 = f x := by
  have eq : 4*(3000000000000000002*x/3)+1 = f x + 4000000000000000001*x := by
    rw [hf]; split <;> omega
  have small : f x < 4000000000000000001 := by rw [hf]; split <;> omega
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]

/- A finite stopping certificate. For each free ternary digit d, the whole
class with first digit d either stops immediately or can be replaced by
the progression f(y+dP)+5P*u. At depth zero just test the single seed. -/
private theorem leaf_test (f : ℕ → ℕ)
    (hf : ∀ x, f x = if x%3 = 1 then 5*(x/3) else 5*(x/3)+3) (L y : ℕ)
    (h : Nat.rec (motive := fun _ => ℕ → Bool) (fun z => decide (z%3 = 0))
      (fun _ c z => if z%3 = 0 then true else decide (z < 1000000000000000000) && c ((4*(3000000000000000002*z/3)+1)%4000000000000000001)) L y = true) :
    ∃ i ≤ L, f^[i] y % 3 = 0 := by
  induction L generalizing y with
  | zero => exact ⟨0,le_rfl,of_decide_eq_true h⟩
  | succ L ih =>
    by_cases hz : y%3 = 0
    · exact ⟨0, Nat.zero_le _,hz⟩
    simp only [if_neg hz,Bool.and_eq_true,decide_eq_true_eq] at h
    have h := (fast_step f hf y hz h.1) ▸ h.2
    obtain ⟨i,hi,e⟩ := ih _ h
    exact ⟨i+1, Nat.succ_le_succ hi, by rw [Function.iterate_succ_apply]; exact e⟩

private theorem tree_test (f : ℕ → ℕ)
    (hf : ∀ x, f x = if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)
    (L t y P : ℕ)
    (h : let leaf := Nat.rec (motive := fun _ => ℕ → Bool) (fun z => decide (z%3 = 0))
            (fun _ c z => if z%3 = 0 then true else decide (z < 1000000000000000000) && c ((4*(3000000000000000002*z/3)+1)%4000000000000000001)) L
         Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun z _ => leaf z)
           (fun _ c z p =>
              let branch := fun w => if w%3 = 0 then true else decide (w < 1000000000000000000) && c ((4*(3000000000000000002*w/3)+1)%4000000000000000001) (5*p)
              branch z && branch (z+p) && branch (z+2*p)) t y P = true) :
    ∀ n < 3^t, ∃ i ≤ t+L, f^[i] (y+P*n) % 3 = 0 := by
  induction t generalizing y P with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst n
    simpa using leaf_test f hf L y h
  | succ t ih =>
    intro n hn
    let z := y+n%3*P
    have eq : y+P*n = z+3*(P*(n/3)) := by
      have e : n = n%3+3*(n/3) := (Nat.mod_add_div n 3).symm
      unfold z
      calc
        _ = y+P*(n%3+3*(n/3)) := by rw [← e]
        _ = _ := by ring
    have hz : (z+3*(P*(n/3)))%3 = z%3 := by omega
    rw [eq]
    by_cases h0 : z%3 = 0
    · exact ⟨0, Nat.zero_le _,hz.trans h0⟩
    have ef : f (z+3*(P*(n/3))) = f z + 5*P*(n/3) := by
      have hd : (z+3*(P*(n/3)))/3 = z/3 + P*(n/3) := by omega
      rw [hf,hf,hz,hd]
      split <;> ring
    have small : n/3 < 3^t := by rw [pow_succ] at hn; omega
    have step := ih (f z) (5*P)
    have valid : ∃ j ≤ t+L, f^[j] (f z + 5*P*(n/3)) % 3 = 0 := by
      apply step _ _ small
      have bb : (if z%3 = 0 then true else decide (z < 1000000000000000000) &&
          Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
            (fun z _ => Nat.rec (motive := fun _ => ℕ → Bool) (fun u => decide (u%3 = 0))
              (fun _ c v => if v%3 = 0 then true else decide (v < 1000000000000000000) &&
                c ((4*(3000000000000000002*v/3)+1)%4000000000000000001)) L z)
            (fun _ c z p =>
              let branch := fun w => if w%3 = 0 then true else decide (w < 1000000000000000000) &&
                c ((4*(3000000000000000002*w/3)+1)%4000000000000000001) (5*p)
              branch z && branch (z+p) && branch (z+2*p)) t ((4*(3000000000000000002*z/3)+1)%4000000000000000001) (5*P)) = true := by
        simp only [Bool.and_eq_true] at h
        have d : n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 := by omega
        unfold z at *
        rcases d with d|d|d
        · simp only [d,zero_mul,add_zero] at h0 ⊢
          exact h.1.1
        · simp only [d,one_mul] at h0 ⊢
          exact h.1.2
        · rw [d] at h0 ⊢
          exact h.2
      rw [if_neg h0,Bool.and_eq_true,decide_eq_true_eq] at bb
      rw [← fast_step f hf z h0 bb.1]
      exact bb.2
    obtain ⟨j,hj,e⟩ := valid
    exact ⟨j+1,by omega,by rw [Function.iterate_succ_apply,ef]; exact e⟩

private theorem combine (f : ℕ → ℕ)
    (hf : ∀ x, f x = if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)
    (L t y P : ℕ)
    (h : ∀ d < 3, (y+d*P)%3 ≠ 0 → ∀ n < 3^t,
      ∃ i ≤ t+L, f^[i] (f (y+d*P)+5*P*n) % 3 = 0) :
    ∀ n < 3^(t+1), ∃ i ≤ t+1+L, f^[i] (y+P*n) % 3 = 0 := by
    intro n hn
    let z := y+n%3*P
    have eq : y+P*n = z+3*(P*(n/3)) := by
      have e : n = n%3+3*(n/3) := (Nat.mod_add_div n 3).symm
      unfold z
      calc
        _ = y+P*(n%3+3*(n/3)) := by rw [← e]
        _ = _ := by ring
    have hz : (z+3*(P*(n/3)))%3 = z%3 := by omega
    rw [eq]
    by_cases h0 : z%3 = 0
    · exact ⟨0, Nat.zero_le _,hz.trans h0⟩
    have ef : f (z+3*(P*(n/3))) = f z + 5*P*(n/3) := by
      have hd : (z+3*(P*(n/3)))/3 = z/3 + P*(n/3) := by omega
      rw [hf,hf,hz,hd]
      split <;> ring
    have small : n/3 < 3^t := by rw [pow_succ] at hn; omega
    obtain ⟨j,hj,e⟩ := h (n%3) (by omega) h0 _ small
    exact ⟨j+1,by omega,by rw [Function.iterate_succ_apply,ef]; exact e⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 30000000 in
private theorem layer3seed4 :
    ∀ n < 3^13, ∃ i ≤ 40, (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)^[i] (13+125*n) % 3 = 0 :=
  tree_test (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3) (fun _ => rfl) 27 13 13 125 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 30000000 in
private theorem layer3seed22 :
    ∀ n < 3^13, ∃ i ≤ 40, (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)^[i] (95+125*n) % 3 = 0 :=
  tree_test (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3) (fun _ => rfl) 27 13 95 125 (by decide +kernel)

private theorem layer2seed4 :
    ∀ n < 3^14, ∃ i ≤ 41, (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)^[i] (8+25*n) % 3 = 0 :=
  combine (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3) (fun _ => rfl) 27 13 8 25 (by
    intro d hd
    interval_cases d
    · intro _; exact layer3seed4
    · intro h; exact False.elim (h (by decide))
    · intro _; exact layer3seed22)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 30000000 in
private theorem layer3seed16 :
    ∀ n < 3^13, ∃ i ≤ 40, (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)^[i] (65+125*n) % 3 = 0 :=
  tree_test (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3) (fun _ => rfl) 27 13 65 125 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 30000000 in
private theorem layer3seed25 :
    ∀ n < 3^13, ∃ i ≤ 40, (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)^[i] (108+125*n) % 3 = 0 :=
  tree_test (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3) (fun _ => rfl) 27 13 108 125 (by decide +kernel)

private theorem layer2seed7 :
    ∀ n < 3^14, ∃ i ≤ 41, (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)^[i] (15+25*n) % 3 = 0 :=
  combine (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3) (fun _ => rfl) 27 13 15 25 (by
    intro d hd
    interval_cases d
    · intro h; exact False.elim (h (by decide))
    · intro _; exact layer3seed16
    · intro _; exact layer3seed25)

private theorem layer1seed1 :
    ∀ n < 3^15, ∃ i ≤ 42, (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)^[i] (0+5*n) % 3 = 0 :=
  combine (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3) (fun _ => rfl) 27 14 0 5 (by
    intro d hd
    interval_cases d
    · intro h; exact False.elim (h (by decide))
    · intro _; exact layer2seed4
    · intro _; exact layer2seed7)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 30000000 in
private theorem layer3seed5 :
    ∀ n < 3^13, ∃ i ≤ 40, (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)^[i] (20+125*n) % 3 = 0 :=
  tree_test (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3) (fun _ => rfl) 27 13 20 125 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 30000000 in
private theorem layer3seed14 :
    ∀ n < 3^13, ∃ i ≤ 40, (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)^[i] (63+125*n) % 3 = 0 :=
  tree_test (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3) (fun _ => rfl) 27 13 63 125 (by decide +kernel)

private theorem layer2seed5 :
    ∀ n < 3^14, ∃ i ≤ 41, (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)^[i] (13+25*n) % 3 = 0 :=
  combine (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3) (fun _ => rfl) 27 13 13 25 (by
    intro d hd
    interval_cases d
    · intro _; exact layer3seed5
    · intro _; exact layer3seed14
    · intro h; exact False.elim (h (by decide)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 30000000 in
private theorem layer3seed8 :
    ∀ n < 3^13, ∃ i ≤ 40, (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)^[i] (33+125*n) % 3 = 0 :=
  tree_test (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3) (fun _ => rfl) 27 13 33 125 (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 30000000 in
private theorem layer3seed26 :
    ∀ n < 3^13, ∃ i ≤ 40, (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)^[i] (115+125*n) % 3 = 0 :=
  tree_test (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3) (fun _ => rfl) 27 13 115 125 (by decide +kernel)

private theorem layer2seed8 :
    ∀ n < 3^14, ∃ i ≤ 41, (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)^[i] (20+25*n) % 3 = 0 :=
  combine (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3) (fun _ => rfl) 27 13 20 25 (by
    intro d hd
    interval_cases d
    · intro _; exact layer3seed8
    · intro h; exact False.elim (h (by decide))
    · intro _; exact layer3seed26)

private theorem layer1seed2 :
    ∀ n < 3^15, ∃ i ≤ 42, (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)^[i] (3+5*n) % 3 = 0 :=
  combine (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3) (fun _ => rfl) 27 14 3 5 (by
    intro d hd
    interval_cases d
    · intro h; exact False.elim (h (by decide))
    · intro _; exact layer2seed5
    · intro _; exact layer2seed8)

private theorem layer0seed0 :
    ∀ n < 3^16, ∃ i ≤ 43, (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)^[i] (0+1*n) % 3 = 0 :=
  combine (fun x : ℕ => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3) (fun _ => rfl) 27 15 0 1 (by
    intro d hd
    interval_cases d
    · intro h; exact False.elim (h (by decide))
    · intro _; exact layer1seed1
    · intro _; exact layer1seed2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 30000000 in
theorem cutoff :
    let f : ℕ → ℕ := fun x => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3
    ∀ n < 43046721, ∃ i ≤ 43, f^[i] n % 3 = 0 := by
  intro f n hn
  simpa only [one_mul,zero_add] using layer0seed0 n hn

private theorem lasts (f : ℕ → ℕ)
    (hf : ∀ x, f x = if x%3 = 1 then 5*(x/3) else 5*(x/3)+3)
    (L y : ℕ)
    (h : Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
      (fun _ c z => decide (z%3 ≠ 0) && decide (z < 1000000000000000000) &&
         c ((4*(3000000000000000002*z/3)+1)%4000000000000000001)) L y = true) :
    ∀ i < L, f^[i] y % 3 ≠ 0 := by
  induction L generalizing y with
  | zero => simp
  | succ L ih =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have e := fast_step f hf y h.1.1 h.1.2
    intro i hi
    cases i with
    | zero => exact h.1.1
    | succ j =>
      rw [Function.iterate_succ_apply,← e]
      exact ih _ h.2 j (by omega)

theorem sharp :
    let f : ℕ → ℕ := fun x => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3
    ∀ i < 43, f^[i] 30242807 % 3 ≠ 0 :=
  lasts _ (fun _ => rfl) 43 30242807 (by decide +kernel)

/-- The backward residues in the real problem recover two more
non-stopping steps before the first label. -/
theorem preimage {y : ℕ} (hy : y ≤ 119574220)
    (hs : y%25 ∈ ({8,13,15,20} : Finset ℕ)) :
    let f : ℕ → ℕ := fun x => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3
    ∃ x < 43046721, x%3 ≠ 0 ∧ f x%3 ≠ 0 ∧ f (f x) = y := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  dsimp only
  rcases hs with h|h|h|h
  · refine ⟨(9*y+28)/25,?_⟩
    split_ifs <;> omega
  · refine ⟨(9*y+8)/25,?_⟩
    split_ifs <;> omega
  · refine ⟨(9*y+40)/25,?_⟩
    split_ifs <;> omega
  · refine ⟨(9*y+20)/25,?_⟩
    split_ifs <;> omega

/- Finite version of the recovery argument in R1.H2.R2.H2.R1
by @Zihanbubu. Each pair of constrained labels recovers two steps. -/
theorem bounded_escape (b : ℝ) (bound : b ≤ 119574218) (r : ℕ) :
    ∃ j ≤ 21, ∀ y : ℕ, y%4 = r →
      y%25 ∈ ({8,13,15,20} : Finset ℕ) →
      ¬ (b*(25/9:ℝ)^j+1/2 ≤ y ∧ (y:ℝ) ≤ b*(25/9:ℝ)^j+5/2) := by
  let f := fun n : ℕ => if n%3 = 1 then 5*(n/3) else 5*(n/3)+3
  by_contra! h
  choose! z hz using h
  have lift (i : ℕ) (hi : i ≤ 20) :
      z i % 3 ≠ 0 ∧ f (z i) % 3 ≠ 0 ∧ f (f (z i)) = z (i+1) := by
    obtain ⟨h0,_,l,u⟩ := hz i (by omega)
    obtain ⟨h1,hr,l',u'⟩ := hz (i+1) (by omega)
    rw [pow_succ] at l' u'
    have hi : 25*z i ≤ 9*z (i+1) + 58 := by
      have e : 25*(z i:ℝ) ≤ 9*(z (i+1):ℝ)+58 := by linarith only [u,l']
      exact_mod_cast e
    have lo : 9*z (i+1) ≤ 25*z i + 10 := by
      have e : 9*(z (i+1):ℝ) ≤ 25*(z i:ℝ)+10 := by linarith only [l,u']
      exact_mod_cast e
    clear l u l' u'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    have dd : 25*z i = 9*z (i+1)+8 ∨ 25*z i = 9*z (i+1)+20 ∨
        25*z i = 9*z (i+1)+28 ∨ 25*z i = 9*z (i+1)+40 := by omega
    clear hr hi lo h0 h1
    unfold f
    split_ifs <;> omega
  have step (i : ℕ) (hi : i ≤ 20) : f^[2*i] (z 0) = z i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show 2*(i+1) = 2+2*i by omega, Function.iterate_add_apply, ih (by omega)]
      exact (lift i (by omega)).2.2
  have hsmall : z 0 ≤ 119574220 := by
    have u := (hz 0 (by omega)).2.2.2
    rw [pow_zero,mul_one] at u
    have l : (z 0 : ℝ) < 119574221 := by linarith
    have l' : z 0 < 119574221 := by exact_mod_cast l
    omega
  obtain ⟨x,hx,h0,h1,he⟩ := preimage hsmall (hz 0 (by omega)).2.1
  obtain ⟨t,ht,hm⟩ := cutoff x hx
  change f^[t] x % 3 = 0 at hm
  change f (f x) = z 0 at he
  have lo : 2 ≤ t := by
    by_contra! h'
    rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
    · exact h0 hm
    · exact h1 hm
  obtain ⟨j,hj,hbad⟩ : ∃ j ≤ 41, f^[j] (z 0) % 3 = 0 := by
    refine ⟨t-2,by omega,?_⟩
    rw [← he,show f (f x) = f^[2] x by rfl,← Function.iterate_add_apply,
      Nat.sub_add_cancel lo]
    exact hm
  have hj' : j/2 ≤ 20 := by omega
  by_cases e : j%2 = 0
  · rw [show j = 2*(j/2) by omega,step _ hj'] at hbad
    exact (lift _ hj').1 hbad
  · rw [show j = 2*(j/2)+1 by omega,Function.iterate_succ_apply',step _ hj'] at hbad
    exact (lift _ hj').2.1 hbad

set_option maxHeartbeats 3000000 in
/- Index 21 cannot be improved on this range, even for residue 3. -/
theorem sharp_escape :
    ∃ b : ℝ, 1 ≤ b ∧ b ≤ 119574218 ∧
    ∀ j : ℕ, j < 21 → ∃ y : ℕ, y%4 = 3 ∧ y%25 ∈ ({8,13,15,20} : Finset ℕ) ∧
      b*(25/9:ℝ)^j+1/2 ≤ y ∧ (y:ℝ) ≤ b*(25/9:ℝ)^j+5/2 := by
  refine ⟨764046429487542809381343013773309882 / 9094947017729282379150390625,
    by norm_num,by norm_num,?_⟩
  intro j hj
  interval_cases j
  · exact ⟨84007795,by decide,by decide,by norm_num,by norm_num⟩
  · exact ⟨233354983,by decide,by decide,by norm_num,by norm_num⟩
  · exact ⟨648208283,by decide,by decide,by norm_num,by norm_num⟩
  · exact ⟨1800578563,by decide,by decide,by norm_num,by norm_num⟩
  · exact ⟨5001607115,by decide,by decide,by norm_num,by norm_num⟩
  · exact ⟨13893353095,by decide,by decide,by norm_num,by norm_num⟩
  · exact ⟨38592647483,by decide,by decide,by norm_num,by norm_num⟩
  · exact ⟨107201798563,by decide,by decide,by norm_num,by norm_num⟩
  · exact ⟨297782773783,by decide,by decide,by norm_num,by norm_num⟩
  · exact ⟨827174371615,by decide,by decide,by norm_num,by norm_num⟩
  · exact ⟨2297706587815,by decide,by decide,by norm_num,by norm_num⟩
  · exact ⟨6382518299483,by decide,by decide,by norm_num,by norm_num⟩
  · exact ⟨17729217498563,by decide,by decide,by norm_num,by norm_num⟩
  · exact ⟨49247826384895,by decide,by decide,by norm_num,by norm_num⟩
  · exact ⟨136799517735815,by decide,by decide,by norm_num,by norm_num⟩
  · exact ⟨379998660377263,by decide,by decide,by norm_num,by norm_num⟩
  · exact ⟨1055551834381283,by decide,by decide,by norm_num,by norm_num⟩
  · exact ⟨2932088428836895,by decide,by decide,by norm_num,by norm_num⟩
  · exact ⟨8144690080102483,by decide,by decide,by norm_num,by norm_num⟩
  · exact ⟨22624139111395783,by decide,by decide,by norm_num,by norm_num⟩
  · exact ⟨62844830864988283,by decide,by decide,by norm_num,by norm_num⟩

/-- Bound the intersection of the two length-k tests in an interval of
length 5^k by a constant times the independent-density prediction (4/3)^k. -/
def H1 : Prop :=
  let f : ℕ → ℕ := fun x => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3
  let g : ℕ → ℕ := fun y => 3*(y/5)+(if y%5 = 0 then 1 else 2)
  ∃ C : ℕ, ∀ k : ℕ, 3^k * ((range (5^k)).filter (fun y => ∀ i < k,
      (g^[i] y % 5 = 0 ∨ g^[i] y % 5 = 3) ∧ f^[i] y % 3 ≠ 0)).card ≤ C*4^k

/-- At arbitrarily large scales, at least a quarter of the remaining
seeds stop at each test in the third block while at least k remain. -/
def H2 : Prop :=
  let f : ℕ → ℕ := fun x => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3
  let A := fun k t : ℕ =>
    ((range (3^k)).filter (fun n => ∀ i < t, f^[i] n % 3 ≠ 0)).card
  ∀ B : ℕ, ∃ k > B, ∀ i < k, k ≤ A k (2*k+i) →
    4*A k (2*k+i+1) ≤ 3*A k (2*k+i)

theorem contract (A : ℕ → ℕ) (k : ℕ)
    (large : ∀ t, k ≤ A t)
    (loss : ∀ i < k, k ≤ A (2*k+i) → 4*A (2*k+i+1) ≤ 3*A (2*k+i)) :
    k*4^k ≤ 3^k*A (2*k) := by
  have bound (i : ℕ) (hi : i ≤ k) : 4^i*A (2*k+i) ≤ 3^i*A (2*k) := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        _ = 4^i*(4*A (2*k+i+1)) := by rw [pow_succ,mul_assoc,← Nat.add_assoc (2*k)]
        _ ≤ 4^i*(3*A (2*k+i)) :=
          Nat.mul_le_mul_left _ (loss i hi (large _))
        _ = 3*(4^i*A (2*k+i)) := by ring
        _ ≤ 3*(3^i*A (2*k)) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = 3^(i+1)*A (2*k) := by ring
  rw [mul_comm k]
  exact (Nat.mul_le_mul_left _ (large _)).trans (bound k le_rfl)

theorem main : H1 → H2 → OMA.R_oeis_a064537_R1_H2_R2_H2_R1.H2 := by
  rintro ⟨C,hC⟩ loss
  by_contra bad
  obtain ⟨x,hx⟩ := OMA.R_oeis_a064537_R1_H2_R2_H2_R1.recover bad
  let f : ℕ → ℕ := fun x => if x%3 = 1 then 5*(x/3) else 5*(x/3)+3
  let g : ℕ → ℕ := fun y => 3*(y/5)+(if y%5 = 0 then 1 else 2)
  obtain ⟨k,hk,hs⟩ := loss (C+2*x)
  have lower := contract _ k (many f (fun _ => rfl) x hx k · (by omega)) hs
  have upper := Nat.mul_le_mul_left (3^k) (two_blocks f g (fun _ => rfl) (fun _ => rfl) k)
  have bound : k*4^k ≤ C*4^k := lower.trans (upper.trans (hC k))
  exact (Nat.mul_lt_mul_of_pos_right (by omega : C < k) (by positivity : 0 < 4^k)).not_ge bound

end OMA.R_oeis_a064537_R1_H2_R2_H2_R1_H2_R1
