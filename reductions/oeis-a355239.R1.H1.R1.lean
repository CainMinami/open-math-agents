import OMAReductions.R_oeis_a355239_R1

/-!
# An exclusion by the minimum of a first near-return
Credit: @ilpoli
Source: https://github.com/lefttosolve2/open-math-agents/pull/230532
Source: https://github.com/lefttosolve2/open-math-agents/pull/230482

For a fixed minimum m, the return endpoint must occur on the orbit of m
before it drops below m. In turn each of the two neighboring candidate
starts need only be followed until it drops below m or reaches a neighbor.
The minimum includes both the start and the endpoint. Exhausting either
fuel budget rejects the certificate.

The affine inequalities are from the proof of A355239.R1.H2. For each
odd count a, one comparison on either side of floor(log2(3^a)) suffices
to exclude all even counts. The remaining cases are split by direction.
-/

namespace OMA.R_oeis_a355239_R1_H1_R1
open OMA.S_oeis_a355239

def H1 : Prop :=
  ∀ k t : ℕ, 791 ≤ t → (∀ i ≤ t, 27649 < f^[i] k) →
    f^[t] k = k-1 → ¬ Good k t

def H2 : Prop :=
  ∀ k t : ℕ, 791 ≤ t → (∀ i ≤ t, 27649 < f^[i] k) →
    f^[t] k = k+1 → ¬ Good k t

/-- Two affine bounds for a segment that stays at or above M.
The correction in the upper bound accumulates only at odd inputs. -/
theorem segment (s M L : ℕ) (hmin : ∀ i < L, M ≤ f^[i] s) :
    ∃ a e : ℕ, a + e = L ∧
      (3:ℤ)^a * s ≤ 2^e * (f^[L] s : ℤ) ∧
      2^e * (f^[L] s : ℤ) * (3*(M:ℤ)-a) ≤ 3*M * 3^a * (s:ℤ) := by
  induction L with
  | zero => exact ⟨0, 0, rfl, by simp, by simp; ring_nf; rfl⟩
  | succ L ih =>
    obtain ⟨a,e,hlen,lo,hi⟩ := ih (fun i h => hmin i (by omega))
    let z := f^[L] s
    change (3:ℤ)^a*s ≤ 2^e*(z:ℤ) at lo
    change (2:ℤ)^e*z*(3*M-a) ≤ 3*M*3^a*(s:ℤ) at hi
    have hz : (M:ℤ) ≤ z := by exact_mod_cast hmin L (by omega)
    rw [Function.iterate_succ_apply']
    change ∃ a e : ℕ, a+e=L+1 ∧ _ ≤ _ * (f z : ℤ) ∧ _ * (f z : ℤ) * _ ≤ _
    by_cases parity : z%2 = 0
    · have hstep : (2:ℤ) * (f z : ℤ) = z := by
        exact_mod_cast (show 2*f z = z by simp [f,show z%2 ≠ 1 by omega]; omega)
      refine ⟨a,e+1,by omega,?_,?_⟩
      · rwa [pow_succ, mul_assoc, hstep]
      · rwa [pow_succ, mul_assoc ((2:ℤ)^e) 2, hstep]
    · have hstep : (f z : ℤ) = 3*z+1 := by simp [f,show z%2 = 1 by omega]
      refine ⟨a+1,e,by omega,?_,?_⟩
      · rw [hstep, pow_succ]
        nlinarith [show 0 ≤ (2:ℤ)^e by positivity]
      · rw [hstep,pow_succ, Nat.cast_add, Nat.cast_one]
        have hr : (3*(z:ℤ)+1)*(3*M-(a+1)) ≤ 3*(z:ℤ)*(3*M-a) := by
          nlinarith [show (0:ℤ) ≤ a by positivity]
        have hh := mul_le_mul_of_nonneg_left hr (show 0 ≤ (2:ℤ)^e by positivity)
        linarith only [show (2:ℤ)^e*(3*z+1)*(3*M-(a+1)) ≤
            3*((2:ℤ)^e*z*(3*M-a)) by linear_combination hh, hi]

/-- At a near-return the two powers must lie within an explicit interval. -/
theorem powers {s M L : ℕ} (hL : 0 < L)
    (hmin : ∀ i < L, M ≤ f^[i] s)
    (near : (f^[L] s : ℤ) = s-1 ∨ (f^[L] s : ℤ) = s+1)
    (hs : 0 < s) :
    ∃ a e : ℕ, a+e=L ∧
      (M:ℤ)*3^a ≤ (M+1)*(2:ℤ)^e ∧
      (2:ℤ)^e*(3*M-a-3) ≤ 3*M*(3:ℤ)^a := by
  obtain ⟨a,e,hlen,lo,hi⟩ := segment s M L hmin
  have hM : (M:ℤ) ≤ s := by exact_mod_cast hmin 0 hL
  let p : ℤ := 3^a
  let q : ℤ := 2^e
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  change p * s ≤ q * _ at lo
  change q * _ * _ ≤ 3*M*p*(s:ℤ) at hi
  refine ⟨a,e,hlen,?_,?_⟩
  · change (M:ℤ)*p ≤ (M+1)*q
    by_cases h : p ≤ q
    · nlinarith [mul_le_mul_of_nonneg_left h (show (0:ℤ) ≤ M by positivity)]
    · have H := mul_le_mul_of_nonneg_right hM (show 0 ≤ p-q by omega)
      rcases near with he|he <;> rw [he] at lo <;> nlinarith
  · change q*(3*M-a-3) ≤ 3*M*p
    by_contra! h
    have hpos : (0:ℤ) < s := by exact_mod_cast hs
    have H := mul_lt_mul_of_pos_right h hpos
    have hz : 0 ≤ (3*(M:ℤ)-a) := by
      by_contra! hn
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hq (show 3*(M:ℤ)-a-3 ≤ 0 by omega),
        mul_nonneg (show 0 ≤ 3*(M:ℤ) by positivity) hp]
    have haux := mul_le_mul_of_nonneg_left (show 3*(M:ℤ)-a ≤ 3*s by omega) hq
    rcases near with he|he <;> rw [he] at hi
    · nlinarith only [H,hi,haux]
    · nlinarith only [H,hi,haux,mul_nonneg hq hz]


set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem long {k t : ℕ} (hk : 4 < k) (h : Good k t)
    (hm : ∀ i ≤ t, 27649 < f^[i] k) : 791 ≤ t := by
  have adj := h.1
  unfold Hit at adj
  have ht : 0 < t := by
    by_contra! hz
    have := show t = 0 by omega
    subst t
    simp only [Function.iterate_zero, id_eq] at adj
    omega
  obtain ⟨a,e,len,lo,hi⟩ := powers (M := 27650) ht (fun i hi ↦ hm i hi.le)
    (by omega) (by omega : 0 < k)
  by_contra! short
  norm_num at lo hi
  let row (a : ℕ) :=
    let b := Nat.log2 (3^a)
    decide ((a = 0 ∨ (27651:ℤ)*2^b < 27650*3^a) ∧
      (791 ≤ a+b+1 ∨ (82950:ℤ)*3^a < 2^(b+1)*(82950-a-3)))
  have table : (List.range 791).all row = true := by decide +kernel
  have entry := List.all_eq_true.mp table a (List.mem_range.mpr (by omega))
  simp only [row, decide_eq_true_eq] at entry
  let b := Nat.log2 (3^a)
  by_cases small : e ≤ b
  · have bound := pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) small
    rcases entry.1 with zero|bad
    · simp [b,zero,show Nat.log2 1 = 0 by decide] at small
      omega
    · change (27651:ℤ)*2^b < _ at bad
      linarith only [lo, bound, bad]
  · have bound := pow_le_pow_right₀ (show (1:ℤ) ≤ 2 by decide) (by omega : b+1 ≤ e)
    have pos : (0:ℤ) ≤ 82950-a-3 := by omega
    rcases entry.2 with big|bad
    · change 791 ≤ a+b+1 at big
      omega
    · change _ < (2:ℤ)^(b+1)*(82950-a-3) at bad
      linarith only [hi, mul_le_mul_of_nonneg_right bound pos, bad]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem checked_min (P W : ℕ) :
  let probe (m k : ℕ) := Nat.rec (motive := fun _ ↦ ℕ → ℕ → Bool)
    (fun _ _ ↦ false) (fun _ next t x ↦
      if x < m then true
      else if x = k-1 ∨ x = k+1 then [3,8,13,44,75,88,101,119].contains t
      else next (t+1) (f x))
  let check (m k : ℕ) := k < 5 || probe m k P 0 k
  let walk (m : ℕ) := Nat.rec (motive := fun _ ↦ ℕ → Bool)
    (fun _ ↦ false) (fun _ next v ↦
      if v < m then true else check m (v-1) && check m (v+1) && next (f v))
  let block (b : ℕ) := (List.range 128).all (fun i ↦
    let m := 2+128*b+i
    walk m W m)
  (∀ b : Fin 216, block b.val = true) →
  ∀ k t : ℕ, 4 < k → Good k t → t ∉ ({3,8,13,44,75,88,101,119} : Set ℕ) →
    ∀ i ≤ t, 27649 < f^[i] k := by
  intro probe check walk block cert k t hk h ht
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image (Finset.range (t+1)) (fun i ↦ f^[i] k)
    ⟨0, Finset.mem_range.mpr (by omega)⟩
  let m := f^[j] k
  have lower (i : ℕ) (hi : i ≤ t) : m ≤ f^[i] k :=
    hmin i (Finset.mem_range.mpr (by omega))
  have before : j ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have adj := h.1
  unfold Hit at adj
  have pos (i : ℕ) : 0 < f^[i] k := by
    induction i with
    | zero => simpa using (show 0 < k by omega)
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have fp (x : ℕ) (hx : 0 < x) : 0 < f x := by unfold f; split <;> omega
      exact fp _ ih
  have lo : 2 ≤ m := by
    have hm : 0 < m := pos j
    rcases before.eq_or_lt with rfl|lt
    · dsimp [m] at hm ⊢
      omega
    · have ne : m ≠ 1 := (h.2 j lt).1
      omega
  intro i hi
  by_contra! bad
  have cap : m ≤ 27649 := (lower i hi).trans bad
  let b : Fin 216 := ⟨(m-2)/128, by omega⟩
  have row := List.all_eq_true.mp (cert b) ((m-2)%128) (List.mem_range.mpr (by omega))
  have eq : 2+128*b.val+(m-2)%128 = m := by dsimp [b]; omega
  have passed : walk m W m = true := by simpa only [eq] using row
  have miss (r u : ℕ) (hu : u ≤ t) : probe m k r u (f^[u] k) ≠ true := by
    induction r generalizing u with
    | zero => exact Bool.false_ne_true
    | succ r ih =>
      change (if f^[u] k < m then true
        else if f^[u] k = k-1 ∨ f^[u] k = k+1 then [3,8,13,44,75,88,101,119].contains u
        else probe m k r (u+1) (f (f^[u] k))) ≠ true
      rw [if_neg (not_lt.mpr (lower u hu))]
      rcases hu.eq_or_lt with rfl|lt
      · rw [if_pos adj]
        simpa [List.contains_iff_mem] using ht
      · have notHit := (h.2 u lt).2
        unfold Hit at notHit
        rw [if_neg notHit, ← Function.iterate_succ_apply' f u k]
        exact ih (u+1) lt
  have noCheck : check m k ≠ true := by
    simpa [check,show ¬ k < 5 by omega] using miss P 0 (Nat.zero_le _)
  have noWalk (r u : ℕ) (hu : u ≤ t) : walk m r (f^[u] k) ≠ true := by
    induction r generalizing u with
    | zero => exact Bool.false_ne_true
    | succ r ih =>
      change (if f^[u] k < m then true
        else check m (f^[u] k-1) && check m (f^[u] k+1) &&
          walk m r (f (f^[u] k))) ≠ true
      rw [if_neg (not_lt.mpr (lower u hu))]
      simp only [ne_eq, Bool.and_eq_true]
      rintro ⟨⟨left,right⟩,next⟩
      rcases hu.eq_or_lt with rfl|lt
      · rcases adj with a|a
        · rw [show f^[u] k+1 = k by omega] at right
          exact noCheck right
        · rw [show f^[u] k-1 = k by omega] at left
          exact noCheck left
      · exact ih (u+1) lt (by rwa [Function.iterate_succ_apply'])
  exact noWalk W j before passed

set_option maxHeartbeats 180000000 in
set_option maxRecDepth 8192 in
theorem high_min {k t : ℕ} (hk : 4 < k) (h : Good k t)
    (ht : t ∉ ({3,8,13,44,75,88,101,119} : Set ℕ)) :
    ∀ i ≤ t, 27649 < f^[i] k := by
  apply checked_min 512 256 _ k t hk h ht
  intro b
  fin_cases b <;> decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a355239_R1.H1 := by
  intro down up k t hk h
  by_contra ht
  have large := high_min hk h ht
  have late := long hk h large
  exact h.1.elim (fun a ↦ down k t late large a h) (fun a ↦ up k t late large a h)

end OMA.R_oeis_a355239_R1_H1_R1
