import OMAStatements.S_oeis_a040976
import Mathlib

-- Credit: @kumagi
-- Source: https://oeis.org/A040976
-- A finite Fourier comparison for twin primes, with triangular weights.

namespace OMA.R_oeis_a040976_R2

open Finset ZMod
open scoped ComplexConjugate

/-- The spectral mass for shift two measures exactly the number
of upper twins. The period is chosen to exclude cyclic wraparound. -/
def H1 : Prop := ∀ N : ℕ,
    let P := Nat.primesLE N
    let S := fun j : ZMod (4*N+1) => ∑ p ∈ P, stdAddChar ((p : ZMod (4*N+1))*j)
    (∑ j : ZMod (4*N+1), Complex.normSq (S j) * (stdAddChar (2*j)).re) =
      ((4*N+1 : ℕ) : ℝ) * ((P.filter fun p => (p-2).Prime).card : ℝ)

/-- Open comparison with a triangular average over short even shifts.
Subtracting H removes the diagonal of the squared geometric sum. -/
def H2 : Prop := ∀ B : ℕ, ∃ N : ℕ, B < N ∧
    let H := 10*N / N.primeCounting + 1
    let P := Nat.primesLE N
    let S := fun j : ZMod (4*N+1) => ∑ p ∈ P, stdAddChar ((p : ZMod (4*N+1))*j)
    let D := fun j : ZMod (4*N+1) => ∑ h ∈ range H, stdAddChar (2*(h : ZMod (4*N+1))*j)
    (∑ j : ZMod (4*N+1), Complex.normSq (S j) * (Complex.normSq (D j) - H)) ≤
      2*(H:ℝ)^2 * ∑ j : ZMod (4*N+1), Complex.normSq (S j) * (stdAddChar (2*j)).re

lemma orthogonal {L : ℕ} [NeZero L] (p q k : ℕ) (hp : p < L) (hq : q+k < L) :
    (∑ j : ZMod L, conj (stdAddChar ((p:ZMod L)*j)) * stdAddChar ((q:ZMod L)*j) * stdAddChar ((k:ZMod L)*j)) =
      if q+k = p then (L:ℂ) else 0 := by
  have eq : ((q : ZMod L)+(k:ZMod L)-(p:ZMod L) = 0) ↔ q+k = p := by
    rw [sub_eq_zero,← Nat.cast_add,natCast_eq_natCast_iff]
    exact ⟨fun e => e.eq_of_lt_of_lt hq hp,fun e => e ▸ Nat.ModEq.refl _⟩
  calc
    _ = ∑ j : ZMod L, stdAddChar (j*((q:ZMod L)+(k:ZMod L)-(p:ZMod L))) := by
      apply sum_congr rfl
      intro j _
      rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
      congr 1
      ring
    _ = _ := by
      rw [AddChar.sum_mulShift _ (isPrimitive_stdAddChar L),ZMod.card]
      simp [eq]

set_option maxHeartbeats 650000 in
lemma correlation {L : ℕ} [NeZero L] (P : Finset ℕ) (k : ℕ)
    (bound : ∀ p ∈ P, p+k < L) :
    let S := fun j : ZMod L => ∑ p ∈ P, stdAddChar ((p:ZMod L)*j)
    (∑ j : ZMod L, Complex.normSq (S j) * (stdAddChar ((k:ZMod L)*j)).re) =
      (L:ℝ) * ((P.filter fun q => q+k ∈ P).card : ℝ) := by
  intro S
  have h : (∑ j : ZMod L, conj (S j) * S j * stdAddChar ((k:ZMod L)*j)) =
      (L:ℂ) * ((P.filter fun q => q+k ∈ P).card : ℂ) := by
    unfold S
    simp only [map_sum,sum_mul]
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    calc
      _ = ∑ p ∈ P, ∑ q ∈ P, if q+k = p then (L:ℂ) else 0 := by
        apply sum_congr rfl
        intro p hp
        rw [sum_comm]
        apply sum_congr rfl
        intro q hq
        exact orthogonal p q k (by have := bound p hp; omega) (bound q hq)
      _ = _ := by
        rw [sum_comm]
        simp [← sum_filter,mul_comm]
  apply_fun Complex.re at h
  simpa only [Complex.re_sum,mul_comm (conj _),Complex.mul_conj,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero] using h

lemma translate (N : ℕ) :
    ((Nat.primesLE N).filter fun q => q+2 ∈ Nat.primesLE N).card =
    ((Nat.primesLE N).filter fun p => (p-2).Prime).card := by
  apply card_bij (fun q _ => q+2)
  · intro q h
    obtain ⟨hq,he⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨he,by simpa using (Nat.mem_primesLE.mp hq).2⟩
  · intro q _ r _ e
    omega
  intro p hp
  obtain ⟨h,pr⟩ := mem_filter.mp hp
  obtain ⟨le,hp⟩ := Nat.mem_primesLE.mp h
  have := hp.two_le
  exact ⟨p-2,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,pr⟩,
    by rwa [Nat.sub_add_cancel (by omega)]⟩,by omega⟩

theorem exactCount : H1 := by
  intro N
  have h := correlation (L := 4*N+1) (Nat.primesLE N) 2 (by
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    have := pr.two_le
    omega)
  simpa only [Nat.cast_ofNat,translate] using h

theorem mass (N : ℕ) :
    let S := fun j : ZMod (4*N+1) => ∑ p ∈ Nat.primesLE N, stdAddChar ((p:ZMod (4*N+1))*j)
    (∑ j : ZMod (4*N+1), Complex.normSq (S j)) =
      ((4*N+1:ℕ):ℝ) * (N.primeCounting:ℝ) := by
  have h := correlation (L := 4*N+1) (Nat.primesLE N) 0 (by
    intro p hp
    have := (Nat.mem_primesLE.mp hp).1
    omega)
  simpa [Nat.primesLE_card_eq_primeCounting] using h

/-- The zero frequency alone pays for the entire diagonal and still
leaves at least half its energy. No prime distribution estimate enters. -/
theorem triangularLower (N H : ℕ) (hn : 0 < N) (many : 10*N ≤ H*N.primeCounting) :
    let S := fun j : ZMod (4*N+1) => ∑ p ∈ Nat.primesLE N, stdAddChar ((p:ZMod (4*N+1))*j)
    let D := fun j : ZMod (4*N+1) => ∑ h ∈ range H, stdAddChar (2*(h : ZMod (4*N+1))*j)
    (H:ℝ)^2 * (N.primeCounting:ℝ)^2 ≤
      2 * ∑ j : ZMod (4*N+1), Complex.normSq (S j) * (Complex.normSq (D j) - H) := by
  intro S D
  have m : (∑ j, Complex.normSq (S j)) = ((4*N+1:ℕ):ℝ) * N.primeCounting := mass N
  have s0 : S 0 = (N.primeCounting:ℂ) := by simp [S,Nat.primesLE_card_eq_primeCounting]
  have d0 : D 0 = (H:ℂ) := by simp [D]
  have main := single_le_sum (s := univ) (f := fun j => Complex.normSq (S j) * Complex.normSq (D j))
    (fun i _ => mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (mem_univ 0)
  rw [s0,d0,Complex.normSq_natCast,Complex.normSq_natCast] at main
  simp only [mul_sub,sum_sub_distrib,← sum_mul,m]
  have d : (2:ℝ) * ((4*N+1:ℕ):ℝ) ≤ (H:ℝ)*N.primeCounting := by
    exact_mod_cast (show 2*(4*N+1) ≤ H*N.primeCounting by omega)
  have b := mul_le_mul_of_nonneg_right d (show (0:ℝ) ≤ (H:ℝ)*N.primeCounting by positivity)
  linarith only [b,main]

lemma admissible {N : ℕ} (hn : 31 ≤ N) :
    let H := 10*N / N.primeCounting + 1
    0 < H ∧ H ≤ N ∧ 10*N ≤ H*N.primeCounting := by
  have m : 11 ≤ N.primeCounting := (show 11 ≤ Nat.primeCounting 31 by decide).trans
    (Nat.monotone_primeCounting hn)
  have pos : 0 < N.primeCounting := by omega
  refine ⟨Nat.succ_pos _,?_,?_⟩
  · apply Nat.succ_le_of_lt
    rw [Nat.div_lt_iff_lt_mul pos]
    nlinarith
  rw [add_mul,one_mul,mul_comm _ N.primeCounting]
  have := Nat.mod_add_div (10*N) N.primeCounting
  have := Nat.mod_lt (10*N) pos
  omega

theorem consequence (a : H1) (h : H2) (B : ℕ) :
    ∃ N : ℕ, B < N ∧ N.primeCounting^2 ≤
      20*N*((Nat.primesLE N).filter fun p => (p-2).Prime).card := by
  obtain ⟨N,hn,comp⟩ := h (B+31)
  let H := 10*N / N.primeCounting + 1
  obtain ⟨hh,_,many⟩ := admissible (by omega : 31 ≤ N)
  have low := triangularLower N H (by omega) many
  have eq := a N
  dsimp only at eq low comp
  rw [eq] at comp
  let T := ((Nat.primesLE N).filter fun p => (p-2).Prime).card
  have bound : (H:ℝ)^2 * (N.primeCounting:ℝ)^2 ≤
      (H:ℝ)^2 * (4*((4*N+1:ℕ):ℝ)*T) := by
    unfold T H
    linarith only [low,comp]
  have b := (mul_le_mul_iff_right₀ (show (0:ℝ) < (H:ℝ)^2 by positivity)).mp bound
  have bn : N.primeCounting^2 ≤ 4*(4*N+1)*T := by exact_mod_cast b
  exact ⟨N,by omega,bn.trans (Nat.mul_le_mul_right T (by omega))⟩

-- Power estimate adapted from my PR #425583 on A232442.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/425583
/-- A direct Chebyshev estimate at a power, using log x ≤ 2√x.
One extra power of the base suffices to go from rank to prime. -/
lemma primeAtPower (x d : ℕ) (hx : (4*(d+3))^2 ≤ x) :
    x^d ≤ Nat.primeCounting (x^(d+1)) := by
  have hx' : (4*((d:ℝ)+3))^2 ≤ x := by exact_mod_cast hx
  have h2 : (2:ℝ) ≤ x := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have pos : (0:ℝ) < x := by linarith
  have l : Real.log x ≤ 2*Real.sqrt x := by
    have a := Real.log_sqrt pos.le
    have b := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr pos)
    linarith
  have c : 4*((d:ℝ)+3) ≤ Real.sqrt x := (Real.le_sqrt (by positivity) pos.le).mpr hx'
  have b : ((d:ℝ)+3)*Real.log x ≤ (x:ℝ)*Real.log 2 := by
    have u := mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ d+3 by positivity)
    have v := mul_le_mul_of_nonneg_right c (Real.sqrt_nonneg (x:ℝ))
    have w := mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) pos.le
    nlinarith [Real.sq_sqrt pos.le]
  have g : (1:ℝ) < (x:ℝ)^(d+1) := one_lt_pow₀ (by linarith) (by omega)
  have z : Real.log ((x:ℝ)^(d+1)+1) ≤ ((d:ℝ)+2)*Real.log x := by
    have z' : (x:ℝ)^(d+1)+1 ≤ (x:ℝ)^(d+2) := by
      rw [pow_succ _ (d+1)]
      nlinarith
    simpa [Real.log_pow] using Real.log_le_log (by positivity) z'
  have q := Chebyshev.pi_ge (x^(d+1))
  rw [Nat.cast_pow] at q
  suffices (x:ℝ)^d ≤ (Nat.primeCounting (x^(d+1)) : ℝ) by exact_mod_cast this
  apply le_trans _ q
  rw [le_div_iff₀ (Real.log_pos g),Real.log_pow,Nat.cast_add,Nat.cast_one,pow_succ]
  rw [pow_succ] at z
  have w := mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ (x:ℝ)^d by positivity)
  have f : (d:ℝ)+2 ≤ 2*(x:ℝ)^d := by
    cases d with
    | zero => simp
    | succ j =>
      have : (x:ℝ) ≤ (x:ℝ)^(j+1) := le_self_pow₀ (by linarith) (by omega)
      push_cast at *
      nlinarith
  have i := mul_le_mul_of_nonneg_right f (Real.log_nonneg (by linarith : (1:ℝ) ≤ x))
  linarith
lemma cubeRoot (x : ℕ) : ∃ y : ℕ, y^3 ≤ x ∧ x < (y+1)^3 := by
  have h : ∃ j : ℕ, x < j^3 := ⟨x+1,lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow (by decide))⟩
  have spec := Nat.find_spec h
  have nz : Nat.find h ≠ 0 := by
    intro e
    rw [e] at spec
    simp at spec
  refine ⟨Nat.find h - 1,?_,by rwa [Nat.sub_add_cancel (by omega)]⟩
  by_contra! w
  have := Nat.find_min' h w
  omega


/-- The square of the prime count dominates any constant times N.
Using a cube root makes a weak form of Chebyshev sufficient. -/
theorem manyPrimes (B N : ℕ) (h : (400+8*B)^3 < N) :
    B*N < N.primeCounting^2 := by
  obtain ⟨x,lo,hi⟩ := cubeRoot N
  have large : 400+8*B ≤ x := by
    by_contra! small
    exact (h.trans hi).not_ge (Nat.pow_le_pow_left small 3)
  have gt : 1 ≤ x := by omega
  have cnt : x^2 ≤ N.primeCounting :=
    (primeAtPower x 2 (by norm_num; omega)).trans (Nat.monotone_primeCounting lo)
  calc
    B*N ≤ B*(x+1)^3 := Nat.mul_le_mul_left _ hi.le
    _ ≤ B*(2*x)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 8*B*x^3 := by ring
    _ < x*x^3 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = (x^2)^2 := by ring
    _ ≤ N.primeCounting^2 := Nat.pow_le_pow_left cnt _

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a040976.main := by
  intro a h
  refine Set.infinite_iff_exists_gt.mpr ?_
  intro k
  let B := Nat.nth Nat.Prime k + 1
  obtain ⟨N,hN,large⟩ := consequence a h ((400+8*(20*B))^3)
  have big := manyPrimes (20*B) N hN
  let T := (Nat.primesLE N).filter fun p => (p-2).Prime
  have gt : B < T.card := by
    by_contra! small
    have cmp := Nat.mul_le_mul_left (20*N) small
    exact big.not_ge (large.trans (cmp.trans (by exact le_of_eq (by ring))))
  have ex : ∃ p ∈ T, Nat.nth Nat.Prime k < p := by
    by_contra! bounded
    have sub : T ⊆ range B := fun p hp => mem_range.mpr (Nat.lt_succ_of_le (bounded p hp))
    exact gt.not_ge ((card_le_card sub).trans (card_range B).le)
  obtain ⟨p,hp,lt⟩ := ex
  obtain ⟨pmem,pr⟩ := mem_filter.mp hp
  have e := Nat.nth_count (Nat.mem_primesLE.mp pmem).2
  refine ⟨Nat.count Nat.Prime p,?_,?_⟩
  · change (Nat.nth Nat.Prime (Nat.count Nat.Prime p)-2).Prime
    rwa [e]
  by_contra! small
  have le := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone small
  rw [e] at le
  exact lt.not_ge le

/-- Taking the real part makes both orientations of the lag identical. -/
lemma kernel {L : ℕ} [NeZero L] (j : ZMod L) (H : ℕ) :
    Complex.normSq (∑ h ∈ range H, stdAddChar (2*(h:ZMod L)*j)) =
    ∑ h ∈ range H, ∑ k ∈ range H, (stdAddChar (((2*Nat.dist h k:ℕ):ZMod L)*j)).re := by
  let f := fun h : ℕ => stdAddChar (2*(h:ZMod L)*j)
  have term (a b : ℕ) (le : b ≤ a) :
      f a * conj (f b) = stdAddChar (((2*Nat.dist a b:ℕ):ZMod L)*j) := by
    unfold f
    rw [← AddChar.map_neg_eq_conj,← AddChar.map_add_eq_mul,Nat.dist_eq_sub_of_le_right le,
      Nat.cast_mul,Nat.cast_sub le,Nat.cast_ofNat]
    congr 1
    ring
  have eq : ((∑ h ∈ range H, f h) * conj (∑ h ∈ range H, f h)).re =
      Complex.normSq (∑ h ∈ range H, f h) := by rw [Complex.mul_conj,Complex.ofReal_re]
  change Complex.normSq (∑ h ∈ range H, f h) = _
  rw [← eq,map_sum,sum_mul,Complex.re_sum]
  apply sum_congr rfl
  intro h _
  rw [mul_sum,Complex.re_sum]
  apply sum_congr rfl
  intro k _
  rcases le_total k h with le|le
  · rw [term h k le]
  rw [Nat.dist_comm,← term k h le]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

/-- Exact triangular identity. The distance d is represented by
2(H-d) ordered off-diagonal pairs and contributes the gap 2d. -/
theorem evenLags (N H : ℕ) (le : H ≤ N) :
    let S := fun j : ZMod (4*N+1) => ∑ p ∈ Nat.primesLE N, stdAddChar ((p:ZMod (4*N+1))*j)
    let D := fun j : ZMod (4*N+1) => ∑ h ∈ range H, stdAddChar (2*(h : ZMod (4*N+1))*j)
    (∑ j : ZMod (4*N+1), Complex.normSq (S j) * (Complex.normSq (D j) - H)) =
      ((4*N+1:ℕ):ℝ) * ∑ h ∈ range H, ∑ k ∈ range H,
        if h = k then 0 else
        (((Nat.primesLE N).filter fun q => q+2*Nat.dist h k ∈ Nat.primesLE N).card : ℝ) := by
  intro S D
  have diag (h : ℕ) (hh : h ∈ range H) :
      (∑ k ∈ range H, if h = k then (1:ℝ) else 0) = 1 := by simp [hh]
  have d : (∑ h ∈ range H, ∑ k ∈ range H, if h = k then (1:ℝ) else 0) = H := by
    rw [sum_congr rfl diag]
    simp
  have e (j : ZMod (4*N+1)) : Complex.normSq (D j) - H =
      ∑ h ∈ range H, ∑ k ∈ range H, if h = k then 0 else
      (stdAddChar (((2*Nat.dist h k:ℕ):ZMod (4*N+1))*j)).re := by
    unfold D
    rw [kernel,← d,← sum_sub_distrib]
    apply sum_congr rfl
    intro h _
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    by_cases u : h=k
    · subst k; simp
    simp [u]
  simp only [e,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro h hh
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  by_cases u : h=k
  · simp [u]
  simp only [if_neg u]
  apply correlation
  intro q hq
  have := (Nat.mem_primesLE.mp hq).1
  rw [mem_range] at hh hk
  unfold Nat.dist
  omega

/-- Unconditionally some short even gap recurs at least this often.
The open comparison in H2 asks to control the specific shift two. -/
theorem frequentGap {N : ℕ} (hn : 31 ≤ N) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 10*N / N.primeCounting ∧
      N.primeCounting^2 ≤ 10*N*((Nat.primesLE N).filter fun q =>
        q+2*d ∈ Nat.primesLE N).card := by
  let H := 10*N / N.primeCounting + 1
  let M := N.primeCounting
  have m : 0 < M := lt_of_lt_of_le (by decide : 0 < Nat.primeCounting 31)
    (Nat.monotone_primeCounting hn)
  obtain ⟨hh,le,many⟩ := admissible hn
  have low := triangularLower N H (by omega) many
  have eq := evenLags N H le
  dsimp only at eq low
  rw [eq] at low
  let f := fun h k : ℕ => if h = k then 0 else
    ((Nat.primesLE N).filter fun q => q+2*Nat.dist h k ∈ Nat.primesLE N).card
  have l : H^2*M^2 ≤ 2*((4*N+1) * ∑ h ∈ range H, ∑ k ∈ range H, f h k) := by
    unfold M f
    exact_mod_cast low
  by_contra! bad
  have each (h : ℕ) (ah : h ∈ range H) (k : ℕ) (ak : k ∈ range H) :
      10*N*f h k < M^2 := by
    by_cases e : h=k
    · simp [f,e,pow_pos m]
    have d : 0 < Nat.dist h k := by unfold Nat.dist; omega
    rw [mem_range] at ah ak
    have u : Nat.dist h k ≤ 10*N/N.primeCounting := by
      unfold Nat.dist
      unfold H at ah ak
      omega
    simpa only [f,if_neg e] using bad _ d u
  have non : (range H).Nonempty := nonempty_range_iff.mpr (by omega)
  have upper : 10*N*(∑ h ∈ range H, ∑ k ∈ range H, f h k) < H^2*M^2 := by
    simp only [mul_sum]
    calc
      _ < ∑ _h ∈ range H, ∑ _k ∈ range H, M^2 :=
        sum_lt_sum_of_nonempty non fun h ah => sum_lt_sum_of_nonempty non (each h ah)
      _ = _ := by simp; ring
  have cmp := Nat.mul_le_mul_right (∑ h ∈ range H, ∑ k ∈ range H, f h k)
    (show 2*(4*N+1) ≤ 10*N by omega)
  rw [mul_assoc] at cmp
  omega

end OMA.R_oeis_a040976_R2

