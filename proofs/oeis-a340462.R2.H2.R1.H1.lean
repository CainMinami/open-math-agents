import OMAReductions.R_oeis_a340462_R2_H2_R1
import Mathlib

/-!
Step oeis-a340462.R2.H2.R1.H1
Credit: @djinyus

With X = 5z + 1 the equation becomes (Y/5)^2 = z(5z^2 + 2z + 2), so z = a^2 and 5z^2 + 2z + 2 = b^2.
Then u = 5a^2 + 1 satisfies u^2 + 9 = 5b^2, so u = 3 U_m where 2 U_m is the Lucas number L_(6m+3).
Squares modulo 7, 23, 47, 769, 1103 exclude every m not divisible by 32. For m > 0 divisible by 32,
Cohn's method gives U_m = -2 modulo w = L_(2^t), so (5a)^2 = -35 modulo w, but the Jacobi symbol (-35/w) is -1.
-/
namespace EC

def S : ℕ → ℤ × ℤ
  | 0 => (2, 1)
  | n+1 => (9*(S n).1 + 20*(S n).2, 4*(S n).1 + 9*(S n).2)
def T : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n+1 => (9*(T n).1 + 20*(T n).2, 4*(T n).1 + 9*(T n).2)

theorem add (m : ℕ) : ∀ n, (S (m+n)).1 = (T n).1*(S m).1 + 5*(T n).2*(S m).2 ∧
    (S (m+n)).2 = (T n).2*(S m).1 + (T n).1*(S m).2
  | 0 => by simp [T]
  | n+1 => by
    obtain ⟨h1, h2⟩ := add m n
    rw [← add_assoc]
    simp only [S, T, h1, h2]
    constructor <;> ring

theorem addT (m : ℕ) : ∀ n, (T (m+n)).1 = (T n).1*(T m).1 + 5*(T n).2*(T m).2 ∧
    (T (m+n)).2 = (T n).2*(T m).1 + (T n).1*(T m).2
  | 0 => by simp [T]
  | n+1 => by
    obtain ⟨h1, h2⟩ := addT m n
    rw [← add_assoc]
    simp only [T, h1, h2]
    constructor <;> ring

theorem pell : ∀ n, (T n).1^2 - 5*(T n).2^2 = 1
  | 0 => by simp [T]
  | n+1 => by
    have h := pell n
    simp only [T]; linear_combination h

theorem refl (m n : ℕ) : (S (m+n+n)).1 + (S m).1 = 2*(T n).1*(S (m+n)).1 := by
  rw [(add (m+n) n).1, (add m n).1, (add m n).2]
  linear_combination (-(S m).1) * pell n

theorem solutions : ∀ (N : ℕ) (u b : ℤ), 0 < u → 0 < b → b < N → u^2 + 1 = 5*b^2 → ∃ m, u = (S m).1 ∧ b = (S m).2
  | 0 => fun u b _ h2 h3 _ => by simp at h3; omega
  | N+1 => fun u b h1 h2 h3 h => by
    push_cast at h3
    by_cases hb : b < 5
    · have hu : u < 12 := by nlinarith
      interval_cases b <;> interval_cases u <;> first | omega | exact ⟨0, rfl, rfl⟩
    · push Not at hb
      have p1 : 0 < 9*u - 20*b := by nlinarith
      have p2 : 0 < 9*b - 4*u := by nlinarith
      have p3 : 9*b - 4*u < b := by nlinarith
      obtain ⟨m, m1, m2⟩ := solutions N (9*u-20*b) (9*b-4*u) p1 p2 (by omega) (by linear_combination h)
      refine ⟨m+1, ?_, ?_⟩
      · simp only [S]; rw [← m1, ← m2]; ring
      · simp only [S]; rw [← m1, ← m2]; ring

/-- Lucas numbers at powers of two -/
def w : ℕ → ℤ
  | 0 => 3
  | t+1 => (w t)^2 - 2

theorem w_T : ∀ t, 2*(T (2^t)).1 = (w t)^3 - 3*w t
  | 0 => by simp [T, w]
  | t+1 => by
    have h := w_T t
    have p := pell (2^t)
    rw [pow_succ, mul_two, (addT (2^t) (2^t)).1]
    simp only [w]
    linear_combination (2*(T (2^t)).1 + (w t)^3 - 3*w t) * h - 2*p

theorem w_mod : ∀ t, w (t+3) % 140 = 107 ∧ 0 < w (t+3)
  | 0 => by decide
  | t+1 => by
    obtain ⟨h1, h2⟩ := w_mod t
    have h3 : 107 ≤ w (t+3) := by omega
    refine ⟨?_, ?_⟩
    · show ((w (t+3))^2 - 2) % 140 = 107
      rw [Int.sub_emod, pow_two, Int.mul_emod, h1]; norm_num
    · show 0 < (w (t+3))^2 - 2
      nlinarith

theorem step (t m : ℕ) : w t ∣ (S (m + 2^t + 2^t)).1 + (S m).1 := by
  rw [refl, w_T]
  exact ⟨((w t)^2 - 3) * (S (m+2^t)).1, by ring⟩

theorem odd_mult (t : ℕ) : ∀ g, w t ∣ (S ((2*g+1)*(2^t+2^t))).1 + 2
  | 0 => by
    have h := step t 0
    rw [show (2*0+1)*(2^t+2^t) = 0 + 2^t + 2^t by ring]
    exact h
  | g+1 => by
    obtain ⟨c, h⟩ := odd_mult t g
    obtain ⟨c1, h1⟩ := step t ((2*g+1)*(2^t+2^t))
    obtain ⟨c2, h2⟩ := step t ((2*g+1)*(2^t+2^t) + 2^t + 2^t)
    rw [show (2*(g+1)+1)*(2^t+2^t) = (2*g+1)*(2^t+2^t) + 2^t + 2^t + 2^t + 2^t by ring]
    exact ⟨c2 - c1 + c, by linear_combination h2 - h1 + h⟩

theorem no_sq (t : ℕ) (a : ℤ) : ¬ w (t+3) ∣ (5*a)^2 + 35 := by
  intro h
  obtain ⟨h1, h2⟩ := w_mod t
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h2.le
  rw [hn] at h h1
  have hn1 : n % 140 = 107 := by omega
  have ho : Odd n := by rw [Nat.odd_iff]; omega
  have hj : jacobiSym (-35) n = -1 := by
    rw [jacobiSym.mod_right _ ho, show 4 * (-35 : ℤ).natAbs = 140 by rfl, hn1]
    norm_num
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  refine ⟨((5*a : ℤ) : ZMod n), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  push_cast at h ⊢
  linear_combination -h

def sieve (r : ℕ) (p : ℕ) : Bool := (List.range p).all fun a => (3*(S r).1 - 1 - 5*(a:ℤ)^2) % p != 0
theorem sieve_ok : ∀ r < 32, r ≠ 0 → ∃ p ∈ [7, 23, 47, 769, 1103], sieve r p = true := by decide +kernel
theorem per : ∀ p ∈ ([7, 23, 47, 769, 1103] : List ℕ), ((T 32).1 - 1) % (p:ℤ) = 0 ∧ (T 32).2 % (p:ℤ) = 0 := by decide +kernel

theorem periodic (p : ℕ) (hp : p ∈ [7, 23, 47, 769, 1103]) (r : ℕ) : ∀ q, (p:ℤ) ∣ (S (r + 32*q)).1 - (S r).1 ∧ (p:ℤ) ∣ (S (r+32*q)).2 - (S r).2
  | 0 => by simp
  | q+1 => by
    obtain ⟨⟨c1, h1⟩, ⟨c2, h2⟩⟩ := periodic p hp r q
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := (per p hp).imp Int.dvd_of_emod_eq_zero Int.dvd_of_emod_eq_zero
    rw [show r + 32*(q+1) = r + 32*q + 32 by ring, (add _ 32).1, (add _ 32).2]
    have e : (T 32).1 = 1 + p*c := by linarith
    rw [e, hd]
    constructor
    · exact ⟨c1 + c*(S (r+32*q)).1 + 5*d*(S (r+32*q)).2, by linear_combination h1⟩
    · exact ⟨c2 + d*(S (r+32*q)).1 + c*(S (r+32*q)).2, by linear_combination h2⟩

theorem key (m : ℕ) (a : ℤ) (h : 5*a^2 + 1 = 3*(S m).1) : m = 0 := by
  by_contra hm
  by_cases h32 : m % 32 = 0
  · obtain ⟨e, g, hg, hmg⟩ := Nat.exists_eq_two_pow_mul_odd hm
    obtain ⟨g', rfl⟩ := hg
    have he : 5 ≤ e := by
      by_contra hc
      have hd : 32 ∣ 2^e * (2*g'+1) := hmg ▸ Nat.dvd_of_mod_eq_zero h32
      have : Nat.Coprime (2^5) (2*g'+1) := Nat.Coprime.pow_left 5 (by simp)
      have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp (this.dvd_of_dvd_mul_right hd)
      omega
    obtain ⟨t, rfl⟩ : ∃ t, e = t + 3 + 1 := ⟨e - 4, by omega⟩
    have hd := odd_mult (t+3) g'
    rw [show (2*g'+1)*(2^(t+3)+2^(t+3)) = m by rw [hmg, pow_succ]; ring] at hd
    apply no_sq t a
    obtain ⟨c, hc⟩ := hd
    exact ⟨15*c, by linear_combination 5*h + 15*hc⟩
  · obtain ⟨p, hp, hs⟩ := sieve_ok (m % 32) (Nat.mod_lt _ (by norm_num)) h32
    have hq := (periodic p hp (m % 32) (m / 32)).1
    rw [Nat.mod_add_div] at hq
    have hp0 : (0:ℤ) < p := by simp at hp; omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg a hp0.ne')
    have hl := Int.emod_lt_of_pos a hp0
    have := List.all_eq_true.mp hs n (List.mem_range.mpr (by omega))
    simp only [bne_iff_ne, ne_eq] at this
    apply this
    apply Int.emod_eq_zero_of_dvd
    have h5 : (p:ℤ) ∣ a - n := by rw [← hn]; exact Int.dvd_self_sub_emod
    have h6 : 3*(S (m%32)).1 - 1 - 5*(n:ℤ)^2 = 5*(a+n)*(a-n) - 3*((S m).1 - (S (m%32)).1) := by linear_combination -h
    rw [h6]
    exact (h5.mul_left _).sub (hq.mul_left _)

theorem final (X Y : ℤ) (hX : 6 < X) (h20 : X % 20 = 6) : Y^2 ≠ X^3 - X^2 + 9*X - 9 := by
  intro h
  obtain ⟨z, hz⟩ : ∃ z, X = 5*z + 1 := ⟨(X-1)/5, by omega⟩
  have zo : z % 2 = 1 := by omega
  have z1 : 1 < z := by omega
  subst hz
  have h5 : (5:ℤ) ∣ Y := by
    have h5 : ((5:ℕ):ℤ) ∣ Y^2 := ⟨5*(z*(5*z^2+2*z+2)), by rw [h]; push_cast; ring⟩
    exact_mod_cast Int.Prime.dvd_pow' Nat.prime_five h5
  obtain ⟨y, rfl⟩ := h5
  have e1 : z*(5*z^2+2*z+2) = y^2 := by nlinarith
  have cop : IsCoprime z (5*z^2+2*z+2) := by
    obtain ⟨k, hk⟩ : ∃ k, z = 2*k+1 := ⟨z/2, by omega⟩
    exact ⟨1 + k*(5*z+2), -k, by rw [hk]; ring⟩
  obtain ⟨a, ha⟩ := Int.sq_of_isCoprime cop e1
  obtain ⟨b, hb⟩ := Int.sq_of_isCoprime cop.symm (by rw [mul_comm]; exact e1)
  have ha : z = a^2 := by rcases ha with ha | ha <;> nlinarith [sq_nonneg a]
  have hb : 5*z^2+2*z+2 = b^2 := by rcases hb with hb | hb <;> nlinarith [sq_nonneg b, sq_nonneg z]
  have h9 : (5*z+1)^2 + 9 = 5*b^2 := by rw [← hb]; ring
  have h3 : (3:ℤ) ∣ 5*z+1 ∧ (3:ℤ) ∣ b := by
    have : ((5*z+1)^2 + 9 - 5*b^2) % 3 = 0 := by rw [h9]; simp
    have r1 : (5*z+1) % 3 = 0 ∨ (5*z+1) % 3 = 1 ∨ (5*z+1) % 3 = 2 := by omega
    have r2 : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases r1 with r1 | r1 | r1 <;> rcases r2 with r2 | r2 | r2 <;>
      simp [pow_two, Int.sub_emod, Int.add_emod, Int.mul_emod, r1, r2] at this ⊢ <;> omega
  obtain ⟨⟨u, hu⟩, ⟨c, hc⟩⟩ := h3
  have hp : u^2 + 1 = 5*|c|^2 := by rw [sq_abs]; rw [hu, hc] at h9; linarith
  have hc0 : 0 < |c| := abs_pos.mpr (by rintro rfl; nlinarith [sq_nonneg u])
  obtain ⟨m, m1, _⟩ := solutions (|c|.toNat + 1) u |c| (by omega) hc0 (by push_cast; omega) hp
  have := key m a (by rw [← ha, hu, m1])
  subst this
  simp only [S] at m1
  omega
end EC

theorem OMA.solution : OMA.R_oeis_a340462_R2_H2_R1.H1 := EC.final
