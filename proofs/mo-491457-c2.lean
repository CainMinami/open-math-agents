import OMAStatements.S_mo_491457_c2
import Mathlib.NumberTheory.SumTwoSquares

open OMA.S_mo_491457_c2

private def g (a b : ℤ) : GaussianInt := ⟨a, b⟩

private theorem gn (z : GaussianInt) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  change z.re * z.re - (-1) * z.im * z.im = _
  ring

private theorem gstar (z : GaussianInt) : star z = g z.re (-z.im) := by
  cases z
  rfl

private theorem gprod (z : GaussianInt) : z * star z = g z.norm 0 := by
  apply Zsqrtd.ext <;> simp [gstar, g, gn, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

private theorem primary (z : GaussianInt) :
    (2 * (1 + Zsqrtd.sqrtd) : GaussianInt) ∣ z - 1 ↔
      z.im % 2 = 0 ∧ (z.re + z.im) % 4 = 1 := by
  have hmul (q : GaussianInt) :
      (2 * (1 + Zsqrtd.sqrtd) : GaussianInt) * q =
        g (2 * (q.re - q.im)) (2 * (q.re + q.im)) := by
    apply Zsqrtd.ext <;> simp [g, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
  have hsub : z - 1 = g (z.re - 1) z.im := by
    apply Zsqrtd.ext <;> simp [g]
  constructor
  · rintro ⟨q, hq⟩
    rw [hsub, hmul] at hq
    have h₁ := congrArg Zsqrtd.re hq
    have h₂ := congrArg Zsqrtd.im hq
    change z.re - 1 = 2 * (q.re - q.im) at h₁
    change z.im = 2 * (q.re + q.im) at h₂
    omega
  · rintro ⟨h₁, h₂⟩
    refine ⟨g ((z.re + z.im - 1) / 4) ((z.im - z.re + 1) / 4), ?_⟩
    rw [hsub, hmul]
    apply Zsqrtd.ext <;> change _ = 2 * _ <;> dsimp [g] <;> omega

private theorem unit_norm (z : GaussianInt) : z.norm = 1 ↔ IsUnit z :=
  Zsqrtd.norm_eq_one_iff' (by decide) z

private theorem prime_g (p : ℕ) (hp : p.Prime) (z : GaussianInt) (hz : z.norm = p) :
    Prime z := by
  apply irreducible_iff_prime.mp
  refine ⟨?_, ?_⟩
  · intro hu
    have h := (unit_norm z).mpr hu
    have hp₂ := hp.two_le
    omega
  · intro a b hab
    have hm : a.norm * b.norm = (p : ℤ) := by
      rw [← Zsqrtd.norm_mul, ← hab, hz]
    have hn : a.norm.natAbs * b.norm.natAbs = p := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hm
    have hd : a.norm.natAbs ∣ p := ⟨_, hn.symm⟩
    have ha : 0 ≤ a.norm := by rw [gn]; positivity
    have hb : 0 ≤ b.norm := by rw [gn]; positivity
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · exact Or.inl ((unit_norm a).mp (by omega))
    · have hb₁ : b.norm.natAbs = 1 := by
        rw [h] at hn
        exact Nat.eq_of_mul_eq_mul_left hp.pos (hn.trans (Nat.mul_one p).symm)
      exact Or.inr ((unit_norm b).mp (by omega))

private theorem star_selected {p : ℕ} {z : GaussianInt} (hz : z ∈ selected p) :
    star z ∈ selected p := by
  change z.norm = p ∧ _ at hz
  change (star z).norm = p ∧ _
  rw [primary] at hz ⊢
  rw [gn] at hz ⊢
  rw [gstar]
  dsimp [g]
  refine ⟨by nlinarith [hz.1], ?_⟩
  omega

private theorem selected_dvd_eq {p : ℕ} {z w : GaussianInt}
    (hz : z ∈ selected p) (hw : w ∈ selected p) (hd : z ∣ w) (hp : p.Prime) :
    w = z := by
  obtain ⟨q, hq⟩ := hd
  have hz₁ : z.norm = p := hz.1
  have hw₁ : w.norm = p := hw.1
  rw [hq, Zsqrtd.norm_mul, hz₁] at hw₁
  have hp₁ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hqn : q.norm = 1 := by
    apply mul_left_cancel₀ hp₁
    simpa using hw₁
  let d : GaussianInt := 2 * (1 + Zsqrtd.sqrtd)
  have hzd : d ∣ z - 1 := hz.2
  have hwd : d ∣ w - 1 := hw.2
  have hqd : d ∣ q - 1 := by
    have h := dvd_sub hwd (dvd_mul_of_dvd_left hzd q)
    convert h using 1
    rw [hq]
    ring
  have hqp := (primary q).mp hqd
  rw [gn] at hqn
  have hqr : q.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg q.im]
  have hqi : q.im ^ 2 ≤ 1 := by nlinarith [sq_nonneg q.re]
  have hsmall (x : ℤ) (hx : x ^ 2 ≤ 1) : -1 ≤ x ∧ x ≤ 1 := by
    constructor <;> by_contra! h
    · have hh : x ≤ -2 := by omega
      nlinarith [sq_nonneg (x + 2)]
    · have hh : 2 ≤ x := by omega
      nlinarith [sq_nonneg (x - 2)]
  have hr := hsmall q.re hqr
  have hi := hsmall q.im hqi
  have hq₁ : q = 1 := by
    apply Zsqrtd.ext
    · change q.re = 1
      omega
    · change q.im = 0
      omega
  simpa [hq₁] using hq

theorem OMA.solution : type_of% @OMA.S_mo_491457_c2.main := by
  intro p hp hp4
  have hs : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
    have hn : p % 4 ≠ 3 := by omega
    letI : Fact p.Prime := ⟨hp⟩
    exact Nat.Prime.sq_add_sq hn
  obtain ⟨a, b, hab⟩ := hs
  have hpar (n : ℕ) : n ^ 2 % 4 = n % 2 := by
    have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rw [pow_two, Nat.mul_mod n n 4]
    rcases h with h | h | h | h <;> rw [h] <;> omega
  have hab4 := congrArg (fun n : ℕ => n % 4) hab
  change (a ^ 2 + b ^ 2) % 4 = p % 4 at hab4
  rw [Nat.add_mod, hpar, hpar, hp4] at hab4
  have hchoose (a b : ℕ) (hab : a ^ 2 + b ^ 2 = p)
      (ha : a % 2 = 1) (hb : b % 2 = 0) : ∃ z, z ∈ selected p := by
    have habz : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = p := by exact_mod_cast hab
    have ha' : (a : ℤ) % 2 = 1 := by exact_mod_cast ha
    have hb' : (b : ℤ) % 2 = 0 := by exact_mod_cast hb
    by_cases h : ((a : ℤ) + b) % 4 = 1
    · refine ⟨g a b, ?_⟩
      exact ⟨by simpa [gn, g] using habz, (primary _).mpr ⟨hb', h⟩⟩
    · refine ⟨g (-(a : ℤ)) (-(b : ℤ)), ?_⟩
      refine ⟨by simpa [gn, g] using habz, (primary _).mpr ?_⟩
      dsimp [g]
      omega
  obtain ⟨z, hz⟩ : ∃ z, z ∈ selected p := by
    by_cases ha : a % 2 = 1
    · exact hchoose a b hab ha (by omega)
    · exact hchoose b a (by rwa [add_comm]) (by omega) (by omega)
  have hzstar := star_selected hz
  have hzp := prime_g p hp z hz.1
  refine ⟨z, ?_, ?_, ?_⟩
  · intro h
    have hi := congrArg Zsqrtd.im h
    rw [gstar] at hi
    change z.im = -z.im at hi
    have hz₁ : z.norm = p := hz.1
    rw [gn, show z.im = 0 by omega] at hz₁
    have hsquare : z.re.natAbs * z.re.natAbs = p := by
      have hh : z.re * z.re = (p : ℤ) := by nlinarith
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hh
    rcases (Nat.dvd_prime hp).mp ⟨_, hsquare.symm⟩ with h₁ | h₁
    · rw [h₁] at hsquare
      have := hp.two_le
      omega
    · rw [h₁] at hsquare
      nlinarith [hp.two_le]
  · ext w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hw
      have hmul : w * star w = z * star z := by rw [gprod, gprod, hw.1, hz.1]
      have hd : z ∣ w * star w := ⟨star z, hmul⟩
      rcases hzp.dvd_mul.mp hd with h | h
      · exact Or.inl (selected_dvd_eq hz hw h hp)
      · have he := selected_dvd_eq hz (star_selected hw) h hp
        exact Or.inr (by rw [← he, star_star])
    · rintro (rfl | rfl)
      · exact hz
      · exact hzstar
  · rw [gn, gn, gstar]
    simp [g, Zsqrtd.re_sub, Zsqrtd.im_sub]
