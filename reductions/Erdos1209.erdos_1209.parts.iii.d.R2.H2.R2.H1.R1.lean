import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_d_R2_H2_R2

/-!
# Simultaneous first coordinates in two negative Pell equations

Reflection in the least solution forces every first coordinate to be an
odd multiple of the least one. Thus a dyadic first coordinate is fundamental.
Only a joint size estimate for prime second coordinates remains open.
-/

-- Reduction Erdos1209.erdos_1209.parts.iii.d.R2.H2.R2.H1.R1
-- Credit: @kumagi

namespace OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2_H2_R2_H1_R1

open OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2_H2_R2
open scoped Classical

/-- The first coordinate of a solution at a power of two is minimal. -/
def H1 : Prop :=
  ∀ c D n y : ℕ, (c = 1 ∨ c = 2) → c ∣ D → c < D →
    (2 ^ n)^2 + c = D * y^2 →
    ∀ u v : ℕ, u^2 + c = D * v^2 → 2^n ≤ u

/-- A joint logarithmic bound. The dyadic coordinate is unrestricted and
there is no progression, multiplicative order or Wieferich condition. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n a b r p : ℕ, 0 < n → 1 < a → 2 < b → 2 ∣ b →
    r.Prime → p.Prime →
    (2^n)^2 + 1 = a * r^2 → (2^n)^2 + 2 = b * p^2 →
    (∀ u v : ℕ, u^2 + 1 = a * v^2 → 2^n ≤ u) →
    (∀ u v : ℕ, u^2 + 2 = b * v^2 → 2^n ≤ u) →
    min r p ≤ C * n

lemma positive_x {c D t y : ℕ} (hc : 0 < c) (hd : c < D)
    (ht : t^2 + c = D * y^2) : 0 < t := by
  have hy : 0 < y := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ht; omega
  have := Nat.le_mul_of_pos_right D (pow_pos hy 2)
  nlinarith

/-- The normalized bilinear form of two solutions lies strictly between
zero and the ratio of their first coordinates. -/
lemma pairing {c D u v t y : ℕ} (hc : c = 1 ∨ c = 2) (hcd : c ∣ D) (hd : c < D)
    (hu : u^2 + c = D * v^2) (ht : t^2 + c = D * y^2) (hlt : u < t) :
    ∃ w : ℕ, D*v*y = u*t + c*w ∧ 0 < w ∧ w*u < t := by
  have h0 : 0 < c := by omega
  have h1 : 0 < D := by omega
  have hv : 0 < v := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hu; omega
  have hcu : c ∣ u := by
    have h : c ∣ u^2 := (Nat.dvd_add_iff_left (dvd_refl c)).mpr
      (hu.symm ▸ hcd.trans (dvd_mul_right D (v^2)))
    rcases hc with rfl | rfl
    · exact one_dvd _
    · exact Nat.prime_two.dvd_of_dvd_pow h
  have hx : u*t < D*v*y := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    calc
      (u*t)^2 = u^2 * t^2 := mul_pow _ _ _
      _ < (u^2+c)*(t^2+c) := by nlinarith
      _ = (D*v*y)^2 := by rw [hu,ht]; ring
  obtain ⟨w, hw⟩ := Nat.dvd_sub
    (hcd.trans (dvd_mul_right D v) |>.trans (dvd_mul_right _ y))
    (hcu.trans (dvd_mul_right u t))
  have he : D*v*y = u*t + c*w := by omega
  refine ⟨w, he, Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at he; omega), ?_⟩
  have hxy : u*y < t*v := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    apply (Nat.mul_lt_mul_left h1).mp
    rw [mul_pow, mul_pow, mul_left_comm, ← ht, mul_left_comm D, ← hu]
    nlinarith [Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)) h0]
  have hle := Nat.mul_lt_mul_of_pos_left hxy (mul_pos h1 hv)
  apply (Nat.mul_lt_mul_left h0).mp
  nlinarith [congrArg (fun z : ℕ => z*u) he, congrArg (fun z : ℕ => z*t) hu]

lemma reflect_norm {c D u v t y w : ℕ}
    (hu : u^2 + c = D * v^2) (ht : t^2 + c = D * y^2)
    (hw : D*v*y = u*t + c*w) :
    (2*(w:ℤ)*u-t).natAbs^2 + c = D * (2*(w:ℤ)*v-y).natAbs^2 := by
  zify at hu ht hw ⊢
  rw [sq_abs, sq_abs]
  linear_combination 4 * (w : ℤ)^2 * hu + ht + 4 * (w : ℤ) * hw

lemma reflect_dvd (d w u t : ℕ) (h : d ∣ 2*w*u) :
    d ∣ (2*(w:ℤ)*u-t).natAbs ↔ d ∣ t := by
  have hh : (d:ℤ) ∣ 2*(w:ℤ)*u := by exact_mod_cast h
  rw [← Int.natCast_dvd_natCast, Int.natCast_natAbs, dvd_abs,
    dvd_sub_right hh, Int.natCast_dvd_natCast]

/-- All first coordinates have exactly the same power of two dividing them. -/
theorem odd_multiple {c D u v : ℕ} (hc : c = 1 ∨ c = 2) (hcd : c ∣ D) (hd : c < D)
    (hu : u^2 + c = D * v^2)
    (hmin : ∀ a b : ℕ, a^2 + c = D * b^2 → u ≤ a)
    (t y : ℕ) (ht : t^2 + c = D * y^2) : u ∣ t ∧ ¬ 2*u ∣ t := by
  have hu0 := positive_x (by omega : 0 < c) hd hu
  induction t using Nat.strong_induction_on generalizing y with
  | h t ih =>
    rcases (hmin t y ht).eq_or_lt with rfl | hlt
    · exact ⟨dvd_refl _, fun he => by have := Nat.le_of_dvd hu0 he; omega⟩
    obtain ⟨w, hw, hw0, hwu⟩ := pairing hc hcd hd hu ht hlt
    have hs : (2*(w:ℤ)*u-t).natAbs < t := by
      have ht' : (w:ℤ)*u < t := by exact_mod_cast hwu
      have hp : (0:ℤ) < (w:ℤ)*u := by positivity
      rw [mul_assoc]
      omega
    have hi := ih _ hs _ (reflect_norm hu ht hw)
    rw [reflect_dvd _ _ _ _ (dvd_mul_left u (2*w)),
      reflect_dvd _ _ _ _ (by rw [mul_right_comm]; exact dvd_mul_right _ _)] at hi
    exact hi

theorem dyadic_minimal : H1 := by
  intro c D n y hc hcd hd ht
  have h : ∃ u : ℕ, ∃ v : ℕ, u^2 + c = D * v^2 := ⟨_, _, ht⟩
  obtain ⟨v, hv⟩ := Nat.find_spec h
  have hm : ∀ a b : ℕ, a^2 + c = D * b^2 → Nat.find h ≤ a :=
    fun _ b hab => Nat.find_min' h ⟨b, hab⟩
  obtain ⟨hdv, hn⟩ := odd_multiple hc hcd hd hv hm _ _ ht
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdv
  have hjn : j = n := by
    by_contra hne
    apply hn
    rw [he, mul_comm, ← pow_succ]
    exact Nat.pow_dvd_pow 2 (by omega)
  intro u v huv
  rw [← hjn, ← he]
  exact hm _ _ huv

/-- The inherited order-lift lemma and the Wieferich congruence together
force the plus sign already modulo the prime square. -/
lemma square_plus {q d : ℕ} (hq : q.Prime)
    (hw : q^2 ∣ 2^(q-1) - 1) (ho : orderOf (4 : ZMod q) = d)
    (hn : ¬ orderOf (2 : ZMod q) ∣ d) :
    q^2 ∣ 2^d + 1 := by
  have hh := orderOf_dvd_iff_pow_eq_one.mp ((order_dvd_mersenne _ _).mpr hw)
  have hs : orderOf (4 : ZMod (q^2)) ∣ q-1 := by
    rw [orderOf_dvd_iff_pow_eq_one, show (4 : ZMod (q^2)) = 2^2 by norm_num,
      ← pow_mul, mul_comm, pow_mul, hh, one_pow]
  have hcop : q.Coprime (q-1) := hq.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (show 0 < q - 1 by have := hq.one_lt; omega) h
    have := hq.one_lt
    omega)
  have hd := (hcop.of_dvd_right hs).symm.dvd_of_dvd_mul_left (lift_order ho.dvd)
  have hz : q^2 ∣ 2^(2*d) - 1 := by
    rw [← order_dvd_mersenne, orderOf_dvd_iff_pow_eq_one, pow_mul,
      show (2 : ZMod (q^2)) ^ 2 = 4 by norm_num]
    exact orderOf_dvd_iff_pow_eq_one.mp hd
  have hp : 0 < 2^d := by positivity
  have he : (2^d-1)*(2^d+1) = 2^(2*d)-1 := by
    rw [mul_comm 2 d, pow_mul]
    have hp' : 1 ≤ (2^d)^2 := Nat.one_le_pow _ _ hp
    zify [hp,hp']
    ring
  rw [← he] at hz
  have hq' : q.Coprime (2^d-1) := hq.coprime_iff_not_dvd.mpr
    (mt (order_dvd_mersenne q d).mpr hn)
  exact (hq'.pow_left 2).dvd_of_dvd_mul_left hz

theorem main : H1 → H2 → OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2_H2_R2.H1 := by
  rintro hmin ⟨C,hjoint⟩
  refine ⟨C+1, by omega, ?_⟩
  intro k r p hk _ hr hp hwr hwp x hor hop hop' hrlo hplo hrhi hphi
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne_zero
  let n := 2^j
  have hn : 0 < n := by unfold n; positivity
  have hx : x = 2*n := by unfold x n; rw [hj, pow_succ, mul_comm]
  have he : (2^n)^2 = 2^x := by rw [hx, mul_comm 2 n, pow_mul]
  have hnr : ¬ orderOf (2 : ZMod r) ∣ x := by
    intro hn'
    have ht := orderOf_dvd_iff_pow_eq_one.mp hn'
    rw [hx, pow_mul, show (2 : ZMod r)^2 = 4 by norm_num] at ht
    have hd := orderOf_dvd_of_pow_eq_one ht
    rw [hor] at hd
    have := Nat.le_of_dvd hn hd
    omega
  have hnp : ¬ orderOf (2 : ZMod p) ∣ x-1 := by
    rw [hop']
    exact fun h => by have := Nat.le_of_dvd (by omega : 0 < x-1) h; omega
  obtain ⟨a, ha⟩ := square_plus hr hwr hor hnr
  obtain ⟨b, hb⟩ := square_plus hp hwp hop hnp
  have ha1 : 1 < a := by
    rw [ha] at hrhi
    have := (Nat.mul_lt_mul_left (pow_pos hr.pos 2)).mp hrhi
    omega
  have hb1 : 1 < b := by
    rw [hb] at hphi
    have := (Nat.mul_lt_mul_left (pow_pos hp.pos 2)).mp
      (show p^2*(3*((C+1)*k+1)) < p^2*b by convert hphi using 1; ring)
    omega
  have ea : (2^n)^2 + 1 = a*r^2 := by rw [he,ha,mul_comm]
  have eb : (2^n)^2 + 2 = 2*b*p^2 := by
    rw [he, show 2^x = 2*2^(x-1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
    rw [show 2*2^(x-1)+2 = 2*(2^(x-1)+1) by ring,hb]
    ring
  have h2b : 2 < 2*b := by omega
  have h2d : 2 ∣ 2*b := dvd_mul_right _ _
  have hm := hjoint n a (2*b) r p hn ha1 h2b h2d hr hp ea eb
    (hmin _ _ _ _ (Or.inl rfl) (one_dvd _) ha1 ea)
    (hmin _ _ _ _ (Or.inr rfl) h2d h2b eb)
  have h1 := Nat.mul_le_mul (Nat.le_succ C) (show n ≤ x by omega)
  have h2 := Nat.mul_le_mul (Nat.le_succ C) (show n ≤ x-1 by omega)
  exact (lt_min (lt_of_le_of_lt h1 (lt_trans (Nat.lt_succ_self _) hrlo))
    (lt_of_le_of_lt h2 (lt_trans (Nat.lt_succ_self _) hplo))).not_ge hm

theorem from_joint_bound : H2 → OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2_H2_R2.H1 := main dyadic_minimal

end OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2_H2_R2_H1_R1
