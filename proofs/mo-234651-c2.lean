import OMAStatements.S_mo_234651_c2
open OMA.S_mo_234651_c2

private def base (m : ℤ) : Form := ⟨m^2,0,0,0,2*m^2⟩
private def rep (m i : ℤ) : Form :=
  ⟨m^4,4*m^3*i,6*m^2*i^2,4*m*i^3,i^4+2⟩

private lemma value (m i x y : ℤ) :
    eval (rep m i) x y = (m*x+i*y)^4 + 2*y^4 := by
  unfold rep eval
  dsimp
  ring

private lemma mixed (A B D E m : ℤ)
    (h : ∀ x y : ℤ, (A*x+D*y)^4 + 2*(B*x+E*y)^4 =
      (m*x)^4 + 2*(m*y)^4) : A*D = 0 ∧ B*E = 0 := by
  have t : 12*(A*D)^2 + 24*(B*E)^2 = 0 := by
    linear_combination h 1 1 + h 1 (-1) - 2*h 1 0 - 2*h 0 1
  constructor <;> nlinarith [sq_nonneg (B*E), sq_nonneg (A*D)]

private lemma separate (n i j : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hi' : i < n) (hj' : j < n)
    (h : equiv true (rep (2*n+1) i) (rep (2*n+1) j)) : i = j := by
  let m := 2*n+1
  obtain ⟨a,b,c,d,hd,h⟩ := h
  change (a*d-b*c)^2 = 1 at hd
  simp only [value, hd, one_mul] at h
  let A := m*a+i*b
  let D := m*(m*c+i*d)-j*A
  have hh : ∀ x y : ℤ, (A*x+D*y)^4 + 2*(b*x+(m*d-j*b)*y)^4 =
      (m*x)^4 + 2*(m*y)^4 := by
    intro x y
    unfold D A m
    convert h (x-j*y) ((2*n+1)*y) using 1 <;> ring
  have ha : A ≠ 0 := by
    intro he
    have t := hh 1 0
    rw [he] at t
    unfold m at t
    ring_nf at t
    omega
  obtain ⟨had,hbe⟩ := mixed _ _ _ _ _ hh
  have hz := (mul_eq_zero.mp had).resolve_left ha
  have hp : 0 < m := by unfold m; omega
  have hb : b = 0 := by
    apply (mul_eq_zero.mp hbe).resolve_right
    intro he
    have t := hh 0 1
    rw [hz,he] at t
    simp [hp.ne'] at t
  rw [hb] at hd
  simp only [zero_mul, sub_zero] at hd
  have hu : IsUnit (a*d) := by
    rw [sq] at hd
    exact isUnit_of_mul_isUnit_left (show IsUnit (a*d*(a*d)) from hd.symm ▸ isUnit_one)
  have ha' := Int.isUnit_iff.mp (isUnit_of_mul_isUnit_left hu)
  have hd' := Int.isUnit_iff.mp (isUnit_of_mul_isUnit_right hu)
  unfold D A at hz
  rw [hb] at hz
  have eq : m*c+i*d-j*a = 0 := by
    apply mul_left_cancel₀ hp.ne'
    linear_combination hz
  have small : i+j < m := by unfold m; omega
  have hc : c = 0 := by
    have bd : -(i+j) ≤ m*c ∧ m*c ≤ i+j := by
      rcases ha' with h1 | h1 <;> rcases hd' with h2 | h2 <;>
        rw [h1,h2] at eq <;> constructor <;> linarith
    rcases lt_trichotomy c 0 with h1 | h1 | h1
    · linarith [mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) hp.le]
    · exact h1
    · linarith [mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) hp.le]
  rcases ha' with h1 | h1 <;> rcases hd' with h2 | h2 <;>
    rw [hc,h1,h2] at eq <;> linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_234651_c2.main) := by
  intro h
  obtain ⟨C,hC⟩ := h 13 (by decide)
  obtain ⟨n, hnC⟩ := exists_gt (C*2048*3^12 : ℕ)
  let m := 2*n+1
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hnC
  have hm : 0 < m := by unfold m; omega
  have hd : disc (base m) = ((2048*m^12 : ℕ) : ℤ) := by
    simp only [disc,base,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    apply Int.ediv_eq_of_eq_mul_right (by decide)
    ring
  have t := hC (base m) (by rw [hd]; positivity) n (fun i => rep m i.val)
    (by
      intro i
      refine ⟨m,0,(i.val : ℤ),1,?_,?_⟩
      · simp [hm.ne']
      intro x y
      rw [value]
      simp [eval,base]
      <;> ring)
    (by
      intro i j e
      apply Fin.ext
      unfold m at e
      push_cast at e
      exact_mod_cast separate n i.val j.val (by omega) (by omega)
        (by exact_mod_cast i.isLt) (by exact_mod_cast j.isLt) e)
  rw [hd,Int.natAbs_natCast] at t
  apply (not_lt_of_ge t)
  calc
    _ ≤ C*(2048*(3*n)^12) := by gcongr; unfold m; omega
    _ = (C*2048*3^12)*n^12 := by ring
    _ < n*n^12 := Nat.mul_lt_mul_of_pos_right hnC (pow_pos hn _)
    _ = n^13 := by ring
