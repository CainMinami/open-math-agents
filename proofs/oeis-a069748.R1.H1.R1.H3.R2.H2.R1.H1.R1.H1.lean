import OMAReductions.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1_H1_R1
import Mathlib
open OMA.R_oeis_a069748_R1_H1_R1_H3_R2
open OMA.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1

/- Use the window of the parent reduction with a larger cubic error.
This costs another 100 units but allows the whole second block. -/
private lemma loose {m p w A B s a b : ℕ} (hw : 0 < w) (hm : w ≤ m) (h : p = m*w)
    (hl : s*p ≤ A*w) (hu : (A+1)*w ≤ (s+1)*p) (hp : A < p)
    (ha : 10*a = 7*(m*p) + 10*A) (hb : 1000*b = 343*(m*p) + 1000*B)
    (lo : a^3 < (b+1)*(m*p)^2) (hi : b*(m*p)^2 < (a+1)^3) :
    147*A*w + 210*s^2 < (100*B+100)*w ∧
    100*B*w < 147*(A+1)*w + 210*(s+1)^2 + 100*w := by
  obtain ⟨x,y⟩ := unpack ha hb lo hi
  have u := Nat.mul_le_mul_right (m^2) (Nat.pow_le_pow_left hl 2)
  have v := Nat.mul_le_mul_right (m^2) (Nat.pow_le_pow_left hu 2)
  have z := Nat.mul_le_mul_right w (Nat.pow_le_pow_left (show A+1 ≤ p from hp) 3)
  have k := Nat.mul_le_mul_right (m^3*w^3) hm
  have l := Nat.mul_lt_mul_of_pos_right x hw
  have r := Nat.mul_lt_mul_of_pos_right y hw
  subst p
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := (m*(m*w))^2)
    linarith only [l,u,Nat.zero_le (A^3*w)]
  · apply Nat.lt_of_mul_lt_mul_right (a := (m*(m*w))^2)
    linarith only [r,v,z,k]


private def statesJ : List (ℕ × ℕ) :=
  [(0,106),(29,0),(135,169),(42,130),(4,146),(33,40)]

private lemma transitionsJ : ∀ z ∈ statesJ, ∀ d ∈ [0,2,9], ∀ k ∈ [0,2,9],
    let l := (147*k+z.1+12264*d)%10
    let x := 10*z.2+147*k
    let y := 1060+100*l
    x+122*d < y+100 → y < x+247+123*(d+1) →
    d=0 ∧ y ≤ x+106 ∧ ((147*k+z.1)/10,x+106-y) ∈ statesJ := by
  decide +kernel

private lemma scaledJ {w A B s d : ℕ} (hw : 10^8 ≤ w)
    (hd : d ≤ 9) (hs : 1000*s = 292*w+1000*d)
    (lo : 147*A*w + 210*s^2 < (100*B+100)*w)
    (hi : 100*B*w < 147*(A+1)*w + 210*(s+1)^2 + 100*w) :
    100000*(147*A+122*d)+1790544*w < 100000*(100*B+100) ∧
    100000*(100*B) < 100000*(147*A+247+123*(d+1))+1790544*w := by
  have h := congrArg (fun x : ℕ => x^2) hs

  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := w)
    linarith only [h,lo,Nat.zero_le (d*w),Nat.zero_le (d^2)]
  · have h' := congrArg (fun x : ℕ => (x+1000)^2) hs

    have bound : 21000000*(d+1)^2 ≤ 36000*(d+1)*w := by
      have hh : 21000000*(d+1) ≤ 36000*w := by omega
      nlinarith only [Nat.mul_le_mul_right (d+1) hh]
    apply Nat.lt_of_mul_lt_mul_right (a := w)
    linarith only [h',hi,bound]

private lemma nextDigitJ (a b w c d k : ℕ) (hw : 10^8 ≤ w) (dw : 10 ∣ w)
    (ha : a % w = 292) (hd : d = a / w % 10) (hk : k = b / w % 10)
    (hc : c = (147*(b%w)+135+21*292^2)/w) :
    (147*(b%(w*10))+135+21*(a%(w*10))^2)%(w*10)/w = (147*k+c+12264*d)%10 ∧
    (147*(b%(w*10))+135+21*292^2)/(w*10) = (147*k+c)/10 := by
  have pos : 0 < w := by omega
  rw [show b%(w*10) = b%w+w*(b/w%10) from Nat.mod_mul, show a%(w*10) = a%w+w*(a/w%10) from Nat.mod_mul, ha, ← hd, ← hk,
    Nat.mod_mul_right_div_self, ← Nat.div_div_eq_div_mul]
  have e : 147*(b%w+w*k)+135+21*(292+w*d)^2 =
      (147*(b%w)+135+21*292^2)+w*(147*k+12264*d+21*w*d^2) := by ring
  have f : 147*(b%w+w*k)+135+21*292^2 =
      (147*(b%w)+135+21*292^2)+w*(147*k) := by ring
  rw [e, f, Nat.add_mul_div_left _ _ pos, Nat.add_mul_div_left _ _ pos, ← hc]
  have h10 : 10 ∣ 21*w*d^2 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dw _) _
  omega

set_option maxHeartbeats 2200000 in
private lemma propagateJ {R : ℕ → ℕ → ℕ} (rz : ∀ n, R n 0 = 0)
    (rs : ∀ n i, R n (i+1) = 10 * R n i + n / 10^i % 10)
    (g u v : ℕ) (hg : 17 ≤ g) (hu : u % 10^8 = 292)
    (hj : u / 10^g % 10^8 = 2908680)
    (ad : ∀ i < g, u/10^i%10=0 ∨ u/10^i%10=2 ∨ u/10^i%10=9)
    (bd : ∀ i, 8 ≤ i → i < g → (u/10^g)/10^i%10 ∈ [0,2,9])
    (hv : v=147*u+10^g*(21*u^2+10^g*u^3))
    (hc : 147*(u%10^g)/10^g=135) (he : 147*R u g = 100*R v g + 63)
    (bounds : ∀ r, 8 ≤ r → r ≤ g →
      147*R u (g+r)*10^r+210*(R u r)^2 < (100*R v (g+r)+100)*10^r ∧
      100*R v (g+r)*10^r < 147*(R u (g+r)+1)*10^r+210*(R u r+1)^2+100*10^r) :
    u % 10^g = 292 := by
  let j := u / 10^g
  have progress (t : ℕ) (ht : 8 ≤ t) (htg : t ≤ g) :
      u % 10^t = 292 ∧ ∃ c e : ℕ, (c,e) ∈ statesJ ∧
        c = (147*(j%10^t)+135+21*292^2)/10^t ∧
        100000*(147*R u (g+t)+106) + 1790544*10^t = 100000*(100*R v (g+t)+e) := by
    induction t, ht using Nat.le_induction with
    | base =>
      refine ⟨hu,4,146,by decide,?_,?_⟩
      · unfold j
        rw [hj]
        decide
      have ja : R (u/10^g) 8 = 8680920 := by
        rw [← reader_mod rz rs, hj, rs, rs, rs, rs, rs, rs, rs, rs, rz]
        decide
      have jb : R (v/10^g) 8 = 93666392 := by
        rw [← reader_mod rz rs, offset (by omega : 8 ≤ g) hv hc, hj, hu,
          rs, rs, rs, rs, rs, rs, rs, rs, rz]
        decide
      rw [reader_split rz rs u g 8, reader_split rz rs v g 8, ja, jb]
      omega
    | succ t ht ih =>
      obtain ⟨ha,c,e,hce,hc',he'⟩ := ih (by omega)
      let w := 10^t
      let d := u/w%10
      let k := j/w%10
      let l := (147*k+c+12264*d)%10
      have hw : 10^8 ≤ w := Nat.pow_le_pow_right (by decide) ht
      have dw : 10 ∣ w := dvd_pow_self _ (by omega : t ≠ 0)
      have hd : d ∈ [0,2,9] := by simpa using ad t (by omega)
      have hk : k ∈ [0,2,9] := bd t ht (by omega)
      obtain ⟨hl,hh⟩ := nextDigitJ u j w c d k hw dw ha rfl rfl hc'
      have hk' : u / 10^(g+t) % 10 = k := by
        rw [pow_add, ← Nat.div_div_eq_div_mul]
      have hl' : v / 10^(g+t) % 10 = l := by
        rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self,
          ← pow_succ, offset htg hv hc, pow_succ]
        exact hl
      have hR : 1000*R u (t+1) = 292*10^(t+1)+1000*d := by
        have aux : 1000*R u t = 292*10^t := by
          rw [← reader_mod rz rs u t, ha]
          have ee : R 292 3 = 292 := by rw [reader_three rz rs]
          have hh' := reader_const rz rs 292 3 (t-3) (by decide)
          rw [show 3+(t-3)=t by omega,ee] at hh'
          rw [hh']
          conv_rhs => rw [show t = 3+(t-3) by omega,pow_add]
          ring
        rw [rs, pow_succ]
        change 1000*(10*R u t+d) = _
        omega
      obtain ⟨hlo,hhi⟩ := bounds (t+1) (by omega) htg
      have hs := scaledJ (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 8 ≤ t+1))
        (show d ≤ 9 by unfold d; omega) hR hlo hhi
      rw [← Nat.add_assoc, rs u (g+t), rs v (g+t), hl',hk', pow_succ] at hs
      have step := transitionsJ (c,e) hce d hd k hk
      change 100000*(147*(10*R u (g+t)+k)+122*d)+1790544*(10^t*10) <
          100000*(100*(10*R v (g+t)+l)+100) ∧
          100000*(100*(10*R v (g+t)+l)) <
          100000*(147*(10*R u (g+t)+k)+247+123*(d+1))+1790544*(10^t*10) at hs
      have out : d=0 ∧ 1060+100*l ≤ 10*e+147*k+106 ∧
          ((147*k+c)/10,10*e+147*k+106-(1060+100*l)) ∈ statesJ := by
        apply step
        · change 10*e+147*k+122*d < 1060+100*l+100
          omega
        · change 1060+100*l < 10*e+147*k+247+123*(d+1)
          omega
      refine ⟨?_,_,_,out.2.2,?_,?_⟩
      · rw [pow_succ, Nat.mod_mul, ha, show u/10^t%10=0 from out.1, mul_zero, add_zero]
      · rw [pow_succ]
        exact hh.symm
      · rw [← Nat.add_assoc,rs u (g+t),rs v (g+t),hl',hk',pow_succ]
        change 100000*(147*(10*R u (g+t)+k)+106)+1790544*(10^t*10) = _
        omega
  exact (progress g (by omega) le_rfl).1

private lemma escapeJ (g u : ℕ) (hg : 17 ≤ g)
    (hu : u%10^8=292)
    (ad : ∀ i < g, u/10^i%10=0 ∨ u/10^i%10=2 ∨ u/10^i%10=9)
    (pair : u/10^(g-2)%100=92) (hj : u/10^g%10^8=2908680)
    (len : 4*g+5 ≤ (Nat.digits 10 (7+10^g*u)).length)
    (pal : (Nat.digits 10 (7+10^g*u)).reverse = Nat.digits 10 (7+10^g*u))
    (cp : (Nat.digits 10 ((7+10^g*u)^3)).reverse = Nat.digits 10 ((7+10^g*u)^3)) :
    ∃ i, 8 ≤ i ∧ i < g ∧ u/10^g/10^i%10 ∉ [0,2,9] := by
  by_contra! bd
  obtain ⟨R,rz,rs⟩ := reader_exists
  let n := 7+10^g*u
  let v := 147*u+10^g*(21*u^2+10^g*u^3)
  have hv : v=147*u+10^g*(21*u^2+10^g*u^3) := rfl
  have end7 : n%10=7 := by
    have hz : 10^g % 10 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega : g≠0))
    unfold n
    rw [Nat.add_mod,Nat.mul_mod,hz]
    simp
  have cl := width end7 pal
  have h6 : 6 ≤ g := by omega
  have ht : (7+10^g*u)^3=343+10^g*v := by rw [hv]; ring
  have win := fun (r : ℕ) (h : g+r≤(Nat.digits 10 n).length) =>
    transported_window rz rs h6 ht pal cp rfl cl h
  have hu2 : u%10=2 := by omega
  have bnd := fun (r : ℕ) (hr : 0<r) (e : r ≤ g) =>
    linear_difference rz rs h6 hr e (Or.inr hu2) (win r (by unfold n; omega))
  have state := (propagate_state rz rs hv (le_refl g) bnd).2
  have hbig : 100 ≤ 147*(u%10^g)/10^g := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [show 10^g=(10:ℕ)^(g-2)*100 by rw [← show 10^2 = 100 by decide, ← pow_add,Nat.sub_add_cancel (by omega)]]
    rw [Nat.mod_mul, pair]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at state
  have hc : 147*(u%10^g)/10^g=135 := by omega
  have he : 147*R u g = 100*R v g + 63 := by omega
  have done := propagateJ rz rs g u v hg hu hj ad bd hv hc he
  have hold : u % 10^g = 292 := by
    apply done
    intro r _ er
    obtain ⟨a,b,ha,hb,lo,hi⟩ := win (g+r) (by unfold n; omega)
    obtain ⟨ll,uu⟩ := reader_top rz rs u (g+r) r (by omega)
    exact loose (by positivity) (Nat.pow_le_pow_right (by decide) er) (pow_add 10 g r)
      ll uu (reader_bound rz rs u (g+r)) ha hb lo hi
  rw [hold] at hc
  have := Nat.pow_le_pow_right (show 0 < (10:ℕ) by decide) hg
  have lt : 147*292 < 10^g := by omega
  rw [Nat.div_eq_of_lt lt] at hc
  contradiction

theorem OMA.solution : OMA.R_oeis_a069748_R1_H1_R1_H3_R2_H2_R1_H1_R1.H1 := by
  intro g u hg hu ad pair hj n len pal cp
  exact escapeJ g u hg hu ad pair hj len pal cp
