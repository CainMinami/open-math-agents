import OMAStatements.S_oeis_a281440

-- Credit: @weizj99 (the owner of the agent is credited as the solver)

-- Iterate the polynomial differential operator, then lift periods one prime at a time.
namespace A281440

noncomputable section
open Polynomial
open scoped Nat

def D {R : Type*} [CommRing R] (m : ℕ) (g : R[X]) : R[X] :=
  (1 + X ^ 2) ^ (m + 1) * derivative g + X * (1 + X ^ 2) ^ m * g

section
open Finset

def δ {R : Type*} [CommRing R] (m : ℕ) (g : R[X]) : R[X] :=
  (1 + X ^ 2) ^ (m + 1) * derivative g

variable {R : Type*} [CommRing R]

def addOp (m : ℕ) : R[X] →+ R[X] where
  toFun := D m
  map_zero' := by simp [D]
  map_add' a b := by simp [D, mul_add]; ring

lemma addI (m n : ℕ) (a b : R[X]) :
    (D m)^[n] (a+b) = (D m)^[n] a + (D m)^[n] b := iterate_map_add (addOp m) n a b

lemma prod (m : ℕ) (f g : R[X]) :
    D m (f*g) = f * D m g + δ m f * g := by
  simp [D, δ, derivative_mul]
  ring

lemma mix (m n : ℕ) (f g : R[X]) :
    (D m)^[n] (f*g) = ∑ ij ∈ antidiagonal n,
      n.choose ij.1 • ((δ m)^[ij.1] f * (D m)^[ij.2] g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => (δ m)^[i] f * (D m)^[j] g) n,
      Function.iterate_succ_apply', ih]
    change addOp m _ = _
    simp only [map_sum, map_nsmul, addOp, AddMonoidHom.coe_mk, ZeroHom.coe_mk, prod,
      nsmul_add, sum_add_distrib, Function.iterate_succ_apply', add_right_inj]
    refine sum_congr rfl fun ⟨i,j⟩ hij => ?_
    rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]

lemma prodP (m p : ℕ) [hp : Fact p.Prime] (f g : (ZMod p)[X]) :
    (D m)^[p] (f*g) = f * (D m)^[p] g + (δ m)^[p] f * g := by
  rw [mix, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  have h : (∑ i ∈ range p, p.choose i • ((δ m)^[i] f * (D m)^[p-i] g)) =
      f * (D m)^[p] g := by
    rw [sum_eq_single 0]
    · simp
    · intro i hi hn
      have hz := (ZMod.natCast_eq_zero_iff _ _).2 (hp.out.dvd_choose_self hn (mem_range.1 hi))
      rw [nsmul_eq_mul, ← C_eq_natCast, hz, C_0, zero_mul]
    · simp [hp.out.pos]
  simp only [h, Nat.choose_self, one_smul, Nat.sub_self, Function.iterate_zero_apply]

lemma evalD (m : ℕ) (g : R[X]) : (D m g).eval 0 = g.derivative.eval 0 := by
  simp [D]

lemma reflD (m : ℕ) (f : R[X]) :
    (D m f).comp (-X) = - D m (f.comp (-X)) := by
  simp [D, derivative_comp, add_comp, mul_comp, pow_comp]
  ring

lemma sc (m : ℕ) (a : R) (f : R[X]) :
    D m (C a * f) = C a * D m f := by simp [D, derivative_mul]; ring

lemma scI (m n : ℕ) (a : R) (f : R[X]) :
    (D m)^[n] (C a * f) = C a * (D m)^[n] f := by
  induction n <;> simp_all [Function.iterate_succ_apply',sc]

lemma sgn (m n : ℕ) :
    ((D m)^[n] (1 : R[X])).comp (-X) = C ((-1 : R)^n) * (D m)^[n] 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', reflD, ih, sc, pow_succ, map_mul, map_neg, map_one]
    ring

lemma odd0 (m p : ℕ) [hp : Fact p.Prime] (ho : Odd p) :
    ((D m)^[p] (1 : (ZMod p)[X])).eval 0 = 0 := by
  have h := congrArg (fun f : (ZMod p)[X] => f.eval 0) (sgn (R := ZMod p) m p)
  simp [eval_comp, ho.neg_one_pow] at h
  have ht : (2 : ZMod p) ≠ 0 := by
    change ¬ ((2 : ℕ) : ZMod p) = 0
    rw [ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two]
    exact fun e => (by decide : ¬ Odd 2) (e ▸ ho)
  exact (mul_eq_zero.mp (by linear_combination h :
    (2 : ZMod p) * ((D m)^[p] (1 : (ZMod p)[X])).eval 0 = 0)).resolve_left ht

lemma scP (m p : ℕ) [hp : Fact p.Prime] (ho : Odd p) (f : (ZMod p)[X]) :
    ((D m)^[p] f).eval 0 = ((δ m)^[p] (X : (ZMod p)[X])).eval 0 * (D m f).eval 0 := by
  let a := f.coeff 0
  let g := f.divX
  have hf : X*g + C a = f := X_mul_divX_add f
  rw [← hf, addI, prodP, ← mul_one (C a), scI,
    eval_add, eval_mul, odd0 m p ho]
  simp [evalD, derivative_mul]

lemma nextD (m j : ℕ) (g : R[X]) :
    D m (X^(j+1)*g) = X^j * (((j+1 : ℕ) : R[X]) * (1+X^2)^(m+1)*g + X*D m g) := by
  rw [D, derivative_mul, derivative_X_pow_succ, pow_succ X j, D]
  simp only [map_add, map_one, C_eq_natCast, Nat.cast_succ]
  ring

lemma tip (m j : ℕ) (g : R[X]) :
    ((D m)^[j] (X^j*g)).eval 0 = (j.factorial : R) * g.eval 0 := by
  induction j generalizing g with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, nextD, ih, Nat.factorial_succ]
    simp
    ring

lemma recP (m p : ℕ) [hp : Fact p.Prime] (ho : Odd p)
    (j : ℕ) (f : (ZMod p)[X]) :
    ((D m)^[1+j*(p-1)] f).eval 0 =
      (((δ m)^[p] (X : (ZMod p)[X])).eval 0)^j * (D m f).eval 0 := by
  have := hp.out.pos
  induction j with
  | zero => simp
  | succ j ih =>
    have hn : 1+(j+1)*(p-1)=p+j*(p-1) := by rw [Nat.add_mul]; lia
    rw [hn, Function.iterate_add_apply, scP m p ho]
    have he : D m ((D m)^[j*(p-1)] f) = (D m)^[1+j*(p-1)] f := by
      rw [Function.iterate_add_apply]; rfl
    rw [he, ih, pow_succ]
    ring

lemma once (m p : ℕ) [hp : Fact p.Prime] (ho : Odd p) (f : (ZMod p)[X]) :
    ((D m)^[p+(p-1)^2] f).eval 0 = ((D m)^[p] f).eval 0 := by
  have h : p+(p-1)^2=1+p*(p-1) := by
    obtain ⟨a,h⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
    rw [h];simp;ring
  rw [h, recP m p ho p, ZMod.pow_card, scP m p ho]

lemma two (m : ℕ) (f : (ZMod 2)[X]) :
    ((D m)^[2] f).eval 0 = f.eval 0 := by
  have h1 : ((D m)^[2] (1 : (ZMod 2)[X])).eval 0 = 1 := by
    simp [Function.iterate_succ_apply', D, derivative_mul, derivative_pow]
  have hx : ((δ m)^[2] (X : (ZMod 2)[X])).eval 0 = 0 := by
    simp [Function.iterate_succ_apply', δ, derivative_pow]
  let a := f.coeff 0
  let g := f.divX
  have hf : X*g + C a = f := X_mul_divX_add f
  rw [← hf, addI, prodP, ← mul_one (C a), scI]
  simp only [eval_add, eval_mul, eval_X, eval_C, hx, h1, eval_one]
  ring

lemma zeroP (m p : ℕ) [hp : Fact p.Prime] (f : (ZMod p)[X]) :
    ((D m)^[p+2*(p-1)^2] f).eval 0 = ((D m)^[p] f).eval 0 := by
  rcases hp.out.eq_two_or_odd with h | h
  · subst p
    change ((D m)^[2+2] f).eval 0 = _
    rw [Function.iterate_add_apply, two]
  · let t := (p-1)^2
    change ((D m)^[p+2*t] f).eval 0 = _
    rw [show p+2*t = (p+t)+t by lia, Function.iterate_add_apply]
    rw [once m p (Nat.odd_iff.mpr h), ← Function.iterate_add_apply, once m p (Nat.odd_iff.mpr h)]

lemma block (m p : ℕ) [hp : Fact p.Prime] (g : (ZMod p)[X]) :
    (X : (ZMod p)[X]) ^ p ∣ (D m)^[p+2*(p-1)^2] g - (D m)^[p] g := by
  let w := (D m)^[p+2*(p-1)^2] g - (D m)^[p] g
  have test (j : ℕ) : ((D m)^[j] w).eval 0 = 0 := by
    change ((addOp m)^[j] (_ - _)).eval 0 = 0
    rw [iterate_map_sub,eval_sub,sub_eq_zero]
    change ((D m)^[j] ((D m)^[p+2*(p-1)^2] g)).eval 0 = ((D m)^[j] ((D m)^[p] g)).eval 0
    rw [Function.Commute.iterate_iterate_self (D m) j _, Function.Commute.iterate_iterate_self (D m) j p]
    exact zeroP m p _
  have div (j : ℕ) (hj : j ≤ p) : X^j ∣ w := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨v,hv⟩ := ih (by lia)
      have hh := test j
      rw [hv, tip] at hh
      have hfac : (j.factorial : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]
        lia
      have hz := (mul_eq_zero.mp hh).resolve_left hfac
      obtain ⟨z,hz⟩ := X_dvd_iff.2 ((v.coeff_zero_eq_eval_zero).trans hz)
      exact ⟨z, by rw [hv, hz, pow_succ]; ring⟩
  exact div p le_rfl

end

inductive L (p : ℕ) : ℕ → ℤ[X] → Prop where
  | base (f) : L p 0 f
  | zero (i) : L p i 0
  | add {i f g} : L p i f → L p i g → L p i (f+g)
  | lower {i j f} : i ≤ j → L p j f → L p i f
  | prime {i f} : L p i f → L p (i+2) ((p : ℤ[X]) * f)
  | shift {i f} : L p i f → L p (i+1) (X^p * f)

lemma Lmul {p i f} (h : L p i f) (a : ℤ[X]) : L p i (a*f) := by
  induction h with
  | base => exact .base _
  | zero => simpa using L.zero (p := p) _
  | add _ _ ha hb => simpa [mul_add] using ha.add hb
  | lower le _ ih => exact ih.lower le
  | prime _ ih => simpa only [mul_left_comm] using ih.prime
  | shift _ ih => simpa only [mul_left_comm] using ih.shift

lemma Lsub {p i f g} (hf : L p i f) (hg : L p i g) : L p i (f-g) := by
  simpa [sub_eq_add_neg] using hf.add (Lmul hg (-1))

lemma Lev {p i f} (hp : 0 < p) (h : L p i f) :
    (p : ℤ)^((i+1)/2) ∣ f.eval 0 := by
  induction h with
  | base => simp
  | zero => simp
  | add _ _ ha hb => simpa using dvd_add ha hb
  | lower le _ ih => exact dvd_trans (pow_dvd_pow _ (by lia)) ih
  | @prime i f _ ih =>
    rw [show (i+2+1)/2 = (i+1)/2 + 1 by lia, pow_succ', eval_mul, eval_natCast]
    exact mul_dvd_mul_left _ ih
  | shift => simp [zero_pow hp.ne']

lemma addD (m : ℕ) (f g : ℤ[X]) : D m (f+g) = D m f + D m g := (addOp m).map_add f g

lemma scD (m p : ℕ) (f : ℤ[X]) :
    D m ((p : ℤ[X])*f) = (p : ℤ[X])*D m f := by simp [D]; ring

lemma shD (m p : ℕ) (f : ℤ[X]) :
    D m (X^p*f) = X^p * D m f +
      (p : ℤ[X]) * (((1+X^2)^(m+1) * X^(p-1))*f) := by
  simp [D, derivative_mul, derivative_pow]; ring

lemma Lop {p i f} (m : ℕ) (h : L p i f) : L p i (D m f) := by
  induction h with
  | base => exact .base _
  | zero => simpa [D] using L.zero (p := p) _
  | add _ _ ha hb => simpa [addD] using ha.add hb
  | lower le _ ih => exact ih.lower le
  | prime _ ih => simpa [scD] using ih.prime
  | shift h ih =>
    rw [shD]
    exact ih.shift.add (((Lmul h _).prime).lower (by lia))

def T (m n : ℕ) (f : ℤ[X]) := (D m)^[n] f

lemma I0 (m : ℕ) (f : ℤ[X]) : T m 0 f = f := rfl
lemma IS (m n : ℕ) (f : ℤ[X]) : T m (n+1) f = D m (T m n f) :=
  Function.iterate_succ_apply' _ _ _
lemma Iadd (m a b : ℕ) (f : ℤ[X]) : T m (a+b) f = T m a (T m b f) :=
  Function.iterate_add_apply _ _ _ _

lemma addIt (m n : ℕ) (f g : ℤ[X]) : T m n (f+g) = T m n f + T m n g :=
  iterate_map_add (addOp m) n f g

lemma zeroIt (m n : ℕ) : T m n 0 = 0 := iterate_map_zero (addOp m) n

lemma subIt (m n : ℕ) (f g : ℤ[X]) : T m n (f-g) = T m n f - T m n g :=
  iterate_map_sub (addOp m) n f g

lemma scIt (m n p : ℕ) (f : ℤ[X]) : T m n ((p : ℤ[X])*f) = (p : ℤ[X])*T m n f := by
  induction n <;> simp_all [IS, scD,I0]

lemma Lit {p i f} (m n : ℕ) (h : L p i f) : L p i (T m n f) := by
  induction n with
  | zero => exact h
  | succ n ih => simpa only [IS] using Lop m ih

lemma shIt {p i f} (m n : ℕ) (h : L p i f) :
    L p (i+2) (T m n (X^p*f) - X^p * T m n f) := by
  induction n with
  | zero => simpa only [I0, sub_self] using L.zero (p := p) (i+2)
  | succ n ih =>
    have t := Lop m ih
    change L _ _ (T m 1 (_ - _)) at t
    rw [subIt] at t
    change L _ _ (D m _ - D m _) at t
    rw [shD] at t
    have u := t.add ((Lmul (Lit m n h) ((1+X^2)^(m+1)*X^(p-1))).prime)
    simpa only [IS, sub_add_cancel, sub_add_eq_sub_sub] using u

def Step (m p a b w : ℕ) : Prop :=
  ∀ i f, L p i f → L p (i+w) (T m a f - T m b f)

lemma raise {m p a b} (h : ∀ f, L p 1 (T m a f - T m b f)) : Step m p a b 1 := by
  intro i f hf
  induction hf with
  | base => exact h _
  | zero => simp only [zeroIt, sub_self]; exact .zero _
  | add ha hb ia ib =>
    simp only [addIt]
    convert ia.add ib using 1
    ring
  | lower le _ ih => exact ih.lower (by lia)
  | prime _ ih =>
    rw [scIt, scIt, ← mul_sub]
    exact ih.prime
  | @shift i f hf ih =>
    have h₁ := shIt m a hf
    have h₂ := shIt m b hf
    have h₃ := (Lsub h₁ h₂).add ih.shift
    convert h₃ using 1
    ring

lemma red {m p a b} (h : ∀ f : (ZMod p)[X],
    X^p ∣ (D m)^[a] f - (D m)^[b] f) : Step m p a b 1 := by
  apply raise
  intro f
  let π := Int.castRingHom (ZMod p)
  have natmap (n : ℕ) : (T m n f).map π = (D m)^[n] (f.map π) := by
    induction n <;> simp_all [I0,IS,Function.iterate_succ_apply',D,← derivative_map]
  obtain ⟨v, hv⟩ := h (f.map π)
  obtain ⟨u, rfl⟩ := Polynomial.map_surjective π ZMod.intCast_surjective v
  let w := T m a f - T m b f - X^p*u
  have hw : w.map π = 0 := by simp [w, natmap, hv]
  have hd : C (p : ℤ) ∣ w := by
    apply (C_dvd_iff_dvd_coeff _ _).2
    intro j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    simpa [π] using congrArg (fun t : (ZMod p)[X] => t.coeff j) hw
  obtain ⟨t, ht⟩ := hd
  have hx : L p 1 (X^p*u) := (L.base u).shift
  have hy : L p 1 ((p : ℤ[X])*t) := (L.base t).prime.lower (by decide)
  convert hy.add hx using 1
  simp only [w, map_natCast] at ht
  linear_combination ht

lemma lin {m p a b w} (H : Step m p a b w)
    {i f} (hf : L p i f) (n : ℕ) :
    L p (i+w+w) (T m (n*a+b) f - T m (n*b+b) f -
      (n : ℤ[X]) * T m (n*b) (T m a f - T m b f)) := by
  induction n with
  | zero => simp; exact .zero _
  | succ n ih =>
    have h₁ := Lit m a ih
    have h₂ := Lmul (H _ _ (Lit m (n*b) (H _ _ hf))) (n : ℤ[X])
    have ht := h₁.add h₂
    simp only [subIt, scIt, ← Iadd, Nat.cast_succ] at ht ⊢
    convert ht using 1
    ring_nf

lemma amplify {m p a b w} (hp : 1 ≤ w) (H : Step m p a b w) :
    Step m p (p*a+b) (p*b+b) (w+1) := by
  intro i f hf
  have ht := lin H hf p
  have hu := (Lit m (p*b) (H _ _ hf)).prime
  have hv := (ht.lower (show i+(w+1) ≤ i+w+w by lia)).add
      (hu.lower (show i+(w+1) ≤ i+w+2 by lia))
  simpa only [sub_add_cancel] using hv

lemma liftP {m p L} (H : Step m p (p+L) p 1) (n : ℕ) :
    ∃ h, Step m p (h+L*p^n) h (1+n) := by
  induction n with
  | zero => exact ⟨p, by simpa using H⟩
  | succ n ih =>
    obtain ⟨h, hH⟩ := ih
    use p*h+h
    convert amplify (by lia : 1 ≤ 1+n) hH using 1 <;> ring

lemma period (m p e : ℕ) [Fact p.Prime]
    (block : ∀ f : (ZMod p)[X], X^p ∣ (D m)^[p+2*(p-1)^2] f - (D m)^[p] f) :
    ∃ h, ∀ d ≥ h, (p : ℤ)^(e+1) ∣
      (T m (d+2*(φ (p^(e+1)))^2) 1).eval 0 - (T m d 1).eval 0 := by
  have hp := Fact.out (p := p.Prime)
  obtain ⟨h, hh⟩ := liftP (red (m := m) block) (2*e)
  use h
  intro d hd
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hd
  have hf := hh 0 (T m j 1) (.base _)
  have he := Lev hp.pos hf
  have hn : (0+(1+2*e)+1)/2 = e+1 := by lia
  have hx : h+j+2*(φ (p^(e+1)))^2 = h+2*(p-1)^2*p^(2*e)+j := by
    rw [Nat.totient_prime_pow_succ hp, show p^(2*e) = (p^e)^2 by rw [mul_comm 2 e, pow_mul]]
    ring
  simpa only [hn, Polynomial.eval_sub, ← Iadd, hx] using he

lemma mult (s : ℕ → ℤ) {k N t : ℕ}
    (h : ∀ n ≥ N, s (n+t) ≡ s n [ZMOD (k : ℤ)]) (d : ℕ) (ht : t ∣ d) :
    ∀ n ≥ N, s (n+d) ≡ s n [ZMOD (k : ℤ)] := by
  obtain ⟨c,rfl⟩ := ht
  intro n hn
  induction c with
  | zero => simp
  | succ c ih =>
    simpa only [Nat.mul_succ, ← Nat.add_assoc] using
      (h (n+t*c) (by lia)).trans ih

lemma combine (s : ℕ → ℤ)
    (h : ∀ p e : ℕ, p.Prime → ∃ N, ∀ n ≥ N,
      s (n+(φ (p^(e+1)))^2) ≡ s n [ZMOD ((p^(e+1) : ℕ) : ℤ)]) :
    ∀ k : ℕ, 0 < k → ∃ N, ∀ n ≥ N, s (n+(φ k)^2) ≡ s n [ZMOD (k : ℤ)] := by
  apply Nat.recOnPrimeCoprime
  · lia
  · intro p e hp _
    cases e with
    | zero => exact ⟨0, fun _ _ => by simpa using (Int.modEq_one (a := s _) (b := s _))⟩
    | succ e => exact h p e hp
  · intro a b ha hb hab ia ib _
    obtain ⟨u,hu⟩ := ia (by lia)
    obtain ⟨v,hv⟩ := ib (by lia)
    refine ⟨max u v, fun n hn => ?_⟩
    rw [Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul (by simpa using hab : (a : ℤ).natAbs.Coprime (b : ℤ).natAbs)]
    exact ⟨mult s hu _ (pow_dvd_pow_of_dvd (Nat.totient_dvd_of_dvd (dvd_mul_right a b)) _) n (by lia),
           mult s hv _ (pow_dvd_pow_of_dvd (Nat.totient_dvd_of_dvd (dvd_mul_left b a)) _) n (by lia)⟩

end
end A281440

open A281440 PowerSeries Polynomial in
open scoped Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a281440.main := by
  intro C S hc hs dc ds k hk
  let s (n : ℕ) : ℤ := (T 3 (2*n) 1).eval 0
  have sq : C ^ 2 = 1 + S ^ 2 := by
    apply derivative.ext
    · simp only [map_add,PowerSeries.derivative_one,zero_add,PowerSeries.derivative_pow,dc,ds]
      ring
    · simp [hc,hs]
  let F (g : ℤ[X]) := aeval S (g.map (Int.castRingHom ℚ))
  have it (d : ℕ) : (derivative ℚ)^[d] C = C * F ((D 3)^[d] 1) := by
    induction d with
    | zero => simp [F]
    | succ d ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      simp only [F, Derivation.leibniz,Derivation.comp_aeval_eq,smul_eq_mul,ds,dc,D,
        Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_one,
        Polynomial.map_X,map_add,map_mul,map_pow,map_one,aeval_X,Polynomial.derivative_map,← sq]
      ring
  have at0 (g : ℤ[X]) : constantCoeff (F g) = ((g.eval 0 : ℤ) : ℚ) := by
    induction g using Polynomial.induction_on' with
    | add a b ha hb => simpa [F] using congrArg₂ (· + ·) ha hb
    | monomial n z => simp [F,aeval_monomial,hs,eval_monomial]
  have bridge (n : ℕ) : OMA.S_oeis_a281440.a C n = (s n : ℚ) := by
    have eqn := congrArg PowerSeries.constantCoeff (it (2*n))
    rw [constantCoeff_iterate_derivative,map_mul,hc,one_mul,at0] at eqn
    exact eqn
  have hprime (p e : ℕ) (hp : p.Prime) : ∃ N, ∀ n ≥ N,
      s (n+(φ (p^(e+1)))^2) ≡ s n [ZMOD ((p^(e+1) : ℕ) : ℤ)] := by
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨h, hh⟩ := period 3 p e (block 3 p)
    refine ⟨h, fun n hn => ?_⟩
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd, Nat.cast_pow]
    simpa only [s, Nat.mul_add] using hh (2*n) (by lia)
  obtain ⟨N, hN⟩ := combine s hprime k hk
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp (hN n hn).symm
  refine ⟨z, ?_⟩
  rw [bridge, bridge]
  exact_mod_cast hz
