import OMAReductions.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H2_R2
import Mathlib

open Finset OMA.S_oeis_a262922

/-!
We work in progressions with step equal to the half-period. In the last
square-root length interval before a hypothetical failure, the odd terms
on that progression are all small. We show that almost all the corresponding
moduli split into two small factors, which contradicts the lcm estimate.
-/

namespace OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H2_R2_H3_R1

set_option maxHeartbeats 2600000 in
private lemma positiveTrace (R t B : ℕ) (hr : 7 ≤ R) :
    ∃ W : ℕ, ∀ (e b g : ℕ → ℕ) (k : ℕ), b k ≤ B →
      (∀ h ≥ k, e (h+1) = b h + 2*h+3+R) →
      (∀ h > k, g h ∣ e h ∧ g h ∣ 2*h+2) →
      (∀ h > k, (g h = 1 ∧ b h = e h + 2*h+2+R ∧ g (h+1) ≠ 1) ∨
        (2 ≤ g h ∧ e h = g h*b h)) →
      g (k+1+t) ≤ W := by
  let w := Nat.rec (motive := fun _ => ℕ) (B+R) (fun _ v => v+v*v*(2*R))
  refine ⟨w t,?_⟩
  intro e b g k hk add dv hs
  have bound {h P A C : ℕ} (hh : k < h) (hc : 0 < C)
      (he : P*e h = A*(2*h+2)+C) : g h ≤ C := by
    have hd := dvd_mul_of_dvd_right (dv h hh).1 P
    rw [he] at hd
    exact Nat.le_of_dvd hc ((Nat.dvd_add_right (dvd_mul_of_dvd_right (dv h hh).2 A)).mp hd)
  have rep : ∀ i : ℕ, ∃ P A C : ℕ, 0 < P ∧ P ≤ w i ∧ A ≤ 6*P ∧
      (g (k+1+i) = 1 → A ≤ 4*P) ∧ 0 < C ∧ C ≤ w i ∧
      P*e (k+1+i) = A*(2*(k+1+i)+2)+C := by
    intro i
    induction i with
    | zero =>
      refine ⟨1,1,b k+R-1,by omega,?_,by omega,by omega,by omega,?_,?_⟩
      · change 1 ≤ B+R
        omega
      · change b k+R-1 ≤ B+R
        omega
      · rw [Nat.add_zero,add k le_rfl,one_mul,one_mul]
        omega
    | succ i ih =>
      obtain ⟨P,A,C,hp,hw,ha,ha',hc,hc',he⟩ := ih
      let h := k+1+i
      have wstep : w (i+1) = w i+w i*w i*(2*R) := rfl
      have hsq : w i ≤ w i*w i := Nat.le_mul_of_pos_right _ (by omega)
      rw [← Nat.add_assoc (k+1) i, wstep]
      rcases hs h (by dsimp [h]; omega) with z|z
      · have h4 := ha' z.1
        have t0 : 2*A+3*P < C+P*(2*R) := by nlinarith only [hc,hp,h4,hr]
        refine ⟨P,A+2*P,C+P*(2*R)-(2*A+3*P),hp,by omega,by omega,
          fun hh => False.elim (z.2.2 hh),by omega,?_,?_⟩
        · have := Nat.mul_le_mul_right (2*R) (hw.trans hsq)
          omega
        · change P*e (h+1) = (A+2*P)*(2*(h+1)+2)+(C+P*(2*R)-(2*A+3*P))
          rw [add h (by dsimp [h]; omega),z.2.1]
          change P*e h = A*(2*h+2)+C at he
          have ht := Nat.sub_add_cancel t0.le
          nlinarith only [he,ht]
      · have hg := bound (P := P) (A := A) (C := C) (h := h) (by dsimp [h]; omega) hc he
        have pg := Nat.mul_le_mul_left P z.1
        have hm := Nat.mul_le_mul hw (hg.trans hc')
        have t0 : 2*A+P*g h < C+P*g h*R := by
          nlinarith only [ha,hc,pg,Nat.mul_le_mul_left (P*g h) hr]
        have hb : A+P*g h ≤ 4*(P*g h) := by omega
        refine ⟨P*g h,A+P*g h,C+P*g h*R-(2*A+P*g h),by omega,?_,by omega,
          fun _ => hb,by omega,?_,?_⟩
        · have := Nat.le_mul_of_pos_right (w i*w i) (show 0 < 2*R by omega)
          omega
        · have := Nat.mul_le_mul hm (show R ≤ 2*R by omega)
          omega
        · change P*g h*e (h+1) = (A+P*g h)*(2*(h+1)+2)+(C+P*g h*R-(2*A+P*g h))
          rw [add h (by dsimp [h]; omega)]
          change P*e h = A*(2*h+2)+C at he
          rw [z.2] at he
          have ht := Nat.sub_add_cancel t0.le
          nlinarith only [he,ht]
  obtain ⟨P,A,C,_,_,_,_,hc,hc',he⟩ := rep t
  exact (bound (by omega) hc he).trans hc'

private lemma carry {s i t : ℕ} {b : ℕ → ℕ}
    (step : ∀ j ≥ s, b j ≤ b (j+t) + 2*t)
    (h : ∃ r, i = s+r*t) :
    ∀ r, s+r*t ≤ i → b (s+r*t) ≤ b i + 2*(i-(s+r*t)) := by
  obtain ⟨z,rfl⟩ := h
  intro r hr
  by_cases ht : 0 < t
  · have hz : r ≤ z := Nat.le_of_mul_le_mul_right (by omega) ht
    clear hr
    induction z, hz using Nat.le_induction with
    | base => omega
    | succ z hz ih =>
      have h1 := step (s+z*t) (by omega)
      have h2 := Nat.mul_le_mul_right t hz
      rw [Nat.succ_mul z t,← Nat.add_assoc]
      omega
  · simp [show t = 0 by omega]

/-- In a short progression, at least a quarter of the terms resist balanced factorization. -/
def H1 : Prop :=
  ∀ (t C : ℕ) (_ht : 0 < t),
    ∃ K, ∀ n ≥ K, ∀ a : ℕ, n^2 ≤ a → a+4*n*t ≤ n^3 →
      ∀ bad : Finset ℕ, bad ⊆ range (4*n) → bad.card ≤ n →
      ∃ i < 4*n, i ∉ bad ∧ ¬ ∃ x y : ℕ, x ≤ C*n ∧ y ≤ C*n ∧ a+i*t = x*y

/-- Count changes in the gcd after truncating it at a small multiple of the square root. -/
def H2 : Prop :=
  ∀ (e b g : ℕ → ℕ) (s n t U w : ℕ)
    (_hn : 0 < n) (_hs : t ≤ s) (_hw : 401*t*n ≤ w) (_hw' : 4*t*U ≤ w)
    (_hw'' : w*U ≤ n^2) (_hp : 0 < w)
    (_size : ∀ i, s-t ≤ i → i ≤ s+4*n*t → n^2 ≤ e i ∧ e i ≤ 100*n^2)
    (_grow : ∀ i ≥ s-t, e i < e (i+t) ∧ b i ≤ b (i+t)+2*t)
    (_rel : ∀ i ≥ s-t, 0 < g i ∧ e i ≤ g i*b i ∧ (2 ≤ g i → e i = g i*b i)),
    ∃ bad : Finset ℕ, bad ⊆ range (4*n) ∧ bad.card ≤ n ∧
      ∀ r < 4*n, r ∉ bad → ∀ k, k ≤ s+r*t → s+r*t < k+t →
        min (g k) U = min (g (k+t)) U

/-- Trace one short segment with small divisors and bound the terminal gcd. -/
def H3 : Prop :=
  ∀ (R t : ℕ) (_ht : 0 < t),
    ∃ D, ∀ (e b g : ℕ → ℕ) (k j : ℕ), k < j → j ≤ k+t →
      (∀ i ≥ k, e (i+1) = b i + 2*i+3+R) →
      (∀ i, k < i → i < j → g i ≤ 2*t ∧
        ((g i = 1 ∧ b i = e i + 2*i+2+R) ∨ (2 ≤ g i ∧ e i = g i * b i))) →
      g j ∣ e j → g j ∣ 2*j+2 → D < b k → g j ≤ b k+D

/-- For the three smallest parameters the odd terms eventually leave every finite set. -/
def H4 : Prop :=
  ∀ (R u M t : ℕ), 4 ≤ R → R ≤ 6 → 0 < u → 0 < t →
    (∀ k ≥ M, (sequence R u (2*k+1)).gcd (2*k+3) = 1) →
    (∀ k ≥ M+1, sequence R u (2*k) < sequence R u (2*(k+t))) →
    ∀ D : ℕ, ∃ B : ℕ, ∀ i ≥ B, D < sequence R u (2*i+1)

set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H2_R2.H3 := by
  intro h1 h2 h3 h4
  have transfer (R K t : ℕ) (e b g : ℕ → ℕ) (ht : 0 < t)
      (dv : ∀ i, g i ∣ e i ∧ g i ∣ 2*i+2)
      (lo : ∀ i ≥ K, 2*i+2 ≤ e i)
      (inc : ∀ i ≥ K, e i < e (i+t))
      (hn : ∀ i ≥ K, e (i+1) = b i + 2*i+3+R)
      (hs : ∀ i ≥ K, (g i = 1 ∧ b i = e i + 2*i+2+R ∧ g (i+1) ≠ 1) ∨
        (2 ≤ g i ∧ e i = g i * b i))
      (diverges : ∀ D : ℕ, ∃ B : ℕ, ∀ i ≥ B, D < b i) :
      ∀ A : ℕ, ∃ B : ℕ, ∀ i ≥ B, A*g i < b i := by
    let C := e K + 10*R + 20
    have hC : C = e K + 10*R + 20 := rfl
    have upper : ∀ i ≥ K, e i ≤ 20*i+C ∧ (g i = 1 → e i + 2*R+5 ≤ 14*i+C) := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => omega
      | succ i hi ih =>
        have h := hn i hi
        rcases hs i hi with h' | h'
        · have ht' := ih.2 h'.1
          exact ⟨by omega, fun hh => False.elim (h'.2.2 hh)⟩
        · have hm := Nat.mul_le_mul_right (b i) h'.1
          rw [← h'.2] at hm
          omega
    have rel : ∀ i ≥ K, 0 < g i ∧ e i ≤ g i*b i ∧ (2 ≤ g i → e i = g i*b i) := by
      intro i hi
      rcases hs i hi with h|h
      · rw [h.1,one_mul]
        omega
      · omega
    have shift : ∀ i ≥ K, b i ≤ b (i+t)+2*t := by
      intro i hi
      have z := inc (i+1) (by omega)
      rw [show i+1+t = i+t+1 by omega,hn _ (by omega),hn _ (by omega)] at z
      omega
    obtain ⟨D,trace⟩ := h3 R t ht
    obtain ⟨B,big⟩ := diverges D
    intro A
    let V := 401*t
    let F := (100*A+1+10*t+200*V+D)
    obtain ⟨L,miss⟩ := h1 (2*t) F (by omega)
    let N := L+K+B+10*t+2*V+C+A+20
    refine ⟨N^2,?_⟩
    intro i hi
    by_contra! fail
    let n := Nat.sqrt i
    have nr : n^2 ≤ i := by rw [sq]; exact Nat.sqrt_le i
    have nr' : i < (n+1)^2 := Nat.lt_succ_sqrt' i
    have ng : L+K+B+10*t+2*V+C+A+20 ≤ n := Nat.le_sqrt.mpr (by simpa [sq] using hi)
    have np : 0 < n := by omega
    have nn : n ≤ n^2 := by nlinarith only [np]
    have ib : i ≤ 4*n^2 := by nlinarith only [np,nr']
    let s := i-4*n*t
    have margin : n^2+2*(4*n*t)+2*t ≤ 2*i := by
      have x := Nat.mul_le_mul_right n (show 10*t ≤ n by omega)
      nlinarith only [nr,x,Nat.le_mul_of_pos_left t np]
    have si : s+4*n*t = i := by dsimp [s]; omega
    have nn' : 2*n ≤ n^2 := by nlinarith only [show 2 ≤ n by omega]
    have sk : K+B+t ≤ s := by omega
    have size : ∀ j, s-t ≤ j → j ≤ s+4*n*t → n^2 ≤ e j ∧ e j ≤ 100*n^2 := by
      intro j hj hj'
      have := lo j (by omega)
      have := (upper j (by omega)).1
      omega
    have bound : b i ≤ (100*A+1)*n := by
      have hr := (rel i (by omega)).2.2
      have hh : 2 ≤ g i := by
        rcases hs i (by omega) with h|h
        · rw [h.1,Nat.mul_one] at fail
          have := lo i (by omega)
          omega
        · exact h.1
      have hh' := hr hh
      have hu := (size i (by omega) (by omega)).2
      have xx : b i ^ 2 ≤ A*(100*n^2) := by
        rw [sq]
        apply le_trans (Nat.mul_le_mul_right (b i) fail)
        rw [Nat.mul_assoc,← hh']
        exact Nat.mul_le_mul_left A hu
      have zz : A*(100*n^2) ≤ ((100*A+1)*n)^2 := by
        rw [mul_pow,← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by nlinarith)
      by_contra! hhx
      exact not_lt_of_ge (xx.trans zz) (Nat.pow_lt_pow_left hhx (by decide))
    let U := n/V
    have vp : 0 < V := by dsimp [V]; omega
    have vu : V*U ≤ n := Nat.mul_div_le n V
    have un : U ≤ n := Nat.div_le_self _ _
    have nu : n ≤ 2*V*U := by
      have x : n < (U+1)*V := (Nat.div_lt_iff_lt_mul vp).mp (by dsimp [U]; omega)
      nlinarith only [x,show 2*V ≤ n by omega]
    have u2 : 2 ≤ U := (Nat.le_div_iff_mul_le vp).mpr (by omega)
    have w1 : 4*t*U ≤ V*n := Nat.mul_le_mul (by dsimp [V]; omega) un
    have w2 : V*n*U ≤ n^2 := by
      rw [show V*n*U = n*(V*U) by ring,sq]
      exact Nat.mul_le_mul_left _ vu
    obtain ⟨bad,sub,card,good⟩ := h2 e b g s n t U (V*n) np (by omega) le_rfl w1 w2
      (by positivity) size (fun j hj => ⟨inc j (by omega),shift j (by omega)⟩)
      (fun j hj => rel j (by omega))
    have top : 2*s+2+4*n*(2*t) ≤ n^3 := by
      have z := Nat.mul_le_mul_right (n^2) (show 10 ≤ n by omega)
      nlinarith only [si,z,ib,nn,show 10 ≤ n by omega]
    obtain ⟨r,hr,hgood,impossible⟩ := miss n (by omega) (2*s+2) (by omega) top bad sub card
    let j := s+r*t
    have js : s ≤ j := Nat.le_add_right _ _
    have ji : j ≤ i := by
      have := Nat.mul_le_mul_right t hr.le
      dsimp [j]
      omega
    have oddsmall : b j ≤ (100*A+1+8*t)*n := by
      have z := carry (i := i) (s := s) (t := t) (b := b)
        (fun l hl => shift l (by omega)) ⟨4*n,si.symm⟩ r ji
      change b j ≤ b i + 2*(i-j) at z
      rw [Nat.add_mul (100*A+1),show 8*t*n = 2*(4*n*t) by ring]
      omega
    have dich : ∀ l, l ≤ j → j < l+t → 2*t < g l → U ≤ g l := by
      intro l hl hl' hl''
      have h := good r hr hgood l hl hl'
      by_contra! hh
      have h' : g l = g (l+t) := by omega
      have hd := (dv (l+t)).2
      rw [← h', show 2*(l+t)+2 = 2*l+2+2*t by omega] at hd
      have := Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dv l).2).mp hd)
      omega
    let S := (Ico (j-t) j).filter (fun l => l = j-t ∨ 2*t < g l)
    have ne : S.Nonempty :=
      ⟨j-t,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,by omega⟩,Or.inl rfl⟩⟩
    let k := S.max' ne
    obtain ⟨hk,hk'⟩ := mem_filter.mp (S.max'_mem ne)
    change k = j-t ∨ 2*t < g k at hk'
    have kk : j-t ≤ k ∧ k < j := mem_Ico.mp hk
    have gb : g j ≤ b k+D := by
      refine trace e b g k j kk.2 (by omega) (fun l hl => hn l (by omega)) ?_
        (dv j).1 (dv j).2 (big _ (by omega))
      intro l hl hl'
      constructor
      · by_contra! h
        have hm : l ∈ S := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hl'⟩,Or.inr h⟩
        have : l ≤ k := le_max' S _ hm
        omega
      · rcases hs l (by omega) with h|h
        · exact Or.inl ⟨h.1,h.2.1⟩
        · exact Or.inr h
    have gb' : g j ≤ F*n := by
      have dk := Nat.le_mul_of_pos_right D np
      by_cases h : k = j-t
      · have hl := shift k (by omega)
        rw [show k+t = j by omega] at hl
        have hm := Nat.le_mul_of_pos_right t np
        dsimp only [F]
        nlinarith only [gb,dk,hl,hm,oddsmall,Nat.zero_le (V*n)]
      · have ug := dich k kk.2.le (by omega) (hk'.resolve_left h)
        have e0 := (rel k (by omega)).2.2 (by omega)
        have h0 := (size k (by omega) (by omega)).2
        have bk : b k ≤ 200*V*n := by
          apply Nat.le_of_mul_le_mul_left _ (show 0 < U by omega)
          have h1' := Nat.mul_le_mul_right (b k) ug
          have h2' := Nat.mul_le_mul_right n nu
          nlinarith only [h1',h2',h0,e0]
        dsimp only [F]
        nlinarith only [gb,bk,dk,Nat.zero_le (A*n),Nat.zero_le (t*n),np]
    have gj := (rel j (by omega)).1
    have yy : (2*j+2)/g j ≤ b j := by
      apply Nat.le_of_mul_le_mul_left _ gj
      rw [Nat.mul_div_cancel' (dv j).2]
      exact (lo j (by omega)).trans (rel j (by omega)).2.1
    apply impossible
    refine ⟨g j,(2*j+2)/g j,gb',yy.trans (oddsmall.trans (Nat.mul_le_mul_right _ ?_)),?_⟩
    · dsimp [F]; omega
    · rw [Nat.mul_div_cancel' (dv j).2]
      dsimp [j]
      ring
  intro R u M t hr hu ht od inc
  let e := fun k => sequence R u (2*k)
  let b := fun k => sequence R u (2*k+1)
  let g := fun k => (e k).gcd (2*k+2)
  have add : ∀ k ≥ M, e (k+1) = b k + 2*k+3+R := by
    intro k hk
    dsimp [e,b]
    rw [show 2*(k+1) = 2*k+1+1 by omega,
        OMA.S_oeis_a262922.sequence.eq_2 R u (2*k+1), if_pos (od k hk)]
    omega
  have grow : ∀ k ≥ M+1, 2*k+2 ≤ e k := by
    intro k hk
    have h := add (k-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    omega
  suffices hs : ∀ i ≥ M+1, (g i = 1 ∧ b i = e i + 2*i+2+R ∧ g (i+1) ≠ 1) ∨
      (2 ≤ g i ∧ e i = g i * b i) by
    have dv : ∀ i, g i ∣ e i ∧ g i ∣ 2*i+2 :=
      fun _ => ⟨Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _⟩
    refine transfer R (M+1) t e b g ht dv grow inc (fun i hi => add i (by omega)) hs ?_
    by_cases hR : R ≤ 6
    · exact h4 R u M t hr hR hu ht od inc
    intro D
    obtain ⟨W,hw⟩ := positiveTrace R (t-1) (D+2*t) (by omega)
    refine ⟨M+1+t+W*D,?_⟩
    intro i hi
    by_contra! hf
    let k := i-t
    have hk : M+1 ≤ k := by dsimp [k]; omega
    have hi' : k+t = i := by dsimp [k]; omega
    have hb : b k ≤ D+2*t := by
      have h : e (k+1) < e (k+1+t) := inc (k+1) (by omega)
      rw [show k+1+t = i+1 by omega,add i (by omega),add k (by omega)] at h
      omega
    have h := hw e b g k hb (fun l hl => add l (by omega)) (fun l _ => dv l)
      (fun l hl => hs l (by omega))
    rw [show k+1+(t-1) = i by omega] at h
    have x := grow i (by omega)
    have y : e i ≤ g i*b i := by
      rcases hs i (by omega) with z|z
      · rw [z.1,one_mul]; omega
      · exact z.2.le
    have := y.trans (Nat.mul_le_mul h hf)
    omega
  intro k hk
  by_cases h : g k = 1
  · left
    have x : b k = e k + 2*k+2+R := by
      dsimp [b]
      rw [OMA.S_oeis_a262922.sequence.eq_2 R u (2*k), if_pos h]
      dsimp [e]
      omega
    have no2 : ¬ 2 ∣ e k := by
      intro he
      have hd : 2 ∣ g k := Nat.dvd_gcd he (by omega)
      omega
    have y := add k (by omega)
    have hd : 2 ∣ g (k+1) := Nat.dvd_gcd (by omega : 2 ∣ e (k+1)) (by omega)
    exact ⟨h,x,by omega⟩
  · right
    have hp : 0 < g k := Nat.gcd_pos_of_pos_right _ (by omega)
    refine ⟨by omega, ?_⟩
    change _ = _ * sequence R u (2*k+1)
    rw [OMA.S_oeis_a262922.sequence.eq_2 R u (2*k), if_neg h]
    exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm

end OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H2_R2_H3_R1
