import OMAStatements.S_oeis_a195415_c2
open OMA.S_oeis_a195415_c2 Function

namespace Bala
open Polynomial

lemma splitEval (f a b : ℤ[X]) :
    ∃ r s : ℤ[X], ∀ x y : ℤ, y^2 = eval x b →
      eval (eval x a + y) f = eval x r + y * eval x s ∧
      eval (eval x a - y) f = eval x r - y * eval x s := by
  induction f using Polynomial.induction_on with
  | C c => exact ⟨C c, 0, by simp⟩
  | add f g hf hg =>
    obtain ⟨r,s,h⟩ := hf
    obtain ⟨u,v,k⟩ := hg
    refine ⟨r+u,s+v,fun x y hy => ?_⟩
    simp only [eval_add, (h x y hy).1, (h x y hy).2, (k x y hy).1, (k x y hy).2]
    constructor <;> ring
  | monomial c n hf =>
    rw [pow_succ, ← mul_assoc]
    obtain ⟨r,s,h⟩ := hf
    refine ⟨a*r+b*s,r+a*s,fun x y hy => ?_⟩
    simp only [eval_mul, eval_X, eval_add, (h x y hy).1, (h x y hy).2, ← hy]
    constructor <;> ring

lemma evenAux (m : ℕ) (f : ℤ[X]) (c : ℤ) :
    4^m * c ∣ (step^[m] (fun j => c * eval (j^2) f)) 1 := by
  induction m generalizing f c with
  | zero => simp
  | succ m ih =>
    obtain ⟨r,s,h⟩ := splitEval f (X+1) (C 4*X)
    have e : step (fun j => c * eval (j^2) f) =
        fun j => 4*c * eval (j^2) (X*s) := by
      funext j
      have k := h (j^2) (2*j) (by simp; ring)
      simp only [eval_add, eval_X, eval_one] at k
      simp only [step]
      rw [show (j+1)^2 = j^2+1+2*j by ring, show (j-1)^2 = j^2+1-2*j by ring,
        k.1, k.2, eval_mul, eval_X]
      ring
    rw [iterate_succ_apply, e, pow_succ, mul_assoc]
    exact ih _ _

lemma oddAux (m : ℕ) (g : ℤ → ℤ) (f : ℤ[X]) (c : ℤ)
    (h : ∀ j, g (2*j) = c * eval j f) :
    4^m * c ∣ (step^[2*m+1] g) 1 := by
  induction m generalizing g f c with
  | zero =>
    simp only [pow_zero, one_mul, mul_zero, zero_add, iterate_one, step]
    exact ⟨eval 1 f - eval 0 f, by
      rw [show (1:ℤ)+1 = 2*1 by norm_num, show (1:ℤ)-1 = 2*0 by norm_num, h, h]
      ring⟩
  | succ m ih =>
    obtain ⟨r,s,k⟩ := splitEval f X 1
    rw [show 2*(m+1)+1 = (2*m+1)+1+1 by omega, iterate_succ_apply,
      iterate_succ_apply, pow_succ, mul_assoc]
    refine ih _ (X*(C 2*X*(r-f)+s)) _ ?_
    intro j
    have q := k j 1 (by simp)
    simp only [eval_X, one_mul] at q
    unfold step
    rw [show 2*j+1+1 = 2*(j+1) by ring, show 2*j+1-1 = 2*j by ring,
      show 2*j-1+1 = 2*j by ring, show 2*j-1-1 = 2*(j-1) by ring,
      h, h, h, q.1, q.2]
    simp only [eval_mul, eval_X, eval_add, eval_sub, eval_C]
    ring

lemma term (n : ℕ) (hn : 1 ≤ n) : ∃ a, IsTerm n a := by
  change 2 * (4:ℤ)^(n-1) ∣ _
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h := evenAux n (X^m) 1
    simp only [eval_pow, eval_X, ← pow_mul, one_mul, mul_one, two_mul, ← hm] at h
    apply dvd_trans _ h
    exact ⟨2, by conv => lhs; rw [show n = n-1+1 by omega, pow_succ]
                 ring⟩
  · subst n
    have h := oddAux m (fun j => j^(2*m+1)) (X^(2*m+1)) (2^(2*m+1))
      (by intro j; simp [mul_pow])
    rw [pow_succ, pow_mul] at h
    rw [Nat.add_sub_cancel, show (4:ℤ)^(2*m) = 4^m * 4^m by rw [two_mul, pow_add]]
    convert h using 1
    norm_num
    ring

variable {p : ℕ} [Fact p.Prime]
abbrev V (p : ℕ) := ZMod p → ZMod p

def T (f : V p) : V p := fun x => x * (f (x+1) - f (x-1))

lemma tadd (f g : V p) : T (f+g) = T f + T g := by
  ext x
  simp only [T, Pi.add_apply]
  ring

lemma tscale (a : ZMod p) (f : V p) : T (a • f) = a • T f := by
  ext x
  simp only [T, Pi.smul_apply, smul_eq_mul]
  ring

inductive E (d : ℕ) : V p → Prop where
  | zero : E d 0
  | eig (i : ℕ) (hi : i < d) (f : V p) (hf : T f = (2*(i : ZMod p)) • f) : E d f
  | add {f g : V p} : E d f → E d g → E d (f+g)
  | scale (a : ZMod p) {f : V p} : E d f → E d (a • f)

lemma enlarge {d e : ℕ} {f : V p} (h : E d f) (he : d ≤ e) : E e f := by
  induction h with
  | zero => exact .zero
  | eig i hi f hf => exact .eig i (by omega) f hf
  | add _ _ a b => exact .add a b
  | scale c _ a => exact .scale c a

lemma solveLower {d : ℕ} (hd : d < p) (hp : 2 < p) {f : V p} (h : E d f) :
    ∃ g : V p, E d g ∧ T g - (2*(d : ZMod p)) • g = f := by
  induction h with
  | zero => exact ⟨0, .zero, by ext; simp [T]⟩
  | eig i hi f hf =>
    have h2 : (2 : ZMod p) ≠ 0 := by
      exact_mod_cast (show ((2 : ℕ) : ZMod p) ≠ 0 by
        rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) hp)
    have hne : (i : ZMod p) ≠ d := by
      intro he
      have hv := congrArg ZMod.val he
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hi.trans hd),
        Nat.mod_eq_of_lt hd] at hv
      omega
    let c : ZMod p := 2*i - 2*d
    have hc : c ≠ 0 := sub_ne_zero.mpr (fun e => hne (mul_left_cancel₀ h2 e))
    refine ⟨c⁻¹ • f, .scale _ (.eig i hi f hf), ?_⟩
    rw [tscale, hf, smul_comm (2*(d : ZMod p)), ← smul_sub, ← sub_smul]
    exact inv_smul_smul₀ hc f
  | add _ _ a b =>
    obtain ⟨u,hu,eu⟩ := a
    obtain ⟨v,hv,ev⟩ := b
    refine ⟨u+v, .add hu hv, ?_⟩
    rw [tadd, smul_add, ← eu, ← ev]
    abel
  | scale c _ a =>
    obtain ⟨u,hu,eu⟩ := a
    exact ⟨c • u, .scale c hu, by rw [tscale, smul_comm (2*(d : ZMod p)), ← smul_sub, eu]⟩

def mon (p d : ℕ) : V p := fun x => x^d

lemma triangular (d : ℕ) :
    T (mon p (d+1)) - (2*((d+1 : ℕ) : ZMod p)) • mon p (d+1) =
    ∑ i ∈ Finset.range d, (((d+1).choose i : ZMod p) *
      (1 - (-1 : ZMod p)^(d+1-i))) • mon p (i+1) := by
  funext x
  simp only [T, mon, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [sub_eq_add_neg x 1, add_pow, add_pow, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.choose_succ_self_right,
    Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, pow_one, one_pow, mul_one, Nat.cast_one,
    Nat.cast_add]
  have e : ∀ a b c z : ZMod p, x * ((a + x^d * z + c) -
      (b + x^d * (-1) * z + c)) - 2*z*x^(d+1) = x*a - x*b := by intros; ring
  rw [e, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma esum {d : ℕ} (s : Finset ℕ) (f : ℕ → V p) (h : ∀ i ∈ s, E d (f i)) :
    E d (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact .add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

lemma basisMon (hp : 2 < p) (n : ℕ) (hn : n < p) : E (n+1) (mon p n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have low : E n (T (mon p n) - (2*(n : ZMod p)) • mon p n) := by
      cases n with
      | zero =>
        have e : T (mon p 0) - (2*((0 : ℕ) : ZMod p)) • mon p 0 = 0 := by
          ext; simp [mon,T]
        rw [e]
        exact .zero
      | succ d =>
        rw [triangular]
        apply esum
        intro i hi
        have : i < d := Finset.mem_range.mp hi
        exact .scale _ (enlarge (ih (i+1) (by omega) (by omega)) (by omega))
    obtain ⟨g,hg,eg⟩ := solveLower hn hp low
    have e : T (mon p n - g) = (2*(n : ZMod p)) • (mon p n - g) := by
      rw [sub_eq_add_neg, ← neg_one_smul (ZMod p) g, tadd, tscale, neg_one_smul,
        neg_one_smul, smul_add, smul_neg]
      rw [show T g = _ from (sub_eq_iff_eq_add.mp eg)]
      abel
    simpa using E.add (E.eig n (Nat.lt_succ_self n) _ e)
      (enlarge hg (Nat.le_succ n))

lemma powerT {d : ℕ} {f : V p} (h : E d f) : T^[p] f = T f := by
  have hadd (m : ℕ) (u v : V p) : T^[m] (u+v) = T^[m] u + T^[m] v := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [iterate_succ_apply', ih, tadd]
  have hs (m : ℕ) (c : ZMod p) (u : V p) : T^[m] (c • u) = c • T^[m] u := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [iterate_succ_apply', ih, tscale]
  induction h with
  | zero =>
    have e : T (0 : V p) = 0 := by ext; simp [T]
    rw [e]
    exact iterate_fixed e _
  | eig i hi f hf =>
    have aux (m : ℕ) : T^[m] f = (2*(i : ZMod p))^m • f := by
      induction m with
      | zero => simp
      | succ m ih => rw [iterate_succ_apply', ih, tscale, hf, smul_smul, pow_succ]
    rw [aux, ZMod.pow_card, hf]
  | add _ _ a b => rw [hadd, a, b, tadd]
  | scale c _ a => rw [hs, a, tscale]

lemma monPeriod (_hp : 2 < p) (n : ℕ) (hn : 1 ≤ n) :
    mon p (n+(p-1)) = mon p n := by
  funext x
  unfold mon
  rw [pow_add]
  by_cases hx : x = 0
  · rw [hx, zero_pow (by omega : n ≠ 0), zero_mul]
  rw [ZMod.pow_card_sub_one_eq_one hx, mul_one]

lemma allMon (hp : 2 < p) (n : ℕ) : T^[p] (mon p n) = T (mon p n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < p
    · exact powerT (basisMon hp n hn)
    have e := monPeriod hp (n-(p-1)) (by omega)
    rw [Nat.sub_add_cancel (by omega : p-1 ≤ n)] at e
    rw [e]
    exact ih _ (by omega)

lemma castIter (m n : ℕ) (j : ℤ) :
    ((step^[m] (fun k => k^n) j : ℤ) : ZMod p) = T^[m] (mon p n) j := by
  induction m generalizing j with
  | zero => simp [mon]
  | succ m ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    simp only [step, T, Int.cast_mul, Int.cast_sub, ih, Int.cast_add, Int.cast_one]

lemma residues (hp : 2 < p) (n : ℕ) (hn : 1 ≤ n) (a b : ℤ)
    (ha : IsTerm n a) (hb : IsTerm (n+(p-1)) b) : (a : ZMod p) = b := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast (show ((2 : ℕ) : ZMod p) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) hp)
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2*2 by norm_num]
    exact mul_ne_zero h2 h2
  have eq : T^[n+(p-1)] (mon p (n+(p-1))) = T^[n] (mon p n) := by
    rw [monPeriod hp n hn, show n+(p-1) = (n-1)+p by omega, iterate_add_apply,
      allMon hp, ← iterate_succ_apply, show (n-1).succ = n by omega]
  have e := congrFun eq ((1 : ℤ) : ZMod p)
  unfold IsTerm at ha hb
  rw [← castIter, ← castIter, ha, hb] at e
  push_cast at e
  rw [show n+(p-1)-1 = (n-1)+(p-1) by omega, pow_add,
    ZMod.pow_card_sub_one_eq_one h4, mul_one] at e
  exact mul_left_cancel₀ (mul_ne_zero h2 (pow_ne_zero _ h4)) e.symm

end Bala

theorem OMA.solution : type_of% @OMA.S_oeis_a195415_c2.main := by
  intro p prime hp n hn
  let : Fact p.Prime := ⟨prime⟩
  obtain ⟨a,ha⟩ := Bala.term n hn
  obtain ⟨b,hb⟩ := Bala.term (n+(p-1)) (by omega)
  exact ⟨a,b,ha,hb,(ZMod.intCast_eq_intCast_iff a b p).mp (Bala.residues hp n hn a b ha hb)⟩
