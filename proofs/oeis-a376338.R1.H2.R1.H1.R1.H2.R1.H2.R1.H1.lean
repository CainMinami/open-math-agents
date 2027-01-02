import OMAReductions.R_oeis_a376338_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @JieMing-0625 and @HelpfulEngineer
-- Odd prime powers by a totient deficit. Even prime powers by the cubic size bound.

namespace PhiOdd

open Finset OMA.S_oeis_a376338

/-- Gauss's identity over a proper divisor leaves at least the
full totient of the original number outside that subsum. -/
lemma missing {n a : ℕ} (ha : a ∣ n) (lt : a < n) : a + n.totient ≤ n := by
  have hn : n ∈ n.divisors := Nat.mem_divisors_self _ (by omega)
  have sub : a.divisors ⊆ n.divisors.erase n := by
    intro d hd
    obtain ⟨dv, ne⟩ := Nat.mem_divisors.mp hd
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero ne) dv
    exact mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨dv.trans ha, by omega⟩⟩
  calc
    _ = a.divisors.sum Nat.totient + n.totient := by rw [Nat.sum_totient]
    _ ≤ (n.divisors.erase n).sum Nat.totient + n.totient :=
      Nat.add_le_add_right (sum_le_sum_of_subset sub) _
    _ = n := by rw [sum_erase_add _ _ hn, Nat.sum_totient]

/-- A primitive cube root modulo the whole odd part.
This works even when the modulus has several prime divisors. -/
lemma cube {m x : ℕ} (hm : 3 < m) (eq : x ^ 2 + x + 1 = 3 * m) :
    3 ∣ m.totient := by
  let z : ZMod m := x
  have hz : z ^ 2 + z + 1 = 0 := by
    have h : m ∣ x ^ 2 + x + 1 := ⟨3, by rw [eq, mul_comm]⟩
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, z] using
      (ZMod.natCast_eq_zero_iff _ _).mpr h
  have ne : z ≠ 1 := by
    intro h
    rw [h] at hz
    have zero : ((3 : ℕ) : ZMod m) = 0 := by
      convert hz using 1
      norm_num
    have d := (ZMod.natCast_eq_zero_iff _ _).mp zero
    exact hm.not_ge (Nat.le_of_dvd (by decide) d)
  have pow : z ^ 3 = 1 := by
    calc
      _ = (z ^ 2 + z + 1) * (z - 1) + 1 := by ring
      _ = 1 := by rw [hz, zero_mul, zero_add]
  let u : (ZMod m)ˣ := ⟨z, z ^ 2, by rw [← pow, show z * z ^ 2 = z ^ 3 by ring],
    by rw [← pow_succ]; exact pow⟩
  have hu : u ≠ 1 := fun h => ne (congrArg Units.val h)
  have h3 : u ^ 3 = 1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using pow)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [← orderOf_eq_prime h3 hu]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_totient u)

lemma three {j m : ℕ} (hj : 0 < j) (eq : 3 ^ (2 * j + 1) + 1 = 4 * m) :
    3 ∣ m.totient := by
  have hm : 3 < m := by
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 3 ≤ 2 * j + 1)
    omega
  obtain ⟨x, hx⟩ := (show Odd (3 ^ (j + 1) : ℕ) from (show Odd (3 : ℕ) by decide).pow)
  apply cube (x := x) hm
  have pw : (2 * x + 1) ^ 2 = 3 * 3 ^ (2 * j + 1) := by
    rw [← hx, ← pow_mul, show (j + 1) * 2 = 2 * j + 1 + 1 by omega, pow_succ, mul_comm]
  nlinarith

lemma odd_part {p j m : ℕ} (h4 : p % 4 = 3)
    (eq : p ^ (2 * j + 1) + 1 = 4 * m)
    (term : p ^ (2 * j) * (p - 1) = 2 * (4 * m).totient + 2) : Odd m := by
  by_contra no
  have dvd : 8 ∣ 4 * m := by
    obtain ⟨a, ha⟩ := Nat.not_odd_iff_even.mp no
    exact ⟨a, by omega⟩
  have hd := (show 4 ∣ Nat.totient 8 by decide).trans (Nat.totient_dvd_of_dvd dvd)
  have sq : p ^ 2 % 8 = 1 := by
    rcases (show p % 8 = 3 ∨ p % 8 = 7 by omega) with h | h <;> norm_num [pow_two, Nat.mul_mod, h]
  have pw : p ^ (2 * j) % 8 = 1 := by rw [pow_mul, Nat.pow_mod, sq, one_pow]; decide
  have rem : p ^ (2 * j + 1) % 8 = p % 8 := by
    rw [pow_succ, Nat.mul_mod, pw, one_mul, Nat.mod_mod]
  have h : (p ^ (2 * j) * (p - 1)) % 8 = 6 := by
    rw [Nat.mul_mod, pw, one_mul, Nat.mod_mod]
    omega
  omega

/-- When p > 3, the divisor a = (p^(2j+1)+1)/(p+1) alone
already forces too large a deficit from the totient. -/
lemma large {p j m a : ℕ} (hp : 3 < p) (hj : 0 < j) (h4 : p % 4 = 3)
    (eq : p ^ (2 * j + 1) + 1 = 4 * m) (ha : 4 * m = (p + 1) * a)
    (term : p ^ (2 * j) * (p - 1) = 4 * m.totient + 2) : False := by
  have hpos : 0 < a := by
    by_contra! z
    rw [show a = 0 by omega, mul_zero] at ha
    omega
  obtain ⟨b, hb⟩ := (show 4 ∣ p + 1 by omega)
  have key : m = a * b := by nlinarith
  have sm := missing (show a ∣ m from ⟨b, key⟩) (by nlinarith [show 2 ≤ b by omega])
  rw [pow_succ] at eq
  have ht : 4 * a ≤ p ^ (2 * j) + 3 := by
    have lift : p ^ (2 * j) * (p - 1) + p ^ (2 * j) = p ^ (2 * j) * p := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    nlinarith
  have h := Nat.mul_le_mul_left (p + 1) ht
  have he : 1 < p ^ (2 * j) := Nat.one_lt_pow (by omega) (by omega)
  nlinarith [show 0 < (3 * p - 1) * (p ^ (2 * j) - 1) from Nat.mul_pos (by omega) (by omega),
    Nat.sub_add_cancel (show 1 ≤ 3 * p by omega), Nat.sub_add_cancel he.le]

theorem odd_false (p j : ℕ) (hp : p.Prime) (h4 : p % 4 = 3) (hj : 0 < j)
    (term : IsTerm (p ^ (2 * j + 1))) : False := by
  have odd : Odd (2 * j + 1) := ⟨j, rfl⟩
  have dv : p + 1 ∣ p ^ (2 * j + 1) + 1 := by
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow p 1
  obtain ⟨m, eq⟩ := (show 4 ∣ p + 1 by omega).trans dv
  have h : (p ^ (2 * j + 1)).totient = 2 * (p ^ (2 * j + 1) + 1).totient + 2 := by
    exact_mod_cast (show ((p ^ (2 * j + 1)).totient : ℚ) =
        2 * ((p ^ (2 * j + 1) + 1).totient : ℚ) + 2 from by linarith [term.2])
  rw [Nat.totient_prime_pow_succ hp, eq] at h
  have hm := odd_part h4 eq h
  have hc : Nat.Coprime 4 m := hm.coprime_two_left.pow_left 2
  rw [Nat.totient_mul hc, show Nat.totient 4 = 2 by decide, ← mul_assoc] at h
  rcases eq_or_lt_of_le (show 3 ≤ p by omega) with hh | hh
  · subst p
    have hd := three hj eq
    have h3 : 3 ∣ 3 ^ (2 * j) := dvd_pow_self _ (by omega)
    omega
  obtain ⟨a, ha⟩ := dv
  exact large hh hj h4 eq (eq.symm.trans ha) h



end PhiOdd

namespace EvenCut
open Finset OMA.S_oeis_a376338

theorem totient_mul_prime_le {q : ℕ} (hq : q.Prime) (r : ℕ) :
    (q * r).totient ≤ (q - 1) * r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hz : r = 0
    · simp [hz]
    by_cases hdiv : q ∣ r
    · obtain ⟨a, rfl⟩ := hdiv
      have ha : 0 < a := by
        by_contra! hn
        have : a = 0 := by omega
        simp [this] at hz
      have hlt : a < q * a := by nlinarith [hq.two_le]
      rw [Nat.totient_mul_of_prime_of_dvd hq (dvd_mul_right q a)]
      exact (Nat.mul_le_mul_left q (ih a hlt)).trans_eq (by ring)
    · rw [Nat.totient_mul (hq.coprime_iff_not_dvd.mpr hdiv), Nat.totient_prime hq]
      exact Nat.mul_le_mul_left _ (Nat.totient_le r)



theorem large_factor {p P m q : ℕ} (hp : 7 ≤ p) (hb : p^2 ≤ P)
    (hm : 2*m = p*P+1) (ht : P*(p-1) = 2*m.totient+2)
    (hq : q.Prime) (hd : q ∣ m) : p < q := by
  obtain ⟨r,rfl⟩ := hd
  have le := totient_mul_prime_le hq r
  have hq1 : q-1+1 = q := by have := hq.two_le; omega
  have hp1 : p-1+1 = p := by omega
  have hr : 2*r ≤ P+3 := by
    nlinarith only [le,hm,ht,congrArg (fun x => x*r) hq1,congrArg (fun x => P*x) hp1]
  have hge : p ≤ q := by
    by_contra! h
    nlinarith only [hm,hb,Nat.mul_le_mul_left q hr, Nat.mul_le_mul_right (P+3) (show q+1 ≤ p from h), Nat.mul_le_mul_left p hp]
  by_contra! h
  have he : p = q := by omega
  subst q
  have div : p ∣ p*P+1 := hm ▸ (dvd_mul_of_dvd_right (dvd_mul_right p r) 2)
  have := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_right (dvd_mul_right p P)).mp div)
  omega

theorem square_free {p P m : ℕ} (hp : p%8 = 7) (hb : p^2 ≤ P)
    (hm : 2*m = p*P+1) (ht : P*(p-1) = 2*m.totient+2) : Squarefree m := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q pr hd
  have hq := pr
  have div : q ∣ m := (dvd_mul_right q q).trans hd
  have big := large_factor (by omega : 7 ≤ p) hb hm ht hq div
  have hφ : q ∣ m.totient := by
    apply dvd_trans _ (Nat.totient_dvd_of_dvd hd)
    rw [Nat.totient_mul_of_prime_of_dvd hq dvd_rfl]
    exact dvd_mul_right _ _
  have hsub : p-1+1 = p := by omega
  have ident : 2*m*(p-1) = 2*m.totient*p + (3*p-1) := by
    nlinarith only [congrArg (fun x => x*(p-1)) hm,congrArg (fun x => x*p) ht,
      hsub,show 3*p-1+1=3*p by omega]
  have dq : q ∣ 3*p-1 := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hφ 2) p)).mp
    rw [← ident]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right div 2) _
  have co : Nat.Coprime 4 q := (hq.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd (by decide : 0 < 4) h; omega)).symm
  have := Nat.le_of_dvd (by omega : 0 < 3*p-1)
    (co.mul_dvd_of_dvd_of_dvd (by omega) dq)
  omega



/-- All the small denominators belong to the same remaining set. -/
private theorem tail_cost (S : Finset ℕ) (r : ℕ) (hr : ∀ q ∈ S, r ≤ q)
    (hp : ∀ q ∈ S, 1 ≤ q) :
    r * (∏ q ∈ S, q) ≤ S.card * (∏ q ∈ S, q) + r * (∏ q ∈ S, (q-1)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hn ih =>
    have hq := hr q (mem_insert_self _ _)
    have hq1 := hp q (mem_insert_self _ _)
    have hd : (∏ x ∈ S, (x-1)) ≤ ∏ x ∈ S, x :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun x _ => Nat.sub_le x 1)
    specialize ih (fun p h => hr p (mem_insert_of_mem h)) (fun p h => hp p (mem_insert_of_mem h))
    rw [prod_insert hn, prod_insert hn, card_insert_of_notMem hn]
    generalize (∏ x ∈ S, x) = P, (∏ x ∈ S, (x-1)) = D at *
    calc
      _ = q * (r * P) := by ring
      _ ≤ q * (S.card * P + r * D) := Nat.mul_le_mul_left _ ih
      _ = S.card * (q * P) + r * D + r * ((q-1)*D) := by
        obtain ⟨x,hx⟩ : ∃ x, q = x+1 := ⟨q-1,by omega⟩
        rw [hx,Nat.add_sub_cancel]
        ring
      _ ≤ S.card * (q * P) + q * P + r * ((q-1)*D) :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul hq hd) _) _
      _ = _ := by ring

private theorem step_limit {S : Finset ℕ} {r a b f : ℕ}
    (hmin : ∀ q ∈ S, r ≤ q) (hs : ∀ q ∈ S, 1 ≤ q)
    (hgap : b * (∏ q ∈ S, (q-1)) ≤ a * (∏ q ∈ S, q))
    (hb : b = a+f) : r*f ≤ S.card*b := by
  have h := tail_cost S r hmin hs
  have hpos : 0 < ∏ q ∈ S, q := prod_pos (fun q h => hs q h)
  generalize (∏ x ∈ S, x) = P, (∏ x ∈ S, (x-1)) = D at *
  apply Nat.le_of_mul_le_mul_right _ hpos
  apply Nat.le_of_add_le_add_right (b := r * (b*D))
  calc
    _ ≤ r*f*P + r*(a*P) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hgap) _
    _ = r*P*b := by rw [hb]; ring
    _ ≤ (S.card*P + r*D)*b := Nat.mul_le_mul_right _ h
    _ = _ := by ring

/-- Control the square of the numerator divided by the positive gap.
    The small factor (g−1) is kept in the comparison until the last step. -/
private theorem square_step {a b f r g v : ℕ} (hf : 0 < f) (hb : b = a+f)
    (hg : 0 < g) (hid : f*r = g+b)
    (hs : g+b+b ≤ b*b) (hv : b^2 ≤ f*v) :
    (b*(r-1))^2 ≤ g*(v^2) := by
  have he : f*(r-1) = g+a := by rw [Nat.mul_sub, Nat.mul_one, hid]; omega
  have hcomp : (g+a)^2 ≤ g*b^2 := by
    obtain ⟨z, hz⟩ : ∃ z, g = z+1 := ⟨g-1,by omega⟩
    calc
      _ ≤ (b+z)^2 := Nat.pow_le_pow_left (by omega) _
      _ = b^2 + z*(b+b+z) := by ring
      _ ≤ b^2 + z*(b*b) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
      _ = _ := by rw [hz]; ring
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hf 2)
  calc
    f^2 * (b*(r-1))^2 = b^2 * (f*(r-1))^2 := by ring
    _ = b^2 * (g+a)^2 := by rw [he]
    _ ≤ b^2 * (g*b^2) := Nat.mul_le_mul_left _ hcomp
    _ = g * (b^2)^2 := by ring
    _ ≤ g * (f*v)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _)
    _ = _ := by ring

/-- A small terminal excess controls all proper prefixes. The estimate
    uses the *same* next denominator for both products. -/
theorem crossing_bound (S : Finset ℕ) (a b f v d : ℕ)
    (hs : ∀ q ∈ S, 3 ≤ q) (hc : S.card < b)
    (hb : b = a + f) (hf : 0 < f) (hv : b^2 ≤ f*v)
    (hd : d < 2*b)
    (heq : b * (∏ q ∈ S, (q-1)) + d = a * (∏ q ∈ S, q)) :
    a * (∏ q ∈ S, q) ≤ v^(2^(S.card-1)) := by
  induction S using Finset.induction_on_min generalizing a b f v with
  | empty =>
    simp only [prod_empty, mul_one] at heq
    omega
  | insert r T hmin ih =>
    have hr := hs r (mem_insert_self _ _)
    have hn : r ∉ T := fun hr => lt_irrefl _ (hmin r hr)
    have hT : ∀ q ∈ T, 3 ≤ q := fun q h => hs q (mem_insert_of_mem h)
    have hmin' : ∀ q ∈ insert r T, r ≤ q := by
      intro q hq
      rcases mem_insert.mp hq with h|h
      · exact h.ge
      exact (hmin q h).le
    have hstep := step_limit hmin' (fun q h => (by have := hs q h; omega))
      (show b * (∏ q ∈ insert r T, (q-1)) ≤ a * (∏ q ∈ insert r T, q) by omega) hb
    rw [card_insert_of_notMem hn] at hc hstep ⊢
    rw [prod_insert hn, prod_insert hn, ← mul_assoc, ← mul_assoc] at heq
    rw [prod_insert hn, ← mul_assoc]
    rcases T.eq_empty_or_nonempty with h|h
    · subst T
      simp only [card_empty,zero_add,one_mul] at hstep
      simp only [card_empty,zero_add,Nat.sub_self,pow_zero,pow_one,prod_empty,mul_one]
      apply Nat.le_of_mul_le_mul_left _ hf
      calc
        f*(a*r) = a*(r*f) := by ring
        _ ≤ b*b := Nat.mul_le_mul (by omega) hstep
        _ ≤ _ := by simpa [pow_two] using hv
    have hB : 2*b ≤ b*(r-1) := by
      rw [mul_comm 2]
      exact Nat.mul_le_mul_left _ (by omega)
    have hlt : a*r < b*(r-1) := by
      by_contra! hbad
      have hcost : (∏ q ∈ T,(q-1))+1 ≤ ∏ q ∈ T,q :=
        Finset.prod_lt_prod_of_nonempty (f := fun r : ℕ => r-1) (g := fun r => r)
          (fun q hq => by have := hT q hq; omega)
          (fun q hq => by have := hT q hq; omega) h
      have hint := Nat.mul_le_mul hbad hcost
      rw [Nat.mul_add,Nat.mul_one] at hint
      omega
    let g := b*(r-1)-a*r
    have hg : 0 < g := Nat.sub_pos_of_lt hlt
    have hnext : b*(r-1) = a*r + g := by unfold g; omega
    have hfg : f*r = g+b := by
      have ht : r*f = f*r := mul_comm _ _
      rw [Nat.mul_sub,Nat.mul_one] at hnext
      have : b ≤ b*r := Nat.le_mul_of_pos_right _ (by omega)
      have : b*r = a*r+f*r := by rw [hb,add_mul]
      omega
    have hlim : g+b+b ≤ b*b := by
      have h' := Nat.mul_le_mul_right b (show T.card+1+1 ≤ b by omega)
      rw [add_mul,one_mul] at h'
      rw [mul_comm f r] at hfg
      omega
    have hsq := square_step hf hb hg hfg hlim hv
    have hrec := ih (a*r) (b*(r-1)) g (v^2) hT (by omega) hnext hg hsq (by omega) heq
    have hpos := Finset.card_pos.mpr h
    rw [← pow_mul, show 2 * 2^(T.card-1) = (2:ℕ)^T.card by
      rw [← pow_succ',Nat.sub_add_cancel hpos]] at hrec
    simpa only [Nat.add_sub_cancel] using hrec

/-- If every candidate is at least p+2, the first positive gap is at
    least two. Keeping this gap improves the base of the power bound. -/
theorem first_gap_bound (S : Finset ℕ) (p d : ℕ) (hp : 5 ≤ p) (ho : Odd p)
    (hs : ∀ q ∈ S, p+2 ≤ q) (hc : 2*S.card ≤ p) (hd : d < 2*p)
    (hgap : p * (∏ q ∈ S, (q-1)) + d = (p-1) * (∏ q ∈ S, q)) :
    (p-1) * (∏ q ∈ S, q) ≤ (p^2 * ((p+1)^2 / 2))^(2^(S.card-2)) := by
  have hne : S.Nonempty := by
    by_contra! h
    rw [h,prod_empty,prod_empty,mul_one,mul_one] at hgap
    omega
  let r := S.min' hne
  have hr : r ∈ S := S.min'_mem hne
  have hr0 := hs r hr
  have hs0 : ∀ q ∈ S, 1 ≤ q := fun q h => by have := hs q h; omega
  have hmin : ∀ q ∈ S, r ≤ q := fun q h => S.min'_le q h
  have hr1 : r ≤ S.card * p := by
    have hh := step_limit hmin hs0
      (show p * (∏ q ∈ S, (q-1)) ≤ (p-1) * (∏ q ∈ S, q) by omega)
      (by omega : p=p-1+1)
    simpa using hh
  have hr2 : 2*r ≤ p*p := by
    have := Nat.mul_le_mul_right p hc
    rw [mul_assoc] at this
    omega
  let T := S.erase r
  have htc : T.card = S.card - 1 := card_erase_of_mem hr
  have hB : p ≤ p*(r-1) := Nat.le_mul_of_pos_right _ (by omega)
  have hsum : p*(r-1) = (p-1)*r + (r-p) := by
    rw [Nat.mul_sub, Nat.mul_one,Nat.sub_mul,Nat.one_mul]
    have hp1 := Nat.le_mul_of_pos_left r (show 0 < p by omega)
    have hp2 := Nat.le_mul_of_pos_right p (show 0 < r by omega)
    omega
  have hquad : 2*(r-1)^2 ≤ (r-p)*(p+1)^2 := by
    obtain ⟨z,hz⟩ : ∃ z, r = p+2+z := ⟨r-(p+2),by omega⟩
    have haux : 2*(2*p+2+z) ≤ (p+1)^2 := by nlinarith only [hr2,hz]
    calc
      _ = 2*(p+1)^2 + z*(2*(2*p+2+z)) := by rw [show r-1=p+1+z by omega]; ring
      _ ≤ 2*(p+1)^2 + z*(p+1)^2 := Nat.add_le_add_left (Nat.mul_le_mul_left z haux) _
      _ = _ := by rw [show r-p=2+z by omega];ring
  have hwt : (p*(r-1))^2 ≤ (r-p)*(p^2*((p+1)^2/2)) := by
    have h2 : 2 ∣ (p+1)^2 := dvd_pow (even_iff_two_dvd.mp ho.add_one) (by decide : (2:ℕ) ≠ 0)
    have hh := Nat.mul_div_cancel' h2
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ) by decide)
    calc
      _ = p^2 * (2*(r-1)^2) := by ring
      _ ≤ p^2 * ((r-p)*(p+1)^2) := Nat.mul_le_mul_left _ hquad
      _ = p^2 * ((r-p)*(2*((p+1)^2/2))) := by rw [hh]
      _ = _ := by ring
  have heq : p*(r-1)*(∏ q ∈ T,(q-1)) + d = (p-1)*r*(∏ q ∈ T,q) := by
    rw [← mul_prod_erase _ _ hr, ← mul_prod_erase _ (fun q => q) hr] at hgap
    rw [mul_assoc, mul_assoc (p-1)]
    exact hgap
  have hh := crossing_bound T ((p-1)*r) (p*(r-1)) (r-p) (p^2*((p+1)^2/2)) d
    (fun q h => by have := hs q (mem_of_mem_erase h); omega) (by omega) hsum
    (by omega) hwt (by omega) heq
  rw [htc,Nat.sub_sub] at hh
  rw [← mul_prod_erase _ (fun q => q) hr, ← mul_assoc]
  exact hh

private theorem root_neg {p a q : ℕ} (hd : q ∣ p^a+1) :
    (p : ZMod q)^a = -1 := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using
    (ZMod.natCast_eq_zero_iff _ _).mpr hd

/-- Compare the two ways to raise p to the same exponent. -/
private theorem root_power {p a q : ℕ} (hq : q.Prime) (h2 : 2 < q)
    (hd : q ∣ p^a+1) (ha : 0 < a) (t : ℕ) (ht : 2^t ∣ a) :
    2^(t+1) ∣ q-1 := by
  induction t with
  | zero =>
    have ho := hq.eq_two_or_odd.resolve_left (by omega)
    rw [Nat.pow_one]
    omega
  | succ t ih =>
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨u,hu⟩ := ht
    obtain ⟨v,hv⟩ := ih ((pow_dvd_pow 2 (by omega : t ≤ t+1)).trans ⟨u,hu⟩)
    have hz := root_neg hd
    have hx : (p : ZMod q) ≠ 0 := by
      intro h
      rw [h, zero_pow ha.ne'] at hz
      exact neg_ne_zero.mpr one_ne_zero hz.symm
    have hrel : (-1 : ZMod q)^v = 1 := by
      rw [← hz, ← pow_mul, show a*v=(q-1)*u by rw [hu,hv]; ring, pow_mul,
        ZMod.pow_card_sub_one_eq_one hx, one_pow]
    rcases Nat.even_or_odd v with hev|hod
    · rw [hv, pow_succ (2:ℕ) (t+1)]
      exact Nat.mul_dvd_mul (dvd_refl _) (even_iff_two_dvd.mp hev)
    rw [hod.neg_pow,one_pow] at hrel
    have hzero : ((2 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination -hrel
    exact False.elim (h2.not_ge (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 2 q).mp hzero)))

/-- The odd unit after cancelling p+1 from p^(a-1)(p-1)-2. -/
private theorem odd_cofactor {p a : ℕ} (hp : 3 ≤ p) (ho : Odd p)
    (ha : 2 ≤ a) (he : Even a) :
    ∃ u : ℕ, Odd u ∧ p^(a-1)*(p-1) = (p+1)*u+2 := by
  obtain ⟨k,hk⟩ : ∃ k, a = 2*k+2 := by
    obtain ⟨t,ht⟩ := he
    exact ⟨t-1,by omega⟩
  have hmod : 1 ≡ p^2 [MOD p+1] := by
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mpr
    refine ⟨p-1, ?_⟩
    apply Nat.sub_eq_of_eq_add
    obtain ⟨t,ht⟩ : ∃ t : ℕ, p = t+1 := ⟨p-1,by omega⟩
    rw [ht,Nat.add_sub_cancel]
    ring
  have hv : p+1 ∣ p^(2*k)-1 := by
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp
    simpa only [one_pow, ← pow_mul] using hmod.pow k
  obtain ⟨z,hz⟩ := hv
  have hz' : p^(2*k) = (p+1)*z+1 := by
    have : 1 ≤ p^(2*k) := Nat.one_le_pow _ _ (by omega)
    omega
  refine ⟨p-2+p*(p-1)*z, ?_, ?_⟩
  · have oe : Even (p-1) := by rw [Nat.even_iff]; rw [Nat.odd_iff] at ho; omega
    exact Odd.add_even (by rw [Nat.odd_iff]; rw [Nat.odd_iff] at ho; omega)
      ((oe.mul_left p).mul_right z)
  rw [hk,show 2*k+2-1=2*k+1 by omega,pow_succ,hz']
  obtain ⟨u,hpu⟩ : ∃ u, p = u+2 := ⟨p-2,by omega⟩
  rw [hpu, show u+2-1=u+1 by omega, show u+2-2=u by omega]
  ring

private theorem support_divisor {p a m : ℕ} (hp : 3 ≤ p) (ho : Odd p)
    (ha : 2 ≤ a) (he : Even a) (hm : 2*m=p^a+1)
    (ht : p^(a-1)*(p-1)=2*m.totient+2)
    (large : ∀ q ∈ m.primeFactors, p < q) (t : ℕ) (hd : 2^t ∣ a) :
    2^((t+1)*m.primeFactors.card+1) ∣ p+1 := by
  have hv : (∏ _q ∈ m.primeFactors, 2^(t+1)) ∣ ∏ q ∈ m.primeFactors, (q-1) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    have hq2 := large q hq
    have hqm : q ∣ p^a+1 := hm ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) 2
    exact root_power (Nat.prime_of_mem_primeFactors hq) (by omega) hqm (by omega) t hd
  rw [Finset.prod_const, ← pow_mul] at hv
  have hφ : 2^((t+1)*m.primeFactors.card) ∣ m.totient := by
    rw [Nat.totient_eq_div_primeFactors_mul]
    exact dvd_mul_of_dvd_right hv _
  obtain ⟨u,hu,h⟩ := odd_cofactor hp ho ha he
  rw [h] at ht
  have heq := Nat.add_right_cancel ht
  apply ((Nat.coprime_two_left.mpr hu).pow_left _).dvd_of_dvd_mul_right
  rw [heq,pow_succ']
  exact Nat.mul_dvd_mul (dvd_refl _) hφ

private theorem four_length {p a m : ℕ} (hp : 5 ≤ p) (ho : Odd p)
    (he : Even a) (hm : 2*m=p^a+1)
    (ht : p^(a-1)*(p-1)=2*m.totient+2)
    (large : ∀ q ∈ m.primeFactors, p < q) : 4 ∣ a := by
  by_contra h
  obtain ⟨j, hj⟩ := he
  have hj' : Odd j := by rw [Nat.odd_iff]; omega
  let N := (p^2+1)/2
  have hN : 2*N=p^2+1 := by
    have hodd : Odd (p^2) := ho.pow
    rw [Nat.odd_iff] at hodd
    unfold N
    omega
  have hdiv : N ∣ m := by
    have hneg : (p : ZMod (p^2+1))^2 = -1 := root_neg (dvd_refl _)
    have hdz : p^2+1 ∣ p^a+1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one,show a=2*j by omega,pow_mul,hneg,hj'.neg_pow]
      simp
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [hN,hm]
    exact hdz
  have hbig : 1 < N := by nlinarith
  have hprime : N.Prime := by
    by_contra hn
    have ht0 := Nat.minFac_prime (by omega : N ≠ 1)
    have hlarge := large N.minFac (Nat.mem_primeFactors.mpr
      ⟨ht0,(Nat.minFac_dvd _).trans hdiv,by omega⟩)
    have hlim := Nat.minFac_sq_le_self (by omega : 0 < N) hn
    nlinarith
  have hfac := Nat.totient_dvd_of_dvd hdiv
  rw [Nat.totient_prime hprime] at hfac
  have hpn : p-1 ∣ 2*(N-1) := by
    refine ⟨p+1, ?_⟩
    rw [Nat.mul_sub, Nat.mul_one, hN]
    obtain ⟨u,hu⟩ : ∃ u, p = u+1 := ⟨p-1,by omega⟩
    rw [hu,Nat.add_sub_cancel]
    apply Nat.sub_eq_of_eq_add
    ring
  have hdiv2 : p-1 ∣ 2 :=
    (Nat.dvd_add_right (hpn.trans (Nat.mul_dvd_mul (dvd_refl 2) hfac))).mp
      (ht ▸ dvd_mul_left (p-1) (p^(a-1)))
  have hh := Nat.le_of_dvd (by decide : 0 < 2) hdiv2
  omega

private theorem gap_identity {p a m : ℕ} (hp : 3 ≤ p)
    (ha : 2 ≤ a) (hm : 2*m=p^a+1) (ht : p^(a-1)*(p-1)=2*m.totient+2) :
    p*m.totient + (3*p-1)/2 = (p-1)*m := by
  have hpow : p*p^(a-1)=p^a := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have h1 : 2*(p*m.totient) + (3*p-1) = 2*((p-1)*m) := by
    have hp1 : p-1+1=p := by omega
    have hp2 : 3*p-1+1=3*p := by omega
    nlinarith only [congrArg (fun x => x*(p-1)) hm, congrArg (fun x => x*p) ht,
      congrArg (fun x => x*(p-1)) hpow,hp1,hp2]
  omega

private theorem exponent_bound {p a m : ℕ} (hp : 5 ≤ p) (ho : Odd p)
    (ha : 2 ≤ a) (he : Even a) (hm : 2*m=p^a+1)
    (ht : p^(a-1)*(p-1)=2*m.totient+2) (hsq : Squarefree m)
    (large : ∀ q ∈ m.primeFactors, p < q) :
    4 ∣ a ∧ a < 2^m.primeFactors.card ∧
    ∀ t : ℕ, 2^t ∣ a → 2^((t+1)*m.primeFactors.card+1) ∣ p+1 ∧
      2*(a+1)^(t+1) ≤ p+1 := by
  have div := support_divisor (by omega : 3 ≤ p) ho ha he hm ht large
  have hk : m.primeFactors.card < p := by
    have hsmall := div 0 (by simp)
    rw [zero_add,one_mul] at hsmall
    have ht0 := Nat.le_of_dvd (by omega : 0 < p+1) hsmall
    have := (Nat.lt_two_pow_self (n := m.primeFactors.card+1)).trans_le ht0
    omega
  have hpos : 1 < m := by
    have := Nat.le_self_pow (by omega : a ≠ 0) p
    omega
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  have hne : 0 < m.primeFactors.card := by
    by_contra! h
    rw [Finset.card_eq_zero.mp (by omega : m.primeFactors.card=0),Finset.prod_empty] at hprod
    omega
  have hφ := Nat.totient_eq_div_primeFactors_mul m
  rw [hprod, Nat.div_self (by omega : 0 < m),one_mul] at hφ
  have hgap := gap_identity (by omega : 3 ≤ p) ha hm ht
  have hbound := crossing_bound m.primeFactors (p-1) p 1 (p^2) ((3*p-1)/2)
    (fun q hq => by have := large q hq; omega) hk (by omega) (by decide)
    (by simp) (by omega) (by rw [hprod,← hφ]; exact hgap)
  rw [hprod, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hne] at hbound
  have hpower : p^a < p^(2^m.primeFactors.card) := by
    have hpm : 2*m ≤ (p-1)*m := Nat.mul_le_mul_right m (by omega)
    exact lt_of_lt_of_le (by omega) hbound
  have ha' : a < 2^m.primeFactors.card := by
    by_contra! hh
    exact hpower.not_ge (Nat.pow_le_pow_right (by omega) hh)
  refine ⟨four_length hp ho he hm ht large, ha', ?_⟩
  intro t hta
  have hd := div t hta
  refine ⟨hd, ?_⟩
  apply le_trans _ (Nat.le_of_dvd (by omega : 0 < p+1) hd)
  rw [pow_succ' (2:ℕ), mul_comm (t+1), pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha' _)

private theorem transfer {p a m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ha : 4 ≤ a)
    (he : Even a) (hm : 2*m=p^a+1)
    (hterm : ((p^a).totient : ℚ) / 2 - 1 = (p^a+1).totient) :
    7 ≤ p ∧ p^2 ≤ p^(a-1) ∧ 2*m=p*p^(a-1)+1 ∧
      p^(a-1)*(p-1)=2*m.totient+2 := by
  have hp2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hmod : p^2 ≡ 1 [MOD 4] := by
    change p^2%4 = 1%4
    rw [Nat.pow_mod]
    rcases (show p%4=1 ∨ p%4=3 by omega) with h|h <;> rw [h]
  obtain ⟨u,hu⟩ := he
  have hmod' : p^a ≡ 1 [MOD 4] := by
    rw [show a=2*u by omega, pow_mul]
    simpa using hmod.pow u
  have ho : Odd m := by
    change p^a % 4 = 1 % 4 at hmod'
    rw [Nat.odd_iff]
    omega
  have hφ : (p^a+1).totient = m.totient := by
    rw [← hm,Nat.totient_mul (Nat.coprime_two_left.mpr ho),Nat.totient_two,one_mul]
  rw [hφ] at hterm
  have ht : (p^a).totient = 2*m.totient+2 := by
    exact_mod_cast (show ((p^a).totient : ℚ) = 2*m.totient+2 by linarith)
  rw [Nat.totient_prime_pow hp (by omega)] at ht
  have h5 : p ≠ 5 := by
    intro h
    subst p
    have hv := Nat.le_self_pow (by omega : a ≠ 0) 5
    obtain ⟨b,hb⟩ := Nat.totient_even (show 2 < m by omega)
    omega
  refine ⟨by omega,Nat.pow_le_pow_right (by omega) (by omega), ?_, ht⟩
  rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ a)]
  exact hm

private theorem strengthened {p a m : ℕ} (hp : 5 ≤ p) (ho : Odd p)
    (ha : 2 ≤ a) (he : Even a) (hm : 2*m=p^a+1)
    (ht : p^(a-1)*(p-1)=2*m.totient+2) (hsq : Squarefree m)
    (large : ∀ q ∈ m.primeFactors, p < q) :
    (p-1)*m ≤ (p^2*((p+1)^2/2))^(2^(m.primeFactors.card-2)) := by
  have hs : ∀ q ∈ m.primeFactors, p+2 ≤ q := by
    intro q hq
    have b := large q hq
    have hq' := (Nat.prime_of_mem_primeFactors hq).eq_two_or_odd
    have hp' := Nat.odd_iff.mp ho
    omega
  have hd := support_divisor (by omega) ho ha he hm ht large 0 (by simp)
  rw [zero_add,one_mul,pow_succ'] at hd
  have hbound := Nat.le_of_dvd (by omega : 0 < p+1) hd
  have hpow := Nat.lt_two_pow_self (n := m.primeFactors.card)
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  have hφ := Nat.totient_eq_div_primeFactors_mul m
  rw [hprod, Nat.div_self (by omega : 0 < m),one_mul] at hφ
  have hgap := gap_identity (by omega : 3 ≤ p) ha hm ht
  have h := first_gap_bound m.primeFactors p ((3*p-1)/2) hp ho hs (by omega)
    (by omega) (by rw [hprod,← hφ]; exact hgap)
  rwa [hprod] at h

open OMA.S_oeis_a376338

/-- Simultaneous restrictions for *arbitrary* prime bases at least five
    and even exponents at least four. The same support both controls the
    exponent from above and contributes powers of two to p+1. -/
theorem prime_power_bounds {p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : 4 ≤ a) (he : Even a) (ht : IsTerm (p^a)) :
    let m := (p^a+1)/2
    let k := m.primeFactors.card
    4 ∣ a ∧ a < 2^k ∧
    (p-1)*m ≤ (p^2*((p+1)^2/2))^(2^(k-2)) ∧
    ∀ t : ℕ, 2^t ∣ a → 2^((t+1)*k+1) ∣ p+1 ∧ 2*(a+1)^(t+1) ≤ p+1 := by
  let m := (p^a+1)/2
  have ho : Odd p := hp.odd_of_ne_two (by omega)
  have hm : 2*m=p^a+1 := Nat.mul_div_cancel'
    (even_iff_two_dvd.mp (show Even (p^a+1) from (show Odd (p^a) from ho.pow).add_one))
  obtain ⟨hp7,hpow,hm',ht'⟩ := transfer hp hp5 ha he hm ht.2
  have hlarge : ∀ q ∈ m.primeFactors, p < q := by
    intro q h
    exact large_factor hp7 hpow hm' ht' (Nat.prime_of_mem_primeFactors h)
      (Nat.dvd_of_mem_primeFactors h)
  have hp8 : p % 8 = 7 := by
    have hd := support_divisor (by omega) ho (by omega) he hm ht' hlarge 1 (even_iff_two_dvd.mp he)
    have hp1 : 1 < m := by
      have := Nat.le_self_pow (by omega : a ≠ 0) p
      omega
    have hcount := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hp1)
    have h8 : 8 ∣ p+1 := (pow_dvd_pow 2
      (show 3 ≤ (1+1)*m.primeFactors.card+1 by omega)).trans hd
    omega
  have hsq := square_free hp8 hpow hm' ht'
  obtain ⟨hd,he',htall⟩ := exponent_bound hp5 ho (by omega) he hm ht' hsq hlarge
  exact ⟨hd,he',strengthened hp5 ho (by omega) he hm ht' hsq hlarge,htall⟩


/-- An exponent now directly fixes a residue of the base. This avoids
    needing the prime factorization of (p^a+1)/2 to state the obstruction. -/
theorem residue_obstruction {p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : 4 ≤ a) (he : Even a) (ht : IsTerm (p^a)) (t : ℕ) (h : 2^t ∣ a) :
    2^((t+1)*(Nat.log 2 a+1)+1) ∣ p+1 ∧ 2*(a+2^t)^(t+1) ≤ p+1 := by
  let k := ((p^a+1)/2).primeFactors.card
  obtain ⟨_,hcard,_,hlevels⟩ := prime_power_bounds hp hp5 ha he ht
  change a < 2^k at hcard
  have hlog : Nat.log 2 a < k := by
    by_contra! hk
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    exact hcard.not_ge (hle.trans (Nat.pow_log_le_self 2 (by omega : a ≠ 0)))
  have htk : t ≤ k := by
    by_contra! hh
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hh.le
    exact hcard.not_ge (hle.trans (Nat.le_of_dvd (by omega : 0 < a) h))
  have hdiv : 2^t ∣ 2^k - a := Nat.dvd_sub (pow_dvd_pow 2 htk) h
  have hadv : a+2^t ≤ 2^k := by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hcard) hdiv
    omega
  have hhigh : 2^((t+1)*k+1) ∣ p+1 := (hlevels t h).1
  refine ⟨(pow_dvd_pow 2 (Nat.add_le_add_right (Nat.mul_le_mul_left (t+1) hlog) 1)).trans hhigh, ?_⟩
  apply le_trans _ (Nat.le_of_dvd (by omega : 0 < p+1) hhigh)
  rw [pow_succ' (2:ℕ), mul_comm (t+1), pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hadv _)

/-- In particular all even exponents in this unbounded region fail. -/
theorem cubic_exclusion {p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ha : 4 ≤ a) (he : Even a) (hb : p+1 < 2*(a+4)^3) : ¬ IsTerm (p^a) := by
  intro ht
  have hd := (prime_power_bounds hp hp5 ha he ht).1
  exact hb.not_ge (residue_obstruction hp hp5 ha he ht 2 hd).2


end EvenCut

theorem OMA.solution :
    OMA.R_oeis_a376338_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p e hlo hhi hp h4 hge
  rcases Nat.even_or_odd e with he | ho
  · obtain ⟨k, hk⟩ := he
    have ha : 4 ≤ e := by omega
    have hp5 : 5 ≤ p := by omega
    have hb : p + 1 < 2 * (e + 4) ^ 3 := by
      have h151 : p + 1 ≤ 601 := by omega
      have h8 : (8 : ℕ) ≤ e + 4 := by omega
      calc
        p + 1 ≤ 601 := h151
        _ < 1024 := by decide
        _ = 2 * 8 ^ 3 := by decide
        _ ≤ 2 * (e + 4) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h8 3)
    exact EvenCut.cubic_exclusion hp hp5 ha ⟨k, hk⟩ hb
  · obtain ⟨j, rfl⟩ := ho
    have hj : 0 < j := by omega
    intro ht
    exact PhiOdd.odd_false p j hp h4 hj ht
