import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
import Mathlib.Tactic

-- Reduction OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2.R1 of step OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2
-- Credit: @PythonProgrammer77

/-!
Write q = 1046 + 1890h. Column 20 handles h = 0 or 2 modulo 5.
Column 21 certifies 24 more classes modulo 105. The remaining 39
classes split according to h modulo 5. Certificates only contain
remainders and parity bits. The kernel recomputes all intervals.
-/
namespace OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1

-- Credit: @PanPapag
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.lean
-- Credit: @BAIPIAOKER
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/48b30a624bf40a555428e8988acd6e5464d41ab7/proofs/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1.lean
-- Credit: @para1lel
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f906012d8573e3e6e085ac6e3fb1480a3549399/reductions/OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H4.R1.H3.R1.H3.R1.H2.R1.lean

/- We adapt the periodic and quotient parity arguments. Certify the division
   intervals on shared cycles once and assemble the digits from them. -/

open OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1

private theorem weight_half (n : ℕ) :
    (Nat.digits 2 n).count 1 = (Nat.digits 2 (n/2)).count 1 + n%2 := by
  have hh := count_ones_append (n/2) 1 (n%2) (by simpa using Nat.mod_lt n (by decide : 0 < 2))
  rw [pow_one, Nat.div_add_mod'] at hh
  change (Nat.digits 2 n).count 1 = (Nat.digits 2 (n / 2)).count 1 + (Nat.digits 2 (n % 2)).count 1 at hh
  rw [hh]
  have h : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases h with h | h <;> rw [h] <;> rfl

private theorem xor_weight (a b : ℕ) : (Nat.digits 2 (a ^^^ b)).count 1 % 2 = ((Nat.digits 2 a).count 1 + (Nat.digits 2 b).count 1) % 2 := by
  induction h : a+b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases hzero : n = 0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst a; subst b; rfl
    have half := ih (a/2+b/2) (by omega) (a/2) (b/2) rfl
    have ha := weight_half a
    have hb := weight_half b
    have hab := weight_half (a ^^^ b)
    rw [Nat.xor_div_two] at hab
    have hmod := Nat.xor_mod_two_eq (m := a) (n := b)
    omega

private lemma folded (x : ℕ) (j : ℕ) :
    (Nat.digits 2
      (Nat.rec (motive := fun _ => ℕ → ℕ) (fun n => n)
       (fun i f n => let hi := n >>> (2^i)
                     f (hi ^^^ (n - (hi <<< (2^i))))) j x)).count 1 % 2 =
      (Nat.digits 2 x).count 1 % 2 := by
  let shrink := Nat.rec (motive := fun _ => ℕ → ℕ) (fun n => n)
    (fun i f n => let hi := n >>> (2^i)
                  f (hi ^^^ (n - (hi <<< (2^i)))))
  change (Nat.digits 2 (shrink j x)).count 1 % 2 = _
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    let w := 2^j
    have splitLow : x - ((x >>> w) <<< w) = x % 2^w := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_comm]
      have h := Nat.mod_add_div x (2^w)
      omega
    change (Nat.digits 2 (shrink j ((x >>> w) ^^^ (x - ((x >>> w) <<< w))))).count 1 % 2 = _
    rw [splitLow, Nat.shiftRight_eq_div_pow, ih, xor_weight]
    have h := count_ones_append (x/2^w) w (x%2^w) (Nat.mod_lt _ (by positivity))
    rw [Nat.div_add_mod'] at h
    exact congrArg (· % 2) h.symm

private lemma calcState {n d r p : ℕ}
    (h : ((n % d, Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
      (fun i f x => let hi := x >>> (2^i)
                    f (hi ^^^ (x - (hi <<< (2^i))))) 30 (n/d)) = (r,p)))
    (hp : p < 2) :
    (n % d, (Nat.digits 2 (n/d)).count 1 % 2) = (r,p) := by
  rw [← folded (n/d) 30, show n % d = r from congrArg Prod.fst h,
    show Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
      (fun i f x => let hi := x >>> (2^i)
                    f (hi ^^^ (x - (hi <<< (2^i))))) 30 (n/d) = p from congrArg Prod.snd h]
  rcases (show p = 0 ∨ p = 1 by omega) with h0|h1
  · subst p; rfl
  · subst p; rfl

private lemma joinState {n r p w d c : ℕ} (hd : 0 < d) (hc : c < 2^w)
    (hs : (n%d, (Nat.digits 2 (n/d)).count 1 % 2) = (r,p)) :
    ((n*2^w+c)%d, (Nat.digits 2 ((n*2^w+c)/d)).count 1 % 2) =
    ((r*2^w+c)%d, (p + (Nat.digits 2 ((r*2^w+c)/d)).count 1) % 2) := by
  have hr : n % d = r := congrArg Prod.fst hs
  have hp : (Nat.digits 2 (n/d)).count 1 % 2 = p := congrArg Prod.snd hs
  subst r p
  have he : n * 2 ^ w + c = (n % d * 2 ^ w + c) + (n / d * 2 ^ w) * d := by
    calc
      _ = (n % d + d * (n / d)) * 2 ^ w + c := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have hv : (n % d * 2 ^ w + c) / d < 2 ^ w := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    have h := Nat.mul_le_mul_right (2 ^ w) (Nat.succ_le_of_lt (Nat.mod_lt n hd))
    rw [Nat.succ_mul] at h
    nlinarith only [h, hc]
  rw [he, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hd,
    Nat.add_comm _ (n / d * 2 ^ w), count_ones_append _ _ _ hv, Nat.mod_add_mod]

private lemma chain {d a w b p u c q : ℕ} (hd : 0 < d)
    (h : ((a * 2^w)%d, (Nat.digits 2 ((a * 2^w)/d)).count 1 % 2) = (b,p)) (k : ((b * 2^u)%d, (Nat.digits 2 ((b * 2^u)/d)).count 1 % 2) = (c,q)) :
    ((a * 2^(w+u))%d, (Nat.digits 2 ((a * 2^(w+u))/d)).count 1 % 2) = (c, (p+q)%2) := by
  have hr : (b * 2 ^ u) % d = c := congrArg Prod.fst k
  have hp : (Nat.digits 2 ((b * 2 ^ u) / d)).count 1 % 2 = q := congrArg Prod.snd k
  have hh := joinState (w := u) (c := 0) hd (by positivity) h
  simpa only [pow_add, ← Nat.mul_assoc, Nat.add_zero, hr, ← hp, Nat.add_mod_mod] using hh

private lemma start (d a : ℕ) (ha : a < d) :
    ((a * 2^0)%d, (Nat.digits 2 ((a * 2^0)/d)).count 1 % 2) = (a,0) := by
  simp [Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt ha]

private lemma extend {d a u b p : ℕ} (j e c t q : ℕ)
    (prev : ((a * 2^u)%d, (Nat.digits 2 ((a * 2^u)/d)).count 1 % 2) = (b,p))
    (h : ((b <<< e) % d, Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
      (fun i f x => let hi := x >>> (2^i)
                    f (hi ^^^ (x - (hi <<< (2^i))))) 30 ((b <<< e)/d)) = (c,t))
    (hc : 0 < d ∧ t < 2 ∧ (p+t)%2=q) (he : u+e=j) :
    ((a * 2^j)%d, (Nat.digits 2 ((a * 2^j)/d)).count 1 % 2) = (c,q) := by
  subst j
  have k := calcState h hc.2.1
  rw [Nat.shiftLeft_eq] at k
  exact hc.2.2 ▸ chain hc.1 prev k

private lemma arc {d a l pc u b p v c q : ℕ} (D B w k z s : ℕ)
    (cycle : ((a * 2^l)%d, (Nat.digits 2 ((a * 2^l)/d)).count 1 % 2) = (a,pc))
    (left : ((a * 2^u)%d, (Nat.digits 2 ((a * 2^u)/d)).count 1 % 2) = (b,p)) (right : ((a * 2^v)%d, (Nat.digits 2 ((a * 2^v)/d)).count 1 % 2) = (c,q))
    (h : 0 < d ∧ 0 < D/d ∧ (D/d)*d=D ∧ (D/d)*b=B ∧ (D/d)*c=z ∧
      u+w=k*l+v ∧ (k*pc+q+p)%2=s) :
    ((B * 2^w)%D, (Nat.digits 2 ((B * 2^w)/D)).count 1 % 2) = (z,s) := by
  rcases h with ⟨hd,hg,hdg,hb,hc,he,hs⟩
  have rep (j : ℕ) : ((a * 2^(j*l+v))%d, (Nat.digits 2 ((a * 2^(j*l+v))/d)).count 1 % 2) = (c, (j*pc+q)%2) := by
    induction j with
    | zero =>
      have hq : (Nat.digits 2 ((a*2^v)/d)).count 1 % 2 = q := congrArg Prod.snd right
      simpa [← hq] using right
    | succ j ih =>
      rw [Nat.succ_mul, show j*l+l+v = l+(j*l+v) by omega]
      rw [chain hd cycle ih, Nat.succ_mul]
      congr 1
      omega
  obtain ⟨⟨x,y⟩,hxy⟩ := Exists.intro ((b * 2^w)%d, (Nat.digits 2 ((b * 2^w)/d)).count 1 % 2) rfl
  have hj := chain hd left hxy
  rw [he, rep] at hj
  have hx := congrArg Prod.fst hj
  have hy := congrArg Prod.snd hj
  have hym : (Nat.digits 2 ((b*2^w)/d)).count 1 % 2 = y := congrArg Prod.snd hxy
  dsimp only at hx hy
  have hys : y=s := by omega
  have hr : ((b * 2^w)%d, (Nat.digits 2 ((b * 2^w)/d)).count 1 % 2) = (c,s) := by rw [hxy, ← hx, hys]
  have scale (g : ℕ) (hg' : 0 < g) :
      (((g*b) * 2^w)%(g*d), (Nat.digits 2 (((g*b) * 2^w)/(g*d))).count 1 % 2) = (g*c,s) := by
    simpa only [Nat.mul_assoc, Nat.mul_mod_mul_left, Nat.mul_div_mul_left _ _ hg']
      using congrArg (fun z : ℕ × ℕ => (g*z.1,z.2)) hr
  have final := scale (D/d) hg
  rw [hdg,hb,hc] at final
  exact final

private lemma step {d n r p w z v : ℕ} (X : ℕ) (hX : X = 2^w) (B0 : ℕ) (b : Bool) (c s t r' : ℕ)
    (prev : (n%d,(Nat.digits 2 (n/d)).count 1 % 2) = (r,p))
    (bits : ((B0 * 2^w)%d, (Nat.digits 2 ((B0 * 2^w)/d)).count 1 % 2) = (z,v))
    (ok : 0 < d ∧ c < 2^90 ∧ b.toNat ≤ z ∧ t < 2 ∧ (p+v+t)%2=r')
    (check : let u := (z-b.toNat)*2^90+c
             (u % d, Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
              (fun i f x => let hi := x >>> (2^i)
                            f (hi ^^^ (x - (hi <<< (2^i))))) 30 (u/d)) = (s,t)) (hb0 : r+b.toNat = B0) :
    let a := (n*X+(if b then X-1 else 0))*2^90+c
    (a%d,(Nat.digits 2 (a/d)).count 1 % 2) = (s,r') := by
  subst X B0
  rcases ok with ⟨hd,hc,hz,ht,hout⟩
  have last := calcState check ht
  let B := 2 ^ w
  let pad := if b then B - 1 else 0
  have hB : 0 < B := Nat.two_pow_pos _
  have hpad : pad < 2 ^ w := by cases b <;> simp [pad, B]
  have he : r * B + pad = (r + b.toNat) * B - b.toNat := by
    cases b <;> simp [pad, Nat.add_mul]
    omega
  let N := (r + b.toNat) * B
  have hr : N % d = z := congrArg Prod.fst bits
  have hp : (Nat.digits 2 (N / d)).count 1 % 2 = v := congrArg Prod.snd bits
  have hh : N - b.toNat = (z - b.toNat) + (N / d) * d := by
    have h := Nat.div_add_mod' N d
    rw [hr] at h
    omega
  have hlt : z - b.toNat < d := by have := Nat.mod_lt N hd; omega
  have h1 := joinState hd hpad prev
  rw [he, hh, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_right _ _ hd,
    Nat.div_eq_of_lt hlt, Nat.zero_add] at h1
  have h2 := joinState hd hc h1
  have hs : ((z - b.toNat) * 2 ^ 90 + c) % d = s := congrArg Prod.fst last
  have hw : (Nat.digits 2 (((z - b.toNat) * 2 ^ 90 + c) / d)).count 1 % 2 = t := congrArg Prod.snd last
  change (((n * 2^w + pad)*2^90+c)%d,
    (Nat.digits 2 (((n*2^w+pad)*2^90+c)/d)).count 1 % 2) = _
  rw [h2, hs]
  congr 1
  omega

private lemma emptyRun (w d : ℕ) : ((0 * 2^w)%d, (Nat.digits 2 ((0 * 2^w)/d)).count 1 % 2) = (0,0) := by
  simp

private lemma finish {n d r : ℕ}
    (h : (n%d,(Nat.digits 2 (n/d)).count 1 % 2) = (r,0)) :
    (Nat.digits 2 (n/d)).count 1 % 2 = 0 :=
  congrArg Prod.snd h

private lemma raise_mod {d n m r s : ℕ} (b : ℕ)
    (h : 2^n ≡ r [MOD d]) (hm : n*b = m) (hs : r^b % d = s) :
    2^m ≡ s [MOD d] := by
  subst m s
  rw [pow_mul]
  exact (h.pow b).trans (Nat.mod_modEq _ _).symm


set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma falling20 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    ([(false, 0), (true, 1237940039163735174490292224), (false, 431565146817638399), (true, 1237940038616770544557970944), (false, 610116075740491775), (true, 1237940038913995487553896224), (false, 161429736530118959), (true, 1237940039233119371536611504), (false, 12953636989943895), (true, 1237940039282876416143656674), (false, 381922055502194), (true, 1237940039285333994251372314), (false, 4465226757380), (true, 1237940039285379932646612324), (false, 20692933629), (true, 1237940039285380273925182324), (false, 34916945), (true, 1237940039285380274898203674), (false, 16814), (true, 1237940039285380274899124034)] : List (Bool × ℕ)).foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 20 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high 0 1237940039285380274899124034) 16814) 1237940039285380274898203674) 34916945) 1237940039285380273925182324) 20692933629) 1237940039285379932646612324) 4465226757380) 1237940039285333994251372314) 381922055502194) 1237940039282876416143656674) 12953636989943895) 1237940039233119371536611504) 161429736530118959) 1237940038913995487553896224) 610116075740491775) 1237940038616770544557970944) 431565146817638399) 1237940039163735174490292224) 0) := by rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide)
        have f2 := lift 1 _ f1 (by decide)
        have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide)
        have f5 := lift 4 _ f4 (by decide)
        have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide)
        have f8 := lift 7 _ f7 (by decide)
        have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide)
        have f11 := lift 10 _ f10 (by decide)
        have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide)
        have f14 := lift 13 _ f13 (by decide)
        have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide)
        have f17 := lift 16 _ f16 (by decide)
        have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide)
        have f20 := lift 19 _ f19 (by decide)
        rw [f20]; simp only [Nat.succ_sub_one]; ring


set_option maxRecDepth 4096 in
private lemma unrolled20 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    ((((((((((((((((((((((((((((((((((((((((0 * x + (if true then x - 1 else 0)) * B + 1237940039285380274899124034) * x + (if false then x - 1 else 0)) * B + 16814) * x + (if true then x - 1 else 0)) * B + 1237940039285380274898203674) * x + (if false then x - 1 else 0)) * B + 34916945) * x + (if true then x - 1 else 0)) * B + 1237940039285380273925182324) * x + (if false then x - 1 else 0)) * B + 20692933629) * x + (if true then x - 1 else 0)) * B + 1237940039285379932646612324) * x + (if false then x - 1 else 0)) * B + 4465226757380) * x + (if true then x - 1 else 0)) * B + 1237940039285333994251372314) * x + (if false then x - 1 else 0)) * B + 381922055502194) * x + (if true then x - 1 else 0)) * B + 1237940039282876416143656674) * x + (if false then x - 1 else 0)) * B + 12953636989943895) * x + (if true then x - 1 else 0)) * B + 1237940039233119371536611504) * x + (if false then x - 1 else 0)) * B + 161429736530118959) * x + (if true then x - 1 else 0)) * B + 1237940038913995487553896224) * x + (if false then x - 1 else 0)) * B + 610116075740491775) * x + (if true then x - 1 else 0)) * B + 1237940038616770544557970944) * x + (if false then x - 1 else 0)) * B + 431565146817638399) * x + (if true then x - 1 else 0)) * B + 1237940039163735174490292224) * x + (if false then x - 1 else 0)) * B + 0) = (x * B).descFactorial 20 :=
  falling20 x B hx hB

private theorem period20 : (2:ℕ)^15309000 % 9280784638125 = 1 % 9280784638125 := by
  have h0 : (2:ℕ)^81 ≡ 155500139852 [MOD 9280784638125] := by decide
  have h1 : (2:ℕ)^2187 ≡ 8062468047278 [MOD 9280784638125] :=
    raise_mod (n := 81) (m := 2187) (r := 155500139852) (s := 8062468047278)
      27 h0 (by decide) (by decide +kernel)
  have h2 : (2:ℕ)^273375 ≡ 2519918233568 [MOD 9280784638125] :=
    raise_mod (n := 2187) (m := 273375) (r := 8062468047278) (s := 2519918233568)
      125 h1 (by decide) (by decide +kernel)
  have h3 : (2:ℕ)^1913625 ≡ 773647715807 [MOD 9280784638125] :=
    raise_mod (n := 273375) (m := 1913625) (r := 2519918233568) (s := 773647715807)
      7 h2 (by decide) (by decide +kernel)
  have h4 : (2:ℕ)^15309000 ≡ 1 [MOD 9280784638125] :=
    raise_mod (n := 1913625) (m := 15309000) (r := 773647715807) (s := 1)
      8 h3 (by decide) (by decide +kernel)
  exact h4


private lemma transfer20 (q w : ℕ) (hw : (3240*q + 2801 - 90) % (15309000+15309000) = w)
    (he : ∀ x : ℕ, x = 2^w → (Nat.digits 2 ((x*2^90).descFactorial 20 / 9280784638125)).count 1 % 2 = 0) :
    ∃ j ∈ List.range' 1 (2 ^ (3240 * q + 2801)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2801)).choose j) = true := by
  have bound : 20 ≤ 2 ^ (3240*q + 2801) :=
    le_trans (by decide : 20 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  apply witness _ 20 (by decide) bound
  apply (periodic_column (t := 90) (l := 15309000) (d := 9280784638125) (z := 18)
    (ds := ([(false, 0), (true, 1237940039163735174490292224), (false, 431565146817638399), (true, 1237940038616770544557970944), (false, 610116075740491775), (true, 1237940038913995487553896224), (false, 161429736530118959), (true, 1237940039233119371536611504), (false, 12953636989943895), (true, 1237940039282876416143656674), (false, 381922055502194), (true, 1237940039285333994251372314), (false, 4465226757380), (true, 1237940039285379932646612324), (false, 20692933629), (true, 1237940039285380273925182324), (false, 34916945), (true, 1237940039285380274898203674), (false, 16814), (true, 1237940039285380274899124034)] : List (Bool × ℕ))) (by omega) (by decide) period20 (by decide)
    (fun e => by rw [pow_add]; exact falling20 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [hw, pow_add]
  exact he _ rfl

private lemma c20o0p0 : ((3 * 2^0)%5, (Nat.digits 2 ((3 * 2^0)/5)).count 1 % 2) = (3,0) :=
  start 5 3 (by decide)
private lemma c20o0p1 : ((3 * 2^3)%5, (Nat.digits 2 ((3 * 2^3)/5)).count 1 % 2) = (4,1) :=
  extend 3 3 4 1 1 c20o0p0 (by decide +kernel) (by decide) (by decide)
private lemma c20o0p2 : ((3 * 2^4)%5, (Nat.digits 2 ((3 * 2^4)/5)).count 1 % 2) = (3,0) :=
  extend 4 1 3 1 0 c20o0p1 (by decide +kernel) (by decide) (by decide)
private lemma c20o1p0 : ((7509253 * 2^0)%24249225, (Nat.digits 2 ((7509253 * 2^0)/24249225)).count 1 % 2) = (7509253,0) :=
  start 24249225 7509253 (by decide)
private lemma c20o1p1 : ((7509253 * 2^191)%24249225, (Nat.digits 2 ((7509253 * 2^191)/24249225)).count 1 % 2) = (12073619,1) :=
  extend 191 191 12073619 1 1 c20o1p0 (by decide +kernel) (by decide) (by decide)
private lemma c20o1p2 : ((7509253 * 2^360)%24249225, (Nat.digits 2 ((7509253 * 2^360)/24249225)).count 1 % 2) = (7509253,0) :=
  extend 360 169 7509253 1 0 c20o1p1 (by decide +kernel) (by decide) (by decide)
private lemma c20o2p0 : ((2575133968 * 2^0)%3817681875, (Nat.digits 2 ((2575133968 * 2^0)/3817681875)).count 1 % 2) = (2575133968,0) :=
  start 3817681875 2575133968 (by decide)
private lemma c20o2p1 : ((2575133968 * 2^1530900)%3817681875, (Nat.digits 2 ((2575133968 * 2^1530900)/3817681875)).count 1 % 2) = (3338670343,0) :=
  extend 1530900 1530900 3338670343 0 0 c20o2p0 (by decide +kernel) (by decide) (by decide)
private lemma c20o2p2 : ((2575133968 * 2^4592700)%3817681875, (Nat.digits 2 ((2575133968 * 2^4592700)/3817681875)).count 1 % 2) = (1048061218,1) :=
  extend 4592700 3061800 1048061218 1 1 c20o2p1 (by decide +kernel) (by decide) (by decide)
private lemma c20o2p3 : ((2575133968 * 2^4922651)%3817681875, (Nat.digits 2 ((2575133968 * 2^4922651)/3817681875)).count 1 % 2) = (1990468064,1) :=
  extend 4922651 329951 1990468064 0 1 c20o2p2 (by decide +kernel) (by decide) (by decide)
private lemma c20o2p4 : ((2575133968 * 2^7654500)%3817681875, (Nat.digits 2 ((2575133968 * 2^7654500)/3817681875)).count 1 % 2) = (2575133968,1) :=
  extend 7654500 2731849 2575133968 0 1 c20o2p3 (by decide +kernel) (by decide) (by decide)
private lemma c20o3p0 : ((3034958351 * 2^0)%3817681875, (Nat.digits 2 ((3034958351 * 2^0)/3817681875)).count 1 % 2) = (3034958351,0) :=
  start 3817681875 3034958351 (by decide)
private lemma c20o3p1 : ((3034958351 * 2^329951)%3817681875, (Nat.digits 2 ((3034958351 * 2^329951)/3817681875)).count 1 % 2) = (1579096798,0) :=
  extend 329951 329951 1579096798 0 0 c20o3p0 (by decide +kernel) (by decide) (by decide)
private lemma c20o3p2 : ((3034958351 * 2^3391751)%3817681875, (Nat.digits 2 ((3034958351 * 2^3391751)/3817681875)).count 1 % 2) = (3106169548,0) :=
  extend 3391751 3061800 3106169548 0 0 c20o3p1 (by decide +kernel) (by decide) (by decide)
private lemma c20o3p3 : ((3034958351 * 2^7654500)%3817681875, (Nat.digits 2 ((3034958351 * 2^7654500)/3817681875)).count 1 % 2) = (3034958351,0) :=
  extend 7654500 4262749 3034958351 0 0 c20o3p2 (by decide +kernel) (by decide) (by decide)
private lemma c20o4p0 : ((3089355937 * 2^0)%5999214375, (Nat.digits 2 ((3089355937 * 2^0)/5999214375)).count 1 % 2) = (3089355937,0) :=
  start 5999214375 3089355937 (by decide)
private lemma c20o4p1 : ((3089355937 * 2^111251)%5999214375, (Nat.digits 2 ((3089355937 * 2^111251)/5999214375)).count 1 % 2) = (4634828126,1) :=
  extend 111251 111251 4634828126 1 1 c20o4p0 (by decide +kernel) (by decide) (by decide)
private lemma c20o4p2 : ((3089355937 * 2^437400)%5999214375, (Nat.digits 2 ((3089355937 * 2^437400)/5999214375)).count 1 % 2) = (689670187,1) :=
  extend 437400 326149 689670187 0 1 c20o4p1 (by decide +kernel) (by decide) (by decide)
private lemma c20o4p3 : ((3089355937 * 2^767351)%5999214375, (Nat.digits 2 ((3089355937 * 2^767351)/5999214375)).count 1 % 2) = (5834671001,1) :=
  extend 767351 329951 5834671001 0 1 c20o4p2 (by decide +kernel) (by decide) (by decide)
private lemma c20o4p4 : ((3089355937 * 2^1093500)%5999214375, (Nat.digits 2 ((3089355937 * 2^1093500)/5999214375)).count 1 % 2) = (3089355937,1) :=
  extend 1093500 326149 3089355937 0 1 c20o4p3 (by decide +kernel) (by decide) (by decide)
private lemma c20o5p0 : ((975854291 * 2^0)%6739858125, (Nat.digits 2 ((975854291 * 2^0)/6739858125)).count 1 % 2) = (975854291,0) :=
  start 6739858125 975854291 (by decide)
private lemma c20o5p1 : ((975854291 * 2^37800)%6739858125, (Nat.digits 2 ((975854291 * 2^37800)/6739858125)).count 1 % 2) = (5019769166,0) :=
  extend 37800 37800 5019769166 0 0 c20o5p0 (by decide +kernel) (by decide) (by decide)
private lemma c20o5p2 : ((975854291 * 2^84251)%6739858125, (Nat.digits 2 ((975854291 * 2^84251)/6739858125)).count 1 % 2) = (354964543,0) :=
  extend 84251 46451 354964543 0 0 c20o5p1 (by decide +kernel) (by decide) (by decide)
private lemma c20o5p3 : ((975854291 * 2^94500)%6739858125, (Nat.digits 2 ((975854291 * 2^94500)/6739858125)).count 1 % 2) = (975854291,1) :=
  extend 94500 10249 975854291 1 1 c20o5p2 (by decide +kernel) (by decide) (by decide)
private lemma c20o6p0 : ((478503376 * 2^0)%13998166875, (Nat.digits 2 ((478503376 * 2^0)/13998166875)).count 1 % 2) = (478503376,0) :=
  start 13998166875 478503376 (by decide)
private lemma c20o6p1 : ((478503376 * 2^329951)%13998166875, (Nat.digits 2 ((478503376 * 2^329951)/13998166875)).count 1 % 2) = (7468194248,0) :=
  extend 329951 329951 7468194248 0 0 c20o6p0 (by decide +kernel) (by decide) (by decide)
private lemma c20o6p2 : ((478503376 * 2^2041200)%13998166875, (Nat.digits 2 ((478503376 * 2^2041200)/13998166875)).count 1 % 2) = (8877403501,1) :=
  extend 2041200 1711249 8877403501 1 1 c20o6p1 (by decide +kernel) (by decide) (by decide)
private lemma c20o6p3 : ((478503376 * 2^2551500)%13998166875, (Nat.digits 2 ((478503376 * 2^2551500)/13998166875)).count 1 % 2) = (478503376,0) :=
  extend 2551500 510300 478503376 1 0 c20o6p2 (by decide +kernel) (by decide) (by decide)
private lemma c20o7p0 : ((2043183617 * 2^0)%20219574375, (Nat.digits 2 ((2043183617 * 2^0)/20219574375)).count 1 % 2) = (2043183617,0) :=
  start 20219574375 2043183617 (by decide)
private lemma c20o7p1 : ((2043183617 * 2^46451)%20219574375, (Nat.digits 2 ((2043183617 * 2^46451)/20219574375)).count 1 % 2) = (9540844141,1) :=
  extend 46451 46451 9540844141 1 1 c20o7p0 (by decide +kernel) (by decide) (by decide)
private lemma c20o7p2 : ((2043183617 * 2^159851)%20219574375, (Nat.digits 2 ((2043183617 * 2^159851)/20219574375)).count 1 % 2) = (1453014391,1) :=
  extend 159851 113400 1453014391 0 1 c20o7p1 (by decide +kernel) (by decide) (by decide)
private lemma c20o7p3 : ((2043183617 * 2^170100)%20219574375, (Nat.digits 2 ((2043183617 * 2^170100)/20219574375)).count 1 % 2) = (18218843117,1) :=
  extend 170100 10249 18218843117 0 1 c20o7p2 (by decide +kernel) (by decide) (by decide)
private lemma c20o7p4 : ((2043183617 * 2^283500)%20219574375, (Nat.digits 2 ((2043183617 * 2^283500)/20219574375)).count 1 % 2) = (2043183617,0) :=
  extend 283500 113400 2043183617 1 0 c20o7p3 (by decide +kernel) (by decide) (by decide)
private lemma c20o8p0 : ((18727837693 * 2^0)%22915517625, (Nat.digits 2 ((18727837693 * 2^0)/22915517625)).count 1 % 2) = (18727837693,0) :=
  start 22915517625 18727837693 (by decide)
private lemma c20o8p1 : ((18727837693 * 2^27551)%22915517625, (Nat.digits 2 ((18727837693 * 2^27551)/22915517625)).count 1 % 2) = (12174937739,0) :=
  extend 27551 27551 12174937739 0 0 c20o8p0 (by decide +kernel) (by decide) (by decide)
private lemma c20o8p2 : ((18727837693 * 2^37800)%22915517625, (Nat.digits 2 ((18727837693 * 2^37800)/22915517625)).count 1 % 2) = (18727837693,1) :=
  extend 37800 10249 18727837693 1 1 c20o8p1 (by decide +kernel) (by decide) (by decide)
private lemma c20o9p0 : ((7237981442 * 2^0)%41994500625, (Nat.digits 2 ((7237981442 * 2^0)/41994500625)).count 1 % 2) = (7237981442,0) :=
  start 41994500625 7237981442 (by decide)
private lemma c20o9p1 : ((7237981442 * 2^329951)%41994500625, (Nat.digits 2 ((7237981442 * 2^329951)/41994500625)).count 1 % 2) = (23878131616,1) :=
  extend 329951 329951 23878131616 1 1 c20o9p0 (by decide +kernel) (by decide) (by decide)
private lemma c20o9p2 : ((7237981442 * 2^3061800)%41994500625, (Nat.digits 2 ((7237981442 * 2^3061800)/41994500625)).count 1 % 2) = (32434681817,1) :=
  extend 3061800 2731849 32434681817 0 1 c20o9p1 (by decide +kernel) (by decide) (by decide)
private lemma c20o9p3 : ((7237981442 * 2^6453551)%41994500625, (Nat.digits 2 ((7237981442 * 2^6453551)/41994500625)).count 1 % 2) = (7080331366,0) :=
  extend 6453551 3391751 7080331366 1 0 c20o9p2 (by decide +kernel) (by decide) (by decide)
private lemma c20o9p4 : ((7237981442 * 2^7654500)%41994500625, (Nat.digits 2 ((7237981442 * 2^7654500)/41994500625)).count 1 % 2) = (7237981442,1) :=
  extend 7654500 1200949 7237981442 1 1 c20o9p3 (by decide +kernel) (by decide) (by decide)
private lemma c20o10p0 : ((30564761131 * 2^0)%41994500625, (Nat.digits 2 ((30564761131 * 2^0)/41994500625)).count 1 % 2) = (30564761131,0) :=
  start 41994500625 30564761131 (by decide)
private lemma c20o10p1 : ((30564761131 * 2^329951)%41994500625, (Nat.digits 2 ((30564761131 * 2^329951)/41994500625)).count 1 % 2) = (19169309363,0) :=
  extend 329951 329951 19169309363 0 0 c20o10p0 (by decide +kernel) (by decide) (by decide)
private lemma c20o10p2 : ((30564761131 * 2^3391751)%41994500625, (Nat.digits 2 ((30564761131 * 2^3391751)/41994500625)).count 1 % 2) = (35967109613,1) :=
  extend 3391751 3061800 35967109613 1 1 c20o10p1 (by decide +kernel) (by decide) (by decide)
private lemma c20o10p3 : ((30564761131 * 2^7654500)%41994500625, (Nat.digits 2 ((30564761131 * 2^7654500)/41994500625)).count 1 % 2) = (30564761131,0) :=
  extend 7654500 4262749 30564761131 1 0 c20o10p2 (by decide +kernel) (by decide) (by decide)
private lemma c20o11p0 : ((247189447 * 2^0)%60658723125, (Nat.digits 2 ((247189447 * 2^0)/60658723125)).count 1 % 2) = (247189447,0) :=
  start 60658723125 247189447 (by decide)
private lemma c20o11p1 : ((247189447 * 2^329951)%60658723125, (Nat.digits 2 ((247189447 * 2^329951)/60658723125)).count 1 % 2) = (29023518731,1) :=
  extend 329951 329951 29023518731 1 1 c20o11p0 (by decide +kernel) (by decide) (by decide)
private lemma c20o11p2 : ((247189447 * 2^670151)%60658723125, (Nat.digits 2 ((247189447 * 2^670151)/60658723125)).count 1 % 2) = (4760029481,1) :=
  extend 670151 340200 4760029481 0 1 c20o11p1 (by decide +kernel) (by decide) (by decide)
private lemma c20o11p3 : ((247189447 * 2^680400)%60658723125, (Nat.digits 2 ((247189447 * 2^680400)/60658723125)).count 1 % 2) = (24510678697,0) :=
  extend 680400 10249 24510678697 1 0 c20o11p2 (by decide +kernel) (by decide) (by decide)
private lemma c20o11p4 : ((247189447 * 2^850500)%60658723125, (Nat.digits 2 ((247189447 * 2^850500)/60658723125)).count 1 % 2) = (247189447,1) :=
  extend 850500 170100 247189447 1 1 c20o11p3 (by decide +kernel) (by decide) (by decide)
private lemma c20o12p0 : ((17104898816 * 2^0)%77989786875, (Nat.digits 2 ((17104898816 * 2^0)/77989786875)).count 1 % 2) = (17104898816,0) :=
  start 77989786875 17104898816 (by decide)
private lemma c20o12p1 : ((17104898816 * 2^111251)%77989786875, (Nat.digits 2 ((17104898816 * 2^111251)/77989786875)).count 1 % 2) = (53549509243,1) :=
  extend 111251 111251 53549509243 1 1 c20o12p0 (by decide +kernel) (by decide) (by decide)
private lemma c20o12p2 : ((17104898816 * 2^656100)%77989786875, (Nat.digits 2 ((17104898816 * 2^656100)/77989786875)).count 1 % 2) = (48300813566,0) :=
  extend 656100 544849 48300813566 1 0 c20o12p1 (by decide +kernel) (by decide) (by decide)
private lemma c20o12p3 : ((17104898816 * 2^986051)%77989786875, (Nat.digits 2 ((17104898816 * 2^986051)/77989786875)).count 1 % 2) = (22353594493,0) :=
  extend 986051 329951 22353594493 0 0 c20o12p2 (by decide +kernel) (by decide) (by decide)
private lemma c20o12p4 : ((17104898816 * 2^1093500)%77989786875, (Nat.digits 2 ((17104898816 * 2^1093500)/77989786875)).count 1 % 2) = (17104898816,0) :=
  extend 1093500 107449 17104898816 0 0 c20o12p3 (by decide +kernel) (by decide) (by decide)
private lemma c20o13p0 : ((85018320067 * 2^0)%545928508125, (Nat.digits 2 ((85018320067 * 2^0)/545928508125)).count 1 % 2) = (85018320067,0) :=
  start 545928508125 85018320067 (by decide)
private lemma c20o13p1 : ((85018320067 * 2^3061800)%545928508125, (Nat.digits 2 ((85018320067 * 2^3061800)/545928508125)).count 1 % 2) = (194204021692,0) :=
  extend 3061800 3061800 194204021692 0 0 c20o13p0 (by decide +kernel) (by decide) (by decide)
private lemma c20o13p2 : ((85018320067 * 2^4592700)%545928508125, (Nat.digits 2 ((85018320067 * 2^4592700)/545928508125)).count 1 % 2) = (521761126567,0) :=
  extend 4592700 1530900 521761126567 0 0 c20o13p1 (by decide +kernel) (by decide) (by decide)
private lemma c20o13p3 : ((85018320067 * 2^4922651)%545928508125, (Nat.digits 2 ((85018320067 * 2^4922651)/545928508125)).count 1 % 2) = (357968932616,0) :=
  extend 4922651 329951 357968932616 0 0 c20o13p2 (by decide +kernel) (by decide) (by decide)
private lemma c20o13p4 : ((85018320067 * 2^6453551)%545928508125, (Nat.digits 2 ((85018320067 * 2^6453551)/545928508125)).count 1 % 2) = (248783230991,0) :=
  extend 6453551 1530900 248783230991 0 0 c20o13p3 (by decide +kernel) (by decide) (by decide)
private lemma c20o13p5 : ((85018320067 * 2^7654500)%545928508125, (Nat.digits 2 ((85018320067 * 2^7654500)/545928508125)).count 1 % 2) = (85018320067,1) :=
  extend 7654500 1200949 85018320067 1 1 c20o13p4 (by decide +kernel) (by decide) (by decide)
private lemma c20o14p0 : ((239059104931 * 2^0)%545928508125, (Nat.digits 2 ((239059104931 * 2^0)/545928508125)).count 1 % 2) = (239059104931,0) :=
  start 545928508125 239059104931 (by decide)
private lemma c20o14p1 : ((239059104931 * 2^329951)%545928508125, (Nat.digits 2 ((239059104931 * 2^329951)/545928508125)).count 1 % 2) = (118822859888,1) :=
  extend 329951 329951 118822859888 1 1 c20o14p0 (by decide +kernel) (by decide) (by decide)
private lemma c20o14p2 : ((239059104931 * 2^1860851)%545928508125, (Nat.digits 2 ((239059104931 * 2^1860851)/545928508125)).count 1 % 2) = (337194263138,0) :=
  extend 1860851 1530900 337194263138 1 0 c20o14p1 (by decide +kernel) (by decide) (by decide)
private lemma c20o14p3 : ((239059104931 * 2^6123600)%545928508125, (Nat.digits 2 ((239059104931 * 2^6123600)/545928508125)).count 1 % 2) = (348244806556,0) :=
  extend 6123600 4262749 348244806556 0 0 c20o14p2 (by decide +kernel) (by decide) (by decide)
private lemma c20o14p4 : ((239059104931 * 2^7654500)%545928508125, (Nat.digits 2 ((239059104931 * 2^7654500)/545928508125)).count 1 % 2) = (239059104931,0) :=
  extend 7654500 1530900 239059104931 0 0 c20o14p3 (by decide +kernel) (by decide) (by decide)
private lemma c20o15p0 : ((292806764834 * 2^0)%545928508125, (Nat.digits 2 ((292806764834 * 2^0)/545928508125)).count 1 % 2) = (292806764834,0) :=
  start 545928508125 292806764834 (by decide)
private lemma c20o15p1 : ((292806764834 * 2^1530900)%545928508125, (Nat.digits 2 ((292806764834 * 2^1530900)/545928508125)).count 1 % 2) = (401992466459,1) :=
  extend 1530900 1530900 401992466459 1 1 c20o15p0 (by decide +kernel) (by decide) (by decide)
private lemma c20o15p2 : ((292806764834 * 2^1860851)%545928508125, (Nat.digits 2 ((292806764834 * 2^1860851)/545928508125)).count 1 % 2) = (274492963582,1) :=
  extend 1860851 329951 274492963582 0 1 c20o15p1 (by decide +kernel) (by decide) (by decide)
private lemma c20o15p3 : ((292806764834 * 2^3061800)%545928508125, (Nat.digits 2 ((292806764834 * 2^3061800)/545928508125)).count 1 % 2) = (511178168084,1) :=
  extend 3061800 1200949 511178168084 0 1 c20o15p2 (by decide +kernel) (by decide) (by decide)
private lemma c20o15p4 : ((292806764834 * 2^6453551)%545928508125, (Nat.digits 2 ((292806764834 * 2^6453551)/545928508125)).count 1 % 2) = (165307261957,0) :=
  extend 6453551 3391751 165307261957 1 0 c20o15p3 (by decide +kernel) (by decide) (by decide)
private lemma c20o15p5 : ((292806764834 * 2^7654500)%545928508125, (Nat.digits 2 ((292806764834 * 2^7654500)/545928508125)).count 1 % 2) = (292806764834,0) :=
  extend 7654500 1200949 292806764834 0 0 c20o15p4 (by decide +kernel) (by decide) (by decide)
private lemma c20o16p0 : ((493506356047 * 2^0)%545928508125, (Nat.digits 2 ((493506356047 * 2^0)/545928508125)).count 1 % 2) = (493506356047,0) :=
  start 545928508125 493506356047 (by decide)
private lemma c20o16p1 : ((493506356047 * 2^3391751)%545928508125, (Nat.digits 2 ((493506356047 * 2^3391751)/545928508125)).count 1 % 2) = (387195066656,0) :=
  extend 3391751 3391751 387195066656 0 0 c20o16p0 (by decide +kernel) (by decide) (by decide)
private lemma c20o16p2 : ((493506356047 * 2^4592700)%545928508125, (Nat.digits 2 ((493506356047 * 2^4592700)/545928508125)).count 1 % 2) = (384320654422,0) :=
  extend 4592700 1200949 384320654422 0 0 c20o16p1 (by decide +kernel) (by decide) (by decide)
private lemma c20o16p3 : ((493506356047 * 2^4922651)%545928508125, (Nat.digits 2 ((493506356047 * 2^4922651)/545928508125)).count 1 % 2) = (278009365031,1) :=
  extend 4922651 329951 278009365031 1 1 c20o16p2 (by decide +kernel) (by decide) (by decide)
private lemma c20o16p4 : ((493506356047 * 2^7654500)%545928508125, (Nat.digits 2 ((493506356047 * 2^7654500)/545928508125)).count 1 % 2) = (493506356047,0) :=
  extend 7654500 2731849 493506356047 1 0 c20o16p3 (by decide +kernel) (by decide) (by decide)
private lemma c20o17p0 : ((1 * 2^0)%9280784638125, (Nat.digits 2 ((1 * 2^0)/9280784638125)).count 1 % 2) = (1,0) :=
  start 9280784638125 1 (by decide)
private lemma c20o17p1 : ((1 * 2^329951)%9280784638125, (Nat.digits 2 ((1 * 2^329951)/9280784638125)).count 1 % 2) = (1708919914748,0) :=
  extend 329951 329951 1708919914748 0 0 c20o17p0 (by decide +kernel) (by decide) (by decide)
private lemma c20o17p2 : ((1 * 2^3391751)%9280784638125, (Nat.digits 2 ((1 * 2^3391751)/9280784638125)).count 1 % 2) = (5421233769998,1) :=
  extend 3391751 3061800 5421233769998 1 1 c20o17p1 (by decide +kernel) (by decide) (by decide)
private lemma c20o17p3 : ((1 * 2^15309000)%9280784638125, (Nat.digits 2 ((1 * 2^15309000)/9280784638125)).count 1 % 2) = (1,1) :=
  extend 15309000 11917249 1 0 1 c20o17p2 (by decide +kernel) (by decide) (by decide)
private lemma c20o18p0 : ((6042359502112 * 2^0)%9280784638125, (Nat.digits 2 ((6042359502112 * 2^0)/9280784638125)).count 1 % 2) = (6042359502112,0) :=
  start 9280784638125 6042359502112 (by decide)
private lemma c20o18p1 : ((6042359502112 * 2^6123600)%9280784638125, (Nat.digits 2 ((6042359502112 * 2^6123600)/9280784638125)).count 1 % 2) = (7898516429737,0) :=
  extend 6123600 6123600 7898516429737 0 0 c20o18p0 (by decide +kernel) (by decide) (by decide)
private lemma c20o18p2 : ((6042359502112 * 2^6453551)%9280784638125, (Nat.digits 2 ((6042359502112 * 2^6453551)/9280784638125)).count 1 % 2) = (3206333235026,1) :=
  extend 6453551 329951 3206333235026 1 1 c20o18p1 (by decide +kernel) (by decide) (by decide)
private lemma c20o18p3 : ((6042359502112 * 2^9185400)%9280784638125, (Nat.digits 2 ((6042359502112 * 2^9185400)/9280784638125)).count 1 % 2) = (4186202574487,1) :=
  extend 9185400 2731849 4186202574487 0 1 c20o18p2 (by decide +kernel) (by decide) (by decide)
private lemma c20o18p4 : ((6042359502112 * 2^12577151)%9280784638125, (Nat.digits 2 ((6042359502112 * 2^12577151)/9280784638125)).count 1 % 2) = (8774804017901,0) :=
  extend 12577151 3391751 8774804017901 1 0 c20o18p3 (by decide +kernel) (by decide) (by decide)
private lemma c20o18p5 : ((6042359502112 * 2^15309000)%9280784638125, (Nat.digits 2 ((6042359502112 * 2^15309000)/9280784638125)).count 1 % 2) = (6042359502112,1) :=
  extend 15309000 2731849 6042359502112 1 1 c20o18p4 (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert20_0 (x : ℕ) (hx : x=2^3391751) :
    (Nat.digits 2 ((x*2^90).descFactorial 20 / 9280784638125)).count 1 % 2 = 0 := by
  have a0 : (0%9280784638125, (Nat.digits 2 (0/9280784638125)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124034 4186202574487 1 0 a0
    (arc 9280784638125 1 3391751 0 5421233769998 1 c20o17p3 c20o17p0 c20o17p2 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 4186202574487 false 16814 3301468368763 0 1 a1
    (arc 9280784638125 4186202574487 3391751 0 8774804017901 1 c20o18p5 c20o18p3 c20o18p4 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 3301468368764 true 1237940039285380274898203674 8690028857428 0 1 a2
    (arc 9280784638125 3301468368764 3391751 0 4229314926847 0 c20o13p5 c20o13p1 c20o13p4 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 8690028857428 false 34916945 5920161711451 0 0 a3
    (arc 9280784638125 8690028857428 3391751 0 2810223453269 1 c20o15p5 c20o15p3 c20o15p4 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 5920161711452 true 1237940039285380273925182324 2035482959104 0 0 a4
    (arc 9280784638125 5920161711452 3391751 1 5732302473346 0 c20o14p4 c20o14p3 c20o14p2 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 2035482959104 false 20692933629 5885718521162 1 0 a5
    (arc 9280784638125 2035482959104 3391751 3 6372391599917 1 c20o12p4 c20o12p0 c20o12p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 5885718521163 true 1237940039285379932646612324 6754812209951 1 0 a6
    (arc 9280784638125 5885718521163 3391751 2 4951412786424 1 c20o6p3 c20o6p2 c20o6p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 6754812209951 false 4465226757380 8116307603832 1 0 a7
    (arc 9280784638125 6754812209951 3391751 0 7948731224473 1 c20o10p3 c20o10p0 c20o10p2 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 8116307603833 true 1237940039285333994251372314 7377983751281 1 0 a8
    (arc 9280784638125 8116307603833 3391751 0 4838827863584 1 c20o2p4 c20o2p1 c20o2p3 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 7377983751281 false 381922055502194 7168064681556 0 0 a9
    (arc 9280784638125 7377983751281 3391751 0 7551098171188 0 c20o3p3 c20o3p0 c20o3p2 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 7168064681557 true 1237940039282876416143656674 4779233634539 1 0 a10
    (arc 9280784638125 7168064681557 3391751 0 1564753231886 1 c20o9p4 c20o9p2 c20o9p3 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 4779233634539 false 12953636989943895 8389608052798 1 1 a11
    (arc 9280784638125 4779233634539 3391751 3 7170079110922 0 c20o4p4 c20o4p0 c20o4p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 8389608052799 true 1237940039233119371536611504 8362448990703 1 0 a12
    (arc 9280784638125 8389608052799 3391751 0 6582316133152 0 c20o16p4 c20o16p0 c20o16p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 8362448990703 false 161429736530118959 3750133840640 0 0 a13
    (arc 9280784638125 8362448990703 3391751 12 666933605469 0 c20o7p4 c20o7p3 c20o7p2 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 3750133840641 true 1237940038913995487553896224 1343751358707 1 0 a14
    (arc 9280784638125 3750133840641 3391751 4 728284510593 1 c20o11p4 c20o11p3 c20o11p2 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 1343751358707 false 610116075740491775 7584774265664 0 1 a15
    (arc 9280784638125 1343751358707 3391751 35 488786175711 1 c20o5p3 c20o5p0 c20o5p2 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 7584774265665 true 1237940038616770544557970944 2873978854425 1 1 a16
    (arc 9280784638125 7584774265665 3391751 89 4930849784295 1 c20o8p2 c20o8p0 c20o8p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 2873978854425 false 431565146817638399 5568470782874 1 1 a17
    (arc 9280784638125 2873978854425 3391751 9421 4620875831775 1 c20o1p2 c20o1p0 c20o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 5568470782875 true 1237940039163735174490292224 0 0 0 a18
    (arc 9280784638125 5568470782875 3391751 847937 7424627710500 1 c20o0p2 c20o0p0 c20o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 0 false 0 0 0 0 a19 (emptyRun 3391751 9280784638125) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled20 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a20


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert20_2 (x : ℕ) (hx : x=2^15638951) :
    (Nat.digits 2 ((x*2^90).descFactorial 20 / 9280784638125)).count 1 % 2 = 0 := by
  have a0 : (0%9280784638125, (Nat.digits 2 (0/9280784638125)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124034 7898516429737 1 0 a0
    (arc 9280784638125 1 15638951 1 1708919914748 1 c20o17p3 c20o17p0 c20o17p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 7898516429737 false 16814 8869939151638 1 1 a1
    (arc 9280784638125 7898516429737 15638951 1 3206333235026 0 c20o18p5 c20o18p1 c20o18p2 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 8869939151639 true 1237940039285380274898203674 6833871929803 0 1 a2
    (arc 9280784638125 8869939151639 15638951 2 6085471854472 0 c20o13p5 c20o13p2 c20o13p3 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 6833871929803 false 34916945 4064004783826 1 0 a3
    (arc 9280784638125 6833871929803 15638951 2 4666380380894 0 c20o15p5 c20o15p1 c20o15p2 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 4064004783827 true 1237940039285380273925182324 5747796814354 0 1 a4
    (arc 9280784638125 4064004783827 15638951 2 2019988618096 1 c20o14p4 c20o14p0 c20o14p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 5747796814354 false 20692933629 317247738287 0 1 a5
    (arc 9280784638125 5747796814354 15638951 14 2660077744667 0 c20o12p4 c20o12p2 c20o12p3 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 317247738288 true 1237940039285379932646612324 6754812209951 1 0 a6
    (arc 9280784638125 317247738288 15638951 6 4951412786424 0 c20o6p3 c20o6p0 c20o6p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 6754812209951 false 4465226757380 2547836820957 1 1 a7
    (arc 9280784638125 6754812209951 15638951 2 4236417369223 0 c20o10p3 c20o10p0 c20o10p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 2547836820958 true 1237940039285333994251372314 7377983751281 1 0 a8
    (arc 9280784638125 2547836820958 15638951 2 4838827863584 0 c20o2p4 c20o2p2 c20o2p3 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 7377983751281 false 381922055502194 1599593898681 1 1 a9
    (arc 9280784638125 7377983751281 15638951 2 3838784315938 0 c20o3p3 c20o3p0 c20o3p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 1599593898682 true 1237940039282876416143656674 1066919779289 0 0 a10
    (arc 9280784638125 1599593898682 15638951 2 5277067087136 1 c20o9p4 c20o9p0 c20o9p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 1066919779289 false 12953636989943895 6533451125173 0 0 a11
    (arc 9280784638125 1066919779289 15638951 14 9026236038547 0 c20o4p4 c20o4p2 c20o4p3 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 6533451125174 true 1237940039233119371536611504 937821280203 1 0 a12
    (arc 9280784638125 6533451125174 15638951 2 4726159205527 1 c20o16p4 c20o16p2 c20o16p3 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 937821280203 false 161429736530118959 37819985390 1 0 a13
    (arc 9280784638125 937821280203 15638951 55 4379247460719 1 c20o7p4 c20o7p0 c20o7p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 37819985391 true 1237940038913995487553896224 6912222141582 1 0 a14
    (arc 9280784638125 37819985391 15638951 18 4440598365843 1 c20o11p4 c20o11p0 c20o11p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 6912222141582 false 610116075740491775 7584774265664 0 1 a15
    (arc 9280784638125 6912222141582 15638951 165 488786175711 1 c20o5p3 c20o5p1 c20o5p2 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 7584774265665 true 1237940038616770544557970944 2873978854425 1 1 a16
    (arc 9280784638125 7584774265665 15638951 413 4930849784295 1 c20o8p2 c20o8p0 c20o8p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 2873978854425 false 431565146817638399 5568470782874 1 1 a17
    (arc 9280784638125 2873978854425 15638951 43441 4620875831775 1 c20o1p2 c20o1p0 c20o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 5568470782875 true 1237940039163735174490292224 0 0 0 a18
    (arc 9280784638125 5568470782875 15638951 3909737 7424627710500 1 c20o0p2 c20o0p0 c20o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 0 false 0 0 0 0 a19 (emptyRun 15638951 9280784638125) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled20 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a20

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private lemma falling21 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    ([(false, 0), (false, 2432902008176640000), (true, 1237940030532432238137524224), (false, 13803759753640703999), (true, 1237940026414449029748135424), (false, 8037811822645051775), (true, 1237940035685400756951517024), (false, 1206647803780373359), (true, 1237940038974046631737733584), (false, 63030812099294895), (true, 1237940039275237975033612774), (false, 1307535010540394), (true, 1237940039285244689716224694), (false, 11310276995380), (true, 1237940039285379518787939724), (false, 40171771629), (true, 1237940039285380273226843404), (false, 53327945), (true, 1237940039285380274897867374), (false, 20614), (true, 1237940039285380274899124014)] : List (Bool × ℕ)).foldr (fun s n => (n * x + (if s.1 then x - 1 else 0)) * B + s.2) 0 =
      (x * B).descFactorial 21 := by
  let low (n c : ℕ) := (n * x + 0) * B + c
  let high (n c : ℕ) := (n * x + (x - 1)) * B + c
  calc
    _ = (low (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high (low (high 0 1237940039285380274899124014) 20614) 1237940039285380274897867374) 53327945) 1237940039285380273226843404) 40171771629) 1237940039285379518787939724) 11310276995380) 1237940039285244689716224694) 1307535010540394) 1237940039275237975033612774) 63030812099294895) 1237940038974046631737733584) 1206647803780373359) 1237940035685400756951517024) 8037811822645051775) 1237940026414449029748135424) 13803759753640703999) 1237940030532432238137524224) 2432902008176640000) 0) := by rfl
    _ = _ := by
      dsimp only [low, high]
      cases x with
      | zero => omega
      | succ y =>
        subst B
        have shift (j : ℕ) (hj : j ≤ 1237940039285380274899124224) :
            y.succ * 1237940039285380274899124224 - j = y * 1237940039285380274899124224 + (1237940039285380274899124224 - j) := by
          rw [Nat.succ_mul, Nat.add_sub_assoc hj]
        have lift (j r : ℕ) (h : (y.succ * 1237940039285380274899124224).descFactorial j = r)
            (hj : j ≤ 1237940039285380274899124224) :
            (y.succ * 1237940039285380274899124224).descFactorial (j+1) = (y * 1237940039285380274899124224 + (1237940039285380274899124224 - j)) * r :=
          congrArg₂ Nat.mul (shift j hj) h
        have f0 : (y.succ * 1237940039285380274899124224).descFactorial 0 = 1 := rfl
        have f1 := lift 0 _ f0 (by decide)
        have f2 := lift 1 _ f1 (by decide)
        have f3 := lift 2 _ f2 (by decide)
        have f4 := lift 3 _ f3 (by decide)
        have f5 := lift 4 _ f4 (by decide)
        have f6 := lift 5 _ f5 (by decide)
        have f7 := lift 6 _ f6 (by decide)
        have f8 := lift 7 _ f7 (by decide)
        have f9 := lift 8 _ f8 (by decide)
        have f10 := lift 9 _ f9 (by decide)
        have f11 := lift 10 _ f10 (by decide)
        have f12 := lift 11 _ f11 (by decide)
        have f13 := lift 12 _ f12 (by decide)
        have f14 := lift 13 _ f13 (by decide)
        have f15 := lift 14 _ f14 (by decide)
        have f16 := lift 15 _ f15 (by decide)
        have f17 := lift 16 _ f16 (by decide)
        have f18 := lift 17 _ f17 (by decide)
        have f19 := lift 18 _ f18 (by decide)
        have f20 := lift 19 _ f19 (by decide)
        have f21 := lift 20 _ f20 (by decide)
        rw [f21]; simp only [Nat.succ_sub_one]; ring


set_option maxRecDepth 4096 in
private lemma unrolled21 (x B : ℕ) (hx : 0 < x) (hB : B = 1237940039285380274899124224) :
    ((((((((((((((((((((((((((((((((((((((((((0 * x + (if true then x - 1 else 0)) * B + 1237940039285380274899124014) * x + (if false then x - 1 else 0)) * B + 20614) * x + (if true then x - 1 else 0)) * B + 1237940039285380274897867374) * x + (if false then x - 1 else 0)) * B + 53327945) * x + (if true then x - 1 else 0)) * B + 1237940039285380273226843404) * x + (if false then x - 1 else 0)) * B + 40171771629) * x + (if true then x - 1 else 0)) * B + 1237940039285379518787939724) * x + (if false then x - 1 else 0)) * B + 11310276995380) * x + (if true then x - 1 else 0)) * B + 1237940039285244689716224694) * x + (if false then x - 1 else 0)) * B + 1307535010540394) * x + (if true then x - 1 else 0)) * B + 1237940039275237975033612774) * x + (if false then x - 1 else 0)) * B + 63030812099294895) * x + (if true then x - 1 else 0)) * B + 1237940038974046631737733584) * x + (if false then x - 1 else 0)) * B + 1206647803780373359) * x + (if true then x - 1 else 0)) * B + 1237940035685400756951517024) * x + (if false then x - 1 else 0)) * B + 8037811822645051775) * x + (if true then x - 1 else 0)) * B + 1237940026414449029748135424) * x + (if false then x - 1 else 0)) * B + 13803759753640703999) * x + (if true then x - 1 else 0)) * B + 1237940030532432238137524224) * x + (if false then x - 1 else 0)) * B + 2432902008176640000) * x + (if false then x - 1 else 0)) * B + 0) = (x * B).descFactorial 21 :=
  falling21 x B hx hB

private theorem period21 : (2:ℕ)^321489000 % 194896477400625 = 1 % 194896477400625 := by
  have h0 : (2:ℕ)^81 ≡ 120805700435477 [MOD 194896477400625] := by decide
  have h1 : (2:ℕ)^6561 ≡ 101558629817702 [MOD 194896477400625] :=
    raise_mod (n := 81) (m := 6561) (r := 120805700435477) (s := 101558629817702)
      81 h0 (by decide) (by decide +kernel)
  have h2 : (2:ℕ)^820125 ≡ 15045778713932 [MOD 194896477400625] :=
    raise_mod (n := 6561) (m := 820125) (r := 101558629817702) (s := 15045778713932)
      125 h1 (by decide) (by decide +kernel)
  have h3 : (2:ℕ)^40186125 ≡ 110505277848932 [MOD 194896477400625] :=
    raise_mod (n := 820125) (m := 40186125) (r := 15045778713932) (s := 110505277848932)
      49 h2 (by decide) (by decide +kernel)
  have h4 : (2:ℕ)^321489000 ≡ 1 [MOD 194896477400625] :=
    raise_mod (n := 40186125) (m := 321489000) (r := 110505277848932) (s := 1)
      8 h3 (by decide) (by decide +kernel)
  exact h4


private lemma transfer21 (q w : ℕ) (hw : (3240*q + 2801 - 90) % (321489000+321489000) = w)
    (he : ∀ x : ℕ, x = 2^w → (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0) :
    ∃ j ∈ List.range' 1 (2 ^ (3240 * q + 2801)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2801)).choose j) = true := by
  have bound : 21 ≤ 2 ^ (3240*q + 2801) :=
    le_trans (by decide : 21 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
  apply witness _ 21 (by decide) bound
  apply (periodic_column (t := 90) (l := 321489000) (d := 194896477400625) (z := 18)
    (ds := ([(false, 0), (false, 2432902008176640000), (true, 1237940030532432238137524224), (false, 13803759753640703999), (true, 1237940026414449029748135424), (false, 8037811822645051775), (true, 1237940035685400756951517024), (false, 1206647803780373359), (true, 1237940038974046631737733584), (false, 63030812099294895), (true, 1237940039275237975033612774), (false, 1307535010540394), (true, 1237940039285244689716224694), (false, 11310276995380), (true, 1237940039285379518787939724), (false, 40171771629), (true, 1237940039285380273226843404), (false, 53327945), (true, 1237940039285380274897867374), (false, 20614), (true, 1237940039285380274899124014)] : List (Bool × ℕ))) (by omega) (by decide) period21 (by decide)
    (fun e => by rw [pow_add]; exact falling21 (2 ^ e) (2 ^ 90) (by positivity) (by decide))
    (by decide)).2
  rw [hw, pow_add]
  exact he _ rfl

private lemma c21o0p0 : ((19 * 2^0)%21, (Nat.digits 2 ((19 * 2^0)/21)).count 1 % 2) = (19,0) :=
  start 21 19 (by decide)
private lemma c21o0p1 : ((19 * 2^5)%21, (Nat.digits 2 ((19 * 2^5)/21)).count 1 % 2) = (20,1) :=
  extend 5 5 20 1 1 c21o0p0 (by decide +kernel) (by decide) (by decide)
private lemma c21o0p2 : ((19 * 2^6)%21, (Nat.digits 2 ((19 * 2^6)/21)).count 1 % 2) = (19,0) :=
  extend 6 1 19 1 0 c21o0p1 (by decide +kernel) (by decide) (by decide)
private lemma c21o1p0 : ((4274269 * 2^0)%20369349, (Nat.digits 2 ((4274269 * 2^0)/20369349)).count 1 % 2) = (4274269,0) :=
  start 20369349 4274269 (by decide)
private lemma c21o1p1 : ((4274269 * 2^2351)%20369349, (Nat.digits 2 ((4274269 * 2^2351)/20369349)).count 1 % 2) = (20216150,1) :=
  extend 2351 2351 20216150 1 1 c21o1p0 (by decide +kernel) (by decide) (by decide)
private lemma c21o1p2 : ((4274269 * 2^2520)%20369349, (Nat.digits 2 ((4274269 * 2^2520)/20369349)).count 1 % 2) = (4274269,1) :=
  extend 2520 169 4274269 0 1 c21o1p1 (by decide +kernel) (by decide) (by decide)
private lemma c21o2p0 : ((3551308528 * 2^0)%3564636075, (Nat.digits 2 ((3551308528 * 2^0)/3564636075)).count 1 % 2) = (3551308528,0) :=
  start 3564636075 3551308528 (by decide)
private lemma c21o2p1 : ((3551308528 * 2^2351)%3564636075, (Nat.digits 2 ((3551308528 * 2^2351)/3564636075)).count 1 % 2) = (250876919,0) :=
  extend 2351 2351 250876919 0 0 c21o2p0 (by decide +kernel) (by decide) (by decide)
private lemma c21o2p2 : ((3551308528 * 2^2520)%3564636075, (Nat.digits 2 ((3551308528 * 2^2520)/3564636075)).count 1 % 2) = (2023607353,1) :=
  extend 2520 169 2023607353 1 1 c21o2p1 (by decide +kernel) (by decide) (by decide)
private lemma c21o2p3 : ((3551308528 * 2^4871)%3564636075, (Nat.digits 2 ((3551308528 * 2^4871)/3564636075)).count 1 % 2) = (1269344369,1) :=
  extend 4871 2351 1269344369 0 1 c21o2p2 (by decide +kernel) (by decide) (by decide)
private lemma c21o2p4 : ((3551308528 * 2^5040)%3564636075, (Nat.digits 2 ((3551308528 * 2^5040)/3564636075)).count 1 % 2) = (495906178,0) :=
  extend 5040 169 495906178 1 0 c21o2p3 (by decide +kernel) (by decide) (by decide)
private lemma c21o2p5 : ((3551308528 * 2^7391)%3564636075, (Nat.digits 2 ((3551308528 * 2^7391)/3564636075)).count 1 % 2) = (2287811819,0) :=
  extend 7391 2351 2287811819 0 0 c21o2p4 (by decide +kernel) (by decide) (by decide)
private lemma c21o2p6 : ((3551308528 * 2^7560)%3564636075, (Nat.digits 2 ((3551308528 * 2^7560)/3564636075)).count 1 % 2) = (2532841078,1) :=
  extend 7560 169 2532841078 1 1 c21o2p5 (by decide +kernel) (by decide) (by decide)
private lemma c21o2p7 : ((3551308528 * 2^9911)%3564636075, (Nat.digits 2 ((3551308528 * 2^9911)/3564636075)).count 1 % 2) = (3306279269,1) :=
  extend 9911 2351 3306279269 0 1 c21o2p6 (by decide +kernel) (by decide) (by decide)
private lemma c21o2p8 : ((3551308528 * 2^10080)%3564636075, (Nat.digits 2 ((3551308528 * 2^10080)/3564636075)).count 1 % 2) = (1005139903,1) :=
  extend 10080 169 1005139903 0 1 c21o2p7 (by decide +kernel) (by decide) (by decide)
private lemma c21o2p9 : ((3551308528 * 2^12431)%3564636075, (Nat.digits 2 ((3551308528 * 2^12431)/3564636075)).count 1 % 2) = (760110644,0) :=
  extend 12431 2351 760110644 1 0 c21o2p8 (by decide +kernel) (by decide) (by decide)
private lemma c21o2p10 : ((3551308528 * 2^12600)%3564636075, (Nat.digits 2 ((3551308528 * 2^12600)/3564636075)).count 1 % 2) = (3042074803,0) :=
  extend 12600 169 3042074803 0 0 c21o2p9 (by decide +kernel) (by decide) (by decide)
private lemma c21o2p11 : ((3551308528 * 2^14951)%3564636075, (Nat.digits 2 ((3551308528 * 2^14951)/3564636075)).count 1 % 2) = (1778578094,0) :=
  extend 14951 2351 1778578094 0 0 c21o2p10 (by decide +kernel) (by decide) (by decide)
private lemma c21o2p12 : ((3551308528 * 2^15120)%3564636075, (Nat.digits 2 ((3551308528 * 2^15120)/3564636075)).count 1 % 2) = (1514373628,0) :=
  extend 15120 169 1514373628 0 0 c21o2p11 (by decide +kernel) (by decide) (by decide)
private lemma c21o2p13 : ((3551308528 * 2^17471)%3564636075, (Nat.digits 2 ((3551308528 * 2^17471)/3564636075)).count 1 % 2) = (2797045544,0) :=
  extend 17471 2351 2797045544 0 0 c21o2p12 (by decide +kernel) (by decide) (by decide)
private lemma c21o2p14 : ((3551308528 * 2^17640)%3564636075, (Nat.digits 2 ((3551308528 * 2^17640)/3564636075)).count 1 % 2) = (3551308528,0) :=
  extend 17640 169 3551308528 0 0 c21o2p13 (by decide +kernel) (by decide) (by decide)
private lemma c21o3p0 : ((6383855824 * 2^0)%19249034805, (Nat.digits 2 ((6383855824 * 2^0)/19249034805)).count 1 % 2) = (6383855824,0) :=
  start 19249034805 6383855824 (by decide)
private lemma c21o3p1 : ((6383855824 * 2^22680)%19249034805, (Nat.digits 2 ((6383855824 * 2^22680)/19249034805)).count 1 % 2) = (17383304284,0) :=
  extend 22680 22680 17383304284 0 0 c21o3p0 (by decide +kernel) (by decide) (by decide)
private lemma c21o3p2 : ((6383855824 * 2^45360)%19249034805, (Nat.digits 2 ((6383855824 * 2^45360)/19249034805)).count 1 % 2) = (9133717939,0) :=
  extend 45360 22680 9133717939 0 0 c21o3p1 (by decide +kernel) (by decide) (by decide)
private lemma c21o3p3 : ((6383855824 * 2^68040)%19249034805, (Nat.digits 2 ((6383855824 * 2^68040)/19249034805)).count 1 % 2) = (884131594,1) :=
  extend 68040 22680 884131594 1 1 c21o3p2 (by decide +kernel) (by decide) (by decide)
private lemma c21o3p4 : ((6383855824 * 2^90720)%19249034805, (Nat.digits 2 ((6383855824 * 2^90720)/19249034805)).count 1 % 2) = (11883580054,1) :=
  extend 90720 22680 11883580054 0 1 c21o3p3 (by decide +kernel) (by decide) (by decide)
private lemma c21o3p5 : ((6383855824 * 2^113400)%19249034805, (Nat.digits 2 ((6383855824 * 2^113400)/19249034805)).count 1 % 2) = (3633993709,0) :=
  extend 113400 22680 3633993709 1 0 c21o3p4 (by decide +kernel) (by decide) (by decide)
private lemma c21o3p6 : ((6383855824 * 2^125831)%19249034805, (Nat.digits 2 ((6383855824 * 2^125831)/19249034805)).count 1 % 2) = (15465191642,0) :=
  extend 125831 12431 15465191642 0 0 c21o3p5 (by decide +kernel) (by decide) (by decide)
private lemma c21o3p7 : ((6383855824 * 2^136080)%19249034805, (Nat.digits 2 ((6383855824 * 2^136080)/19249034805)).count 1 % 2) = (14633442169,0) :=
  extend 136080 10249 14633442169 0 0 c21o3p6 (by decide +kernel) (by decide) (by decide)
private lemma c21o3p8 : ((6383855824 * 2^158760)%19249034805, (Nat.digits 2 ((6383855824 * 2^158760)/19249034805)).count 1 % 2) = (6383855824,0) :=
  extend 158760 22680 6383855824 0 0 c21o3p7 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p0 : ((19475790497 * 2^0)%26723773125, (Nat.digits 2 ((19475790497 * 2^0)/26723773125)).count 1 % 2) = (19475790497,0) :=
  start 26723773125 19475790497 (by decide)
private lemma c21o4p1 : ((19475790497 * 2^1860851)%26723773125, (Nat.digits 2 ((19475790497 * 2^1860851)/26723773125)).count 1 % 2) = (5326939381,0) :=
  extend 1860851 1860851 5326939381 0 0 c21o4p0 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p2 : ((19475790497 * 2^2371151)%26723773125, (Nat.digits 2 ((19475790497 * 2^2371151)/26723773125)).count 1 % 2) = (22379251756,1) :=
  extend 2371151 510300 22379251756 1 1 c21o4p1 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p3 : ((19475790497 * 2^6963851)%26723773125, (Nat.digits 2 ((19475790497 * 2^6963851)/26723773125)).count 1 % 2) = (15507424381,1) :=
  extend 6963851 4592700 15507424381 0 1 c21o4p2 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p4 : ((19475790497 * 2^9515351)%26723773125, (Nat.digits 2 ((19475790497 * 2^9515351)/26723773125)).count 1 % 2) = (20597666881,1) :=
  extend 9515351 2551500 20597666881 0 1 c21o4p3 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p5 : ((19475790497 * 2^11556551)%26723773125, (Nat.digits 2 ((19475790497 * 2^11556551)/26723773125)).count 1 % 2) = (8635597006,0) :=
  extend 11556551 2041200 8635597006 1 0 c21o4p4 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p6 : ((19475790497 * 2^14618351)%26723773125, (Nat.digits 2 ((19475790497 * 2^14618351)/26723773125)).count 1 % 2) = (4054378756,0) :=
  extend 14618351 3061800 4054378756 0 0 c21o4p5 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p7 : ((19475790497 * 2^15128651)%26723773125, (Nat.digits 2 ((19475790497 * 2^15128651)/26723773125)).count 1 % 2) = (21106691131,0) :=
  extend 15128651 510300 21106691131 0 0 c21o4p6 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p8 : ((19475790497 * 2^16659551)%26723773125, (Nat.digits 2 ((19475790497 * 2^16659551)/26723773125)).count 1 % 2) = (18816082006,0) :=
  extend 16659551 1530900 18816082006 0 0 c21o4p7 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p9 : ((19475790497 * 2^16777216)%26723773125, (Nat.digits 2 ((19475790497 * 2^16777216)/26723773125)).count 1 % 2) = (3968677892,0) :=
  extend 16777216 117665 3968677892 0 0 c21o4p8 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p10 : ((19475790497 * 2^17169851)%26723773125, (Nat.digits 2 ((19475790497 * 2^17169851)/26723773125)).count 1 % 2) = (9144621256,0) :=
  extend 17169851 392635 9144621256 0 0 c21o4p9 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p11 : ((19475790497 * 2^17680151)%26723773125, (Nat.digits 2 ((19475790497 * 2^17680151)/26723773125)).count 1 % 2) = (26196933631,0) :=
  extend 17680151 510300 26196933631 0 0 c21o4p10 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p12 : ((19475790497 * 2^17860500)%26723773125, (Nat.digits 2 ((19475790497 * 2^17860500)/26723773125)).count 1 % 2) = (10567866122,1) :=
  extend 17860500 180349 10567866122 1 1 c21o4p11 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p13 : ((19475790497 * 2^20231651)%26723773125, (Nat.digits 2 ((19475790497 * 2^20231651)/26723773125)).count 1 % 2) = (4563403006,1) :=
  extend 20231651 2371151 4563403006 0 1 c21o4p12 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p14 : ((19475790497 * 2^21762551)%26723773125, (Nat.digits 2 ((19475790497 * 2^21762551)/26723773125)).count 1 % 2) = (2272793881,1) :=
  extend 21762551 1530900 2272793881 0 1 c21o4p13 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p15 : ((19475790497 * 2^27375851)%26723773125, (Nat.digits 2 ((19475790497 * 2^27375851)/26723773125)).count 1 % 2) = (2781818131,1) :=
  extend 27375851 5613300 2781818131 0 1 c21o4p14 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p16 : ((19475790497 * 2^27886151)%26723773125, (Nat.digits 2 ((19475790497 * 2^27886151)/26723773125)).count 1 % 2) = (19834130506,0) :=
  extend 27886151 510300 19834130506 1 0 c21o4p15 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p17 : ((19475790497 * 2^29417051)%26723773125, (Nat.digits 2 ((19475790497 * 2^29417051)/26723773125)).count 1 % 2) = (17543521381,0) :=
  extend 29417051 1530900 17543521381 0 0 c21o4p16 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p18 : ((19475790497 * 2^30437651)%26723773125, (Nat.digits 2 ((19475790497 * 2^30437651)/26723773125)).count 1 % 2) = (24924373006,0) :=
  extend 30437651 1020600 24924373006 0 0 c21o4p17 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p19 : ((19475790497 * 2^33554432)%26723773125, (Nat.digits 2 ((19475790497 * 2^33554432)/26723773125)).count 1 % 2) = (20513555987,0) :=
  extend 33554432 3116781 20513555987 0 0 c21o4p18 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p20 : ((19475790497 * 2^35540651)%26723773125, (Nat.digits 2 ((19475790497 * 2^35540651)/26723773125)).count 1 % 2) = (8381084881,1) :=
  extend 35540651 1986219 8381084881 1 1 c21o4p19 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p21 : ((19475790497 * 2^35721000)%26723773125, (Nat.digits 2 ((19475790497 * 2^35721000)/26723773125)).count 1 % 2) = (1659941747,0) :=
  extend 35721000 180349 1659941747 1 0 c21o4p20 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p22 : ((19475790497 * 2^42174551)%26723773125, (Nat.digits 2 ((19475790497 * 2^42174551)/26723773125)).count 1 % 2) = (16270960756,0) :=
  extend 42174551 6453551 16270960756 0 0 c21o4p21 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p23 : ((19475790497 * 2^42684851)%26723773125, (Nat.digits 2 ((19475790497 * 2^42684851)/26723773125)).count 1 % 2) = (6599500006,1) :=
  extend 42684851 510300 6599500006 1 1 c21o4p22 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p24 : ((19475790497 * 2^45746651)%26723773125, (Nat.digits 2 ((19475790497 * 2^45746651)/26723773125)).count 1 % 2) = (2018281756,1) :=
  extend 45746651 3061800 2018281756 0 1 c21o4p23 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p25 : ((19475790497 * 2^47787851)%26723773125, (Nat.digits 2 ((19475790497 * 2^47787851)/26723773125)).count 1 % 2) = (16779985006,1) :=
  extend 47787851 2041200 16779985006 0 1 c21o4p24 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p26 : ((19475790497 * 2^50331648)%26723773125, (Nat.digits 2 ((19475790497 * 2^50331648)/26723773125)).count 1 % 2) = (1625099282,1) :=
  extend 50331648 2543797 1625099282 0 1 c21o4p25 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p27 : ((19475790497 * 2^50849651)%26723773125, (Nat.digits 2 ((19475790497 * 2^50849651)/26723773125)).count 1 % 2) = (12198766756,0) :=
  extend 50849651 518003 12198766756 1 0 c21o4p26 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p28 : ((19475790497 * 2^52380551)%26723773125, (Nat.digits 2 ((19475790497 * 2^52380551)/26723773125)).count 1 % 2) = (9908157631,0) :=
  extend 52380551 1530900 9908157631 0 0 c21o4p27 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p29 : ((19475790497 * 2^52890851)%26723773125, (Nat.digits 2 ((19475790497 * 2^52890851)/26723773125)).count 1 % 2) = (236696881,0) :=
  extend 52890851 510300 236696881 0 0 c21o4p28 (by decide +kernel) (by decide) (by decide)
private lemma c21o4p30 : ((19475790497 * 2^53581500)%26723773125, (Nat.digits 2 ((19475790497 * 2^53581500)/26723773125)).count 1 % 2) = (19475790497,0) :=
  extend 53581500 690649 19475790497 0 0 c21o4p29 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p0 : ((31834710272 * 2^0)%32662389375, (Nat.digits 2 ((31834710272 * 2^0)/32662389375)).count 1 % 2) = (31834710272,0) :=
  start 32662389375 31834710272 (by decide)
private lemma c21o5p1 : ((31834710272 * 2^46451)%32662389375, (Nat.digits 2 ((31834710272 * 2^46451)/32662389375)).count 1 % 2) = (23331125206,0) :=
  extend 46451 46451 23331125206 0 0 c21o5p0 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p2 : ((31834710272 * 2^56700)%32662389375, (Nat.digits 2 ((31834710272 * 2^56700)/32662389375)).count 1 % 2) = (19080824897,1) :=
  extend 56700 10249 19080824897 1 1 c21o5p1 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p3 : ((31834710272 * 2^216551)%32662389375, (Nat.digits 2 ((31834710272 * 2^216551)/32662389375)).count 1 % 2) = (20531491831,1) :=
  extend 216551 159851 20531491831 0 1 c21o5p2 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p4 : ((31834710272 * 2^329951)%32662389375, (Nat.digits 2 ((31834710272 * 2^329951)/32662389375)).count 1 % 2) = (7777606456,0) :=
  extend 329951 113400 7777606456 1 0 c21o5p3 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p5 : ((31834710272 * 2^453600)%32662389375, (Nat.digits 2 ((31834710272 * 2^453600)/32662389375)).count 1 % 2) = (27790795397,1) :=
  extend 453600 123649 27790795397 1 1 c21o5p4 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p6 : ((31834710272 * 2^567000)%32662389375, (Nat.digits 2 ((31834710272 * 2^567000)/32662389375)).count 1 % 2) = (2283024647,1) :=
  extend 567000 113400 2283024647 0 1 c21o5p5 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p7 : ((31834710272 * 2^623700)%32662389375, (Nat.digits 2 ((31834710272 * 2^623700)/32662389375)).count 1 % 2) = (22191528647,0) :=
  extend 623700 56700 22191528647 1 0 c21o5p6 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p8 : ((31834710272 * 2^726851)%32662389375, (Nat.digits 2 ((31834710272 * 2^726851)/32662389375)).count 1 % 2) = (12132591706,0) :=
  extend 726851 103151 12132591706 0 0 c21o5p7 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p9 : ((31834710272 * 2^896951)%32662389375, (Nat.digits 2 ((31834710272 * 2^896951)/32662389375)).count 1 % 2) = (9332958331,0) :=
  extend 896951 170100 9332958331 0 0 c21o5p8 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p10 : ((31834710272 * 2^907200)%32662389375, (Nat.digits 2 ((31834710272 * 2^907200)/32662389375)).count 1 % 2) = (23746880522,1) :=
  extend 907200 10249 23746880522 1 1 c21o5p9 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p11 : ((31834710272 * 2^1067051)%32662389375, (Nat.digits 2 ((31834710272 * 2^1067051)/32662389375)).count 1 % 2) = (6533324956,0) :=
  extend 1067051 159851 6533324956 1 0 c21o5p10 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p12 : ((31834710272 * 2^1180451)%32662389375, (Nat.digits 2 ((31834710272 * 2^1180451)/32662389375)).count 1 % 2) = (26441828956,0) :=
  extend 1180451 113400 26441828956 0 0 c21o5p11 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p13 : ((31834710272 * 2^1293851)%32662389375, (Nat.digits 2 ((31834710272 * 2^1293851)/32662389375)).count 1 % 2) = (13687943581,0) :=
  extend 1293851 113400 13687943581 0 0 c21o5p12 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p14 : ((31834710272 * 2^1304100)%32662389375, (Nat.digits 2 ((31834710272 * 2^1304100)/32662389375)).count 1 % 2) = (32456851022,1) :=
  extend 1304100 10249 32456851022 1 1 c21o5p13 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p15 : ((31834710272 * 2^1474200)%32662389375, (Nat.digits 2 ((31834710272 * 2^1474200)/32662389375)).count 1 % 2) = (26857584272,1) :=
  extend 1474200 170100 26857584272 0 1 c21o5p14 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p16 : ((31834710272 * 2^1577351)%32662389375, (Nat.digits 2 ((31834710272 * 2^1577351)/32662389375)).count 1 % 2) = (30796814206,1) :=
  extend 1577351 103151 30796814206 0 1 c21o5p15 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p17 : ((31834710272 * 2^1587600)%32662389375, (Nat.digits 2 ((31834710272 * 2^1587600)/32662389375)).count 1 % 2) = (1349813522,0) :=
  extend 1587600 10249 1349813522 1 0 c21o5p16 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p18 : ((31834710272 * 2^1634051)%32662389375, (Nat.digits 2 ((31834710272 * 2^1634051)/32662389375)).count 1 % 2) = (8088676831,0) :=
  extend 1634051 46451 8088676831 0 0 c21o5p17 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p19 : ((31834710272 * 2^1747451)%32662389375, (Nat.digits 2 ((31834710272 * 2^1747451)/32662389375)).count 1 % 2) = (27997180831,1) :=
  extend 1747451 113400 27997180831 1 1 c21o5p18 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p20 : ((31834710272 * 2^1757700)%32662389375, (Nat.digits 2 ((31834710272 * 2^1757700)/32662389375)).count 1 % 2) = (28412936147,0) :=
  extend 1757700 10249 28412936147 1 0 c21o5p19 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p21 : ((31834710272 * 2^1871100)%32662389375, (Nat.digits 2 ((31834710272 * 2^1871100)/32662389375)).count 1 % 2) = (2905165397,0) :=
  extend 1871100 113400 2905165397 0 0 c21o5p20 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p22 : ((31834710272 * 2^2041200)%32662389375, (Nat.digits 2 ((31834710272 * 2^2041200)/32662389375)).count 1 % 2) = (29968288022,0) :=
  extend 2041200 170100 29968288022 0 0 c21o5p21 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p23 : ((31834710272 * 2^2201051)%32662389375, (Nat.digits 2 ((31834710272 * 2^2201051)/32662389375)).count 1 % 2) = (9644028706,1) :=
  extend 2201051 159851 9644028706 1 1 c21o5p22 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p24 : ((31834710272 * 2^2314451)%32662389375, (Nat.digits 2 ((31834710272 * 2^2314451)/32662389375)).count 1 % 2) = (29552532706,1) :=
  extend 2314451 113400 29552532706 0 1 c21o5p23 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p25 : ((31834710272 * 2^2427851)%32662389375, (Nat.digits 2 ((31834710272 * 2^2427851)/32662389375)).count 1 % 2) = (16798647331,1) :=
  extend 2427851 113400 16798647331 0 1 c21o5p24 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p26 : ((31834710272 * 2^2438100)%32662389375, (Nat.digits 2 ((31834710272 * 2^2438100)/32662389375)).count 1 % 2) = (6015869147,0) :=
  extend 2438100 10249 6015869147 1 0 c21o5p25 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p27 : ((31834710272 * 2^2551500)%32662389375, (Nat.digits 2 ((31834710272 * 2^2551500)/32662389375)).count 1 % 2) = (13170487772,1) :=
  extend 2551500 113400 13170487772 1 1 c21o5p26 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p28 : ((31834710272 * 2^2711351)%32662389375, (Nat.digits 2 ((31834710272 * 2^2711351)/32662389375)).count 1 % 2) = (1245128581,0) :=
  extend 2711351 159851 1245128581 1 0 c21o5p27 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p29 : ((31834710272 * 2^2721600)%32662389375, (Nat.digits 2 ((31834710272 * 2^2721600)/32662389375)).count 1 % 2) = (7571221022,0) :=
  extend 2721600 10249 7571221022 0 0 c21o5p28 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p30 : ((31834710272 * 2^2835000)%32662389375, (Nat.digits 2 ((31834710272 * 2^2835000)/32662389375)).count 1 % 2) = (14725839647,1) :=
  extend 2835000 113400 14725839647 1 1 c21o5p29 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p31 : ((31834710272 * 2^2891700)%32662389375, (Nat.digits 2 ((31834710272 * 2^2891700)/32662389375)).count 1 % 2) = (1971954272,0) :=
  extend 2891700 56700 1971954272 1 0 c21o5p30 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p32 : ((31834710272 * 2^2994851)%32662389375, (Nat.digits 2 ((31834710272 * 2^2994851)/32662389375)).count 1 % 2) = (18353999206,0) :=
  extend 2994851 103151 18353999206 0 0 c21o5p31 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p33 : ((31834710272 * 2^3118500)%32662389375, (Nat.digits 2 ((31834710272 * 2^3118500)/32662389375)).count 1 % 2) = (16281191522,0) :=
  extend 3118500 123649 16281191522 0 0 c21o5p32 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p34 : ((31834710272 * 2^3458700)%32662389375, (Nat.digits 2 ((31834710272 * 2^3458700)/32662389375)).count 1 % 2) = (5082658022,0) :=
  extend 3458700 340200 5082658022 0 0 c21o5p33 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p35 : ((31834710272 * 2^3618551)%32662389375, (Nat.digits 2 ((31834710272 * 2^3618551)/32662389375)).count 1 % 2) = (29863603081,1) :=
  extend 3618551 159851 29863603081 1 1 c21o5p34 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p36 : ((31834710272 * 2^4015451)%32662389375, (Nat.digits 2 ((31834710272 * 2^4015451)/32662389375)).count 1 % 2) = (1556198956,1) :=
  extend 4015451 396900 1556198956 0 1 c21o5p35 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p37 : ((31834710272 * 2^4252500)%32662389375, (Nat.digits 2 ((31834710272 * 2^4252500)/32662389375)).count 1 % 2) = (22502599022,1) :=
  extend 4252500 237049 22502599022 0 1 c21o5p36 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p38 : ((31834710272 * 2^4412351)%32662389375, (Nat.digits 2 ((31834710272 * 2^4412351)/32662389375)).count 1 % 2) = (5911184206,0) :=
  extend 4412351 159851 5911184206 1 0 c21o5p37 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p39 : ((31834710272 * 2^4752551)%32662389375, (Nat.digits 2 ((31834710272 * 2^4752551)/32662389375)).count 1 % 2) = (311917456,0) :=
  extend 4752551 340200 311917456 0 0 c21o5p38 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p40 : ((31834710272 * 2^4819500)%32662389375, (Nat.digits 2 ((31834710272 * 2^4819500)/32662389375)).count 1 % 2) = (25613302772,1) :=
  extend 4819500 66949 25613302772 1 1 c21o5p39 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p41 : ((31834710272 * 2^4979351)%32662389375, (Nat.digits 2 ((31834710272 * 2^4979351)/32662389375)).count 1 % 2) = (7466536081,1) :=
  extend 4979351 159851 7466536081 0 1 c21o5p40 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p42 : ((31834710272 * 2^4989600)%32662389375, (Nat.digits 2 ((31834710272 * 2^4989600)/32662389375)).count 1 % 2) = (20014036022,0) :=
  extend 4989600 10249 20014036022 1 0 c21o5p41 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p43 : ((31834710272 * 2^5149451)%32662389375, (Nat.digits 2 ((31834710272 * 2^5149451)/32662389375)).count 1 % 2) = (4666902706,0) :=
  extend 5149451 159851 4666902706 0 0 c21o5p42 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p44 : ((31834710272 * 2^5273100)%32662389375, (Nat.digits 2 ((31834710272 * 2^5273100)/32662389375)).count 1 % 2) = (21569387897,1) :=
  extend 5273100 123649 21569387897 1 1 c21o5p43 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p45 : ((31834710272 * 2^5432951)%32662389375, (Nat.digits 2 ((31834710272 * 2^5432951)/32662389375)).count 1 % 2) = (21775773331,1) :=
  extend 5432951 159851 21775773331 0 1 c21o5p44 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p46 : ((31834710272 * 2^5546351)%32662389375, (Nat.digits 2 ((31834710272 * 2^5546351)/32662389375)).count 1 % 2) = (9021887956,1) :=
  extend 5546351 113400 9021887956 0 1 c21o5p45 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p47 : ((31834710272 * 2^5726700)%32662389375, (Nat.digits 2 ((31834710272 * 2^5726700)/32662389375)).count 1 % 2) = (17525473022,1) :=
  extend 5726700 180349 17525473022 0 1 c21o5p46 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p48 : ((31834710272 * 2^5840100)%32662389375, (Nat.digits 2 ((31834710272 * 2^5840100)/32662389375)).count 1 % 2) = (24680091647,0) :=
  extend 5840100 113400 24680091647 1 0 c21o5p47 (by decide +kernel) (by decide) (by decide)
private lemma c21o5p49 : ((31834710272 * 2^5953500)%32662389375, (Nat.digits 2 ((31834710272 * 2^5953500)/32662389375)).count 1 % 2) = (31834710272,0) :=
  extend 5953500 113400 31834710272 0 0 c21o5p48 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p0 : ((49800217858 * 2^0)%97987168125, (Nat.digits 2 ((49800217858 * 2^0)/97987168125)).count 1 % 2) = (49800217858,0) :=
  start 97987168125 49800217858 (by decide)
private lemma c21o6p1 : ((49800217858 * 2^850500)%97987168125, (Nat.digits 2 ((49800217858 * 2^850500)/97987168125)).count 1 % 2) = (45134162233,1) :=
  extend 850500 850500 45134162233 1 1 c21o6p0 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p2 : ((49800217858 * 2^1180451)%97987168125, (Nat.digits 2 ((49800217858 * 2^1180451)/97987168125)).count 1 % 2) = (16312804784,1) :=
  extend 1180451 329951 16312804784 0 1 c21o6p1 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p3 : ((49800217858 * 2^1190700)%97987168125, (Nat.digits 2 ((49800217858 * 2^1190700)/97987168125)).count 1 % 2) = (23670306358,0) :=
  extend 1190700 10249 23670306358 1 0 c21o6p2 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p4 : ((49800217858 * 2^1701000)%97987168125, (Nat.digits 2 ((49800217858 * 2^1701000)/97987168125)).count 1 % 2) = (40468106608,1) :=
  extend 1701000 510300 40468106608 1 1 c21o6p3 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p5 : ((49800217858 * 2^2371151)%97987168125, (Nat.digits 2 ((49800217858 * 2^2371151)/97987168125)).count 1 % 2) = (3247849034,1) :=
  extend 2371151 670151 3247849034 0 1 c21o6p4 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p6 : ((49800217858 * 2^2381400)%97987168125, (Nat.digits 2 ((49800217858 * 2^2381400)/97987168125)).count 1 % 2) = (95527562983,0) :=
  extend 2381400 10249 95527562983 1 0 c21o6p5 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p7 : ((49800217858 * 2^2881451)%97987168125, (Nat.digits 2 ((49800217858 * 2^2881451)/97987168125)).count 1 % 2) = (11646749159,1) :=
  extend 2881451 500051 11646749159 1 1 c21o6p6 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p8 : ((49800217858 * 2^3231900)%97987168125, (Nat.digits 2 ((49800217858 * 2^3231900)/97987168125)).count 1 % 2) = (90861507358,1) :=
  extend 3231900 350449 90861507358 0 1 c21o6p7 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p9 : ((49800217858 * 2^3742200)%97987168125, (Nat.digits 2 ((49800217858 * 2^3742200)/97987168125)).count 1 % 2) = (9672139483,1) :=
  extend 3742200 510300 9672139483 0 1 c21o6p8 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p10 : ((49800217858 * 2^4072151)%97987168125, (Nat.digits 2 ((49800217858 * 2^4072151)/97987168125)).count 1 % 2) = (96568961534,1) :=
  extend 4072151 329951 96568961534 0 1 c21o6p9 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p11 : ((49800217858 * 2^4082400)%97987168125, (Nat.digits 2 ((49800217858 * 2^4082400)/97987168125)).count 1 % 2) = (86195451733,0) :=
  extend 4082400 10249 86195451733 1 0 c21o6p10 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p12 : ((49800217858 * 2^4592700)%97987168125, (Nat.digits 2 ((49800217858 * 2^4592700)/97987168125)).count 1 % 2) = (5006083858,0) :=
  extend 4592700 510300 5006083858 0 0 c21o6p11 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p13 : ((49800217858 * 2^4752551)%97987168125, (Nat.digits 2 ((49800217858 * 2^4752551)/97987168125)).count 1 % 2) = (75105105659,1) :=
  extend 4752551 159851 75105105659 1 1 c21o6p12 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p14 : ((49800217858 * 2^5773151)%97987168125, (Nat.digits 2 ((49800217858 * 2^5773151)/97987168125)).count 1 % 2) = (91902905909,0) :=
  extend 5773151 1020600 91902905909 1 0 c21o6p13 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p15 : ((49800217858 * 2^6804000)%97987168125, (Nat.digits 2 ((49800217858 * 2^6804000)/97987168125)).count 1 % 2) = (12471772858,1) :=
  extend 6804000 1030849 12471772858 1 1 c21o6p14 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p16 : ((49800217858 * 2^7133951)%97987168125, (Nat.digits 2 ((49800217858 * 2^7133951)/97987168125)).count 1 % 2) = (48975194159,1) :=
  extend 7133951 329951 48975194159 0 1 c21o6p15 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p17 : ((49800217858 * 2^8154551)%97987168125, (Nat.digits 2 ((49800217858 * 2^8154551)/97987168125)).count 1 % 2) = (65772994409,0) :=
  extend 8154551 1020600 65772994409 1 0 c21o6p16 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p18 : ((49800217858 * 2^8334900)%97987168125, (Nat.digits 2 ((49800217858 * 2^8334900)/97987168125)).count 1 % 2) = (62865173608,0) :=
  extend 8334900 180349 62865173608 0 0 c21o6p17 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p19 : ((49800217858 * 2^8845200)%97987168125, (Nat.digits 2 ((49800217858 * 2^8845200)/97987168125)).count 1 % 2) = (79662973858,1) :=
  extend 8845200 510300 79662973858 1 1 c21o6p18 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p20 : ((49800217858 * 2^9005051)%97987168125, (Nat.digits 2 ((49800217858 * 2^9005051)/97987168125)).count 1 % 2) = (14446382534,0) :=
  extend 9005051 159851 14446382534 1 0 c21o6p19 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p21 : ((49800217858 * 2^9175151)%97987168125, (Nat.digits 2 ((49800217858 * 2^9175151)/97987168125)).count 1 % 2) = (82570794659,0) :=
  extend 9175151 170100 82570794659 0 0 c21o6p20 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p22 : ((49800217858 * 2^9185400)%97987168125, (Nat.digits 2 ((49800217858 * 2^9185400)/97987168125)).count 1 % 2) = (58199117983,0) :=
  extend 9185400 10249 58199117983 0 0 c21o6p21 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p23 : ((49800217858 * 2^9355500)%97987168125, (Nat.digits 2 ((49800217858 * 2^9355500)/97987168125)).count 1 % 2) = (96460774108,0) :=
  extend 9355500 170100 96460774108 0 0 c21o6p22 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p24 : ((49800217858 * 2^10535951)%97987168125, (Nat.digits 2 ((49800217858 * 2^10535951)/97987168125)).count 1 % 2) = (39643082909,1) :=
  extend 10535951 1180451 39643082909 1 1 c21o6p23 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p25 : ((49800217858 * 2^10546200)%97987168125, (Nat.digits 2 ((49800217858 * 2^10546200)/97987168125)).count 1 % 2) = (70330862608,0) :=
  extend 10546200 10249 70330862608 1 0 c21o6p24 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p26 : ((49800217858 * 2^10706051)%97987168125, (Nat.digits 2 ((49800217858 * 2^10706051)/97987168125)).count 1 % 2) = (9780326909,0) :=
  extend 10706051 159851 9780326909 0 0 c21o6p25 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p27 : ((49800217858 * 2^10876151)%97987168125, (Nat.digits 2 ((49800217858 * 2^10876151)/97987168125)).count 1 % 2) = (77904739034,1) :=
  extend 10876151 170100 77904739034 1 1 c21o6p26 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p28 : ((49800217858 * 2^11396700)%97987168125, (Nat.digits 2 ((49800217858 * 2^11396700)/97987168125)).count 1 % 2) = (65664806983,0) :=
  extend 11396700 520549 65664806983 1 0 c21o6p27 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p29 : ((49800217858 * 2^11556551)%97987168125, (Nat.digits 2 ((49800217858 * 2^11556551)/97987168125)).count 1 % 2) = (56440883159,1) :=
  extend 11556551 159851 56440883159 1 1 c21o6p28 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p30 : ((49800217858 * 2^11726651)%97987168125, (Nat.digits 2 ((49800217858 * 2^11726651)/97987168125)).count 1 % 2) = (26578127159,0) :=
  extend 11726651 170100 26578127159 1 0 c21o6p29 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p31 : ((49800217858 * 2^11907000)%97987168125, (Nat.digits 2 ((49800217858 * 2^11907000)/97987168125)).count 1 % 2) = (82462607233,1) :=
  extend 11907000 180349 82462607233 1 1 c21o6p30 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p32 : ((49800217858 * 2^12247200)%97987168125, (Nat.digits 2 ((49800217858 * 2^12247200)/97987168125)).count 1 % 2) = (60998751358,0) :=
  extend 12247200 340200 60998751358 1 0 c21o6p31 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p33 : ((49800217858 * 2^13097700)%97987168125, (Nat.digits 2 ((49800217858 * 2^13097700)/97987168125)).count 1 % 2) = (56332695733,0) :=
  extend 13097700 850500 56332695733 0 0 c21o6p32 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p34 : ((49800217858 * 2^13257551)%97987168125, (Nat.digits 2 ((49800217858 * 2^13257551)/97987168125)).count 1 % 2) = (51774827534,0) :=
  extend 13257551 159851 51774827534 0 0 c21o6p33 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p35 : ((49800217858 * 2^13437900)%97987168125, (Nat.digits 2 ((49800217858 * 2^13437900)/97987168125)).count 1 % 2) = (34868839858,1) :=
  extend 13437900 180349 34868839858 1 1 c21o6p34 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p36 : ((49800217858 * 2^13608000)%97987168125, (Nat.digits 2 ((49800217858 * 2^13608000)/97987168125)).count 1 % 2) = (73130495983,1) :=
  extend 13608000 170100 73130495983 0 1 c21o6p35 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p37 : ((49800217858 * 2^14108051)%97987168125, (Nat.digits 2 ((49800217858 * 2^14108051)/97987168125)).count 1 % 2) = (448215659,1) :=
  extend 14108051 500051 448215659 0 1 c21o6p36 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p38 : ((49800217858 * 2^14278151)%97987168125, (Nat.digits 2 ((49800217858 * 2^14278151)/97987168125)).count 1 % 2) = (68572627784,1) :=
  extend 14278151 170100 68572627784 0 1 c21o6p37 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p39 : ((49800217858 * 2^14788451)%97987168125, (Nat.digits 2 ((49800217858 * 2^14788451)/97987168125)).count 1 % 2) = (76971527909,1) :=
  extend 14788451 510300 76971527909 0 1 c21o6p38 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p40 : ((49800217858 * 2^14798700)%97987168125, (Nat.digits 2 ((49800217858 * 2^14798700)/97987168125)).count 1 % 2) = (47000584483,0) :=
  extend 14798700 10249 47000584483 1 0 c21o6p39 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p41 : ((49800217858 * 2^15128651)%97987168125, (Nat.digits 2 ((49800217858 * 2^15128651)/97987168125)).count 1 % 2) = (17246015909,1) :=
  extend 15128651 329951 17246015909 1 1 c21o6p40 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p42 : ((49800217858 * 2^15309000)%97987168125, (Nat.digits 2 ((49800217858 * 2^15309000)/97987168125)).count 1 % 2) = (63798384733,0) :=
  extend 15309000 180349 63798384733 1 0 c21o6p41 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p43 : ((49800217858 * 2^15809051)%97987168125, (Nat.digits 2 ((49800217858 * 2^15809051)/97987168125)).count 1 % 2) = (93769328159,1) :=
  extend 15809051 500051 93769328159 1 1 c21o6p42 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p44 : ((49800217858 * 2^15979151)%97987168125, (Nat.digits 2 ((49800217858 * 2^15979151)/97987168125)).count 1 % 2) = (63906572159,0) :=
  extend 15979151 170100 63906572159 1 0 c21o6p43 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p45 : ((49800217858 * 2^16159500)%97987168125, (Nat.digits 2 ((49800217858 * 2^16159500)/97987168125)).count 1 % 2) = (59132329108,0) :=
  extend 16159500 180349 59132329108 0 0 c21o6p44 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p46 : ((49800217858 * 2^16777216)%97987168125, (Nat.digits 2 ((49800217858 * 2^16777216)/97987168125)).count 1 % 2) = (67925297263,1) :=
  extend 16777216 617716 67925297263 1 1 c21o6p45 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p47 : ((49800217858 * 2^17339951)%97987168125, (Nat.digits 2 ((49800217858 * 2^17339951)/97987168125)).count 1 % 2) = (20978860409,0) :=
  extend 17339951 562735 20978860409 1 0 c21o6p46 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p48 : ((49800217858 * 2^17510051)%97987168125, (Nat.digits 2 ((49800217858 * 2^17510051)/97987168125)).count 1 % 2) = (89103272534,1) :=
  extend 17510051 170100 89103272534 1 1 c21o6p47 (by decide +kernel) (by decide) (by decide)
private lemma c21o6p49 : ((49800217858 * 2^17860500)%97987168125, (Nat.digits 2 ((49800217858 * 2^17860500)/97987168125)).count 1 % 2) = (49800217858,0) :=
  extend 17860500 350449 49800217858 1 0 c21o6p48 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p0 : ((41816355857 * 2^0)%115803016875, (Nat.digits 2 ((41816355857 * 2^0)/115803016875)).count 1 % 2) = (41816355857,0) :=
  start 115803016875 41816355857 (by decide)
private lemma c21o7p1 : ((41816355857 * 2^329951)%115803016875, (Nat.digits 2 ((41816355857 * 2^329951)/115803016875)).count 1 % 2) = (76326523411,0) :=
  extend 329951 329951 76326523411 0 0 c21o7p0 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p2 : ((41816355857 * 2^840251)%115803016875, (Nat.digits 2 ((41816355857 * 2^840251)/115803016875)).count 1 % 2) = (56474577661,0) :=
  extend 840251 510300 56474577661 0 0 c21o7p1 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p3 : ((41816355857 * 2^1020600)%115803016875, (Nat.digits 2 ((41816355857 * 2^1020600)/115803016875)).count 1 % 2) = (78211589732,1) :=
  extend 1020600 180349 78211589732 1 1 c21o7p2 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p4 : ((41816355857 * 2^2041200)%115803016875, (Nat.digits 2 ((41816355857 * 2^2041200)/115803016875)).count 1 % 2) = (114606823607,0) :=
  extend 2041200 1020600 114606823607 1 0 c21o7p3 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p5 : ((41816355857 * 2^2371151)%115803016875, (Nat.digits 2 ((41816355857 * 2^2371151)/115803016875)).count 1 % 2) = (112721757286,1) :=
  extend 2371151 329951 112721757286 1 1 c21o7p4 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p6 : ((41816355857 * 2^2551500)%115803016875, (Nat.digits 2 ((41816355857 * 2^2551500)/115803016875)).count 1 % 2) = (74902932107,1) :=
  extend 2551500 180349 74902932107 0 1 c21o7p5 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p7 : ((41816355857 * 2^3572100)%115803016875, (Nat.digits 2 ((41816355857 * 2^3572100)/115803016875)).count 1 % 2) = (111298165982,0) :=
  extend 3572100 1020600 111298165982 1 0 c21o7p6 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p8 : ((41816355857 * 2^4592700)%115803016875, (Nat.digits 2 ((41816355857 * 2^4592700)/115803016875)).count 1 % 2) = (31890382982,1) :=
  extend 4592700 1020600 31890382982 1 1 c21o7p7 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p9 : ((41816355857 * 2^5103000)%115803016875, (Nat.digits 2 ((41816355857 * 2^5103000)/115803016875)).count 1 % 2) = (107989508357,0) :=
  extend 5103000 510300 107989508357 1 0 c21o7p8 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p10 : ((41816355857 * 2^5432951)%115803016875, (Nat.digits 2 ((41816355857 * 2^5432951)/115803016875)).count 1 % 2) = (109413099661,0) :=
  extend 5432951 329951 109413099661 0 0 c21o7p9 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p11 : ((41816355857 * 2^6123600)%115803016875, (Nat.digits 2 ((41816355857 * 2^6123600)/115803016875)).count 1 % 2) = (28581725357,0) :=
  extend 6123600 690649 28581725357 0 0 c21o7p10 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p12 : ((41816355857 * 2^7474151)%115803016875, (Nat.digits 2 ((41816355857 * 2^7474151)/115803016875)).count 1 % 2) = (30005316661,0) :=
  extend 7474151 1350551 30005316661 0 0 c21o7p11 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p13 : ((41816355857 * 2^7984451)%115803016875, (Nat.digits 2 ((41816355857 * 2^7984451)/115803016875)).count 1 % 2) = (10153370911,1) :=
  extend 7984451 510300 10153370911 1 1 c21o7p12 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p14 : ((41816355857 * 2^8675100)%115803016875, (Nat.digits 2 ((41816355857 * 2^8675100)/115803016875)).count 1 % 2) = (61668301607,1) :=
  extend 8675100 690649 61668301607 0 1 c21o7p13 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p15 : ((41816355857 * 2^10025651)%115803016875, (Nat.digits 2 ((41816355857 * 2^10025651)/115803016875)).count 1 % 2) = (46548604786,1) :=
  extend 10025651 1350551 46548604786 0 1 c21o7p14 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p16 : ((41816355857 * 2^10206000)%115803016875, (Nat.digits 2 ((41816355857 * 2^10206000)/115803016875)).count 1 % 2) = (58359643982,0) :=
  extend 10206000 180349 58359643982 1 0 c21o7p15 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p17 : ((41816355857 * 2^10535951)%115803016875, (Nat.digits 2 ((41816355857 * 2^10535951)/115803016875)).count 1 % 2) = (26696659036,0) :=
  extend 10535951 329951 26696659036 0 0 c21o7p16 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p18 : ((41816355857 * 2^11046251)%115803016875, (Nat.digits 2 ((41816355857 * 2^11046251)/115803016875)).count 1 % 2) = (6844713286,0) :=
  extend 11046251 510300 6844713286 0 0 c21o7p17 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p19 : ((41816355857 * 2^11226600)%115803016875, (Nat.digits 2 ((41816355857 * 2^11226600)/115803016875)).count 1 % 2) = (94754877857,0) :=
  extend 11226600 180349 94754877857 0 0 c21o7p18 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p20 : ((41816355857 * 2^12577151)%115803016875, (Nat.digits 2 ((41816355857 * 2^12577151)/115803016875)).count 1 % 2) = (63091892911,0) :=
  extend 12577151 1350551 63091892911 0 0 c21o7p19 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p21 : ((41816355857 * 2^12757500)%115803016875, (Nat.digits 2 ((41816355857 * 2^12757500)/115803016875)).count 1 % 2) = (91446220232,1) :=
  extend 12757500 180349 91446220232 1 1 c21o7p20 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p22 : ((41816355857 * 2^13087451)%115803016875, (Nat.digits 2 ((41816355857 * 2^13087451)/115803016875)).count 1 % 2) = (43239947161,0) :=
  extend 13087451 329951 43239947161 1 0 c21o7p21 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p23 : ((41816355857 * 2^13597751)%115803016875, (Nat.digits 2 ((41816355857 * 2^13597751)/115803016875)).count 1 % 2) = (23388001411,1) :=
  extend 13597751 510300 23388001411 1 1 c21o7p22 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p24 : ((41816355857 * 2^13778100)%115803016875, (Nat.digits 2 ((41816355857 * 2^13778100)/115803016875)).count 1 % 2) = (12038437232,1) :=
  extend 13778100 180349 12038437232 0 1 c21o7p23 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p25 : ((41816355857 * 2^14798700)%115803016875, (Nat.digits 2 ((41816355857 * 2^14798700)/115803016875)).count 1 % 2) = (48433671107,1) :=
  extend 14798700 1020600 48433671107 0 1 c21o7p24 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p26 : ((41816355857 * 2^15309000)%115803016875, (Nat.digits 2 ((41816355857 * 2^15309000)/115803016875)).count 1 % 2) = (8729779607,1) :=
  extend 15309000 510300 8729779607 0 1 c21o7p25 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p27 : ((41816355857 * 2^15638951)%115803016875, (Nat.digits 2 ((41816355857 * 2^15638951)/115803016875)).count 1 % 2) = (59783235286,0) :=
  extend 15638951 329951 59783235286 1 0 c21o7p26 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p28 : ((41816355857 * 2^16149251)%115803016875, (Nat.digits 2 ((41816355857 * 2^16149251)/115803016875)).count 1 % 2) = (39931289536,0) :=
  extend 16149251 510300 39931289536 0 0 c21o7p27 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p29 : ((41816355857 * 2^16777216)%115803016875, (Nat.digits 2 ((41816355857 * 2^16777216)/115803016875)).count 1 % 2) = (41384340227,1) :=
  extend 16777216 627965 41384340227 1 1 c21o7p28 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p30 : ((41816355857 * 2^17350200)%115803016875, (Nat.digits 2 ((41816355857 * 2^17350200)/115803016875)).count 1 % 2) = (81520247357,0) :=
  extend 17350200 572984 81520247357 1 0 c21o7p29 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p31 : ((41816355857 * 2^17680151)%115803016875, (Nat.digits 2 ((41816355857 * 2^17680151)/115803016875)).count 1 % 2) = (96178469161,0) :=
  extend 17680151 329951 96178469161 0 0 c21o7p30 (by decide +kernel) (by decide) (by decide)
private lemma c21o7p32 : ((41816355857 * 2^17860500)%115803016875, (Nat.digits 2 ((41816355857 * 2^17860500)/115803016875)).count 1 % 2) = (41816355857,0) :=
  extend 17860500 180349 41816355857 0 0 c21o7p31 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p0 : ((63476417024 * 2^0)%115803016875, (Nat.digits 2 ((63476417024 * 2^0)/115803016875)).count 1 % 2) = (63476417024,0) :=
  start 115803016875 63476417024 (by decide)
private lemma c21o8p1 : ((63476417024 * 2^840251)%115803016875, (Nat.digits 2 ((63476417024 * 2^840251)/115803016875)).count 1 % 2) = (46109721577,1) :=
  extend 840251 840251 46109721577 1 1 c21o8p0 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p2 : ((63476417024 * 2^850500)%115803016875, (Nat.digits 2 ((63476417024 * 2^850500)/115803016875)).count 1 % 2) = (8332123274,1) :=
  extend 850500 10249 8332123274 0 1 c21o8p1 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p3 : ((63476417024 * 2^1520651)%115803016875, (Nat.digits 2 ((63476417024 * 2^1520651)/115803016875)).count 1 % 2) = (70373210827,0) :=
  extend 1520651 670151 70373210827 1 0 c21o8p2 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p4 : ((63476417024 * 2^1701000)%115803016875, (Nat.digits 2 ((63476417024 * 2^1701000)/115803016875)).count 1 % 2) = (68990846399,1) :=
  extend 1701000 180349 68990846399 1 1 c21o8p3 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p5 : ((63476417024 * 2^2211300)%115803016875, (Nat.digits 2 ((63476417024 * 2^2211300)/115803016875)).count 1 % 2) = (105386080274,1) :=
  extend 2211300 510300 105386080274 0 1 c21o8p4 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p6 : ((63476417024 * 2^2711351)%115803016875, (Nat.digits 2 ((63476417024 * 2^2711351)/115803016875)).count 1 % 2) = (54932808577,1) :=
  extend 2711351 500051 54932808577 0 1 c21o8p5 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p7 : ((63476417024 * 2^3221651)%115803016875, (Nat.digits 2 ((63476417024 * 2^3221651)/115803016875)).count 1 % 2) = (15228917077,1) :=
  extend 3221651 510300 15228917077 0 1 c21o8p6 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p8 : ((63476417024 * 2^3231900)%115803016875, (Nat.digits 2 ((63476417024 * 2^3231900)/115803016875)).count 1 % 2) = (62373531149,1) :=
  extend 3231900 10249 62373531149 0 1 c21o8p7 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p9 : ((63476417024 * 2^4252500)%115803016875, (Nat.digits 2 ((63476417024 * 2^4252500)/115803016875)).count 1 % 2) = (19360982024,0) :=
  extend 4252500 1020600 19360982024 1 0 c21o8p8 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p10 : ((63476417024 * 2^4412351)%115803016875, (Nat.digits 2 ((63476417024 * 2^4412351)/115803016875)).count 1 % 2) = (115591531702,0) :=
  extend 4412351 159851 115591531702 0 0 c21o8p9 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p11 : ((63476417024 * 2^4932900)%115803016875, (Nat.digits 2 ((63476417024 * 2^4932900)/115803016875)).count 1 % 2) = (67887960524,0) :=
  extend 4932900 520549 67887960524 0 0 c21o8p10 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p12 : ((63476417024 * 2^5613300)%115803016875, (Nat.digits 2 ((63476417024 * 2^5613300)/115803016875)).count 1 % 2) = (611922149,0) :=
  extend 5613300 680400 611922149 0 0 c21o8p11 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p13 : ((63476417024 * 2^5943251)%115803016875, (Nat.digits 2 ((63476417024 * 2^5943251)/115803016875)).count 1 % 2) = (112282874077,1) :=
  extend 5943251 329951 112282874077 1 1 c21o8p12 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p14 : ((63476417024 * 2^6113351)%115803016875, (Nat.digits 2 ((63476417024 * 2^6113351)/115803016875)).count 1 % 2) = (60447237952,1) :=
  extend 6113351 170100 60447237952 0 1 c21o8p13 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p15 : ((63476417024 * 2^6463800)%115803016875, (Nat.digits 2 ((63476417024 * 2^6463800)/115803016875)).count 1 % 2) = (61270645274,1) :=
  extend 6463800 350449 61270645274 0 1 c21o8p14 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p16 : ((63476417024 * 2^6804000)%115803016875, (Nat.digits 2 ((63476417024 * 2^6804000)/115803016875)).count 1 % 2) = (85534134524,0) :=
  extend 6804000 340200 85534134524 1 0 c21o8p15 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p17 : ((63476417024 * 2^7474151)%115803016875, (Nat.digits 2 ((63476417024 * 2^7474151)/115803016875)).count 1 % 2) = (108974216452,0) :=
  extend 7474151 670151 108974216452 0 0 c21o8p16 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p18 : ((63476417024 * 2^7644251)%115803016875, (Nat.digits 2 ((63476417024 * 2^7644251)/115803016875)).count 1 % 2) = (57138580327,0) :=
  extend 7644251 170100 57138580327 0 0 c21o8p17 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p19 : ((63476417024 * 2^7654500)%115803016875, (Nat.digits 2 ((63476417024 * 2^7654500)/115803016875)).count 1 % 2) = (30389840774,1) :=
  extend 7654500 10249 30389840774 1 1 c21o8p18 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p20 : ((63476417024 * 2^8324651)%115803016875, (Nat.digits 2 ((63476417024 * 2^8324651)/115803016875)).count 1 % 2) = (81402069577,1) :=
  extend 8324651 670151 81402069577 0 1 c21o8p19 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p21 : ((63476417024 * 2^8334900)%115803016875, (Nat.digits 2 ((63476417024 * 2^8334900)/115803016875)).count 1 % 2) = (78916819274,0) :=
  extend 8334900 10249 78916819274 1 0 c21o8p20 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p22 : ((63476417024 * 2^8505000)%115803016875, (Nat.digits 2 ((63476417024 * 2^8505000)/115803016875)).count 1 % 2) = (91048563899,0) :=
  extend 8505000 170100 91048563899 0 0 c21o8p21 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p23 : ((63476417024 * 2^8664851)%115803016875, (Nat.digits 2 ((63476417024 * 2^8664851)/115803016875)).count 1 % 2) = (93533814202,1) :=
  extend 8664851 159851 93533814202 1 1 c21o8p22 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p24 : ((63476417024 * 2^9015300)%115803016875, (Nat.digits 2 ((63476417024 * 2^9015300)/115803016875)).count 1 % 2) = (11640780899,0) :=
  extend 9015300 350449 11640780899 1 0 c21o8p23 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p25 : ((63476417024 * 2^9175151)%115803016875, (Nat.digits 2 ((63476417024 * 2^9175151)/115803016875)).count 1 % 2) = (53829922702,1) :=
  extend 9175151 159851 53829922702 1 1 c21o8p24 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p26 : ((63476417024 * 2^9185400)%115803016875, (Nat.digits 2 ((63476417024 * 2^9185400)/115803016875)).count 1 % 2) = (23772525524,0) :=
  extend 9185400 10249 23772525524 1 0 c21o8p25 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p27 : ((63476417024 * 2^9345251)%115803016875, (Nat.digits 2 ((63476417024 * 2^9345251)/115803016875)).count 1 % 2) = (1994286577,1) :=
  extend 9345251 159851 1994286577 1 1 c21o8p26 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p28 : ((63476417024 * 2^10035900)%115803016875, (Nat.digits 2 ((63476417024 * 2^10035900)/115803016875)).count 1 % 2) = (84431248649,1) :=
  extend 10035900 690649 84431248649 0 1 c21o8p27 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p29 : ((63476417024 * 2^10195751)%115803016875, (Nat.digits 2 ((63476417024 * 2^10195751)/115803016875)).count 1 % 2) = (90225156577,0) :=
  extend 10195751 159851 90225156577 1 0 c21o8p28 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p30 : ((63476417024 * 2^10206000)%115803016875, (Nat.digits 2 ((63476417024 * 2^10206000)/115803016875)).count 1 % 2) = (96562993274,1) :=
  extend 10206000 10249 96562993274 1 1 c21o8p29 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p31 : ((63476417024 * 2^11726651)%115803016875, (Nat.digits 2 ((63476417024 * 2^11726651)/115803016875)).count 1 % 2) = (86916498952,0) :=
  extend 11726651 1520651 86916498952 1 0 c21o8p30 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p32 : ((63476417024 * 2^11896751)%115803016875, (Nat.digits 2 ((63476417024 * 2^11896751)/115803016875)).count 1 % 2) = (35080862827,1) :=
  extend 11896751 170100 35080862827 1 1 c21o8p31 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p33 : ((63476417024 * 2^12577151)%115803016875, (Nat.digits 2 ((63476417024 * 2^12577151)/115803016875)).count 1 % 2) = (59344352077,1) :=
  extend 12577151 680400 59344352077 0 1 c21o8p32 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p34 : ((63476417024 * 2^12747251)%115803016875, (Nat.digits 2 ((63476417024 * 2^12747251)/115803016875)).count 1 % 2) = (7508715952,0) :=
  extend 12747251 170100 7508715952 1 0 c21o8p33 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p35 : ((63476417024 * 2^12917351)%115803016875, (Nat.digits 2 ((63476417024 * 2^12917351)/115803016875)).count 1 % 2) = (71476096702,0) :=
  extend 12917351 170100 71476096702 0 0 c21o8p34 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p36 : ((63476417024 * 2^13437900)%115803016875, (Nat.digits 2 ((63476417024 * 2^13437900)/115803016875)).count 1 % 2) = (95460107399,0) :=
  extend 13437900 520549 95460107399 0 0 c21o8p35 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p37 : ((63476417024 * 2^14278151)%115803016875, (Nat.digits 2 ((63476417024 * 2^14278151)/115803016875)).count 1 % 2) = (4200058327,0) :=
  extend 14278151 840251 4200058327 0 0 c21o8p36 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p38 : ((63476417024 * 2^14448251)%115803016875, (Nat.digits 2 ((63476417024 * 2^14448251)/115803016875)).count 1 % 2) = (68167439077,0) :=
  extend 14448251 170100 68167439077 0 0 c21o8p37 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p39 : ((63476417024 * 2^14458500)%115803016875, (Nat.digits 2 ((63476417024 * 2^14458500)/115803016875)).count 1 % 2) = (52447558274,1) :=
  extend 14458500 10249 52447558274 1 1 c21o8p38 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p40 : ((63476417024 * 2^14968800)%115803016875, (Nat.digits 2 ((63476417024 * 2^14968800)/115803016875)).count 1 % 2) = (88842792149,1) :=
  extend 14968800 510300 88842792149 0 1 c21o8p39 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p41 : ((63476417024 * 2^15298751)%115803016875, (Nat.digits 2 ((63476417024 * 2^15298751)/115803016875)).count 1 % 2) = (40595292202,0) :=
  extend 15298751 329951 40595292202 1 0 c21o8p40 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p42 : ((63476417024 * 2^15989400)%115803016875, (Nat.digits 2 ((63476417024 * 2^15989400)/115803016875)).count 1 % 2) = (45830243024,0) :=
  extend 15989400 690649 45830243024 0 0 c21o8p41 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p43 : ((63476417024 * 2^16319351)%115803016875, (Nat.digits 2 ((63476417024 * 2^16319351)/115803016875)).count 1 % 2) = (76990526077,1) :=
  extend 16319351 329951 76990526077 1 1 c21o8p42 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p44 : ((63476417024 * 2^16777216)%115803016875, (Nat.digits 2 ((63476417024 * 2^16777216)/115803016875)).count 1 % 2) = (95384174114,1) :=
  extend 16777216 457865 95384174114 0 1 c21o8p43 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p45 : ((63476417024 * 2^16839900)%115803016875, (Nat.digits 2 ((63476417024 * 2^16839900)/115803016875)).count 1 % 2) = (106488966149,0) :=
  extend 16839900 62684 106488966149 1 0 c21o8p44 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p46 : ((63476417024 * 2^17520300)%115803016875, (Nat.digits 2 ((63476417024 * 2^17520300)/115803016875)).count 1 % 2) = (39212927774,0) :=
  extend 17520300 680400 39212927774 0 0 c21o8p45 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p47 : ((63476417024 * 2^17680151)%115803016875, (Nat.digits 2 ((63476417024 * 2^17680151)/115803016875)).count 1 % 2) = (9714487702,1) :=
  extend 17680151 159851 9714487702 1 1 c21o8p46 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p48 : ((63476417024 * 2^17690400)%115803016875, (Nat.digits 2 ((63476417024 * 2^17690400)/115803016875)).count 1 % 2) = (51344672399,1) :=
  extend 17690400 10249 51344672399 0 1 c21o8p47 (by decide +kernel) (by decide) (by decide)
private lemma c21o8p49 : ((63476417024 * 2^17860500)%115803016875, (Nat.digits 2 ((63476417024 * 2^17860500)/115803016875)).count 1 % 2) = (63476417024,1) :=
  extend 17860500 170100 63476417024 0 1 c21o8p48 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p0 : ((242419890176 * 2^0)%293961504375, (Nat.digits 2 ((242419890176 * 2^0)/293961504375)).count 1 % 2) = (242419890176,0) :=
  start 293961504375 242419890176 (by decide)
private lemma c21o9p1 : ((242419890176 * 2^840251)%293961504375, (Nat.digits 2 ((242419890176 * 2^840251)/293961504375)).count 1 % 2) = (229457159023,1) :=
  extend 840251 840251 229457159023 1 1 c21o9p0 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p2 : ((242419890176 * 2^1020600)%293961504375, (Nat.digits 2 ((242419890176 * 2^1020600)/293961504375)).count 1 % 2) = (155631255551,1) :=
  extend 1020600 180349 155631255551 0 1 c21o9p1 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p3 : ((242419890176 * 2^2041200)%293961504375, (Nat.digits 2 ((242419890176 * 2^2041200)/293961504375)).count 1 % 2) = (68842620926,0) :=
  extend 2041200 1020600 68842620926 1 0 c21o9p2 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p4 : ((242419890176 * 2^3572100)%293961504375, (Nat.digits 2 ((242419890176 * 2^3572100)/293961504375)).count 1 % 2) = (85640421176,1) :=
  extend 3572100 1530900 85640421176 1 1 c21o9p3 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p5 : ((242419890176 * 2^4082400)%293961504375, (Nat.digits 2 ((242419890176 * 2^4082400)/293961504375)).count 1 % 2) = (189226856051,1) :=
  extend 4082400 510300 189226856051 0 1 c21o9p4 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p6 : ((242419890176 * 2^6123600)%293961504375, (Nat.digits 2 ((242419890176 * 2^6123600)/293961504375)).count 1 % 2) = (15649586801,0) :=
  extend 6123600 2041200 15649586801 1 0 c21o9p5 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p7 : ((242419890176 * 2^6633900)%293961504375, (Nat.digits 2 ((242419890176 * 2^6633900)/293961504375)).count 1 % 2) = (119236021676,0) :=
  extend 6633900 510300 119236021676 0 0 c21o9p6 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p8 : ((242419890176 * 2^7144200)%293961504375, (Nat.digits 2 ((242419890176 * 2^7144200)/293961504375)).count 1 % 2) = (222822456551,0) :=
  extend 7144200 510300 222822456551 0 0 c21o9p7 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p9 : ((242419890176 * 2^9185400)%293961504375, (Nat.digits 2 ((242419890176 * 2^9185400)/293961504375)).count 1 % 2) = (49245187301,0) :=
  extend 9185400 2041200 49245187301 0 0 c21o9p8 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p10 : ((242419890176 * 2^11736900)%293961504375, (Nat.digits 2 ((242419890176 * 2^11736900)/293961504375)).count 1 % 2) = (273215857301,0) :=
  extend 11736900 2551500 273215857301 0 0 c21o9p9 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p11 : ((242419890176 * 2^16329600)%293961504375, (Nat.digits 2 ((242419890176 * 2^16329600)/293961504375)).count 1 % 2) = (29647753676,0) :=
  extend 16329600 4592700 29647753676 0 0 c21o9p10 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p12 : ((242419890176 * 2^16777216)%293961504375, (Nat.digits 2 ((242419890176 * 2^16777216)/293961504375)).count 1 % 2) = (70239930086,1) :=
  extend 16777216 447616 70239930086 1 1 c21o9p11 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p13 : ((242419890176 * 2^18700751)%293961504375, (Nat.digits 2 ((242419890176 * 2^18700751)/293961504375)).count 1 % 2) = (131469990898,1) :=
  extend 18700751 1923535 131469990898 0 1 c21o9p12 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p14 : ((242419890176 * 2^18881100)%293961504375, (Nat.digits 2 ((242419890176 * 2^18881100)/293961504375)).count 1 % 2) = (253618423676,1) :=
  extend 18881100 180349 253618423676 0 1 c21o9p13 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p15 : ((242419890176 * 2^19391400)%293961504375, (Nat.digits 2 ((242419890176 * 2^19391400)/293961504375)).count 1 % 2) = (63243354176,0) :=
  extend 19391400 510300 63243354176 1 0 c21o9p14 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p16 : ((242419890176 * 2^19901700)%293961504375, (Nat.digits 2 ((242419890176 * 2^19901700)/293961504375)).count 1 % 2) = (166829789051,0) :=
  extend 19901700 510300 166829789051 0 0 c21o9p15 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p17 : ((242419890176 * 2^21432600)%293961504375, (Nat.digits 2 ((242419890176 * 2^21432600)/293961504375)).count 1 % 2) = (183627589301,0) :=
  extend 21432600 1530900 183627589301 0 0 c21o9p16 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p18 : ((242419890176 * 2^25004700)%293961504375, (Nat.digits 2 ((242419890176 * 2^25004700)/293961504375)).count 1 % 2) = (26848120301,1) :=
  extend 25004700 3572100 26848120301 1 1 c21o9p17 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p19 : ((242419890176 * 2^26535600)%293961504375, (Nat.digits 2 ((242419890176 * 2^26535600)/293961504375)).count 1 % 2) = (43645920551,0) :=
  extend 26535600 1530900 43645920551 1 0 c21o9p18 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p20 : ((242419890176 * 2^30107700)%293961504375, (Nat.digits 2 ((242419890176 * 2^30107700)/293961504375)).count 1 % 2) = (180827955926,0) :=
  extend 30107700 3572100 180827955926 0 0 c21o9p19 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p21 : ((242419890176 * 2^32659200)%293961504375, (Nat.digits 2 ((242419890176 * 2^32659200)/293961504375)).count 1 % 2) = (110837121551,1) :=
  extend 32659200 2551500 110837121551 1 1 c21o9p20 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p22 : ((242419890176 * 2^33554432)%293961504375, (Nat.digits 2 ((242419890176 * 2^33554432)/293961504375)).count 1 % 2) = (235292453096,0) :=
  extend 33554432 895232 235292453096 1 0 c21o9p21 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p23 : ((242419890176 * 2^34190100)%293961504375, (Nat.digits 2 ((242419890176 * 2^34190100)/293961504375)).count 1 % 2) = (127634921801,1) :=
  extend 34190100 635668 127634921801 1 1 c21o9p22 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p24 : ((242419890176 * 2^36561251)%293961504375, (Nat.digits 2 ((242419890176 * 2^36561251)/293961504375)).count 1 % 2) = (33482822773,0) :=
  extend 36561251 2371151 33482822773 1 0 c21o9p23 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p25 : ((242419890176 * 2^37251900)%293961504375, (Nat.digits 2 ((242419890176 * 2^37251900)/293961504375)).count 1 % 2) = (161230522301,0) :=
  extend 37251900 690649 161230522301 0 0 c21o9p24 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p26 : ((242419890176 * 2^44396100)%293961504375, (Nat.digits 2 ((242419890176 * 2^44396100)/293961504375)).count 1 % 2) = (141633088676,0) :=
  extend 44396100 7144200 141633088676 0 0 c21o9p25 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p27 : ((242419890176 * 2^44906400)%293961504375, (Nat.digits 2 ((242419890176 * 2^44906400)/293961504375)).count 1 % 2) = (245219523551,0) :=
  extend 44906400 510300 245219523551 0 0 c21o9p26 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p28 : ((242419890176 * 2^47457900)%293961504375, (Nat.digits 2 ((242419890176 * 2^47457900)/293961504375)).count 1 % 2) = (175228689176,1) :=
  extend 47457900 2551500 175228689176 1 1 c21o9p27 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p29 : ((242419890176 * 2^50331648)%293961504375, (Nat.digits 2 ((242419890176 * 2^50331648)/293961504375)).count 1 % 2) = (56060263331,0) :=
  extend 50331648 2873748 56060263331 1 0 c21o9p28 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p30 : ((242419890176 * 2^52560900)%293961504375, (Nat.digits 2 ((242419890176 * 2^52560900)/293961504375)).count 1 % 2) = (35247020426,1) :=
  extend 52560900 2229252 35247020426 1 1 c21o9p29 (by decide +kernel) (by decide) (by decide)
private lemma c21o9p31 : ((242419890176 * 2^53581500)%293961504375, (Nat.digits 2 ((242419890176 * 2^53581500)/293961504375)).count 1 % 2) = (242419890176,1) :=
  extend 53581500 1020600 242419890176 0 1 c21o9p30 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p0 : ((295816062946 * 2^0)%881884513125, (Nat.digits 2 ((295816062946 * 2^0)/881884513125)).count 1 % 2) = (295816062946,0) :=
  start 881884513125 295816062946 (by decide)
private lemma c21o10p1 : ((295816062946 * 2^4922651)%881884513125, (Nat.digits 2 ((295816062946 * 2^4922651)/881884513125)).count 1 % 2) = (520153368608,0) :=
  extend 4922651 4922651 520153368608 0 0 c21o10p0 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p2 : ((295816062946 * 2^16777216)%881884513125, (Nat.digits 2 ((295816062946 * 2^16777216)/881884513125)).count 1 % 2) = (327357290431,1) :=
  extend 16777216 11854565 327357290431 1 1 c21o10p1 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p3 : ((295816062946 * 2^22963500)%881884513125, (Nat.digits 2 ((295816062946 * 2^22963500)/881884513125)).count 1 % 2) = (43849059196,0) :=
  extend 22963500 6186284 43849059196 1 0 c21o10p2 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p4 : ((295816062946 * 2^32478851)%881884513125, (Nat.digits 2 ((295816062946 * 2^32478851)/881884513125)).count 1 % 2) = (545350068983,0) :=
  extend 32478851 9515351 545350068983 0 0 c21o10p3 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p5 : ((295816062946 * 2^33554432)%881884513125, (Nat.digits 2 ((295816062946 * 2^33554432)/881884513125)).count 1 % 2) = (132206119891,0) :=
  extend 33554432 1075581 132206119891 0 0 c21o10p4 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p6 : ((295816062946 * 2^40133351)%881884513125, (Nat.digits 2 ((295816062946 * 2^40133351)/881884513125)).count 1 % 2) = (209394063983,0) :=
  extend 40133351 6578919 209394063983 0 0 c21o10p5 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p7 : ((295816062946 * 2^45927000)%881884513125, (Nat.digits 2 ((295816062946 * 2^45927000)/881884513125)).count 1 % 2) = (673766568571,0) :=
  extend 45927000 5793649 673766568571 0 0 c21o10p6 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p8 : ((295816062946 * 2^47787851)%881884513125, (Nat.digits 2 ((295816062946 * 2^47787851)/881884513125)).count 1 % 2) = (755322572108,1) :=
  extend 47787851 1860851 755322572108 1 1 c21o10p7 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p9 : ((295816062946 * 2^50331648)%881884513125, (Nat.digits 2 ((295816062946 * 2^50331648)/881884513125)).count 1 % 2) = (260419946701,1) :=
  extend 50331648 2543797 260419946701 0 1 c21o10p8 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p10 : ((295816062946 * 2^58504151)%881884513125, (Nat.digits 2 ((295816062946 * 2^58504151)/881884513125)).count 1 % 2) = (814114872983,0) :=
  extend 58504151 8172503 814114872983 1 0 c21o10p9 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p11 : ((295816062946 * 2^60035051)%881884513125, (Nat.digits 2 ((295816062946 * 2^60035051)/881884513125)).count 1 % 2) = (570546769358,1) :=
  extend 60035051 1530900 570546769358 1 1 c21o10p10 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p12 : ((295816062946 * 2^63096851)%881884513125, (Nat.digits 2 ((295816062946 * 2^63096851)/881884513125)).count 1 % 2) = (83410562108,0) :=
  extend 63096851 3061800 83410562108 1 0 c21o10p11 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p13 : ((295816062946 * 2^66158651)%881884513125, (Nat.digits 2 ((295816062946 * 2^66158651)/881884513125)).count 1 % 2) = (478158867983,0) :=
  extend 66158651 3061800 478158867983 0 0 c21o10p12 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p14 : ((295816062946 * 2^67108864)%881884513125, (Nat.digits 2 ((295816062946 * 2^67108864)/881884513125)).count 1 % 2) = (364433049361,0) :=
  extend 67108864 950213 364433049361 0 0 c21o10p13 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p15 : ((295816062946 * 2^67689551)%881884513125, (Nat.digits 2 ((295816062946 * 2^67689551)/881884513125)).count 1 % 2) = (234590764358,1) :=
  extend 67689551 580687 234590764358 1 1 c21o10p14 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p16 : ((295816062946 * 2^68890500)%881884513125, (Nat.digits 2 ((295816062946 * 2^68890500)/881884513125)).count 1 % 2) = (421799564821,1) :=
  extend 68890500 1200949 421799564821 0 1 c21o10p15 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p17 : ((295816062946 * 2^78405851)%881884513125, (Nat.digits 2 ((295816062946 * 2^78405851)/881884513125)).count 1 % 2) = (293383065233,0) :=
  extend 78405851 9515351 293383065233 1 0 c21o10p16 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p18 : ((295816062946 * 2^81467651)%881884513125, (Nat.digits 2 ((295816062946 * 2^81467651)/881884513125)).count 1 % 2) = (688131371108,0) :=
  extend 81467651 3061800 688131371108 0 0 c21o10p17 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p19 : ((295816062946 * 2^82998551)%881884513125, (Nat.digits 2 ((295816062946 * 2^82998551)/881884513125)).count 1 % 2) = (444563267483,0) :=
  extend 82998551 1530900 444563267483 0 0 c21o10p18 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p20 : ((295816062946 * 2^83886080)%881884513125, (Nat.digits 2 ((295816062946 * 2^83886080)/881884513125)).count 1 % 2) = (557814933871,1) :=
  extend 83886080 887529 557814933871 1 1 c21o10p19 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p21 : ((295816062946 * 2^90653051)%881884513125, (Nat.digits 2 ((295816062946 * 2^90653051)/881884513125)).count 1 % 2) = (108607262483,0) :=
  extend 90653051 6766971 108607262483 1 0 c21o10p20 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p22 : ((295816062946 * 2^91854000)%881884513125, (Nat.digits 2 ((295816062946 * 2^91854000)/881884513125)).count 1 % 2) = (169832561071,1) :=
  extend 91854000 1200949 169832561071 1 1 c21o10p21 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p23 : ((295816062946 * 2^96776651)%881884513125, (Nat.digits 2 ((295816062946 * 2^96776651)/881884513125)).count 1 % 2) = (16219361108,0) :=
  extend 96776651 4922651 16219361108 1 0 c21o10p22 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p24 : ((295816062946 * 2^100663296)%881884513125, (Nat.digits 2 ((295816062946 * 2^100663296)/881884513125)).count 1 % 2) = (751199022481,0) :=
  extend 100663296 3886645 751199022481 0 0 c21o10p23 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p25 : ((295816062946 * 2^104431151)%881884513125, (Nat.digits 2 ((295816062946 * 2^104431151)/881884513125)).count 1 % 2) = (562147869233,1) :=
  extend 104431151 3767855 562147869233 1 1 c21o10p24 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p26 : ((295816062946 * 2^109023851)%881884513125, (Nat.digits 2 ((295816062946 * 2^109023851)/881884513125)).count 1 % 2) = (713328071483,0) :=
  extend 109023851 4592700 713328071483 1 0 c21o10p25 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p27 : ((295816062946 * 2^113616551)%881884513125, (Nat.digits 2 ((295816062946 * 2^113616551)/881884513125)).count 1 % 2) = (864508273733,1) :=
  extend 113616551 4592700 864508273733 1 1 c21o10p26 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p28 : ((295816062946 * 2^114817500)%881884513125, (Nat.digits 2 ((295816062946 * 2^114817500)/881884513125)).count 1 % 2) = (799750070446,1) :=
  extend 114817500 1200949 799750070446 0 1 c21o10p27 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p29 : ((295816062946 * 2^117440512)%881884513125, (Nat.digits 2 ((295816062946 * 2^117440512)/881884513125)).count 1 % 2) = (460052947441,0) :=
  extend 117440512 2623012 460052947441 1 0 c21o10p28 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p30 : ((295816062946 * 2^134217728)%881884513125, (Nat.digits 2 ((295816062946 * 2^134217728)/881884513125)).count 1 % 2) = (473826870376,0) :=
  extend 134217728 16777216 473826870376 0 0 c21o10p29 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p31 : ((295816062946 * 2^135049151)%881884513125, (Nat.digits 2 ((295816062946 * 2^135049151)/881884513125)).count 1 % 2) = (100208362358,1) :=
  extend 135049151 831423 100208362358 1 1 c21o10p30 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p32 : ((295816062946 * 2^137781000)%881884513125, (Nat.digits 2 ((295816062946 * 2^137781000)/881884513125)).count 1 % 2) = (547783066696,1) :=
  extend 137781000 2731849 547783066696 0 1 c21o10p31 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p33 : ((295816062946 * 2^139641851)%881884513125, (Nat.digits 2 ((295816062946 * 2^139641851)/881884513125)).count 1 % 2) = (251388564608,0) :=
  extend 139641851 1860851 251388564608 1 0 c21o10p32 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p34 : ((295816062946 * 2^144234551)%881884513125, (Nat.digits 2 ((295816062946 * 2^144234551)/881884513125)).count 1 % 2) = (402568766858,1) :=
  extend 144234551 4592700 402568766858 1 1 c21o10p33 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p35 : ((295816062946 * 2^147296351)%881884513125, (Nat.digits 2 ((295816062946 * 2^147296351)/881884513125)).count 1 % 2) = (797317072733,1) :=
  extend 147296351 3061800 797317072733 0 1 c21o10p34 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p36 : ((295816062946 * 2^150358151)%881884513125, (Nat.digits 2 ((295816062946 * 2^150358151)/881884513125)).count 1 % 2) = (310180865483,0) :=
  extend 150358151 3061800 310180865483 1 0 c21o10p35 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p37 : ((295816062946 * 2^150994944)%881884513125, (Nat.digits 2 ((295816062946 * 2^150994944)/881884513125)).count 1 % 2) = (743210637286,0) :=
  extend 150994944 636793 743210637286 0 0 c21o10p36 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p38 : ((295816062946 * 2^154950851)%881884513125, (Nat.digits 2 ((295816062946 * 2^154950851)/881884513125)).count 1 % 2) = (461361067733,0) :=
  extend 154950851 3955907 461361067733 0 0 c21o10p37 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p39 : ((295816062946 * 2^158012651)%881884513125, (Nat.digits 2 ((295816062946 * 2^158012651)/881884513125)).count 1 % 2) = (856109373608,1) :=
  extend 158012651 3061800 856109373608 1 1 c21o10p38 (by decide +kernel) (by decide) (by decide)
private lemma c21o10p40 : ((295816062946 * 2^160744500)%881884513125, (Nat.digits 2 ((295816062946 * 2^160744500)/881884513125)).count 1 % 2) = (295816062946,0) :=
  extend 160744500 2731849 295816062946 1 0 c21o10p39 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p0 : ((27989862913 * 2^0)%1273833185625, (Nat.digits 2 ((27989862913 * 2^0)/1273833185625)).count 1 % 2) = (27989862913,0) :=
  start 1273833185625 27989862913 (by decide)
private lemma c21o11p1 : ((27989862913 * 2^159851)%1273833185625, (Nat.digits 2 ((27989862913 * 2^159851)/1273833185625)).count 1 % 2) = (760270133174,1) :=
  extend 159851 159851 760270133174 1 1 c21o11p0 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p2 : ((27989862913 * 2^329951)%1273833185625, (Nat.digits 2 ((27989862913 * 2^329951)/1273833185625)).count 1 % 2) = (772401877799,1) :=
  extend 329951 170100 772401877799 0 1 c21o11p1 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p3 : ((27989862913 * 2^340200)%1273833185625, (Nat.digits 2 ((27989862913 * 2^340200)/1273833185625)).count 1 % 2) = (76516841413,0) :=
  extend 340200 10249 76516841413 1 0 c21o11p2 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p4 : ((27989862913 * 2^670151)%1273833185625, (Nat.digits 2 ((27989862913 * 2^670151)/1273833185625)).count 1 % 2) = (796665367049,0) :=
  extend 670151 329951 796665367049 0 0 c21o11p3 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p5 : ((27989862913 * 2^1360800)%1273833185625, (Nat.digits 2 ((27989862913 * 2^1360800)/1273833185625)).count 1 % 2) = (222097776913,1) :=
  extend 1360800 690649 222097776913 1 1 c21o11p4 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p6 : ((27989862913 * 2^1860851)%1273833185625, (Nat.digits 2 ((27989862913 * 2^1860851)/1273833185625)).count 1 % 2) = (881587579424,0) :=
  extend 1860851 500051 881587579424 1 0 c21o11p5 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p7 : ((27989862913 * 2^2371151)%1273833185625, (Nat.digits 2 ((27989862913 * 2^2371151)/1273833185625)).count 1 % 2) = (917982813299,0) :=
  extend 2371151 510300 917982813299 0 0 c21o11p6 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p8 : ((27989862913 * 2^3221651)%1273833185625, (Nat.digits 2 ((27989862913 * 2^3221651)/1273833185625)).count 1 % 2) = (978641536424,1) :=
  extend 3221651 850500 978641536424 1 1 c21o11p7 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p9 : ((27989862913 * 2^3742200)%1273833185625, (Nat.digits 2 ((27989862913 * 2^3742200)/1273833185625)).count 1 % 2) = (561786626413,0) :=
  extend 3742200 520549 561786626413 1 0 c21o11p8 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p10 : ((27989862913 * 2^3912300)%1273833185625, (Nat.digits 2 ((27989862913 * 2^3912300)/1273833185625)).count 1 % 2) = (586050115663,0) :=
  extend 3912300 170100 586050115663 0 0 c21o11p9 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p11 : ((27989862913 * 2^4082400)%1273833185625, (Nat.digits 2 ((27989862913 * 2^4082400)/1273833185625)).count 1 % 2) = (610313604913,1) :=
  extend 4082400 170100 610313604913 1 1 c21o11p10 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p12 : ((27989862913 * 2^4762800)%1273833185625, (Nat.digits 2 ((27989862913 * 2^4762800)/1273833185625)).count 1 % 2) = (707367561913,0) :=
  extend 4762800 680400 707367561913 1 0 c21o11p11 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p13 : ((27989862913 * 2^4932900)%1273833185625, (Nat.digits 2 ((27989862913 * 2^4932900)/1273833185625)).count 1 % 2) = (731631051163,1) :=
  extend 4932900 170100 731631051163 1 1 c21o11p12 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p14 : ((27989862913 * 2^5613300)%1273833185625, (Nat.digits 2 ((27989862913 * 2^5613300)/1273833185625)).count 1 % 2) = (828685008163,0) :=
  extend 5613300 680400 828685008163 1 0 c21o11p13 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p15 : ((27989862913 * 2^6283451)%1273833185625, (Nat.digits 2 ((27989862913 * 2^6283451)/1273833185625)).count 1 % 2) = (1197012939674,1) :=
  extend 6283451 670151 1197012939674 1 1 c21o11p14 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p16 : ((27989862913 * 2^6463800)%1273833185625, (Nat.digits 2 ((27989862913 * 2^6463800)/1273833185625)).count 1 % 2) = (950002454413,0) :=
  extend 6463800 180349 950002454413 1 0 c21o11p15 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p17 : ((27989862913 * 2^6633900)%1273833185625, (Nat.digits 2 ((27989862913 * 2^6633900)/1273833185625)).count 1 % 2) = (974265943663,0) :=
  extend 6633900 170100 974265943663 0 0 c21o11p16 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p18 : ((27989862913 * 2^7133951)%1273833185625, (Nat.digits 2 ((27989862913 * 2^7133951)/1273833185625)).count 1 % 2) = (1257671662799,1) :=
  extend 7133951 500051 1257671662799 1 1 c21o11p17 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p19 : ((27989862913 * 2^7144200)%1273833185625, (Nat.digits 2 ((27989862913 * 2^7144200)/1273833185625)).count 1 % 2) = (1047056411413,1) :=
  extend 7144200 10249 1047056411413 0 1 c21o11p18 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p20 : ((27989862913 * 2^7984451)%1273833185625, (Nat.digits 2 ((27989862913 * 2^7984451)/1273833185625)).count 1 % 2) = (44497200299,0) :=
  extend 7984451 840251 44497200299 1 0 c21o11p19 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p21 : ((27989862913 * 2^8164800)%1273833185625, (Nat.digits 2 ((27989862913 * 2^8164800)/1273833185625)).count 1 % 2) = (1192637346913,0) :=
  extend 8164800 180349 1192637346913 0 0 c21o11p20 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p22 : ((27989862913 * 2^8334900)%1273833185625, (Nat.digits 2 ((27989862913 * 2^8334900)/1273833185625)).count 1 % 2) = (1216900836163,1) :=
  extend 8334900 170100 1216900836163 1 1 c21o11p21 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p23 : ((27989862913 * 2^8664851)%1273833185625, (Nat.digits 2 ((27989862913 * 2^8664851)/1273833185625)).count 1 % 2) = (93024178799,0) :=
  extend 8664851 329951 93024178799 1 0 c21o11p22 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p24 : ((27989862913 * 2^9515351)%1273833185625, (Nat.digits 2 ((27989862913 * 2^9515351)/1273833185625)).count 1 % 2) = (153682901924,1) :=
  extend 9515351 850500 153682901924 1 1 c21o11p23 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p25 : ((27989862913 * 2^9695700)%1273833185625, (Nat.digits 2 ((27989862913 * 2^9695700)/1273833185625)).count 1 % 2) = (137175564538,1) :=
  extend 9695700 180349 137175564538 0 1 c21o11p24 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p26 : ((27989862913 * 2^9865800)%1273833185625, (Nat.digits 2 ((27989862913 * 2^9865800)/1273833185625)).count 1 % 2) = (161439053788,0) :=
  extend 9865800 170100 161439053788 1 0 c21o11p25 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p27 : ((27989862913 * 2^10025651)%1273833185625, (Nat.digits 2 ((27989862913 * 2^10025651)/1273833185625)).count 1 % 2) = (190078135799,0) :=
  extend 10025651 159851 190078135799 0 0 c21o11p26 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p28 : ((27989862913 * 2^10716300)%1273833185625, (Nat.digits 2 ((27989862913 * 2^10716300)/1273833185625)).count 1 % 2) = (282756500038,0) :=
  extend 10716300 690649 282756500038 0 0 c21o11p27 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p29 : ((27989862913 * 2^10876151)%1273833185625, (Nat.digits 2 ((27989862913 * 2^10876151)/1273833185625)).count 1 % 2) = (250736858924,0) :=
  extend 10876151 159851 250736858924 0 0 c21o11p28 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p30 : ((27989862913 * 2^11216351)%1273833185625, (Nat.digits 2 ((27989862913 * 2^11216351)/1273833185625)).count 1 % 2) = (275000348174,0) :=
  extend 11216351 340200 275000348174 0 0 c21o11p29 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p31 : ((27989862913 * 2^11386451)%1273833185625, (Nat.digits 2 ((27989862913 * 2^11386451)/1273833185625)).count 1 % 2) = (287132092799,1) :=
  extend 11386451 170100 287132092799 1 1 c21o11p30 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p32 : ((27989862913 * 2^11396700)%1273833185625, (Nat.digits 2 ((27989862913 * 2^11396700)/1273833185625)).count 1 % 2) = (379810457038,0) :=
  extend 11396700 10249 379810457038 1 0 c21o11p31 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p33 : ((27989862913 * 2^12066851)%1273833185625, (Nat.digits 2 ((27989862913 * 2^12066851)/1273833185625)).count 1 % 2) = (335659071299,1) :=
  extend 12066851 670151 335659071299 1 1 c21o11p32 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p34 : ((27989862913 * 2^12247200)%1273833185625, (Nat.digits 2 ((27989862913 * 2^12247200)/1273833185625)).count 1 % 2) = (501127903288,0) :=
  extend 12247200 180349 501127903288 1 0 c21o11p33 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p35 : ((27989862913 * 2^12577151)%1273833185625, (Nat.digits 2 ((27989862913 * 2^12577151)/1273833185625)).count 1 % 2) = (372054305174,0) :=
  extend 12577151 329951 372054305174 0 0 c21o11p34 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p36 : ((27989862913 * 2^12587400)%1273833185625, (Nat.digits 2 ((27989862913 * 2^12587400)/1273833185625)).count 1 % 2) = (549654881788,0) :=
  extend 12587400 10249 549654881788 0 0 c21o11p35 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p37 : ((27989862913 * 2^13087451)%1273833185625, (Nat.digits 2 ((27989862913 * 2^13087451)/1273833185625)).count 1 % 2) = (408449539049,0) :=
  extend 13087451 500051 408449539049 0 0 c21o11p36 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p38 : ((27989862913 * 2^13097700)%1273833185625, (Nat.digits 2 ((27989862913 * 2^13097700)/1273833185625)).count 1 % 2) = (622445349538,1) :=
  extend 13097700 10249 622445349538 1 1 c21o11p37 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p39 : ((27989862913 * 2^13267800)%1273833185625, (Nat.digits 2 ((27989862913 * 2^13267800)/1273833185625)).count 1 % 2) = (646708838788,1) :=
  extend 13267800 170100 646708838788 0 1 c21o11p38 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p40 : ((27989862913 * 2^13767851)%1273833185625, (Nat.digits 2 ((27989862913 * 2^13767851)/1273833185625)).count 1 % 2) = (456976517549,1) :=
  extend 13767851 500051 456976517549 0 1 c21o11p39 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p41 : ((27989862913 * 2^14278151)%1273833185625, (Nat.digits 2 ((27989862913 * 2^14278151)/1273833185625)).count 1 % 2) = (493371751424,0) :=
  extend 14278151 510300 493371751424 1 0 c21o11p40 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p42 : ((27989862913 * 2^14288400)%1273833185625, (Nat.digits 2 ((27989862913 * 2^14288400)/1273833185625)).count 1 % 2) = (792289774288,0) :=
  extend 14288400 10249 792289774288 0 0 c21o11p41 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p43 : ((27989862913 * 2^14618351)%1273833185625, (Nat.digits 2 ((27989862913 * 2^14618351)/1273833185625)).count 1 % 2) = (517635240674,0) :=
  extend 14618351 329951 517635240674 0 0 c21o11p42 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p44 : ((27989862913 * 2^15468851)%1273833185625, (Nat.digits 2 ((27989862913 * 2^15468851)/1273833185625)).count 1 % 2) = (578293963799,0) :=
  extend 15468851 850500 578293963799 0 0 c21o11p43 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p45 : ((27989862913 * 2^16499700)%1273833185625, (Nat.digits 2 ((27989862913 * 2^16499700)/1273833185625)).count 1 % 2) = (1107715134538,0) :=
  extend 16499700 1030849 1107715134538 0 0 c21o11p44 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p46 : ((27989862913 * 2^16777216)%1273833185625, (Nat.digits 2 ((27989862913 * 2^16777216)/1273833185625)).count 1 % 2) = (203313206743,0) :=
  extend 16777216 277516 203313206743 0 0 c21o11p45 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p47 : ((27989862913 * 2^16829651)%1273833185625, (Nat.digits 2 ((27989862913 * 2^16829651)/1273833185625)).count 1 % 2) = (675347920799,1) :=
  extend 16829651 52435 675347920799 1 1 c21o11p46 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p48 : ((27989862913 * 2^17350200)%1273833185625, (Nat.digits 2 ((27989862913 * 2^17350200)/1273833185625)).count 1 % 2) = (1229032580788,0) :=
  extend 17350200 520549 1229032580788 1 0 c21o11p47 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p49 : ((27989862913 * 2^17680151)%1273833185625, (Nat.digits 2 ((27989862913 * 2^17680151)/1273833185625)).count 1 % 2) = (736006643924,0) :=
  extend 17680151 329951 736006643924 0 0 c21o11p48 (by decide +kernel) (by decide) (by decide)
private lemma c21o11p50 : ((27989862913 * 2^17860500)%1273833185625, (Nat.digits 2 ((27989862913 * 2^17860500)/1273833185625)).count 1 % 2) = (27989862913,1) :=
  extend 17860500 180349 27989862913 1 1 c21o11p49 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p0 : ((173683324429 * 2^0)%1273833185625, (Nat.digits 2 ((173683324429 * 2^0)/1273833185625)).count 1 % 2) = (173683324429,0) :=
  start 1273833185625 173683324429 (by decide)
private lemma c21o12p1 : ((173683324429 * 2^1860851)%1273833185625, (Nat.digits 2 ((173683324429 * 2^1860851)/1273833185625)).count 1 % 2) = (696557491892,1) :=
  extend 1860851 1860851 696557491892 1 1 c21o12p0 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p2 : ((173683324429 * 2^2041200)%1273833185625, (Nat.digits 2 ((173683324429 * 2^2041200)/1273833185625)).count 1 % 2) = (319264259929,1) :=
  extend 2041200 180349 319264259929 0 1 c21o12p1 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p3 : ((173683324429 * 2^2551500)%1273833185625, (Nat.digits 2 ((173683324429 * 2^2551500)/1273833185625)).count 1 % 2) = (355659493804,1) :=
  extend 2551500 510300 355659493804 0 1 c21o12p2 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p4 : ((173683324429 * 2^4412351)%1273833185625, (Nat.digits 2 ((173683324429 * 2^4412351)/1273833185625)).count 1 % 2) = (150628983767,1) :=
  extend 4412351 1860851 150628983767 0 1 c21o12p3 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p5 : ((173683324429 * 2^4592700)%1273833185625, (Nat.digits 2 ((173683324429 * 2^4592700)/1273833185625)).count 1 % 2) = (501240429304,1) :=
  extend 4592700 180349 501240429304 0 1 c21o12p4 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p6 : ((173683324429 * 2^5103000)%1273833185625, (Nat.digits 2 ((173683324429 * 2^5103000)/1273833185625)).count 1 % 2) = (537635663179,1) :=
  extend 5103000 510300 537635663179 0 1 c21o12p5 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p7 : ((173683324429 * 2^5613300)%1273833185625, (Nat.digits 2 ((173683324429 * 2^5613300)/1273833185625)).count 1 % 2) = (574030897054,0) :=
  extend 5613300 510300 574030897054 1 0 c21o12p6 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p8 : ((173683324429 * 2^6963851)%1273833185625, (Nat.digits 2 ((173683324429 * 2^6963851)/1273833185625)).count 1 % 2) = (878533661267,0) :=
  extend 6963851 1350551 878533661267 0 0 c21o12p7 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p9 : ((173683324429 * 2^7144200)%1273833185625, (Nat.digits 2 ((173683324429 * 2^7144200)/1273833185625)).count 1 % 2) = (683216598679,1) :=
  extend 7144200 180349 683216598679 1 1 c21o12p8 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p10 : ((173683324429 * 2^7654500)%1273833185625, (Nat.digits 2 ((173683324429 * 2^7654500)/1273833185625)).count 1 % 2) = (719611832554,0) :=
  extend 7654500 510300 719611832554 1 0 c21o12p9 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p11 : ((173683324429 * 2^8164800)%1273833185625, (Nat.digits 2 ((173683324429 * 2^8164800)/1273833185625)).count 1 % 2) = (756007066429,0) :=
  extend 8164800 510300 756007066429 0 0 c21o12p10 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p12 : ((173683324429 * 2^9515351)%1273833185625, (Nat.digits 2 ((173683324429 * 2^9515351)/1273833185625)).count 1 % 2) = (332605153142,0) :=
  extend 9515351 1350551 332605153142 0 0 c21o12p11 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p13 : ((173683324429 * 2^10206000)%1273833185625, (Nat.digits 2 ((173683324429 * 2^10206000)/1273833185625)).count 1 % 2) = (901588001929,0) :=
  extend 10206000 690649 901588001929 0 0 c21o12p12 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p14 : ((173683324429 * 2^10716300)%1273833185625, (Nat.digits 2 ((173683324429 * 2^10716300)/1273833185625)).count 1 % 2) = (937983235804,1) :=
  extend 10716300 510300 937983235804 1 1 c21o12p13 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p15 : ((173683324429 * 2^12066851)%1273833185625, (Nat.digits 2 ((173683324429 * 2^12066851)/1273833185625)).count 1 % 2) = (1060509830642,0) :=
  extend 12066851 1350551 1060509830642 1 0 c21o12p14 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p16 : ((173683324429 * 2^12247200)%1273833185625, (Nat.digits 2 ((173683324429 * 2^12247200)/1273833185625)).count 1 % 2) = (1047168937429,0) :=
  extend 12247200 180349 1047168937429 0 0 c21o12p15 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p17 : ((173683324429 * 2^12757500)%1273833185625, (Nat.digits 2 ((173683324429 * 2^12757500)/1273833185625)).count 1 % 2) = (1083564171304,1) :=
  extend 12757500 510300 1083564171304 1 1 c21o12p16 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p18 : ((173683324429 * 2^13267800)%1273833185625, (Nat.digits 2 ((173683324429 * 2^13267800)/1273833185625)).count 1 % 2) = (1119959405179,0) :=
  extend 13267800 510300 1119959405179 1 0 c21o12p17 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p19 : ((173683324429 * 2^14618351)%1273833185625, (Nat.digits 2 ((173683324429 * 2^14618351)/1273833185625)).count 1 % 2) = (514581322517,0) :=
  extend 14618351 1350551 514581322517 0 0 c21o12p18 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p20 : ((173683324429 * 2^14798700)%1273833185625, (Nat.digits 2 ((173683324429 * 2^14798700)/1273833185625)).count 1 % 2) = (1229145106804,1) :=
  extend 14798700 180349 1229145106804 1 1 c21o12p19 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p21 : ((173683324429 * 2^16777216)%1273833185625, (Nat.digits 2 ((173683324429 * 2^16777216)/1273833185625)).count 1 % 2) = (100663506319,1) :=
  extend 16777216 1978516 100663506319 0 1 c21o12p20 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p22 : ((173683324429 * 2^17169851)%1273833185625, (Nat.digits 2 ((173683324429 * 2^17169851)/1273833185625)).count 1 % 2) = (1242486000017,0) :=
  extend 17169851 392635 1242486000017 1 0 c21o12p21 (by decide +kernel) (by decide) (by decide)
private lemma c21o12p23 : ((173683324429 * 2^17860500)%1273833185625, (Nat.digits 2 ((173683324429 * 2^17860500)/1273833185625)).count 1 % 2) = (173683324429,1) :=
  extend 17860500 690649 173683324429 1 1 c21o12p22 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p0 : ((3388708245248 * 2^0)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^0)/3821499556875)).count 1 % 2) = (3388708245248,0) :=
  start 3821499556875 3388708245248 (by decide)
private lemma c21o13p1 : ((3388708245248 * 2^2041200)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^2041200)/3821499556875)).count 1 % 2) = (3315917777498,1) :=
  extend 2041200 2041200 3315917777498 1 1 c21o13p0 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p2 : ((3388708245248 * 2^3391751)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^3391751)/3821499556875)).count 1 % 2) = (471075878254,1) :=
  extend 3391751 1350551 471075878254 0 1 c21o13p1 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p3 : ((3388708245248 * 2^3902051)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^3902051)/3821499556875)).count 1 % 2) = (1417351959004,0) :=
  extend 3902051 510300 1417351959004 1 0 c21o13p2 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p4 : ((3388708245248 * 2^4592700)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^4592700)/3821499556875)).count 1 % 2) = (1314179914373,1) :=
  extend 4592700 690649 1314179914373 1 1 c21o13p3 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p5 : ((3388708245248 * 2^6123600)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^6123600)/3821499556875)).count 1 % 2) = (3170336841998,1) :=
  extend 6123600 1530900 3170336841998 0 1 c21o13p4 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p6 : ((3388708245248 * 2^6453551)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^6453551)/3821499556875)).count 1 % 2) = (2327232805879,1) :=
  extend 6453551 329951 2327232805879 0 1 c21o13p5 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p7 : ((3388708245248 * 2^9515351)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^9515351)/3821499556875)).count 1 % 2) = (361890176629,0) :=
  extend 9515351 3061800 361890176629 1 0 c21o13p6 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p8 : ((3388708245248 * 2^9695700)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^9695700)/3821499556875)).count 1 % 2) = (1132203744998,1) :=
  extend 9695700 180349 1132203744998 1 1 c21o13p7 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p9 : ((3388708245248 * 2^10716300)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^10716300)/3821499556875)).count 1 % 2) = (1095808511123,0) :=
  extend 10716300 1020600 1095808511123 1 0 c21o13p8 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p10 : ((3388708245248 * 2^11046251)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^11046251)/3821499556875)).count 1 % 2) = (3200718418879,1) :=
  extend 11046251 329951 3200718418879 1 1 c21o13p9 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p11 : ((3388708245248 * 2^11226600)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^11226600)/3821499556875)).count 1 % 2) = (2988360672623,1) :=
  extend 11226600 180349 2988360672623 0 1 c21o13p10 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p12 : ((3388708245248 * 2^12247200)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^12247200)/3821499556875)).count 1 % 2) = (2951965438748,0) :=
  extend 12247200 1020600 2951965438748 1 0 c21o13p11 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p13 : ((3388708245248 * 2^14108051)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^14108051)/3821499556875)).count 1 % 2) = (1235375789629,0) :=
  extend 14108051 1860851 1235375789629 0 0 c21o13p12 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p14 : ((3388708245248 * 2^14798700)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^14798700)/3821499556875)).count 1 % 2) = (950227575623,0) :=
  extend 14798700 690649 950227575623 0 0 c21o13p13 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p15 : ((3388708245248 * 2^16777216)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^16777216)/3821499556875)).count 1 % 2) = (505887042053,0) :=
  extend 16777216 1978516 505887042053 0 0 c21o13p14 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p16 : ((3388708245248 * 2^18700751)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^18700751)/3821499556875)).count 1 % 2) = (2108861402629,1) :=
  extend 18700751 1923535 2108861402629 1 1 c21o13p15 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p17 : ((3388708245248 * 2^18881100)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^18881100)/3821499556875)).count 1 % 2) = (804646640123,1) :=
  extend 18881100 180349 804646640123 0 1 c21o13p16 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p18 : ((3388708245248 * 2^21432600)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^21432600)/3821499556875)).count 1 % 2) = (2624408333873,0) :=
  extend 21432600 2551500 2624408333873 1 0 c21o13p17 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p19 : ((3388708245248 * 2^22272851)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^22272851)/3821499556875)).count 1 % 2) = (1089794854129,1) :=
  extend 22272851 840251 1089794854129 1 1 c21o13p18 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p20 : ((3388708245248 * 2^22453200)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^22453200)/3821499556875)).count 1 % 2) = (2588013099998,1) :=
  extend 22453200 180349 2588013099998 0 1 c21o13p19 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p21 : ((3388708245248 * 2^23984100)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^23984100)/3821499556875)).count 1 % 2) = (622670470748,1) :=
  extend 23984100 1530900 622670470748 0 1 c21o13p20 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p22 : ((3388708245248 * 2^24824351)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^24824351)/3821499556875)).count 1 % 2) = (1999675701004,0) :=
  extend 24824351 840251 1999675701004 1 0 c21o13p21 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p23 : ((3388708245248 * 2^26025300)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^26025300)/3821499556875)).count 1 % 2) = (549880002998,1) :=
  extend 26025300 1200949 549880002998 1 1 c21o13p22 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p24 : ((3388708245248 * 2^26865551)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^26865551)/3821499556875)).count 1 % 2) = (1963280467129,1) :=
  extend 26865551 840251 1963280467129 0 1 c21o13p23 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p25 : ((3388708245248 * 2^27556200)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^27556200)/3821499556875)).count 1 % 2) = (2406036930623,1) :=
  extend 27556200 690649 2406036930623 0 1 c21o13p24 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p26 : ((3388708245248 * 2^29087100)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^29087100)/3821499556875)).count 1 % 2) = (440694301373,1) :=
  extend 29087100 1530900 440694301373 0 1 c21o13p25 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p27 : ((3388708245248 * 2^31128300)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^31128300)/3821499556875)).count 1 % 2) = (367903833623,0) :=
  extend 31128300 2041200 367903833623 1 0 c21o13p26 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p28 : ((3388708245248 * 2^31638600)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^31638600)/3821499556875)).count 1 % 2) = (2260455995123,0) :=
  extend 31638600 510300 2260455995123 0 0 c21o13p27 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p29 : ((3388708245248 * 2^31968551)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^31968551)/3821499556875)).count 1 % 2) = (3783042160879,0) :=
  extend 31968551 329951 3783042160879 0 0 c21o13p28 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p30 : ((3388708245248 * 2^32659200)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^32659200)/3821499556875)).count 1 % 2) = (2224060761248,0) :=
  extend 32659200 690649 2224060761248 0 0 c21o13p29 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p31 : ((3388708245248 * 2^33554432)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^33554432)/3821499556875)).count 1 % 2) = (2647630850783,0) :=
  extend 33554432 895232 2647630850783 0 0 c21o13p30 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p32 : ((3388708245248 * 2^34009751)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^34009751)/3821499556875)).count 1 % 2) = (3746646927004,1) :=
  extend 34009751 455319 3746646927004 1 1 c21o13p31 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p33 : ((3388708245248 * 2^34520051)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^34520051)/3821499556875)).count 1 % 2) = (871423450879,1) :=
  extend 34520051 510300 871423450879 0 1 c21o13p32 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p34 : ((3388708245248 * 2^35210700)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^35210700)/3821499556875)).count 1 % 2) = (222322898123,1) :=
  extend 35210700 690649 222322898123 0 1 c21o13p33 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p35 : ((3388708245248 * 2^36561251)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^36561251)/3821499556875)).count 1 % 2) = (835028217004,1) :=
  extend 36561251 1350551 835028217004 0 1 c21o13p34 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p36 : ((3388708245248 * 2^36741600)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^36741600)/3821499556875)).count 1 % 2) = (2078479825748,0) :=
  extend 36741600 180349 2078479825748 1 0 c21o13p35 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p37 : ((3388708245248 * 2^37071551)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^37071551)/3821499556875)).count 1 % 2) = (1781304297754,0) :=
  extend 37071551 329951 1781304297754 0 0 c21o13p36 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p38 : ((3388708245248 * 2^37581851)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^37581851)/3821499556875)).count 1 % 2) = (2727580378504,1) :=
  extend 37581851 510300 2727580378504 1 1 c21o13p37 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p39 : ((3388708245248 * 2^39112751)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^39112751)/3821499556875)).count 1 % 2) = (1744909063879,0) :=
  extend 39112751 1530900 1744909063879 1 0 c21o13p38 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p40 : ((3388708245248 * 2^39293100)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^39293100)/3821499556875)).count 1 % 2) = (76741962623,1) :=
  extend 39293100 180349 76741962623 1 1 c21o13p39 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p41 : ((3388708245248 * 2^39623051)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^39623051)/3821499556875)).count 1 % 2) = (2691185144629,0) :=
  extend 39623051 329951 2691185144629 1 0 c21o13p40 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p42 : ((3388708245248 * 2^40133351)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^40133351)/3821499556875)).count 1 % 2) = (3637461225379,0) :=
  extend 40133351 510300 3637461225379 0 0 c21o13p41 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p43 : ((3388708245248 * 2^41334300)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^41334300)/3821499556875)).count 1 % 2) = (3951494873,0) :=
  extend 41334300 1200949 3951494873 0 0 c21o13p42 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p44 : ((3388708245248 * 2^42684851)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^42684851)/3821499556875)).count 1 % 2) = (725842515379,1) :=
  extend 42684851 1350551 725842515379 1 1 c21o13p43 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p45 : ((3388708245248 * 2^43885800)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^43885800)/3821499556875)).count 1 % 2) = (1823713188623,1) :=
  extend 43885800 1200949 1823713188623 0 1 c21o13p44 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p46 : ((3388708245248 * 2^44215751)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^44215751)/3821499556875)).count 1 % 2) = (3564670757629,0) :=
  extend 44215751 329951 3564670757629 1 0 c21o13p45 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p47 : ((3388708245248 * 2^44726051)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^44726051)/3821499556875)).count 1 % 2) = (689447281504,1) :=
  extend 44726051 510300 689447281504 1 1 c21o13p46 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p48 : ((3388708245248 * 2^46437300)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^46437300)/3821499556875)).count 1 % 2) = (3643474882373,0) :=
  extend 46437300 1711249 3643474882373 1 0 c21o13p47 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p49 : ((3388708245248 * 2^46767251)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^46767251)/3821499556875)).count 1 % 2) = (653052047629,0) :=
  extend 46767251 329951 653052047629 0 0 c21o13p48 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p50 : ((3388708245248 * 2^50331648)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^50331648)/3821499556875)).count 1 % 2) = (1013452336313,0) :=
  extend 50331648 3564397 1013452336313 0 0 c21o13p49 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p51 : ((3388708245248 * 2^51870251)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^51870251)/3821499556875)).count 1 % 2) = (2472813741379,0) :=
  extend 51870251 1538603 2472813741379 0 0 c21o13p50 (by decide +kernel) (by decide) (by decide)
private lemma c21o13p52 : ((3388708245248 * 2^53581500)%3821499556875, (Nat.digits 2 ((3388708245248 * 2^53581500)/3821499556875)).count 1 % 2) = (3388708245248,1) :=
  extend 53581500 1711249 3388708245248 1 1 c21o13p51 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p0 : ((1867908910594 * 2^0)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^0)/11464498670625)).count 1 % 2) = (1867908910594,0) :=
  start 11464498670625 1867908910594 (by decide)
private lemma c21o14p1 : ((1867908910594 * 2^6123600)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^6123600)/11464498670625)).count 1 % 2) = (9947650830844,0) :=
  extend 6123600 6123600 9947650830844 0 0 c21o14p0 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p2 : ((1867908910594 * 2^16777216)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^16777216)/11464498670625)).count 1 % 2) = (7812828582634,1) :=
  extend 16777216 10653616 7812828582634 1 1 c21o14p1 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p3 : ((1867908910594 * 2^17169851)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^17169851)/11464498670625)).count 1 % 2) = (4414942935812,0) :=
  extend 17169851 392635 4414942935812 1 0 c21o14p2 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p4 : ((1867908910594 * 2^21432600)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^21432600)/11464498670625)).count 1 % 2) = (7218008290219,0) :=
  extend 21432600 4262749 7218008290219 0 0 c21o14p3 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p5 : ((1867908910594 * 2^22963500)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^22963500)/11464498670625)).count 1 % 2) = (3505694434969,0) :=
  extend 22963500 1530900 3505694434969 0 0 c21o14p4 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p6 : ((1867908910594 * 2^26355251)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^26355251)/11464498670625)).count 1 % 2) = (4742500040687,0) :=
  extend 26355251 3391751 4742500040687 0 0 c21o14p5 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p7 : ((1867908910594 * 2^29087100)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^29087100)/11464498670625)).count 1 % 2) = (120937684594,0) :=
  extend 29087100 2731849 120937684594 0 0 c21o14p6 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p8 : ((1867908910594 * 2^30618000)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^30618000)/11464498670625)).count 1 % 2) = (7873122499969,1) :=
  extend 30618000 1530900 7873122499969 1 1 c21o14p7 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p9 : ((1867908910594 * 2^30947951)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^30947951)/11464498670625)).count 1 % 2) = (10638527928437,0) :=
  extend 30947951 329951 10638527928437 1 0 c21o14p8 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p10 : ((1867908910594 * 2^32148900)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^32148900)/11464498670625)).count 1 % 2) = (4160808644719,1) :=
  extend 32148900 1200949 4160808644719 1 1 c21o14p9 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p11 : ((1867908910594 * 2^33554432)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^33554432)/11464498670625)).count 1 % 2) = (5384855009824,1) :=
  extend 33554432 1405532 5384855009824 0 1 c21o14p10 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p12 : ((1867908910594 * 2^36741600)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^36741600)/11464498670625)).count 1 % 2) = (4488365749594,0) :=
  extend 36741600 3187168 4488365749594 1 0 c21o14p11 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p13 : ((1867908910594 * 2^39803400)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^39803400)/11464498670625)).count 1 % 2) = (8528236709719,0) :=
  extend 39803400 3061800 8528236709719 0 0 c21o14p12 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p14 : ((1867908910594 * 2^40133351)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^40133351)/11464498670625)).count 1 % 2) = (10966085033312,1) :=
  extend 40133351 329951 10966085033312 1 1 c21o14p13 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p15 : ((1867908910594 * 2^50331648)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^50331648)/11464498670625)).count 1 % 2) = (4287472649914,1) :=
  extend 50331648 10198297 4287472649914 0 1 c21o14p14 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p16 : ((1867908910594 * 2^53911451)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^53911451)/11464498670625)).count 1 % 2) = (5725171355312,1) :=
  extend 53911451 3579803 5725171355312 0 1 c21o14p15 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p17 : ((1867908910594 * 2^63096851)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^63096851)/11464498670625)).count 1 % 2) = (6052728460187,1) :=
  extend 63096851 9185400 6052728460187 0 1 c21o14p16 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p18 : ((1867908910594 * 2^67108864)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^67108864)/11464498670625)).count 1 % 2) = (874239149404,0) :=
  extend 67108864 4012013 874239149404 1 0 c21o14p17 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p19 : ((1867908910594 * 2^68890500)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^68890500)/11464498670625)).count 1 % 2) = (6781265483719,0) :=
  extend 68890500 1781636 6781265483719 0 0 c21o14p18 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p20 : ((1867908910594 * 2^72282251)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^72282251)/11464498670625)).count 1 % 2) = (6380285565062,1) :=
  extend 72282251 3391751 6380285565062 1 1 c21o14p19 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p21 : ((1867908910594 * 2^78075900)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^78075900)/11464498670625)).count 1 % 2) = (7436379693469,1) :=
  extend 78075900 5793649 7436379693469 0 1 c21o14p20 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p22 : ((1867908910594 * 2^82668600)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^82668600)/11464498670625)).count 1 % 2) = (7763936798344,1) :=
  extend 82668600 4592700 7763936798344 0 1 c21o14p21 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p23 : ((1867908910594 * 2^83886080)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^83886080)/11464498670625)).count 1 % 2) = (5819044076044,1) :=
  extend 83886080 1217480 5819044076044 0 1 c21o14p22 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p24 : ((1867908910594 * 2^84199500)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^84199500)/11464498670625)).count 1 % 2) = (4051622943094,1) :=
  extend 84199500 313420 4051622943094 0 1 c21o14p23 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p25 : ((1867908910594 * 2^86060351)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^86060351)/11464498670625)).count 1 % 2) = (1139371887062,0) :=
  extend 86060351 1860851 1139371887062 1 0 c21o14p24 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p26 : ((1867908910594 * 2^91854000)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^91854000)/11464498670625)).count 1 % 2) = (8419051008094,0) :=
  extend 91854000 5793649 8419051008094 0 0 c21o14p25 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p27 : ((1867908910594 * 2^95245751)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^95245751)/11464498670625)).count 1 % 2) = (1466928991937,0) :=
  extend 95245751 3391751 1466928991937 0 0 c21o14p26 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p28 : ((1867908910594 * 2^99508500)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^99508500)/11464498670625)).count 1 % 2) = (1321980402469,1) :=
  extend 99508500 4262749 1321980402469 1 1 c21o14p27 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p29 : ((1867908910594 * 2^99838451)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^99838451)/11464498670625)).count 1 % 2) = (7362956879687,0) :=
  extend 99838451 329951 7362956879687 1 0 c21o14p28 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p30 : ((1867908910594 * 2^100663296)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^100663296)/11464498670625)).count 1 % 2) = (5232293515084,0) :=
  extend 100663296 824845 5232293515084 0 0 c21o14p29 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p31 : ((1867908910594 * 2^105632100)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^105632100)/11464498670625)).count 1 % 2) = (9401722322719,0) :=
  extend 105632100 4968804 9401722322719 0 0 c21o14p30 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p32 : ((1867908910594 * 2^107163000)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^107163000)/11464498670625)).count 1 % 2) = (5689408467469,0) :=
  extend 107163000 1530900 5689408467469 0 0 c21o14p31 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p33 : ((1867908910594 * 2^109023851)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^109023851)/11464498670625)).count 1 % 2) = (7690513984562,1) :=
  extend 109023851 1860851 7690513984562 1 1 c21o14p32 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p34 : ((1867908910594 * 2^117440512)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^117440512)/11464498670625)).count 1 % 2) = (10911858599899,1) :=
  extend 117440512 8416661 10911858599899 0 1 c21o14p33 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p35 : ((1867908910594 * 2^118209251)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^118209251)/11464498670625)).count 1 % 2) = (8018071089437,1) :=
  extend 118209251 768739 8018071089437 0 1 c21o14p34 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p36 : ((1867908910594 * 2^122472000)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^122472000)/11464498670625)).count 1 % 2) = (2959765926844,1) :=
  extend 122472000 4262749 2959765926844 0 1 c21o14p35 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p37 : ((1867908910594 * 2^122801951)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^122801951)/11464498670625)).count 1 % 2) = (2449600306562,1) :=
  extend 122801951 329951 2449600306562 0 1 c21o14p36 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p38 : ((1867908910594 * 2^128595600)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^128595600)/11464498670625)).count 1 % 2) = (11039507847094,1) :=
  extend 128595600 5793649 11039507847094 0 1 c21o14p37 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p39 : ((1867908910594 * 2^131987351)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^131987351)/11464498670625)).count 1 % 2) = (2777157411437,0) :=
  extend 131987351 3391751 2777157411437 1 0 c21o14p38 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p40 : ((1867908910594 * 2^134217728)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^134217728)/11464498670625)).count 1 % 2) = (4124807875114,1) :=
  extend 134217728 2230377 4124807875114 1 1 c21o14p39 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p41 : ((1867908910594 * 2^139311900)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^139311900)/11464498670625)).count 1 % 2) = (7982308201594,0) :=
  extend 139311900 5094172 7982308201594 1 0 c21o14p40 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p42 : ((1867908910594 * 2^141172751)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^141172751)/11464498670625)).count 1 % 2) = (3104714516312,0) :=
  extend 141172751 1860851 3104714516312 0 0 c21o14p41 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p43 : ((1867908910594 * 2^143904600)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^143904600)/11464498670625)).count 1 % 2) = (8309865306469,0) :=
  extend 143904600 2731849 8309865306469 0 0 c21o14p42 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p44 : ((1867908910594 * 2^146966400)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^146966400)/11464498670625)).count 1 % 2) = (885237595969,1) :=
  extend 146966400 3061800 885237595969 1 1 c21o14p43 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p45 : ((1867908910594 * 2^150994944)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^150994944)/11464498670625)).count 1 % 2) = (6008304475354,1) :=
  extend 150994944 4028544 6008304475354 0 1 c21o14p44 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p46 : ((1867908910594 * 2^154620900)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^154620900)/11464498670625)).count 1 % 2) = (5252665660969,0) :=
  extend 154620900 3625956 5252665660969 1 0 c21o14p45 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p47 : ((1867908910594 * 2^159213600)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^159213600)/11464498670625)).count 1 % 2) = (5580222765844,0) :=
  extend 159213600 4592700 5580222765844 0 0 c21o14p46 (by decide +kernel) (by decide) (by decide)
private lemma c21o14p48 : ((1867908910594 * 2^160744500)%11464498670625, (Nat.digits 2 ((1867908910594 * 2^160744500)/11464498670625)).count 1 % 2) = (1867908910594,1) :=
  extend 160744500 1530900 1867908910594 1 1 c21o14p47 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p0 : ((4284303596549 * 2^0)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^0)/11464498670625)).count 1 % 2) = (4284303596549,0) :=
  start 11464498670625 4284303596549 (by decide)
private lemma c21o15p1 : ((4284303596549 * 2^6453551)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^6453551)/11464498670625)).count 1 % 2) = (437327395402,0) :=
  extend 6453551 6453551 437327395402 0 0 c21o15p0 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p2 : ((4284303596549 * 2^9185400)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^9185400)/11464498670625)).count 1 % 2) = (1663846757549,0) :=
  extend 9185400 2731849 1663846757549 0 0 c21o15p1 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p3 : ((4284303596549 * 2^12247200)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^12247200)/11464498670625)).count 1 % 2) = (8433360258299,0) :=
  extend 12247200 3061800 8433360258299 0 0 c21o15p2 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p4 : ((4284303596549 * 2^15309000)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^15309000)/11464498670625)).count 1 % 2) = (3738375088424,0) :=
  extend 15309000 3061800 3738375088424 0 0 c21o15p3 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p5 : ((4284303596549 * 2^16777216)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^16777216)/11464498670625)).count 1 % 2) = (1022529940139,0) :=
  extend 16777216 1468216 1022529940139 0 0 c21o15p4 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p6 : ((4284303596549 * 2^19901700)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^19901700)/11464498670625)).count 1 % 2) = (2428146668924,0) :=
  extend 19901700 3124484 2428146668924 0 0 c21o15p5 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p7 : ((4284303596549 * 2^29417051)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^29417051)/11464498670625)).count 1 % 2) = (8626255017277,0) :=
  extend 29417051 9515351 8626255017277 0 0 c21o15p6 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p8 : ((4284303596549 * 2^33554432)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^33554432)/11464498670625)).count 1 % 2) = (5328303850004,1) :=
  extend 33554432 4137381 5328303850004 1 1 c21o15p7 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p9 : ((4284303596549 * 2^35210700)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^35210700)/11464498670625)).count 1 % 2) = (1882218160799,0) :=
  extend 35210700 1656268 1882218160799 1 0 c21o15p8 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p10 : ((4284303596549 * 2^39803400)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^39803400)/11464498670625)).count 1 % 2) = (571989741299,1) :=
  extend 39803400 4592700 571989741299 1 1 c21o15p9 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p11 : ((4284303596549 * 2^50331648)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^50331648)/11464498670625)).count 1 % 2) = (11011009507019,0) :=
  extend 50331648 10528248 11011009507019 1 0 c21o15p10 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p12 : ((4284303596549 * 2^50519700)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^50519700)/11464498670625)).count 1 % 2) = (1336289652674,1) :=
  extend 50519700 188052 1336289652674 1 1 c21o15p11 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p13 : ((4284303596549 * 2^52380551)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^52380551)/11464498670625)).count 1 % 2) = (5350683968527,0) :=
  extend 52380551 1860851 5350683968527 1 0 c21o15p12 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p14 : ((4284303596549 * 2^53581500)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^53581500)/11464498670625)).count 1 % 2) = (8105803153424,1) :=
  extend 53581500 1200949 8105803153424 1 1 c21o15p13 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p15 : ((4284303596549 * 2^55112400)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^55112400)/11464498670625)).count 1 % 2) = (26061233174,0) :=
  extend 55112400 1530900 26061233174 1 0 c21o15p14 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p16 : ((4284303596549 * 2^62766900)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^62766900)/11464498670625)).count 1 % 2) = (5485346314424,1) :=
  extend 62766900 7654500 5485346314424 1 1 c21o15p15 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p17 : ((4284303596549 * 2^67108864)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^67108864)/11464498670625)).count 1 % 2) = (8620375581434,1) :=
  extend 67108864 4341964 8620375581434 0 1 c21o15p16 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p18 : ((4284303596549 * 2^75344051)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^75344051)/11464498670625)).count 1 % 2) = (2075112919777,1) :=
  extend 75344051 8235187 2075112919777 0 1 c21o15p17 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p19 : ((4284303596549 * 2^83886080)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^83886080)/11464498670625)).count 1 % 2) = (9426153544124,1) :=
  extend 83886080 8542029 9426153544124 0 1 c21o15p18 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p20 : ((4284303596549 * 2^84199500)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^84199500)/11464498670625)).count 1 % 2) = (7013946137174,1) :=
  extend 84199500 313420 7013946137174 0 1 c21o15p19 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p21 : ((4284303596549 * 2^85730400)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^85730400)/11464498670625)).count 1 % 2) = (10398702887549,0) :=
  extend 85730400 1530900 10398702887549 1 0 c21o15p20 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p22 : ((4284303596549 * 2^93384900)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^93384900)/11464498670625)).count 1 % 2) = (4393489298174,0) :=
  extend 93384900 7654500 4393489298174 0 0 c21o15p21 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p23 : ((4284303596549 * 2^96446700)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^96446700)/11464498670625)).count 1 % 2) = (11163002798924,1) :=
  extend 96446700 3061800 11163002798924 1 1 c21o15p22 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p24 : ((4284303596549 * 2^98307551)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^98307551)/11464498670625)).count 1 % 2) = (10264040541652,0) :=
  extend 98307551 1860851 10264040541652 1 0 c21o15p23 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p25 : ((4284303596549 * 2^100663296)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^100663296)/11464498670625)).count 1 % 2) = (9489756957839,1) :=
  extend 100663296 2355745 9489756957839 1 1 c21o15p24 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p26 : ((4284303596549 * 2^101039400)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^101039400)/11464498670625)).count 1 % 2) = (9852774379424,1) :=
  extend 101039400 376104 9852774379424 0 1 c21o15p25 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p27 : ((4284303596549 * 2^117440512)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^117440512)/11464498670625)).count 1 % 2) = (7179242055329,0) :=
  extend 117440512 16401112 7179242055329 1 0 c21o15p26 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p28 : ((4284303596549 * 2^121271051)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^121271051)/11464498670625)).count 1 % 2) = (6988469492902,0) :=
  extend 121271051 3830539 6988469492902 0 0 c21o15p27 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p29 : ((4284303596549 * 2^122472000)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^122472000)/11464498670625)).count 1 % 2) = (11381374202174,1) :=
  extend 122472000 1200949 11381374202174 1 1 c21o15p28 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p30 : ((4284303596549 * 2^127064700)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^127064700)/11464498670625)).count 1 % 2) = (10071145782674,1) :=
  extend 127064700 4592700 10071145782674 0 1 c21o15p29 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p31 : ((4284303596549 * 2^134217728)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^134217728)/11464498670625)).count 1 % 2) = (3664980050594,0) :=
  extend 134217728 7153028 3664980050594 1 0 c21o15p30 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p32 : ((4284303596549 * 2^134719200)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^134719200)/11464498670625)).count 1 % 2) = (4065932193299,1) :=
  extend 134719200 501472 4065932193299 1 1 c21o15p31 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p33 : ((4284303596549 * 2^139311900)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^139311900)/11464498670625)).count 1 % 2) = (2755703773799,0) :=
  extend 139311900 4592700 2755703773799 1 0 c21o15p32 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p34 : ((4284303596549 * 2^144234551)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^144234551)/11464498670625)).count 1 % 2) = (3712898444152,0) :=
  extend 144234551 4922651 3712898444152 0 0 c21o15p33 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p35 : ((4284303596549 * 2^145435500)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^145435500)/11464498670625)).count 1 % 2) = (4830232104674,1) :=
  extend 145435500 1200949 4830232104674 1 1 c21o15p34 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p36 : ((4284303596549 * 2^150028200)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^150028200)/11464498670625)).count 1 % 2) = (3520003685174,1) :=
  extend 150028200 4592700 3520003685174 0 1 c21o15p35 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p37 : ((4284303596549 * 2^150994944)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^150994944)/11464498670625)).count 1 % 2) = (7174196972009,0) :=
  extend 150994944 966744 7174196972009 1 0 c21o15p36 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p38 : ((4284303596549 * 2^154620900)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^154620900)/11464498670625)).count 1 % 2) = (2209775265674,1) :=
  extend 154620900 3625956 2209775265674 1 1 c21o15p37 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p39 : ((4284303596549 * 2^157682700)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^157682700)/11464498670625)).count 1 % 2) = (8979288766424,0) :=
  extend 157682700 3061800 8979288766424 1 0 c21o15p38 (by decide +kernel) (by decide) (by decide)
private lemma c21o15p40 : ((4284303596549 * 2^160744500)%11464498670625, (Nat.digits 2 ((4284303596549 * 2^160744500)/11464498670625)).count 1 % 2) = (4284303596549,0) :=
  extend 160744500 3061800 4284303596549 0 0 c21o15p39 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p0 : ((9610948270082 * 2^0)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^0)/11464498670625)).count 1 % 2) = (9610948270082,0) :=
  start 11464498670625 9610948270082 (by decide)
private lemma c21o16p1 : ((9610948270082 * 2^1860851)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^1860851)/11464498670625)).count 1 % 2) = (1341778217086,0) :=
  extend 1860851 1860851 1341778217086 0 0 c21o16p0 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p2 : ((9610948270082 * 2^6123600)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^6123600)/11464498670625)).count 1 % 2) = (548535035207,0) :=
  extend 6123600 4262749 548535035207 0 0 c21o16p1 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p3 : ((9610948270082 * 2^6453551)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^6453551)/11464498670625)).count 1 % 2) = (10840934258461,0) :=
  extend 6453551 329951 10840934258461 0 0 c21o16p2 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p4 : ((9610948270082 * 2^7984451)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^7984451)/11464498670625)).count 1 % 2) = (2542820934961,0) :=
  extend 7984451 1530900 2542820934961 0 0 c21o16p3 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p5 : ((9610948270082 * 2^9185400)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^9185400)/11464498670625)).count 1 % 2) = (1749577753082,1) :=
  extend 9185400 1200949 1749577753082 1 1 c21o16p4 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p6 : ((9610948270082 * 2^14108051)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^14108051)/11464498670625)).count 1 % 2) = (3743863652836,0) :=
  extend 14108051 4922651 3743863652836 1 0 c21o16p5 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p7 : ((9610948270082 * 2^16777216)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^16777216)/11464498670625)).count 1 % 2) = (9288399883577,0) :=
  extend 16777216 2669165 9288399883577 0 0 c21o16p6 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p8 : ((9610948270082 * 2^16839900)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^16839900)/11464498670625)).count 1 % 2) = (10484433883082,1) :=
  extend 16839900 62684 10484433883082 1 1 c21o16p7 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p9 : ((9610948270082 * 2^18370800)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^18370800)/11464498670625)).count 1 % 2) = (5352705906707,1) :=
  extend 18370800 1530900 5352705906707 0 1 c21o16p8 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p10 : ((9610948270082 * 2^24494400)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^24494400)/11464498670625)).count 1 % 2) = (7754791342457,0) :=
  extend 24494400 6123600 7754791342457 1 0 c21o16p9 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p11 : ((9610948270082 * 2^29417051)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^29417051)/11464498670625)).count 1 % 2) = (1014221112211,0) :=
  extend 29417051 4922651 1014221112211 0 0 c21o16p10 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p12 : ((9610948270082 * 2^30947951)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^30947951)/11464498670625)).count 1 % 2) = (4180606459336,0) :=
  extend 30947951 1530900 4180606459336 0 0 c21o16p11 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p13 : ((9610948270082 * 2^33554432)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^33554432)/11464498670625)).count 1 % 2) = (3515668571897,1) :=
  extend 33554432 2606481 3515668571897 1 1 c21o16p12 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p14 : ((9610948270082 * 2^36741600)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^36741600)/11464498670625)).count 1 % 2) = (1094463543332,0) :=
  extend 36741600 3187168 1094463543332 1 0 c21o16p13 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p15 : ((9610948270082 * 2^37071551)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^37071551)/11464498670625)).count 1 % 2) = (5381649177211,0) :=
  extend 37071551 329951 5381649177211 0 0 c21o16p14 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p16 : ((9610948270082 * 2^38602451)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^38602451)/11464498670625)).count 1 % 2) = (8548034524336,0) :=
  extend 38602451 1530900 8548034524336 0 0 c21o16p15 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p17 : ((9610948270082 * 2^39803400)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^39803400)/11464498670625)).count 1 % 2) = (2295506261207,1) :=
  extend 39803400 1200949 2295506261207 1 1 c21o16p16 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p18 : ((9610948270082 * 2^40133351)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^40133351)/11464498670625)).count 1 % 2) = (249921200836,0) :=
  extend 40133351 329951 249921200836 1 0 c21o16p17 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p19 : ((9610948270082 * 2^41334300)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^41334300)/11464498670625)).count 1 % 2) = (8628276955457,1) :=
  extend 41334300 1200949 8628276955457 1 1 c21o16p18 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p20 : ((9610948270082 * 2^44726051)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^44726051)/11464498670625)).count 1 % 2) = (9749077242211,1) :=
  extend 44726051 3391751 9749077242211 0 1 c21o16p19 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p21 : ((9610948270082 * 2^47787851)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^47787851)/11464498670625)).count 1 % 2) = (4617349265836,0) :=
  extend 47787851 3061800 4617349265836 1 0 c21o16p20 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p22 : ((9610948270082 * 2^50331648)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^50331648)/11464498670625)).count 1 % 2) = (9290497087667,0) :=
  extend 50331648 2543797 9290497087667 0 0 c21o16p21 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p23 : ((9610948270082 * 2^59705100)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^59705100)/11464498670625)).count 1 % 2) = (4370034592082,0) :=
  extend 59705100 9373452 4370034592082 0 0 c21o16p22 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p24 : ((9610948270082 * 2^64297800)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^64297800)/11464498670625)).count 1 % 2) = (439349333582,1) :=
  extend 64297800 4592700 439349333582 1 1 c21o16p23 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p25 : ((9610948270082 * 2^67108864)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^67108864)/11464498670625)).count 1 % 2) = (4857377996012,0) :=
  extend 67108864 2811064 4857377996012 1 0 c21o16p24 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p26 : ((9610948270082 * 2^67359600)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^67359600)/11464498670625)).count 1 % 2) = (1640392051457,1) :=
  extend 67359600 250736 1640392051457 1 1 c21o16p25 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p27 : ((9610948270082 * 2^75014100)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^75014100)/11464498670625)).count 1 % 2) = (10375248181457,1) :=
  extend 75014100 7654500 10375248181457 0 1 c21o16p26 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p28 : ((9610948270082 * 2^76874951)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^76874951)/11464498670625)).count 1 % 2) = (7456177508086,0) :=
  extend 76874951 1860851 7456177508086 1 0 c21o16p27 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p29 : ((9610948270082 * 2^78075900)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^78075900)/11464498670625)).count 1 % 2) = (111792228707,1) :=
  extend 78075900 1200949 111792228707 1 1 c21o16p28 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p30 : ((9610948270082 * 2^83886080)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^83886080)/11464498670625)).count 1 % 2) = (7140103125182,0) :=
  extend 83886080 5810180 7140103125182 1 0 c21o16p29 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p31 : ((9610948270082 * 2^86060351)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^86060351)/11464498670625)).count 1 % 2) = (3525492249586,0) :=
  extend 86060351 2174271 3525492249586 0 0 c21o16p30 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p32 : ((9610948270082 * 2^90653051)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^90653051)/11464498670625)).count 1 % 2) = (1560149620336,1) :=
  extend 90653051 4592700 1560149620336 1 1 c21o16p31 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p33 : ((9610948270082 * 2^92183951)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^92183951)/11464498670625)).count 1 % 2) = (4726534967461,0) :=
  extend 92183951 1530900 4726534967461 1 0 c21o16p32 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p34 : ((9610948270082 * 2^94915800)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^94915800)/11464498670625)).count 1 % 2) = (985277841707,1) :=
  extend 94915800 2731849 985277841707 1 1 c21o16p33 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p35 : ((9610948270082 * 2^99838451)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^99838451)/11464498670625)).count 1 % 2) = (9093963032461,1) :=
  extend 99838451 4922651 9093963032461 0 1 c21o16p34 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p36 : ((9610948270082 * 2^100663296)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^100663296)/11464498670625)).count 1 % 2) = (2451172571552,1) :=
  extend 100663296 824845 2451172571552 0 1 c21o16p35 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p37 : ((9610948270082 * 2^102570300)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^102570300)/11464498670625)).count 1 % 2) = (9720133971707,0) :=
  extend 102570300 1907004 9720133971707 1 0 c21o16p36 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p38 : ((9610948270082 * 2^105632100)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^105632100)/11464498670625)).count 1 % 2) = (10921176689582,0) :=
  extend 105632100 3061800 10921176689582 0 0 c21o16p37 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p39 : ((9610948270082 * 2^107492951)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^107492951)/11464498670625)).count 1 % 2) = (1996892426836,0) :=
  extend 107492951 1860851 1996892426836 0 0 c21o16p38 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p40 : ((9610948270082 * 2^108693900)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^108693900)/11464498670625)).count 1 % 2) = (657720736832,1) :=
  extend 108693900 1200949 657720736832 1 1 c21o16p39 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p41 : ((9610948270082 * 2^113616551)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^113616551)/11464498670625)).count 1 % 2) = (3197935144711,1) :=
  extend 113616551 4922651 3197935144711 0 1 c21o16p40 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p42 : ((9610948270082 * 2^115147451)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^115147451)/11464498670625)).count 1 % 2) = (6364320491836,0) :=
  extend 115147451 1530900 6364320491836 1 0 c21o16p41 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p43 : ((9610948270082 * 2^116348400)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^116348400)/11464498670625)).count 1 % 2) = (9392576866832,0) :=
  extend 116348400 1200949 9392576866832 0 0 c21o16p42 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p44 : ((9610948270082 * 2^117440512)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^117440512)/11464498670625)).count 1 % 2) = (1315373708372,1) :=
  extend 117440512 1092112 1315373708372 1 1 c21o16p43 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p45 : ((9610948270082 * 2^120941100)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^120941100)/11464498670625)).count 1 % 2) = (5461891608332,0) :=
  extend 120941100 3500588 5461891608332 1 0 c21o16p44 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p46 : ((9610948270082 * 2^124002900)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^124002900)/11464498670625)).count 1 % 2) = (6662934326207,1) :=
  extend 124002900 3061800 6662934326207 1 1 c21o16p45 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p47 : ((9610948270082 * 2^125533800)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^125533800)/11464498670625)).count 1 % 2) = (1531206349832,1) :=
  extend 125533800 1530900 1531206349832 0 1 c21o16p46 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p48 : ((9610948270082 * 2^130456451)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^130456451)/11464498670625)).count 1 % 2) = (3634677951211,1) :=
  extend 130456451 4922651 3634677951211 0 1 c21o16p47 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p49 : ((9610948270082 * 2^134217728)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^134217728)/11464498670625)).count 1 % 2) = (4917515331392,0) :=
  extend 134217728 3761277 4917515331392 1 0 c21o16p48 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p50 : ((9610948270082 * 2^136580051)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^136580051)/11464498670625)).count 1 % 2) = (4835720669086,0) :=
  extend 136580051 2362323 4835720669086 0 0 c21o16p49 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p51 : ((9610948270082 * 2^146966400)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^146966400)/11464498670625)).count 1 % 2) = (9938505374957,0) :=
  extend 146966400 10386349 9938505374957 0 0 c21o16p50 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p52 : ((9610948270082 * 2^147296351)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^147296351)/11464498670625)).count 1 % 2) = (4071420757711,0) :=
  extend 147296351 329951 4071420757711 0 0 c21o16p51 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p53 : ((9610948270082 * 2^150994944)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^150994944)/11464498670625)).count 1 % 2) = (6403290949487,0) :=
  extend 150994944 3698593 6403290949487 0 0 c21o16p52 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p54 : ((9610948270082 * 2^151559100)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^151559100)/11464498670625)).count 1 % 2) = (6007820116457,0) :=
  extend 151559100 564156 6007820116457 0 0 c21o16p53 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p55 : ((9610948270082 * 2^151889051)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^151889051)/11464498670625)).count 1 % 2) = (2106078128461,0) :=
  extend 151889051 329951 2106078128461 0 0 c21o16p54 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p56 : ((9610948270082 * 2^154950851)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^154950851)/11464498670625)).count 1 % 2) = (8438848822711,1) :=
  extend 154950851 3061800 8438848822711 1 1 c21o16p55 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p57 : ((9610948270082 * 2^159213600)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^159213600)/11464498670625)).count 1 % 2) = (3278177575832,0) :=
  extend 159213600 4262749 3278177575832 1 0 c21o16p56 (by decide +kernel) (by decide) (by decide)
private lemma c21o16p58 : ((9610948270082 * 2^160744500)%11464498670625, (Nat.digits 2 ((9610948270082 * 2^160744500)/11464498670625)).count 1 % 2) = (9610948270082,0) :=
  extend 160744500 1530900 9610948270082 0 0 c21o16p57 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p0 : ((23308709338883 * 2^0)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^0)/64965492466875)).count 1 % 2) = (23308709338883,0) :=
  start 64965492466875 23308709338883 (by decide)
private lemma c21o17p1 : ((23308709338883 * 2^2371151)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^2371151)/64965492466875)).count 1 % 2) = (58611526678234,0) :=
  extend 2371151 2371151 58611526678234 0 0 c21o17p0 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p2 : ((23308709338883 * 2^4412351)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^4412351)/64965492466875)).count 1 % 2) = (44380990233109,1) :=
  extend 4412351 2041200 44380990233109 1 1 c21o17p1 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p3 : ((23308709338883 * 2^5103000)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^5103000)/64965492466875)).count 1 % 2) = (17121519580133,0) :=
  extend 5103000 690649 17121519580133 1 0 c21o17p2 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p4 : ((23308709338883 * 2^8164800)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^8164800)/64965492466875)).count 1 % 2) = (39395402711633,1) :=
  extend 8164800 3061800 39395402711633 1 1 c21o17p3 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p5 : ((23308709338883 * 2^9185400)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^9185400)/64965492466875)).count 1 % 2) = (25164866266508,0) :=
  extend 9185400 1020600 25164866266508 1 0 c21o17p4 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p6 : ((23308709338883 * 2^9515351)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^9515351)/64965492466875)).count 1 % 2) = (41287395353734,0) :=
  extend 9515351 329951 41287395353734 0 0 c21o17p5 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p7 : ((23308709338883 * 2^10206000)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^10206000)/64965492466875)).count 1 % 2) = (10934329821383,0) :=
  extend 10206000 690649 10934329821383 0 0 c21o17p6 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p8 : ((23308709338883 * 2^15309000)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^15309000)/64965492466875)).count 1 % 2) = (4747140062633,0) :=
  extend 15309000 5103000 4747140062633 0 0 c21o17p7 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p9 : ((23308709338883 * 2^16777216)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^16777216)/64965492466875)).count 1 % 2) = (60388670687288,1) :=
  extend 16777216 1468216 60388670687288 1 1 c21o17p8 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p10 : ((23308709338883 * 2^18700751)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^18700751)/64965492466875)).count 1 % 2) = (9732727584109,0) :=
  extend 18700751 1923535 9732727584109 1 0 c21o17p9 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p11 : ((23308709338883 * 2^22783151)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^22783151)/64965492466875)).count 1 % 2) = (46237147160734,1) :=
  extend 22783151 4082400 46237147160734 1 1 c21o17p10 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p12 : ((23308709338883 * 2^24494400)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^24494400)/64965492466875)).count 1 % 2) = (6603296990258,0) :=
  extend 24494400 1711249 6603296990258 1 0 c21o17p11 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p13 : ((23308709338883 * 2^27886151)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^27886151)/64965492466875)).count 1 % 2) = (43143552281359,1) :=
  extend 27886151 3391751 43143552281359 1 1 c21o17p12 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p14 : ((23308709338883 * 2^28906751)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^28906751)/64965492466875)).count 1 % 2) = (3545537825359,0) :=
  extend 28906751 1020600 3545537825359 1 0 c21o17p13 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p15 : ((23308709338883 * 2^29597400)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^29597400)/64965492466875)).count 1 % 2) = (416107231508,0) :=
  extend 29597400 690649 416107231508 0 0 c21o17p14 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p16 : ((23308709338883 * 2^33554432)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^33554432)/64965492466875)).count 1 % 2) = (35402996817368,0) :=
  extend 33554432 3957032 35402996817368 0 0 c21o17p15 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p17 : ((23308709338883 * 2^33679800)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^33679800)/64965492466875)).count 1 % 2) = (8459453917883,0) :=
  extend 33679800 125368 8459453917883 0 0 c21o17p16 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p18 : ((23308709338883 * 2^34700400)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^34700400)/64965492466875)).count 1 % 2) = (59194409939633,0) :=
  extend 34700400 1020600 59194409939633 0 0 c21o17p17 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p19 : ((23308709338883 * 2^35721000)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^35721000)/64965492466875)).count 1 % 2) = (44963873494508,1) :=
  extend 35721000 1020600 44963873494508 1 1 c21o17p18 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p20 : ((23308709338883 * 2^38092151)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^38092151)/64965492466875)).count 1 % 2) = (36956362522609,1) :=
  extend 38092151 2371151 36956362522609 0 1 c21o17p19 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p21 : ((23308709338883 * 2^39112751)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^39112751)/64965492466875)).count 1 % 2) = (62323840533484,1) :=
  extend 39112751 1020600 62323840533484 0 1 c21o17p20 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p22 : ((23308709338883 * 2^39803400)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^39803400)/64965492466875)).count 1 % 2) = (53007220180883,1) :=
  extend 39803400 690649 53007220180883 0 1 c21o17p21 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p23 : ((23308709338883 * 2^40824000)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^40824000)/64965492466875)).count 1 % 2) = (38776683735758,1) :=
  extend 40824000 1020600 38776683735758 0 1 c21o17p22 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p24 : ((23308709338883 * 2^43885800)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^43885800)/64965492466875)).count 1 % 2) = (61050566867258,1) :=
  extend 43885800 3061800 61050566867258 0 1 c21o17p23 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p25 : ((23308709338883 * 2^44215751)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^44215751)/64965492466875)).count 1 % 2) = (59230245654109,1) :=
  extend 44215751 329951 59230245654109 0 1 c21o17p24 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p26 : ((23308709338883 * 2^45927000)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^45927000)/64965492466875)).count 1 % 2) = (32589493977008,0) :=
  extend 45927000 1711249 32589493977008 1 0 c21o17p25 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p27 : ((23308709338883 * 2^48298151)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^48298151)/64965492466875)).count 1 % 2) = (30769172763859,0) :=
  extend 48298151 2371151 30769172763859 0 0 c21o17p26 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p28 : ((23308709338883 * 2^49318751)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^49318751)/64965492466875)).count 1 % 2) = (56136650774734,1) :=
  extend 49318751 1020600 56136650774734 1 1 c21o17p27 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p29 : ((23308709338883 * 2^50009400)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^50009400)/64965492466875)).count 1 % 2) = (40632840663383,0) :=
  extend 50009400 690649 40632840663383 1 0 c21o17p28 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p30 : ((23308709338883 * 2^50331648)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^50331648)/64965492466875)).count 1 % 2) = (13533593876498,1) :=
  extend 50331648 322248 13533593876498 1 1 c21o17p29 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p31 : ((23308709338883 * 2^53401151)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^53401151)/64965492466875)).count 1 % 2) = (27675577884484,1) :=
  extend 53401151 3069503 27675577884484 0 1 c21o17p30 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p32 : ((23308709338883 * 2^60215400)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^60215400)/64965492466875)).count 1 % 2) = (28258461145883,0) :=
  extend 60215400 6814249 28258461145883 1 0 c21o17p31 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p33 : ((23308709338883 * 2^60545351)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^60545351)/64965492466875)).count 1 % 2) = (10351446559984,0) :=
  extend 60545351 329951 10351446559984 0 0 c21o17p32 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p34 : ((23308709338883 * 2^65318400)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^65318400)/64965492466875)).count 1 % 2) = (22071271387133,0) :=
  extend 65318400 4773049 22071271387133 0 0 c21o17p33 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p35 : ((23308709338883 * 2^66339000)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^66339000)/64965492466875)).count 1 % 2) = (7840734942008,0) :=
  extend 66339000 1020600 7840734942008 0 0 c21o17p34 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p36 : ((23308709338883 * 2^67108864)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^67108864)/64965492466875)).count 1 % 2) = (6023000798303,0) :=
  extend 67108864 769864 6023000798303 0 0 c21o17p35 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p37 : ((23308709338883 * 2^74833751)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^74833751)/64965492466875)).count 1 % 2) = (40668676377859,1) :=
  extend 74833751 7724887 40668676377859 1 1 c21o17p36 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p38 : ((23308709338883 * 2^79936751)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^79936751)/64965492466875)).count 1 % 2) = (37575081498484,1) :=
  extend 79936751 5103000 37575081498484 0 1 c21o17p37 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p39 : ((23308709338883 * 2^80627400)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^80627400)/64965492466875)).count 1 % 2) = (3509702110883,0) :=
  extend 80627400 690649 3509702110883 1 0 c21o17p38 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p40 : ((23308709338883 * 2^80957351)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^80957351)/64965492466875)).count 1 % 2) = (62942559509359,1) :=
  extend 80957351 329951 62942559509359 1 1 c21o17p39 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p41 : ((23308709338883 * 2^83886080)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^83886080)/64965492466875)).count 1 % 2) = (7486224189533,0) :=
  extend 83886080 2928729 7486224189533 1 0 c21o17p40 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p42 : ((23308709338883 * 2^85039751)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^85039751)/64965492466875)).count 1 % 2) = (34481486619109,1) :=
  extend 85039751 1153671 34481486619109 1 1 c21o17p41 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p43 : ((23308709338883 * 2^86751000)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^86751000)/64965492466875)).count 1 % 2) = (48057468373883,0) :=
  extend 86751000 1711249 48057468373883 1 0 c21o17p42 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p44 : ((23308709338883 * 2^89122151)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^89122151)/64965492466875)).count 1 % 2) = (6020413728859,1) :=
  extend 89122151 2371151 6020413728859 1 1 c21o17p43 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p45 : ((23308709338883 * 2^89812800)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^89812800)/64965492466875)).count 1 % 2) = (5365859038508,0) :=
  extend 89812800 690649 5365859038508 1 0 c21o17p44 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p46 : ((23308709338883 * 2^94225151)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^94225151)/64965492466875)).count 1 % 2) = (2926818849484,1) :=
  extend 94225151 4412351 2926818849484 1 1 c21o17p45 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p47 : ((23308709338883 * 2^94915800)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^94915800)/64965492466875)).count 1 % 2) = (64144161746633,1) :=
  extend 94915800 690649 64144161746633 0 1 c21o17p46 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p48 : ((23308709338883 * 2^96266351)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^96266351)/64965492466875)).count 1 % 2) = (53661774871234,0) :=
  extend 96266351 1350551 53661774871234 1 0 c21o17p47 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p49 : ((23308709338883 * 2^99328151)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^99328151)/64965492466875)).count 1 % 2) = (64798716436984,1) :=
  extend 99328151 3061800 64798716436984 1 1 c21o17p48 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p50 : ((23308709338883 * 2^100663296)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^100663296)/64965492466875)).count 1 % 2) = (27848542407563,1) :=
  extend 100663296 1335145 27848542407563 0 1 c21o17p49 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p51 : ((23308709338883 * 2^101369351)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^101369351)/64965492466875)).count 1 % 2) = (50568179991859,1) :=
  extend 101369351 706055 50568179991859 0 1 c21o17p50 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p52 : ((23308709338883 * 2^102060000)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^102060000)/64965492466875)).count 1 % 2) = (29495899097633,1) :=
  extend 102060000 690649 29495899097633 0 1 c21o17p51 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p53 : ((23308709338883 * 2^105121800)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^105121800)/64965492466875)).count 1 % 2) = (51769782229133,0) :=
  extend 105121800 3061800 51769782229133 1 0 c21o17p52 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p54 : ((23308709338883 * 2^105451751)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^105451751)/64965492466875)).count 1 % 2) = (22107107101609,0) :=
  extend 105451751 329951 22107107101609 0 0 c21o17p53 (by decide +kernel) (by decide) (by decide)
private lemma c21o17p55 : ((23308709338883 * 2^107163000)%64965492466875, (Nat.digits 2 ((23308709338883 * 2^107163000)/64965492466875)).count 1 % 2) = (23308709338883,0) :=
  extend 107163000 1711249 23308709338883 0 0 c21o17p54 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p0 : ((1 * 2^0)%194896477400625, (Nat.digits 2 ((1 * 2^0)/194896477400625)).count 1 % 2) = (1,0) :=
  start 194896477400625 1 (by decide)
private lemma c21o18p1 : ((1 * 2^16777216)%194896477400625, (Nat.digits 2 ((1 * 2^16777216)/194896477400625)).count 1 % 2) = (37595366749411,0) :=
  extend 16777216 16777216 37595366749411 0 0 c21o18p0 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p2 : ((1 * 2^21762551)%194896477400625, (Nat.digits 2 ((1 * 2^21762551)/194896477400625)).count 1 % 2) = (129783747920873,1) :=
  extend 21762551 4985335 129783747920873 1 1 c21o18p1 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p3 : ((1 * 2^24824351)%194896477400625, (Nat.digits 2 ((1 * 2^24824351)/194896477400625)).count 1 % 2) = (3565076842373,0) :=
  extend 24824351 3061800 3565076842373 1 0 c21o18p2 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p4 : ((1 * 2^33554432)%194896477400625, (Nat.digits 2 ((1 * 2^33554432)/194896477400625)).count 1 % 2) = (66168956280046,0) :=
  extend 33554432 8730081 66168956280046 0 0 c21o18p3 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p5 : ((1 * 2^50331648)%194896477400625, (Nat.digits 2 ((1 * 2^50331648)/194896477400625)).count 1 % 2) = (141409876911031,1) :=
  extend 50331648 16777216 141409876911031 1 1 c21o18p4 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p6 : ((1 * 2^52380551)%194896477400625, (Nat.digits 2 ((1 * 2^52380551)/194896477400625)).count 1 % 2) = (36975901539623,0) :=
  extend 52380551 2048903 36975901539623 1 0 c21o18p5 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p7 : ((1 * 2^67108864)%194896477400625, (Nat.digits 2 ((1 * 2^67108864)/194896477400625)).count 1 % 2) = (41508449707741,0) :=
  extend 67108864 14728313 41508449707741 0 0 c21o18p6 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p8 : ((1 * 2^73813151)%194896477400625, (Nat.digits 2 ((1 * 2^73813151)/194896477400625)).count 1 % 2) = (127927590993248,0) :=
  extend 73813151 6704287 127927590993248 0 0 c21o18p7 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p9 : ((1 * 2^82998551)%194896477400625, (Nat.digits 2 ((1 * 2^82998551)/194896477400625)).count 1 % 2) = (139064532558998,1) :=
  extend 82998551 9185400 139064532558998 1 1 c21o18p8 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p10 : ((1 * 2^83886080)%194896477400625, (Nat.digits 2 ((1 * 2^83886080)/194896477400625)).count 1 % 2) = (146867530081801,1) :=
  extend 83886080 887529 146867530081801 0 1 c21o18p9 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p11 : ((1 * 2^100663296)%194896477400625, (Nat.digits 2 ((1 * 2^100663296)/194896477400625)).count 1 % 2) = (78660889983586,0) :=
  extend 100663296 16777216 78660889983586 1 0 c21o18p10 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p12 : ((1 * 2^104431151)%194896477400625, (Nat.digits 2 ((1 * 2^104431151)/194896477400625)).count 1 % 2) = (35119744611998,0) :=
  extend 104431151 3767855 35119744611998 0 0 c21o18p11 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p13 : ((1 * 2^116678351)%194896477400625, (Nat.digits 2 ((1 * 2^116678351)/194896477400625)).count 1 % 2) = (114934492499873,0) :=
  extend 116678351 12247200 114934492499873 0 0 c21o18p12 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p14 : ((1 * 2^117440512)%194896477400625, (Nat.digits 2 ((1 * 2^117440512)/194896477400625)).count 1 % 2) = (73103346384721,1) :=
  extend 117440512 762161 73103346384721 1 1 c21o18p13 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p15 : ((1 * 2^134217728)%194896477400625, (Nat.digits 2 ((1 * 2^134217728)/194896477400625)).count 1 % 2) = (6880766092456,1) :=
  extend 134217728 16777216 6880766092456 0 1 c21o18p14 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p16 : ((1 * 2^135049151)%194896477400625, (Nat.digits 2 ((1 * 2^135049151)/194896477400625)).count 1 % 2) = (137208375631373,0) :=
  extend 135049151 831423 137208375631373 1 0 c21o18p15 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p17 : ((1 * 2^150994944)%194896477400625, (Nat.digits 2 ((1 * 2^150994944)/194896477400625)).count 1 % 2) = (33955055344666,1) :=
  extend 150994944 15945793 33955055344666 1 1 c21o18p16 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p18 : ((1 * 2^159543551)%194896477400625, (Nat.digits 2 ((1 * 2^159543551)/194896477400625)).count 1 % 2) = (101941394006498,0) :=
  extend 159543551 8548607 101941394006498 1 0 c21o18p17 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p19 : ((1 * 2^167772160)%194896477400625, (Nat.digits 2 ((1 * 2^167772160)/194896477400625)).count 1 % 2) = (194706865767976,0) :=
  extend 167772160 8228609 194706865767976 0 0 c21o18p18 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p20 : ((1 * 2^177914351)%194896477400625, (Nat.digits 2 ((1 * 2^177914351)/194896477400625)).count 1 % 2) = (124215277137998,0) :=
  extend 177914351 10142191 124215277137998 0 0 c21o18p19 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p21 : ((1 * 2^184549376)%194896477400625, (Nat.digits 2 ((1 * 2^184549376)/194896477400625)).count 1 % 2) = (28285887578386,0) :=
  extend 184549376 6635025 28285887578386 0 0 c21o18p20 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p22 : ((1 * 2^193223351)%194896477400625, (Nat.digits 2 ((1 * 2^193223351)/194896477400625)).count 1 % 2) = (77811353947373,1) :=
  extend 193223351 8673975 77811353947373 1 1 c21o18p21 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p23 : ((1 * 2^196285151)%194896477400625, (Nat.digits 2 ((1 * 2^196285151)/194896477400625)).count 1 % 2) = (146489160269498,0) :=
  extend 196285151 3061800 146489160269498 1 0 c21o18p22 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p24 : ((1 * 2^201326592)%194896477400625, (Nat.digits 2 ((1 * 2^201326592)/194896477400625)).count 1 % 2) = (139661722504396,1) :=
  extend 201326592 5041441 139661722504396 1 1 c21o18p23 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p25 : ((1 * 2^218103808)%194896477400625, (Nat.digits 2 ((1 * 2^218103808)/194896477400625)).count 1 % 2) = (63621717877006,0) :=
  extend 218103808 16777216 63621717877006 1 0 c21o18p24 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p26 : ((1 * 2^220779551)%194896477400625, (Nat.digits 2 ((1 * 2^220779551)/194896477400625)).count 1 % 2) = (111222178644623,1) :=
  extend 220779551 2675743 111222178644623 1 1 c21o18p25 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p27 : ((1 * 2^223841351)%194896477400625, (Nat.digits 2 ((1 * 2^223841351)/194896477400625)).count 1 % 2) = (179899984966748,0) :=
  extend 223841351 3061800 179899984966748 1 0 c21o18p26 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p28 : ((1 * 2^226903151)%194896477400625, (Nat.digits 2 ((1 * 2^226903151)/194896477400625)).count 1 % 2) = (53681313888248,0) :=
  extend 226903151 3061800 53681313888248 0 0 c21o18p27 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p29 : ((1 * 2^234881024)%194896477400625, (Nat.digits 2 ((1 * 2^234881024)/194896477400625)).count 1 % 2) = (38932973937841,0) :=
  extend 234881024 7977873 38932973937841 0 0 c21o18p28 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p30 : ((1 * 2^239150351)%194896477400625, (Nat.digits 2 ((1 * 2^239150351)/194896477400625)).count 1 % 2) = (133496061776123,1) :=
  extend 239150351 4269327 133496061776123 1 1 c21o18p29 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p31 : ((1 * 2^242212151)%194896477400625, (Nat.digits 2 ((1 * 2^242212151)/194896477400625)).count 1 % 2) = (7277390697623,0) :=
  extend 242212151 3061800 7277390697623 1 0 c21o18p30 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p32 : ((1 * 2^251658240)%194896477400625, (Nat.digits 2 ((1 * 2^251658240)/194896477400625)).count 1 % 2) = (77432709504151,1) :=
  extend 251658240 9446089 77432709504151 1 1 c21o18p31 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p33 : ((1 * 2^268435456)%194896477400625, (Nat.digits 2 ((1 * 2^268435456)/194896477400625)).count 1 % 2) = (43689198268186,0) :=
  extend 268435456 16777216 43689198268186 1 0 c21o18p32 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p34 : ((1 * 2^269768351)%194896477400625, (Nat.digits 2 ((1 * 2^269768351)/194896477400625)).count 1 % 2) = (40688215394873,0) :=
  extend 269768351 1332895 40688215394873 0 0 c21o18p33 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p35 : ((1 * 2^285077351)%194896477400625, (Nat.digits 2 ((1 * 2^285077351)/194896477400625)).count 1 % 2) = (189180769604873,1) :=
  extend 285077351 15309000 189180769604873 1 1 c21o18p34 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p36 : ((1 * 2^285212672)%194896477400625, (Nat.digits 2 ((1 * 2^285212672)/194896477400625)).count 1 % 2) = (12766752700321,0) :=
  extend 285212672 135321 12766752700321 1 0 c21o18p35 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p37 : ((1 * 2^288139151)%194896477400625, (Nat.digits 2 ((1 * 2^288139151)/194896477400625)).count 1 % 2) = (62962098526373,0) :=
  extend 288139151 2926479 62962098526373 0 0 c21o18p36 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p38 : ((1 * 2^297324551)%194896477400625, (Nat.digits 2 ((1 * 2^297324551)/194896477400625)).count 1 % 2) = (74099040092123,0) :=
  extend 297324551 9185400 74099040092123 0 0 c21o18p37 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p39 : ((1 * 2^301989888)%194896477400625, (Nat.digits 2 ((1 * 2^301989888)/194896477400625)).count 1 % 2) = (16316447725306,0) :=
  extend 301989888 4665337 16316447725306 0 0 c21o18p38 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p40 : ((1 * 2^303448151)%194896477400625, (Nat.digits 2 ((1 * 2^303448151)/194896477400625)).count 1 % 2) = (16558175335748,0) :=
  extend 303448151 1458263 16558175335748 0 0 c21o18p39 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p41 : ((1 * 2^315695351)%194896477400625, (Nat.digits 2 ((1 * 2^315695351)/194896477400625)).count 1 % 2) = (96372923223623,1) :=
  extend 315695351 12247200 96372923223623 1 1 c21o18p40 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p42 : ((1 * 2^318757151)%194896477400625, (Nat.digits 2 ((1 * 2^318757151)/194896477400625)).count 1 % 2) = (165050729545748,1) :=
  extend 318757151 3061800 165050729545748 0 1 c21o18p41 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p43 : ((1 * 2^318767104)%194896477400625, (Nat.digits 2 ((1 * 2^318767104)/194896477400625)).count 1 % 2) = (108646808019766,0) :=
  extend 318767104 9953 108646808019766 1 0 c21o18p42 (by decide +kernel) (by decide) (by decide)
private lemma c21o18p44 : ((1 * 2^321489000)%194896477400625, (Nat.digits 2 ((1 * 2^321489000)/194896477400625)).count 1 % 2) = (1,1) :=
  extend 321489000 2721896 1 1 1 c21o18p43 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p0 : ((161959541422592 * 2^0)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^0)/194896477400625)).count 1 % 2) = (161959541422592,0) :=
  start 194896477400625 161959541422592 (by decide)
private lemma c21o19p1 : ((161959541422592 * 2^6453551)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^6453551)/194896477400625)).count 1 % 2) = (102671233729066,1) :=
  extend 6453551 6453551 102671233729066 1 1 c21o19p0 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p2 : ((161959541422592 * 2^15638951)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^15638951)/194896477400625)).count 1 % 2) = (69260409031816,1) :=
  extend 15638951 9185400 69260409031816 0 1 c21o19p1 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p3 : ((161959541422592 * 2^16777216)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^16777216)/194896477400625)).count 1 % 2) = (58086781500812,0) :=
  extend 16777216 1138265 58086781500812 1 0 c21o19p2 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p4 : ((161959541422592 * 2^18370800)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^18370800)/194896477400625)).count 1 % 2) = (28316242633592,1) :=
  extend 18370800 1593584 28316242633592 1 1 c21o19p3 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p5 : ((161959541422592 * 2^21432600)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^21432600)/194896477400625)).count 1 % 2) = (135973344435842,1) :=
  extend 21432600 3061800 135973344435842 0 1 c21o19p4 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p6 : ((161959541422592 * 2^24494400)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^24494400)/194896477400625)).count 1 % 2) = (48733968837467,1) :=
  extend 24494400 3061800 48733968837467 0 1 c21o19p5 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p7 : ((161959541422592 * 2^30947951)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^30947951)/194896477400625)).count 1 % 2) = (143506686136816,1) :=
  extend 30947951 6453551 143506686136816 0 1 c21o19p6 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p8 : ((161959541422592 * 2^33554432)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^33554432)/194896477400625)).count 1 % 2) = (149297510730482,1) :=
  extend 33554432 2606481 149297510730482 0 1 c21o19p7 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p9 : ((161959541422592 * 2^36741600)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^36741600)/194896477400625)).count 1 % 2) = (89569421245217,1) :=
  extend 36741600 3187168 89569421245217 0 1 c21o19p8 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p10 : ((161959541422592 * 2^39803400)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^39803400)/194896477400625)).count 1 % 2) = (2330045646842,0) :=
  extend 39803400 3061800 2330045646842 1 0 c21o19p9 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p11 : ((161959541422592 * 2^46256951)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^46256951)/194896477400625)).count 1 % 2) = (22856485841191,1) :=
  extend 46256951 6453551 22856485841191 1 1 c21o19p10 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p12 : ((161959541422592 * 2^50331648)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^50331648)/194896477400625)).count 1 % 2) = (100422248262977,0) :=
  extend 50331648 4074697 100422248262977 1 0 c21o19p11 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p13 : ((161959541422592 * 2^52380551)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^52380551)/194896477400625)).count 1 % 2) = (130513587643441,1) :=
  extend 52380551 2048903 130513587643441 1 1 c21o19p12 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p14 : ((161959541422592 * 2^67108864)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^67108864)/194896477400625)).count 1 % 2) = (43612871990297,1) :=
  extend 67108864 14728313 43612871990297 0 1 c21o19p13 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p15 : ((161959541422592 * 2^67359600)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^67359600)/194896477400625)).count 1 % 2) = (191658052264592,0) :=
  extend 67359600 250736 191658052264592 1 0 c21o19p14 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p16 : ((161959541422592 * 2^67689551)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^67689551)/194896477400625)).count 1 % 2) = (9863387347816,1) :=
  extend 67689551 329951 9863387347816 1 1 c21o19p15 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p17 : ((161959541422592 * 2^70751351)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^70751351)/194896477400625)).count 1 % 2) = (63691938248941,0) :=
  extend 70751351 3061800 63691938248941 1 0 c21o19p16 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p18 : ((161959541422592 * 2^82668600)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^82668600)/194896477400625)).count 1 % 2) = (145254129073967,1) :=
  extend 82668600 11917249 145254129073967 1 1 c21o19p17 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p19 : ((161959541422592 * 2^82998551)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^82998551)/194896477400625)).count 1 % 2) = (84109664452816,0) :=
  extend 82998551 329951 84109664452816 1 0 c21o19p18 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p20 : ((161959541422592 * 2^83886080)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^83886080)/194896477400625)).count 1 % 2) = (71461898426942,0) :=
  extend 83886080 887529 71461898426942 0 0 c21o19p19 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p21 : ((161959541422592 * 2^85730400)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^85730400)/194896477400625)).count 1 % 2) = (58014753475592,1) :=
  extend 85730400 1844320 58014753475592 1 1 c21o19p20 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p22 : ((161959541422592 * 2^94915800)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^94915800)/194896477400625)).count 1 % 2) = (186089581481717,1) :=
  extend 94915800 9185400 186089581481717 0 1 c21o19p21 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p23 : ((161959541422592 * 2^100663296)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^100663296)/194896477400625)).count 1 % 2) = (127395604676162,0) :=
  extend 100663296 5747496 127395604676162 1 0 c21o19p22 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p24 : ((161959541422592 * 2^101039400)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^101039400)/194896477400625)).count 1 % 2) = (11610830284967,0) :=
  extend 101039400 376104 11610830284967 0 0 c21o19p23 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p25 : ((161959541422592 * 2^107492951)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^107492951)/194896477400625)).count 1 % 2) = (124945116860566,1) :=
  extend 107492951 6453551 124945116860566 1 1 c21o19p24 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p26 : ((161959541422592 * 2^113286600)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^113286600)/194896477400625)).count 1 % 2) = (52446282692717,1) :=
  extend 113286600 5793649 52446282692717 0 1 c21o19p25 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p27 : ((161959541422592 * 2^113616551)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^113616551)/194896477400625)).count 1 % 2) = (37705741262191,0) :=
  extend 113616551 329951 37705741262191 1 0 c21o19p26 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p28 : ((161959541422592 * 2^116348400)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^116348400)/194896477400625)).count 1 % 2) = (160103384494967,0) :=
  extend 116348400 2731849 160103384494967 0 0 c21o19p27 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p29 : ((161959541422592 * 2^116678351)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^116678351)/194896477400625)).count 1 % 2) = (91534292163316,1) :=
  extend 116678351 329951 91534292163316 1 1 c21o19p28 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p30 : ((161959541422592 * 2^117440512)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^117440512)/194896477400625)).count 1 % 2) = (54191280854957,1) :=
  extend 117440512 762161 54191280854957 0 1 c21o19p29 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p31 : ((161959541422592 * 2^134217728)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^134217728)/194896477400625)).count 1 % 2) = (19376595815327,0) :=
  extend 134217728 16777216 19376595815327 1 0 c21o19p30 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p32 : ((161959541422592 * 2^140842800)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^140842800)/194896477400625)).count 1 % 2) = (46877811909842,0) :=
  extend 140842800 6625072 46877811909842 0 0 c21o19p31 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p33 : ((161959541422592 * 2^143904600)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^143904600)/194896477400625)).count 1 % 2) = (154534913712092,0) :=
  extend 143904600 3061800 154534913712092 0 0 c21o19p32 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p34 : ((161959541422592 * 2^150994944)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^150994944)/194896477400625)).count 1 % 2) = (108189324898022,0) :=
  extend 150994944 7090344 108189324898022 0 0 c21o19p33 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p35 : ((161959541422592 * 2^153419951)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^153419951)/194896477400625)).count 1 % 2) = (152787470774941,0) :=
  extend 153419951 2425007 152787470774941 0 0 c21o19p34 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p36 : ((161959541422592 * 2^162605351)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^162605351)/194896477400625)).count 1 % 2) = (119376646077691,0) :=
  extend 162605351 9185400 119376646077691 0 0 c21o19p35 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p37 : ((161959541422592 * 2^167772160)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^167772160)/194896477400625)).count 1 % 2) = (8388920301917,0) :=
  extend 167772160 5166809 8388920301917 0 0 c21o19p36 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p38 : ((161959541422592 * 2^168728951)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^168728951)/194896477400625)).count 1 % 2) = (32137270479316,0) :=
  extend 168728951 956791 32137270479316 0 0 c21o19p37 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p39 : ((161959541422592 * 2^171460800)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^171460800)/194896477400625)).count 1 % 2) = (148966442929217,1) :=
  extend 171460800 2731849 148966442929217 1 1 c21o19p38 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p40 : ((161959541422592 * 2^184037951)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^184037951)/194896477400625)).count 1 % 2) = (106383547584316,1) :=
  extend 184037951 12577151 106383547584316 0 1 c21o19p39 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p41 : ((161959541422592 * 2^184549376)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^184549376)/194896477400625)).count 1 % 2) = (194887073961512,0) :=
  extend 184549376 511425 194887073961512 1 0 c21o19p40 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p42 : ((161959541422592 * 2^190161551)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^190161551)/194896477400625)).count 1 % 2) = (19144171985941,0) :=
  extend 190161551 5612175 19144171985941 0 0 c21o19p41 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p43 : ((161959541422592 * 2^192893400)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^192893400)/194896477400625)).count 1 % 2) = (122980245942467,0) :=
  extend 192893400 2731849 122980245942467 0 0 c21o19p42 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p44 : ((161959541422592 * 2^201326592)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^201326592)/194896477400625)).count 1 % 2) = (67884717078182,0) :=
  extend 201326592 8433192 67884717078182 0 0 c21o19p43 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p45 : ((161959541422592 * 2^202078800)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^202078800)/194896477400625)).count 1 % 2) = (56158596547967,0) :=
  extend 202078800 752208 56158596547967 0 0 c21o19p44 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p46 : ((161959541422592 * 2^218103808)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^218103808)/194896477400625)).count 1 % 2) = (89918946912677,1) :=
  extend 218103808 16025008 89918946912677 1 1 c21o19p45 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p47 : ((161959541422592 * 2^223511400)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^223511400)/194896477400625)).count 1 % 2) = (30172399561217,0) :=
  extend 223511400 5407592 30172399561217 1 0 c21o19p46 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p48 : ((161959541422592 * 2^223841351)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^223841351)/194896477400625)).count 1 % 2) = (26568799696441,0) :=
  extend 223841351 329951 26568799696441 0 0 c21o19p47 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p49 : ((161959541422592 * 2^234881024)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^234881024)/194896477400625)).count 1 % 2) = (74649837781997,1) :=
  extend 234881024 11039673 74649837781997 1 1 c21o19p48 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p50 : ((161959541422592 * 2^235758600)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^235758600)/194896477400625)).count 1 % 2) = (71007851968967,0) :=
  extend 235758600 877576 71007851968967 1 0 c21o19p49 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p51 : ((161959541422592 * 2^239150351)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^239150351)/194896477400625)).count 1 % 2) = (100815076801441,1) :=
  extend 239150351 3391751 100815076801441 1 1 c21o19p50 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p52 : ((161959541422592 * 2^245273951)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^245273951)/194896477400625)).count 1 % 2) = (13575701203066,0) :=
  extend 245273951 6123600 13575701203066 1 0 c21o19p51 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p53 : ((161959541422592 * 2^251397551)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^251397551)/194896477400625)).count 1 % 2) = (121232803005316,0) :=
  extend 251397551 6123600 121232803005316 0 0 c21o19p52 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p54 : ((161959541422592 * 2^251658240)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^251658240)/194896477400625)).count 1 % 2) = (117665679860642,1) :=
  extend 251658240 260689 117665679860642 1 1 c21o19p53 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p55 : ((161959541422592 * 2^254129400)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^254129400)/194896477400625)).count 1 % 2) = (132261030580592,1) :=
  extend 254129400 2471160 132261030580592 0 1 c21o19p54 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p56 : ((161959541422592 * 2^266706551)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^266706551)/194896477400625)).count 1 % 2) = (582602709691,0) :=
  extend 266706551 12577151 582602709691 1 0 c21o19p55 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p57 : ((161959541422592 * 2^268435456)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^268435456)/194896477400625)).count 1 % 2) = (115392858879362,1) :=
  extend 268435456 1728905 115392858879362 1 1 c21o19p56 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p58 : ((161959541422592 * 2^275891951)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^275891951)/194896477400625)).count 1 % 2) = (162068255413066,0) :=
  extend 275891951 7456495 162068255413066 1 0 c21o19p57 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p59 : ((161959541422592 * 2^278623800)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^278623800)/194896477400625)).count 1 % 2) = (19035457995467,0) :=
  extend 278623800 2731849 19035457995467 0 0 c21o19p58 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p60 : ((161959541422592 * 2^282015551)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^282015551)/194896477400625)).count 1 % 2) = (74828879814691,1) :=
  extend 282015551 3391751 74828879814691 1 1 c21o19p59 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p61 : ((161959541422592 * 2^285077351)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^285077351)/194896477400625)).count 1 % 2) = (128657430715816,0) :=
  extend 285077351 3061800 128657430715816 1 0 c21o19p60 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p62 : ((161959541422592 * 2^285212672)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^285212672)/194896477400625)).count 1 % 2) = (64421186372657,0) :=
  extend 285212672 135321 64421186372657 0 0 c21o19p61 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p63 : ((161959541422592 * 2^296994600)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^296994600)/194896477400625)).count 1 % 2) = (80288636607092,1) :=
  extend 296994600 11781928 80288636607092 1 1 c21o19p62 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p64 : ((161959541422592 * 2^301989888)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^301989888)/194896477400625)).count 1 % 2) = (69688342735652,1) :=
  extend 301989888 4995288 69688342735652 0 1 c21o19p63 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p65 : ((161959541422592 * 2^312303600)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^312303600)/194896477400625)).count 1 % 2) = (33884713416467,1) :=
  extend 312303600 10313712 33884713416467 0 1 c21o19p64 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p66 : ((161959541422592 * 2^315365400)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^315365400)/194896477400625)).count 1 % 2) = (141541815218717,0) :=
  extend 315365400 3061800 141541815218717 1 0 c21o19p65 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p67 : ((161959541422592 * 2^318767104)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^318767104)/194896477400625)).count 1 % 2) = (109684737900347,1) :=
  extend 318767104 3401704 109684737900347 1 1 c21o19p66 (by decide +kernel) (by decide) (by decide)
private lemma c21o19p68 : ((161959541422592 * 2^321489000)%194896477400625, (Nat.digits 2 ((161959541422592 * 2^321489000)/194896477400625)).count 1 % 2) = (161959541422592,0) :=
  extend 321489000 2721896 161959541422592 1 0 c21o19p67 (by decide +kernel) (by decide) (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_3 (x : ℕ) (hx : x=2^21762551) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 46877811909842 1 0 a0
    (arc 194896477400625 1 21762551 0 129783747920873 1 c21o18p44 c21o18p0 c21o18p2 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 46877811909842 false 20614 16097577115523 0 0 a1
    (arc 194896477400625 46877811909842 21762551 0 119376646077691 0 c21o19p68 c21o19p32 c21o19p36 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 16097577115524 true 1237940039285380274897867374 201526238523 1 0 a2
    (arc 194896477400625 16097577115524 21762551 1 133142970699327 1 c21o17p55 c21o17p45 c21o17p2 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 201526238523 false 53327945 177364773101141 1 0 a3
    (arc 194896477400625 201526238523 21762551 1 18456399008079 1 c21o13p52 c21o13p43 c21o13p7 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 177364773101142 true 1237940039285380273226843404 93377981551689 0 1 a4
    (arc 194896477400625 177364773101142 21762551 1 101732701473216 1 c21o8p49 c21o8p5 c21o8p14 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 93377981551689 false 40171771629 82113945779457 1 0 a5
    (arc 194896477400625 93377981551689 21762551 1 6808071645747 0 c21o11p50 c21o11p11 c21o11p20 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 82113945779458 true 1237940039285379518787939724 148902411654191 0 1 a6
    (arc 194896477400625 82113945779458 21762551 1 7434565721834 1 c21o15p40 c21o15p35 c21o15p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 148902411654191 false 11310276995380 73485011588312 0 0 a7
    (arc 194896477400625 148902411654191 21762551 0 51844558923118 1 c21o10p40 c21o10p7 c21o10p15 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 73485011588313 true 1237940039285244689716224694 142036940094621 1 0 a8
    (arc 194896477400625 73485011588313 21762551 1 152130096432249 1 c21o9p31 c21o9p21 c21o9p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 142036940094621 false 1307535010540394 69354122477561 1 0 a9
    (arc 194896477400625 142036940094621 21762551 0 16575485774133 1 c21o4p30 c21o4p0 c21o4p14 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 69354122477562 true 1237940039275237975033612774 97149869811774 1 0 a10
    (arc 194896477400625 69354122477562 21762551 1 41726953353501 1 c21o6p49 c21o6p35 c21o6p47 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 97149869811774 false 63030812099294895 7468938670893 1 1 a11
    (arc 194896477400625 97149869811774 21762551 4 38984350012452 0 c21o5p49 c21o5p33 c21o5p11 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 7468938670894 true 1237940038974046631737733584 126418454788973 0 0 a12
    (arc 194896477400625 7468938670894 21762551 0 59933368242962 1 c21o16p58 c21o16p24 c21o16p31 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 126418454788973 false 1206647803780373359 81513868473080 0 1 a13
    (arc 194896477400625 126418454788973 21762551 0 125170266954679 1 c21o14p48 c21o14p21 c21o14p29 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 81513868473081 true 1237940035685400756951517024 171353788992387 1 1 a14
    (arc 194896477400625 81513868473081 21762551 2 95046714203463 1 c21o7p32 c21o7p25 c21o7p2 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 171353788992387 false 8037811822645051775 166325439854024 1 1 a15
    (arc 194896477400625 171353788992387 21762551 1 190100358002601 1 c21o12p23 c21o12p18 c21o12p22 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 166325439854025 true 1237940026414449029748135424 36794186303625 0 1 a16
    (arc 194896477400625 166325439854025 21762551 1234 125086111203825 0 c21o2p14 c21o2p10 c21o2p5 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 36794186303625 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 36794186303625 21762551 137 156585065375250 0 c21o3p8 c21o3p5 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 21762551 8635 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 21762551 3627091 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 21762551 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_8 (x : ℕ) (hx : x=2^52380551) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 148966442929217 0 0 a0
    (arc 194896477400625 1 52380551 0 36975901539623 0 c21o18p44 c21o18p0 c21o18p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 148966442929217 false 20614 118186208134898 0 1 a1
    (arc 194896477400625 148966442929217 52380551 0 26568799696441 1 c21o19p68 c21o19p39 c21o19p48 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 118186208134899 true 1237940039285380274897867374 93009372619773 1 1 a2
    (arc 194896477400625 118186208134899 52380551 0 31054339679952 1 c21o17p55 c21o17p4 c21o17p33 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 93009372619773 false 53327945 1029864976766 0 0 a3
    (arc 194896477400625 93009372619773 52380551 1 37017968284329 1 c21o13p52 c21o13p45 c21o13p44 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 1029864976767 true 1237940039285380273226843404 186185827932939 1 0 a4
    (arc 194896477400625 1029864976767 52380551 3 194540547854466 1 c21o8p49 c21o8p12 c21o8p10 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 186185827932939 false 40171771629 72833161141332 0 1 a5
    (arc 194896477400625 186185827932939 52380551 3 192423764408247 1 c21o11p50 c21o11p22 c21o11p18 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 72833161141333 true 1237940039285379518787939724 37532995996691 1 0 a6
    (arc 194896477400625 72833161141333 52380551 0 90961627464959 0 c21o15p40 c21o15p0 c21o15p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 37532995996691 false 11310276995380 110608150140812 1 1 a7
    (arc 194896477400625 37532995996691 52380551 0 88967697475618 0 c21o10p40 c21o10p22 c21o10p34 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 110608150140813 true 1237940039285244689716224694 77071447627746 0 1 a8
    (arc 194896477400625 110608150140813 52380551 1 87164603965374 0 c21o9p31 c21o9p16 c21o9p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 77071447627746 false 1307535010540394 190004322773186 1 1 a9
    (arc 194896477400625 77071447627746 52380551 1 137225686069758 1 c21o4p30 c21o4p12 c21o4p8 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 190004322773187 true 1237940039275237975033612774 87869085173649 0 0 a10
    (arc 194896477400625 190004322773187 52380551 3 32446168715376 1 c21o6p49 c21o6p6 c21o6p2 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 87869085173649 false 63030812099294895 16749723309018 0 1 a11
    (arc 194896477400625 87869085173649 52380551 9 48265134650577 1 c21o5p49 c21o5p30 c21o5p18 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 16749723309019 true 1237940038974046631737733584 135699239427098 1 1 a12
    (arc 194896477400625 16749723309019 52380551 0 69214152881087 1 c21o16p58 c21o16p34 c21o16p52 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 135699239427098 false 1206647803780373359 137198576301830 0 0 a13
    (arc 194896477400625 135699239427098 52380551 1 180854974783429 1 c21o14p48 c21o14p41 c21o14p9 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 137198576301831 true 1237940035685400756951517024 143511435078012 1 1 a14
    (arc 194896477400625 137198576301831 52380551 3 67204360289088 0 c21o7p32 c21o7p30 c21o7p28 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 143511435078012 false 8037811822645051775 27113670282149 0 1 a15
    (arc 194896477400625 143511435078012 52380551 3 50888588430726 0 c21o12p23 c21o12p14 c21o12p12 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 27113670282150 true 1237940026414449029748135424 148163601961125 0 1 a16
    (arc 194896477400625 27113670282150 52380551 2969 41559049460700 0 c21o2p14 c21o2p4 c21o2p9 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 148163601961125 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 148163601961125 52380551 330 156585065375250 0 c21o3p8 c21o3p7 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 52380551 20785 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 52380551 8730091 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 52380551 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_13 (x : ℕ) (hx : x=2^82998551) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 56158596547967 0 1 a0
    (arc 194896477400625 1 82998551 0 139064532558998 1 c21o18p44 c21o18p0 c21o18p9 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 56158596547967 false 20614 25378361753648 0 1 a1
    (arc 194896477400625 56158596547967 82998551 0 128657430715816 0 c21o19p68 c21o19p45 c21o19p61 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 25378361753649 true 1237940039285380274897867374 185817219001023 1 0 a2
    (arc 194896477400625 25378361753649 82998551 1 123862186061202 0 c21o17p55 c21o17p17 c21o17p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 185817219001023 false 53327945 19591434253016 1 0 a3
    (arc 194896477400625 185817219001023 82998551 2 55579537560579 1 c21o13p52 c21o13p48 c21o13p19 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 19591434253017 true 1237940039285380273226843404 84097196913564 0 0 a4
    (arc 194896477400625 19591434253017 82998551 5 92451916835091 0 c21o8p49 c21o8p24 c21o8p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 84097196913564 false 40171771629 63552376503207 1 1 a5
    (arc 194896477400625 84097196913564 82998551 5 183142979770122 0 c21o11p50 c21o11p36 c21o11p15 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 63552376503208 true 1237940039285379518787939724 121060057739816 1 0 a6
    (arc 194896477400625 63552376503208 82998551 0 174488689208084 0 c21o15p40 c21o15p4 c21o15p24 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 121060057739816 false 11310276995380 147731288693312 0 0 a7
    (arc 194896477400625 121060057739816 82998551 1 126090836028118 0 c21o10p40 c21o10p32 c21o10p11 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 147731288693313 true 1237940039285244689716224694 12105955160871 1 0 a8
    (arc 194896477400625 147731288693313 82998551 1 22199111498499 1 c21o9p31 c21o9p8 c21o9p24 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 12105955160871 false 1307535010540394 115758045668186 1 1 a9
    (arc 194896477400625 12105955160871 82998551 2 62979408964758 0 c21o4p30 c21o4p21 c21o4p5 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 115758045668187 true 1237940039275237975033612774 78588300535524 1 1 a10
    (arc 194896477400625 115758045668187 82998551 5 23165384077251 1 c21o6p49 c21o6p22 c21o6p7 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 78588300535524 false 63030812099294895 26030507947143 1 0 a11
    (arc 194896477400625 78588300535524 82998551 14 57545919288702 0 c21o5p49 c21o5p27 c21o5p23 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 26030507947144 true 1237940038974046631737733584 144980024065223 1 0 a12
    (arc 194896477400625 26030507947144 82998551 1 78494937519212 1 c21o16p58 c21o16p47 c21o16p21 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 144980024065223 false 1206647803780373359 192883284130580 1 0 a13
    (arc 194896477400625 144980024065223 82998551 0 41643205211554 1 c21o14p48 c21o14p13 c21o14p37 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 192883284130581 true 1237940035685400756951517024 115669081163637 1 0 a14
    (arc 194896477400625 192883284130581 82998551 4 39362006374713 1 c21o7p32 c21o7p4 c21o7p23 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 115669081163637 false 8037811822645051775 82798378110899 0 0 a15
    (arc 194896477400625 115669081163637 82998551 5 106573296259476 0 c21o12p23 c21o12p11 c21o12p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 82798378110900 true 1237940026414449029748135424 64636540218000 1 1 a16
    (arc 194896477400625 82798378110900 82998551 4705 152928465118200 0 c21o2p14 c21o2p12 c21o2p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 64636540218000 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 64636540218000 82998551 522 156585065375250 0 c21o3p8 c21o3p0 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 82998551 32935 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 82998551 13833091 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 82998551 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_31 (x : ℕ) (hx : x=2^193223351) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 33884713416467 1 0 a0
    (arc 194896477400625 1 193223351 0 77811353947373 1 c21o18p44 c21o18p0 c21o18p22 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 33884713416467 false 20614 159021660542648 1 1 a1
    (arc 194896477400625 33884713416467 193223351 1 106383547584316 0 c21o19p68 c21o19p65 c21o19p40 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 159021660542649 true 1237940039285380274897867374 169111806652398 1 1 a2
    (arc 194896477400625 159021660542649 193223351 2 29198182752327 1 c21o17p55 c21o17p22 c21o17p10 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 169111806652398 false 53327945 86413083647516 1 1 a3
    (arc 194896477400625 169111806652398 193223351 3 44442595994829 1 c21o13p52 c21o13p1 c21o13p33 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 86413083647517 true 1237940039285380273226843404 145350375525189 0 1 a4
    (arc 194896477400625 86413083647517 193223351 11 114725799966591 0 c21o8p49 c21o8p48 c21o8p38 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 145350375525189 false 40171771629 69120847286082 0 1 a5
    (arc 194896477400625 145350375525189 193223351 11 149732155072872 0 c21o11p50 c21o11p16 c21o11p8 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 69120847286083 true 1237940039285379518787939724 148902411654191 0 0 a6
    (arc 194896477400625 69120847286083 193223351 2 7434565721834 1 c21o15p40 c21o15p32 c21o15p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 148902411654191 false 11310276995380 125457405561812 1 1 a7
    (arc 194896477400625 148902411654191 193223351 1 64837657416493 0 c21o10p40 c21o10p7 c21o10p17 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 125457405561813 true 1237940039285244689716224694 12105955160871 1 0 a8
    (arc 194896477400625 125457405561813 193223351 3 22199111498499 0 c21o9p31 c21o9p5 c21o9p24 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 12105955160871 false 1307535010540394 121326516451061 1 1 a9
    (arc 194896477400625 12105955160871 193223351 4 29568584267508 0 c21o4p30 c21o4p21 c21o4p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 121326516451062 true 1237940039275237975033612774 45177475838274 0 1 a10
    (arc 194896477400625 121326516451062 193223351 11 28733854860126 0 c21o6p49 c21o6p32 c21o6p20 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 45177475838274 false 63030812099294895 176379219084768 0 0 a11
    (arc 194896477400625 45177475838274 193223351 32 129936039466077 1 c21o5p49 c21o5p29 c21o5p45 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 176379219084769 true 1237940038974046631737733584 22473666841973 1 0 a12
    (arc 194896477400625 176379219084769 193223351 1 33947171256212 1 c21o16p58 c21o16p27 c21o16p39 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 22473666841973 false 1206647803780373359 159472459433330 1 1 a13
    (arc 194896477400625 22473666841973 193223351 1 47211675994429 0 c21o14p48 c21o14p28 c21o14p39 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 159472459433331 true 1237940035685400756951517024 54415902552012 1 1 a14
    (arc 194896477400625 159472459433331 193223351 11 17088123243213 1 c21o7p32 c21o7p19 c21o7p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 54415902552012 false 8037811822645051775 166325439854024 1 1 a15
    (arc 194896477400625 54415902552012 193223351 10 190100358002601 1 c21o12p23 c21o12p3 c21o12p22 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 166325439854025 true 1237940026414449029748135424 36794186303625 0 1 a16
    (arc 194896477400625 166325439854025 193223351 10954 125086111203825 0 c21o2p14 c21o2p10 c21o2p5 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 36794186303625 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 36794186303625 193223351 1217 156585065375250 0 c21o3p8 c21o3p5 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 193223351 76675 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 193223351 32203891 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 193223351 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_36 (x : ℕ) (hx : x=2^223841351) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 135973344435842 1 1 a0
    (arc 194896477400625 1 223841351 0 179899984966748 0 c21o18p44 c21o18p0 c21o18p27 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 135973344435842 false 20614 66213814161398 0 0 a1
    (arc 194896477400625 135973344435842 223841351 0 13575701203066 1 c21o19p68 c21o19p5 c21o19p52 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 66213814161399 true 1237940039285380274897867374 67023175633023 0 1 a2
    (arc 194896477400625 66213814161399 223841351 2 122006029133577 1 c21o17p55 c21o17p34 c21o17p37 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 67023175633023 false 53327945 104974652923766 1 1 a3
    (arc 194896477400625 67023175633023 223841351 4 63004165271079 1 c21o13p52 c21o13p4 c21o13p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 104974652923767 true 1237940039285380273226843404 43261744505814 1 1 a4
    (arc 194896477400625 104974652923767 223841351 12 12637168947216 1 c21o8p49 c21o8p8 c21o8p34 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 43261744505814 false 40171771629 59840062647957 1 1 a5
    (arc 194896477400625 43261744505814 223841351 13 140451370434747 1 c21o11p50 c21o11p28 c21o11p7 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 59840062647958 true 1237940039285379518787939724 37532995996691 1 1 a6
    (arc 194896477400625 59840062647958 223841351 2 90961627464959 1 c21o15p40 c21o15p36 c21o15p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 37532995996691 false 11310276995380 162580544114312 1 1 a7
    (arc 194896477400625 37532995996691 223841351 1 101960795968993 1 c21o10p40 c21o10p22 c21o10p38 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 162580544114313 true 1237940039285244689716224694 142036940094621 1 0 a8
    (arc 194896477400625 162580544114313 223841351 5 152130096432249 0 c21o9p31 c21o9p27 c21o9p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 142036940094621 false 1307535010540394 47080239346061 1 0 a9
    (arc 194896477400625 142036940094621 223841351 4 150218784563133 1 c21o4p30 c21o4p0 c21o4p4 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 47080239346062 true 1237940039275237975033612774 35896691200149 0 0 a10
    (arc 194896477400625 47080239346062 223841351 12 19453070222001 0 c21o6p49 c21o6p3 c21o6p26 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 35896691200149 false 63030812099294895 185660003722893 1 1 a11
    (arc 194896477400625 35896691200149 223841351 38 139216824104202 0 c21o5p49 c21o5p26 c21o5p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 185660003722894 true 1237940038974046631737733584 31754451480098 0 1 a12
    (arc 194896477400625 185660003722894 223841351 2 43227955894337 0 c21o16p58 c21o16p38 c21o16p4 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 31754451480098 false 1206647803780373359 20260689861455 0 1 a13
    (arc 194896477400625 31754451480098 223841351 1 102896383823179 0 c21o14p48 c21o14p0 c21o14p17 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 20260689861456 true 1237940035685400756951517024 26573548637637 1 1 a14
    (arc 194896477400625 20260689861456 223841351 13 184142246729463 1 c21o7p32 c21o7p24 c21o7p10 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 26573548637637 false 8037811822645051775 27113670282149 0 1 a15
    (arc 194896477400625 26573548637637 223841351 12 50888588430726 0 c21o12p23 c21o12p0 c21o12p12 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 27113670282150 true 1237940026414449029748135424 148163601961125 0 1 a16
    (arc 194896477400625 27113670282150 223841351 12689 41559049460700 0 c21o2p14 c21o2p4 c21o2p9 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 148163601961125 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 148163601961125 223841351 1410 156585065375250 0 c21o3p8 c21o3p7 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 223841351 88825 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 223841351 37306891 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 223841351 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_39 (x : ℕ) (hx : x=2^242212151) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 2330045646842 0 0 a0
    (arc 194896477400625 1 242212151 0 7277390697623 0 c21o18p44 c21o18p0 c21o18p31 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 2330045646842 false 20614 88487697292898 0 1 a1
    (arc 194896477400625 2330045646842 242212151 0 74828879814691 1 c21o19p68 c21o19p10 c21o19p60 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 88487697292899 true 1237940039285380274897867374 161687178941898 0 1 a2
    (arc 194896477400625 88487697292899 242212151 3 138711441482202 0 c21o17p55 c21o17p52 c21o17p11 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 161687178941898 false 53327945 116111594489516 1 0 a3
    (arc 194896477400625 161687178941898 242212151 4 191078993277204 0 c21o13p52 c21o13p5 c21o13p32 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 116111594489517 true 1237940039285380273226843404 20987861374314 0 0 a4
    (arc 194896477400625 116111594489517 242212151 13 146280467736216 0 c21o8p49 c21o8p4 c21o8p31 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 20987861374314 false 40171771629 93250887345207 1 0 a5
    (arc 194896477400625 20987861374314 242212151 14 134882899651872 1 c21o11p50 c21o11p25 c21o11p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 93250887345208 true 1237940039285379518787939724 9690642082316 1 0 a6
    (arc 194896477400625 93250887345208 242212151 1 63119273550584 1 c21o15p40 c21o15p16 c21o15p34 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 9690642082316 false 11310276995380 28937245325312 1 0 a7
    (arc 194896477400625 9690642082316 242212151 1 124234679100493 1 c21o10p40 c21o10p3 c21o10p25 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 28937245325313 true 1237940039285244689716224694 142036940094621 1 1 a8
    (arc 194896477400625 28937245325313 242212151 5 152130096432249 0 c21o9p31 c21o9p19 c21o9p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 142036940094621 false 1307535010540394 80491064043311 0 1 a9
    (arc 194896477400625 142036940094621 242212151 4 144650313780258 0 c21o4p30 c21o4p0 c21o4p16 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 80491064043312 true 1237940039275237975033612774 30328220417274 1 1 a10
    (arc 194896477400625 80491064043312 242212151 13 52863894919251 1 c21o6p49 c21o6p4 c21o6p30 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 30328220417274 false 63030812099294895 113269883545518 0 0 a11
    (arc 194896477400625 30328220417274 242212151 41 183764590367202 1 c21o5p49 c21o5p34 c21o5p16 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 113269883545519 true 1237940038974046631737733584 76302217743098 0 0 a12
    (arc 194896477400625 113269883545519 242212151 2 165734313117587 0 c21o16p58 c21o16p46 c21o16p20 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 76302217743098 false 1206647803780373359 14692219078580 0 0 a13
    (arc 194896477400625 76302217743098 242212151 1 136307208520429 0 c21o14p48 c21o14p12 c21o14p35 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 14692219078581 true 1237940035685400756951517024 48847431769137 1 0 a14
    (arc 194896477400625 14692219078581 242212151 14 50498947940463 1 c21o7p32 c21o7p26 c21o7p12 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 48847431769137 false 8037811822645051775 138483085939649 1 1 a15
    (arc 194896477400625 48847431769137 242212151 13 162258004088226 0 c21o12p23 c21o12p2 c21o12p15 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 138483085939650 true 1237940026414449029748135424 176005955875500 0 1 a16
    (arc 194896477400625 138483085939650 242212151 13731 69401403375075 0 c21o2p14 c21o2p6 c21o2p3 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 176005955875500 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 176005955875500 242212151 1525 156585065375250 0 c21o3p8 c21o3p1 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 242212151 96115 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 242212151 40368691 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 242212151 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_46 (x : ℕ) (hx : x=2^285077351) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 145254129073967 0 1 a0
    (arc 194896477400625 1 285077351 0 189180769604873 1 c21o18p44 c21o18p0 c21o18p35 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 145254129073967 false 20614 75494598799523 1 0 a1
    (arc 194896477400625 145254129073967 285077351 1 22856485841191 0 c21o19p68 c21o19p18 c21o19p11 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 75494598799524 true 1237940039285380274897867374 57742390994898 0 1 a2
    (arc 194896477400625 75494598799524 285077351 2 112725244495452 1 c21o17p55 c21o17p5 c21o17p38 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 57742390994898 false 53327945 142097791476266 0 0 a3
    (arc 194896477400625 57742390994898 285077351 5 100127303823579 1 c21o13p52 c21o13p8 c21o13p24 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 142097791476267 true 1237940039285380273226843404 33980959867689 1 1 a4
    (arc 194896477400625 142097791476267 285077351 16 3356384309091 0 c21o8p49 c21o8p28 c21o8p27 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 33980959867689 false 40171771629 41278493371707 1 1 a5
    (arc 194896477400625 33980959867689 285077351 16 121889801158497 1 c21o11p50 c21o11p5 c21o11p4 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 41278493371708 true 1237940039285379518787939724 9690642082316 1 0 a6
    (arc 194896477400625 41278493371708 285077351 1 63119273550584 0 c21o15p40 c21o15p6 c21o15p34 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 9690642082316 false 11310276995380 41930343818687 1 0 a7
    (arc 194896477400625 9690642082316 285077351 1 176207073073993 1 c21o10p40 c21o10p3 c21o10p35 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 41930343818688 true 1237940039285244689716224694 12105955160871 1 0 a8
    (arc 194896477400625 41930343818688 285077351 5 22199111498499 1 c21o9p31 c21o9p15 c21o9p24 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 12105955160871 false 1307535010540394 93484162536686 0 0 a9
    (arc 194896477400625 12105955160871 285077351 5 1726230353133 0 c21o4p30 c21o4p21 c21o4p29 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 93484162536687 true 1237940039275237975033612774 17335121923899 1 0 a10
    (arc 194896477400625 93484162536687 285077351 16 891500945751 1 c21o6p49 c21o6p40 c21o6p37 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 17335121923899 false 63030812099294895 9325095598518 1 1 a11
    (arc 194896477400625 17335121923899 285077351 48 157778393380452 0 c21o5p49 c21o5p21 c21o5p12 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 9325095598519 true 1237940038974046631737733584 50316020756348 0 0 a12
    (arc 194896477400625 9325095598519 285077351 1 61789525170587 1 c21o16p58 c21o16p2 c21o16p48 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 50316020756348 false 1206647803780373359 131630105518955 1 0 a13
    (arc 194896477400625 50316020756348 285077351 2 19369322080054 1 c21o14p48 c21o14p36 c21o14p25 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 131630105518956 true 1237940035685400756951517024 165785318209512 0 1 a14
    (arc 194896477400625 131630105518956 285077351 16 128457538900713 1 c21o7p32 c21o7p3 c21o7p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 165785318209512 false 8037811822645051775 138483085939649 1 1 a15
    (arc 194896477400625 165785318209512 285077351 16 162258004088226 1 c21o12p23 c21o12p17 c21o12p15 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 138483085939650 true 1237940026414449029748135424 176005955875500 0 1 a16
    (arc 194896477400625 138483085939650 285077351 16161 69401403375075 0 c21o2p14 c21o2p6 c21o2p3 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 176005955875500 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 176005955875500 285077351 1795 156585065375250 0 c21o3p8 c21o3p1 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 285077351 113125 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 285077351 47512891 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 285077351 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_48 (x : ℕ) (hx : x=2^297324551) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 186089581481717 0 0 a0
    (arc 194896477400625 1 297324551 0 74099040092123 0 c21o18p44 c21o18p0 c21o18p38 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 186089581481717 false 20614 155309346687398 1 0 a1
    (arc 194896477400625 186089581481717 297324551 1 63691938248941 1 c21o19p68 c21o19p22 c21o19p17 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 155309346687399 true 1237940039285380274897867374 55886234067273 1 0 a2
    (arc 194896477400625 155309346687399 297324551 3 188827678528077 1 c21o17p55 c21o17p53 c21o17p40 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 55886234067273 false 53327945 149522419186766 1 0 a3
    (arc 194896477400625 55886234067273 297324551 5 185510522494329 1 c21o13p52 c21o13p9 c21o13p42 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 149522419186767 true 1237940039285380273226843404 149062689380439 0 1 a4
    (arc 194896477400625 149522419186767 297324551 17 157417409301966 1 c21o8p49 c21o8p40 c21o8p23 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 149062689380439 false 40171771629 193483361436957 1 0 a5
    (arc 194896477400625 149062689380439 297324551 17 118177487303247 0 c21o11p50 c21o11p17 c21o11p2 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 193483361436958 true 1237940039285379518787939724 121060057739816 1 0 a6
    (arc 194896477400625 193483361436958 297324551 2 174488689208084 1 c21o15p40 c21o15p29 c21o15p24 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 121060057739816 false 11310276995380 17800303759562 1 1 a7
    (arc 194896477400625 121060057739816 297324551 2 191056328494993 0 c21o10p40 c21o10p32 c21o10p27 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 17800303759563 true 1237940039285244689716224694 142036940094621 1 0 a8
    (arc 194896477400625 17800303759563 297324551 6 152130096432249 0 c21o9p31 c21o9p18 c21o9p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 142036940094621 false 1307535010540394 180723538135061 0 0 a9
    (arc 194896477400625 142036940094621 297324551 5 127944901431633 0 c21o4p30 c21o4p0 c21o4p17 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 180723538135062 true 1237940039275237975033612774 13622808068649 0 0 a10
    (arc 194896477400625 180723538135062 297324551 16 153096369011001 0 c21o6p49 c21o6p8 c21o6p39 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 13622808068649 false 63030812099294895 90996000414018 1 1 a11
    (arc 194896477400625 13622808068649 297324551 50 122511411755577 0 c21o5p49 c21o5p6 c21o5p3 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 90996000414019 true 1237940038974046631737733584 15049039131473 0 1 a12
    (arc 194896477400625 90996000414019 297324551 1 143460429986087 0 c21o16p58 c21o16p9 c21o16p56 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 15049039131473 false 1206647803780373359 192883284130580 1 0 a13
    (arc 194896477400625 15049039131473 297324551 2 41643205211554 0 c21o14p48 c21o14p44 c21o14p37 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 192883284130581 true 1237940035685400756951517024 115669081163637 1 0 a14
    (arc 194896477400625 192883284130581 297324551 16 39362006374713 1 c21o7p32 c21o7p4 c21o7p23 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 115669081163637 false 8037811822645051775 82798378110899 0 0 a15
    (arc 194896477400625 115669081163637 297324551 17 106573296259476 0 c21o12p23 c21o12p11 c21o12p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 82798378110900 true 1237940026414449029748135424 64636540218000 1 1 a16
    (arc 194896477400625 82798378110900 297324551 16855 152928465118200 0 c21o2p14 c21o2p12 c21o2p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 64636540218000 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 64636540218000 297324551 1872 156585065375250 0 c21o3p8 c21o3p0 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 297324551 117985 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 297324551 49554091 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 297324551 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_49 (x : ℕ) (hx : x=2^303448151) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 11610830284967 0 0 a0
    (arc 194896477400625 1 303448151 0 16558175335748 0 c21o18p44 c21o18p0 c21o18p40 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 11610830284967 false 20614 97768481931023 0 0 a1
    (arc 194896477400625 11610830284967 303448151 1 84109664452816 0 c21o19p68 c21o19p24 c21o19p19 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 97768481931024 true 1237940039285380274897867374 152406394303773 1 0 a2
    (arc 194896477400625 97768481931024 303448151 3 129430656844077 1 c21o17p55 c21o17p26 c21o17p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 152406394303773 false 53327945 153234733042016 0 0 a3
    (arc 194896477400625 152406394303773 303448151 5 33305654429079 0 c21o13p52 c21o13p11 c21o13p49 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 153234733042017 true 1237940039285380273226843404 11707076736189 0 0 a4
    (arc 194896477400625 153234733042017 303448151 17 136999683098091 0 c21o8p49 c21o8p22 c21o8p20 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 11707076736189 false 40171771629 74689318068957 0 0 a5
    (arc 194896477400625 11707076736189 303448151 17 116321330375622 0 c21o11p50 c21o11p3 c21o11p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 74689318068958 true 1237940039285379518787939724 176744765568566 1 0 a6
    (arc 194896477400625 74689318068958 303448151 2 35276919636209 1 c21o15p40 c21o15p22 c21o15p18 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 176744765568566 false 11310276995380 103183522430312 0 1 a7
    (arc 194896477400625 176744765568566 303448151 2 3584478804868 1 c21o10p40 c21o10p28 c21o10p23 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 103183522430313 true 1237940039285244689716224694 12105955160871 1 0 a8
    (arc 194896477400625 103183522430313 303448151 5 22199111498499 0 c21o9p31 c21o9p2 c21o9p24 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 12105955160871 false 1307535010540394 126894987233936 0 0 a9
    (arc 194896477400625 12105955160871 303448151 6 191054236970883 0 c21o4p30 c21o4p21 c21o4p11 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 126894987233937 true 1237940039275237975033612774 11766651141024 1 0 a10
    (arc 194896477400625 126894987233937 303448151 17 34302325643001 1 c21o6p49 c21o6p42 c21o6p41 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 11766651141024 false 63030812099294895 131831452821768 1 1 a11
    (arc 194896477400625 11766651141024 303448151 51 7429682242827 0 c21o5p49 c21o5p31 c21o5p28 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 131831452821769 true 1237940038974046631737733584 94863787019348 1 0 a12
    (arc 194896477400625 131831452821769 303448151 2 184295882393837 0 c21o16p58 c21o16p10 c21o16p3 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 94863787019348 false 1206647803780373359 126061634736080 1 1 a13
    (arc 194896477400625 94863787019348 303448151 2 52780146777304 0 c21o14p48 c21o14p47 c21o14p42 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 126061634736081 true 1237940035685400756951517024 188059201341012 1 0 a14
    (arc 194896477400625 126061634736081 303448151 17 189710717512338 0 c21o7p32 c21o7p6 c21o7p5 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 188059201341012 false 8037811822645051775 54956024196524 0 0 a15
    (arc 194896477400625 188059201341012 303448151 17 78730942345101 0 c21o12p23 c21o12p20 c21o12p19 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 54956024196525 true 1237940026414449029748135424 8951832389250 1 0 a16
    (arc 194896477400625 54956024196525 303448151 17202 97243757289450 1 c21o2p14 c21o2p8 c21o2p11 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 8951832389250 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 8951832389250 303448151 1911 156585065375250 1 c21o3p8 c21o3p3 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 303448151 120415 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 303448151 50574691 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 303448151 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_51 (x : ℕ) (hx : x=2^315695351) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 52446282692717 1 0 a0
    (arc 194896477400625 1 315695351 0 96372923223623 1 c21o18p44 c21o18p0 c21o18p41 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 52446282692717 false 20614 177583229818898 1 1 a1
    (arc 194896477400625 52446282692717 315695351 1 124945116860566 0 c21o19p68 c21o19p26 c21o19p25 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 177583229818899 true 1237940039285380274897867374 150550237376148 1 0 a2
    (arc 194896477400625 177583229818899 315695351 3 10636613476077 0 c21o17p55 c21o17p18 c21o17p14 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 150550237376148 false 53327945 160659360752516 0 1 a3
    (arc 194896477400625 150550237376148 315695351 6 118688873099829 1 c21o13p52 c21o13p12 c21o13p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 160659360752517 true 1237940039285380273226843404 126788806248939 0 1 a4
    (arc 194896477400625 160659360752517 315695351 18 96164230690341 0 c21o8p49 c21o8p36 c21o8p18 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 126788806248939 false 40171771629 31997708733582 1 1 a5
    (arc 194896477400625 126788806248939 315695351 17 112609016520372 1 c21o11p50 c21o11p14 c21o11p49 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 31997708733583 true 1237940039285379518787939724 93217703825441 1 0 a6
    (arc 194896477400625 31997708733583 315695351 2 146646335293709 0 c21o15p40 c21o15p9 c21o15p7 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 93217703825441 false 11310276995380 79053482371187 1 0 a7
    (arc 194896477400625 93217703825441 315695351 2 18433734225868 1 c21o10p40 c21o10p16 c21o10p12 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 79053482371188 true 1237940039285244689716224694 142036940094621 1 0 a8
    (arc 194896477400625 79053482371188 315695351 6 152130096432249 1 c21o9p31 c21o9p7 c21o9p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 142036940094621 false 1307535010540394 19237885431686 0 1 a9
    (arc 194896477400625 142036940094621 315695351 5 122376430648758 1 c21o4p30 c21o4p0 c21o4p25 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 19237885431687 true 1237940039275237975033612774 8054337285774 0 1 a10
    (arc 194896477400625 19237885431687 315695351 17 186507193708251 0 c21o6p49 c21o6p9 c21o6p43 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 8054337285774 false 63030812099294895 18605880236643 1 1 a11
    (arc 194896477400625 8054337285774 315695351 53 167059178018577 1 c21o5p49 c21o5p17 c21o5p19 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 18605880236644 true 1237940038974046631737733584 59596805394473 0 1 a12
    (arc 194896477400625 18605880236644 315695351 2 71070309808712 0 c21o16p58 c21o16p14 c21o16p12 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 59596805394473 false 1206647803780373359 187314813347705 0 1 a13
    (arc 194896477400625 59596805394473 315695351 2 75054029908804 0 c21o14p48 c21o14p5 c21o14p3 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 187314813347706 true 1237940035685400756951517024 137942964295137 0 1 a14
    (arc 194896477400625 187314813347706 315695351 17 100615184986338 0 c21o7p32 c21o7p7 c21o7p27 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 137942964295137 false 8037811822645051775 194167793768399 0 0 a15
    (arc 194896477400625 137942964295137 315695351 18 23046234516351 1 c21o12p23 c21o12p13 c21o12p4 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 194167793768400 true 1237940026414449029748135424 92478894132375 0 1 a16
    (arc 194896477400625 194167793768400 315695351 17896 180770819032575 1 c21o2p14 c21o2p0 c21o2p7 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 92478894132375 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 92478894132375 315695351 1988 156585065375250 0 c21o3p8 c21o3p2 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 315695351 125275 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 315695351 52615891 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 315695351 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_56 (x : ℕ) (hx : x=2^346313351) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 154534913712092 1 0 a0
    (arc 194896477400625 1 346313351 1 3565076842373 1 c21o18p44 c21o18p0 c21o18p3 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 154534913712092 false 20614 84775383437648 0 0 a1
    (arc 194896477400625 154534913712092 346313351 1 32137270479316 0 c21o19p68 c21o19p33 c21o19p38 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 84775383437649 true 1237940039285380274897867374 48461606356773 0 1 a2
    (arc 194896477400625 84775383437649 346313351 3 103444459857327 1 c21o17p55 c21o17p32 c21o17p42 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 48461606356773 false 53327945 179220930028766 0 1 a3
    (arc 194896477400625 48461606356773 346313351 6 137250442376079 0 c21o13p52 c21o13p14 c21o13p41 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 179220930028767 true 1237940039285380273226843404 24700175229564 0 0 a4
    (arc 194896477400625 179220930028767 346313351 20 188972077071591 1 c21o8p49 c21o8p45 c21o8p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 24700175229564 false 40171771629 22716924095457 0 0 a5
    (arc 194896477400625 24700175229564 346313351 19 103328231882247 0 c21o11p50 c21o11p26 c21o11p47 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 22716924095458 true 1237940039285379518787939724 176744765568566 1 1 a6
    (arc 194896477400625 22716924095458 346313351 2 35276919636209 0 c21o15p40 c21o15p12 c21o15p18 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 176744765568566 false 11310276995380 116176620923687 0 0 a7
    (arc 194896477400625 176744765568566 346313351 2 55556872778368 1 c21o10p40 c21o10p28 c21o10p33 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 116176620923688 true 1237940039285244689716224694 77071447627746 0 1 a8
    (arc 194896477400625 116176620923688 346313351 7 87164603965374 1 c21o9p31 c21o9p28 c21o9p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 77071447627746 false 1307535010540394 139888085727311 1 0 a9
    (arc 194896477400625 77071447627746 346313351 6 48130153543758 0 c21o4p30 c21o4p12 c21o4p23 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 139888085727312 true 1237940039275237975033612774 193670030048274 0 1 a10
    (arc 194896477400625 139888085727312 346313351 19 177226409070126 1 c21o6p49 c21o6p25 c21o6p48 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 193670030048274 false 63030812099294895 27886664874768 0 1 a11
    (arc 194896477400625 193670030048274 346313351 58 176339962656702 0 c21o5p49 c21o5p14 c21o5p24 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 27886664874769 true 1237940038974046631737733584 68877590032598 0 0 a12
    (arc 194896477400625 27886664874769 346313351 2 80351094446837 1 c21o16p58 c21o16p26 c21o16p33 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 68877590032598 false 1206647803780373359 48103043775830 1 1 a13
    (arc 194896477400625 68877590032598 346313351 2 130738737737554 0 c21o14p48 c21o14p24 c21o14p33 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 48103043775831 true 1237940035685400756951517024 110100610380762 0 1 a14
    (arc 194896477400625 48103043775831 346313351 19 72772831071963 0 c21o7p32 c21o7p11 c21o7p22 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 110100610380762 false 8037811822645051775 54956024196524 0 0 a15
    (arc 194896477400625 110100610380762 346313351 19 78730942345101 1 c21o12p23 c21o12p10 c21o12p19 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 54956024196525 true 1237940026414449029748135424 8951832389250 1 0 a16
    (arc 194896477400625 54956024196525 346313351 19632 97243757289450 1 c21o2p14 c21o2p8 c21o2p11 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 8951832389250 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 8951832389250 346313351 2181 156585065375250 1 c21o3p8 c21o3p3 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 346313351 137425 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 346313351 57718891 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 346313351 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_64 (x : ℕ) (hx : x=2^395302151) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 122980245942467 0 1 a0
    (arc 194896477400625 1 395302151 1 127927590993248 1 c21o18p44 c21o18p0 c21o18p8 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 122980245942467 false 20614 14241420187898 0 1 a1
    (arc 194896477400625 122980245942467 395302151 1 582602709691 0 c21o19p68 c21o19p43 c21o19p56 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 14241420187899 true 1237940039285380274897867374 41036978646273 0 0 a2
    (arc 194896477400625 14241420187899 395302151 3 18061241186577 1 c21o17p55 c21o17p8 c21o17p44 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 41036978646273 false 53327945 14022963470141 1 1 a3
    (arc 194896477400625 41036978646273 395302151 7 88990362257829 0 c21o13p52 c21o13p17 c21o13p39 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 14022963470142 true 1237940039285380273226843404 95234138479314 1 0 a4
    (arc 194896477400625 14022963470142 395302151 22 25630267440591 0 c21o8p49 c21o8p2 c21o8p7 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 95234138479314 false 40171771629 46846964154582 0 1 a5
    (arc 194896477400625 95234138479314 395302151 22 88478976461247 1 c21o11p50 c21o11p38 c21o11p44 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 46846964154583 true 1237940039285379518787939724 37532995996691 1 0 a6
    (arc 194896477400625 46846964154583 395302151 3 90961627464959 0 c21o15p40 c21o15p33 c21o15p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 37532995996691 false 11310276995380 19656460687187 0 1 a7
    (arc 194896477400625 37532995996691 395302151 3 114953894462368 1 c21o10p40 c21o10p22 c21o10p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 19656460687188 true 1237940039285244689716224694 12105955160871 1 1 a8
    (arc 194896477400625 19656460687188 395302151 7 22199111498499 1 c21o9p31 c21o9p11 c21o9p24 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 12105955160871 false 1307535010540394 99052633319561 1 1 a9
    (arc 194896477400625 12105955160871 395302151 8 163211883056508 1 c21o4p30 c21o4p21 c21o4p2 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 99052633319562 true 1237940039275237975033612774 178820774627274 0 0 a10
    (arc 194896477400625 99052633319562 395302151 22 6459971728626 1 c21o6p49 c21o6p0 c21o6p5 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 178820774627274 false 63030812099294895 159673806736143 1 1 a11
    (arc 194896477400625 178820774627274 395302151 66 35272036157202 0 c21o5p49 c21o5p22 c21o5p38 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 159673806736144 true 1237940038974046631737733584 122706140933723 1 0 a12
    (arc 194896477400625 159673806736144 395302151 3 17241758907587 0 c21o16p58 c21o16p43 c21o16p11 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 122706140933723 false 1206647803780373359 98219280821705 1 1 a13
    (arc 194896477400625 122706140933723 395302151 2 24937792862929 0 c21o14p48 c21o14p4 c21o14p27 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 98219280821706 true 1237940035685400756951517024 104532139597887 1 0 a14
    (arc 194896477400625 98219280821706 395302151 22 106183655769213 0 c21o7p32 c21o7p16 c21o7p20 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 104532139597887 false 8037811822645051775 27113670282149 0 1 a15
    (arc 194896477400625 104532139597887 395302151 22 50888588430726 1 c21o12p23 c21o12p9 c21o12p12 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 27113670282150 true 1237940026414449029748135424 148163601961125 0 1 a16
    (arc 194896477400625 27113670282150 395302151 22409 41559049460700 0 c21o2p14 c21o2p4 c21o2p9 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 148163601961125 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 148163601961125 395302151 2490 156585065375250 0 c21o3p8 c21o3p7 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 395302151 156865 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 395302151 65883691 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 395302151 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_69 (x : ℕ) (hx : x=2^425920151) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 30172399561217 0 1 a0
    (arc 194896477400625 1 425920151 1 35119744611998 1 c21o18p44 c21o18p0 c21o18p12 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 30172399561217 false 20614 116330051207273 1 1 a1
    (arc 194896477400625 30172399561217 425920151 2 102671233729066 1 c21o19p68 c21o19p47 c21o19p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 116330051207274 true 1237940039285380274897867374 133844825027523 0 1 a2
    (arc 194896477400625 116330051207274 425920151 4 110869087567827 0 c21o17p55 c21o17p23 c21o17p20 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 133844825027523 false 53327945 32584532746391 0 0 a3
    (arc 194896477400625 133844825027523 425920151 8 107551931534079 1 c21o13p52 c21o13p18 c21o13p16 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 32584532746392 true 1237940039285380273226843404 188041984860564 1 1 a4
    (arc 194896477400625 32584532746392 425920151 24 118438113821841 0 c21o8p49 c21o8p9 c21o8p3 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 188041984860564 false 40171771629 37566179516457 1 0 a5
    (arc 194896477400625 188041984860564 425920151 24 79198191823122 0 c21o11p50 c21o11p48 c21o11p43 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 37566179516458 true 1237940039285379518787939724 121060057739816 1 0 a6
    (arc 194896477400625 37566179516458 425920151 3 174488689208084 1 c21o15p40 c21o15p38 c21o15p24 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 121060057739816 false 11310276995380 56779599239687 1 0 a7
    (arc 194896477400625 121060057739816 425920151 3 152077033014868 1 c21o10p40 c21o10p32 c21o10p18 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 56779599239688 true 1237940039285244689716224694 142036940094621 1 1 a8
    (arc 194896477400625 56779599239688 425920151 8 152130096432249 0 c21o9p31 c21o9p4 c21o9p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 142036940094621 false 1307535010540394 24806356214561 0 1 a9
    (arc 194896477400625 142036940094621 425920151 7 88965605951508 0 c21o4p30 c21o4p0 c21o4p27 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 24806356214562 true 1237940039275237975033612774 169539989989149 0 1 a10
    (arc 194896477400625 24806356214562 425920151 24 192075664491126 0 c21o6p49 c21o6p15 c21o6p10 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 169539989989149 false 63030812099294895 168954591374268 0 0 a11
    (arc 194896477400625 169539989989149 425920151 71 44552820795327 1 c21o5p49 c21o5p20 c21o5p41 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 168954591374269 true 1237940038974046631737733584 131986925571848 1 0 a12
    (arc 194896477400625 168954591374269 425920151 3 26522543545712 1 c21o16p58 c21o16p51 c21o16p32 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 131986925571848 false 1206647803780373359 153903988650455 0 0 a13
    (arc 194896477400625 131986925571848 425920151 3 80622500691679 0 c21o14p48 c21o14p22 c21o14p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 153903988650456 true 1237940035685400756951517024 76689785683512 0 0 a14
    (arc 194896477400625 153903988650456 425920151 24 78341301854838 0 c21o7p32 c21o7p21 c21o7p15 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 76689785683512 false 8037811822645051775 82798378110899 0 0 a15
    (arc 194896477400625 76689785683512 425920151 24 106573296259476 0 c21o12p23 c21o12p5 c21o12p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 82798378110900 true 1237940026414449029748135424 64636540218000 1 1 a16
    (arc 194896477400625 82798378110900 425920151 24145 152928465118200 0 c21o2p14 c21o2p12 c21o2p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 64636540218000 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 64636540218000 425920151 2682 156585065375250 0 c21o3p8 c21o3p0 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 425920151 169015 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 425920151 70986691 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 425920151 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_71 (x : ℕ) (hx : x=2^438167351) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 71007851968967 1 0 a0
    (arc 194896477400625 1 438167351 1 114934492499873 1 c21o18p44 c21o18p0 c21o18p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 71007851968967 false 20614 1248321694523 0 1 a1
    (arc 194896477400625 71007851968967 438167351 2 143506686136816 1 c21o19p68 c21o19p50 c21o19p7 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 1248321694524 true 1237940039285380274897867374 131988668099898 1 1 a2
    (arc 194896477400625 1248321694524 438167351 4 186971521600452 1 c21o17p55 c21o17p15 c21o17p21 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 131988668099898 false 53327945 40009160456891 0 0 a3
    (arc 194896477400625 131988668099898 438167351 8 192935150204829 1 c21o13p52 c21o13p20 c21o13p29 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 40009160456892 true 1237940039285380273226843404 108227236972689 1 1 a4
    (arc 194896477400625 40009160456892 438167351 25 77602661414091 0 c21o8p49 c21o8p26 c21o8p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 108227236972689 false 40171771629 189771047581707 1 0 a5
    (arc 194896477400625 108227236972689 438167351 24 75485877967872 0 c21o11p50 c21o11p12 c21o11p41 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 189771047581708 true 1237940039285379518787939724 37532995996691 1 0 a6
    (arc 194896477400625 189771047581708 438167351 3 90961627464959 1 c21o15p40 c21o15p23 c21o15p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 37532995996691 false 11310276995380 32649559180562 0 0 a7
    (arc 194896477400625 37532995996691 438167351 3 166926288435868 0 c21o10p40 c21o10p22 c21o10p8 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 32649559180563 true 1237940039285244689716224694 77071447627746 0 1 a8
    (arc 194896477400625 32649559180563 438167351 8 87164603965374 1 c21o9p31 c21o9p9 c21o9p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 77071447627746 false 1307535010540394 112045731812936 1 0 a9
    (arc 194896477400625 77071447627746 438167351 8 20287799629383 0 c21o4p30 c21o4p12 c21o4p15 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 112045731812937 true 1237940039275237975033612774 165827676133899 1 0 a10
    (arc 194896477400625 112045731812937 438167351 25 149384055155751 1 c21o6p49 c21o6p33 c21o6p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 165827676133899 false 63030812099294895 55729018789143 0 0 a11
    (arc 194896477400625 165827676133899 438167351 73 9285839170452 0 c21o5p49 c21o5p5 c21o5p36 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 55729018789144 true 1237940038974046631737733584 96719943946973 1 1 a12
    (arc 194896477400625 55729018789144 438167351 3 108193448361212 0 c21o16p58 c21o16p57 c21o16p42 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 96719943946973 false 1206647803780373359 20260689861455 0 1 a13
    (arc 194896477400625 96719943946973 438167351 3 102896383823179 0 c21o14p48 c21o14p32 c21o14p17 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 20260689861456 true 1237940035685400756951517024 26573548637637 1 1 a14
    (arc 194896477400625 20260689861456 438167351 25 184142246729463 1 c21o7p32 c21o7p24 c21o7p10 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 26573548637637 false 8037811822645051775 27113670282149 0 1 a15
    (arc 194896477400625 26573548637637 438167351 24 50888588430726 0 c21o12p23 c21o12p0 c21o12p12 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 27113670282150 true 1237940026414449029748135424 148163601961125 0 1 a16
    (arc 194896477400625 27113670282150 438167351 24839 41559049460700 0 c21o2p14 c21o2p4 c21o2p9 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 148163601961125 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 148163601961125 438167351 2760 156585065375250 0 c21o3p8 c21o3p7 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 438167351 173875 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 438167351 73027891 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 438167351 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_74 (x : ℕ) (hx : x=2^456538151) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 132261030580592 0 1 a0
    (arc 194896477400625 1 456538151 1 137208375631373 1 c21o18p44 c21o18p0 c21o18p16 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 132261030580592 false 20614 23522204826023 1 0 a1
    (arc 194896477400625 132261030580592 456538151 2 9863387347816 0 c21o19p68 c21o19p55 c21o19p16 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 23522204826024 true 1237940039285380274897867374 31756194008148 0 1 a2
    (arc 194896477400625 23522204826024 456538151 4 8780456548452 1 c21o17p55 c21o17p35 c21o17p46 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 31756194008148 false 53327945 51146102022641 0 0 a3
    (arc 194896477400625 31756194008148 456538151 8 126113500810329 1 c21o13p52 c21o13p21 c21o13p51 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 51146102022642 true 1237940039285380273226843404 85953353841189 1 0 a4
    (arc 194896477400625 51146102022642 456538151 25 16349482802466 1 c21o8p49 c21o8p19 c21o8p47 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 85953353841189 false 40171771629 28285394878332 0 0 a5
    (arc 194896477400625 85953353841189 456538151 25 69917407184997 0 c21o11p50 c21o11p9 c21o11p40 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 28285394878333 true 1237940039285379518787939724 9690642082316 1 1 a6
    (arc 194896477400625 28285394878333 456538151 2 63119273550584 0 c21o15p40 c21o15p2 c21o15p34 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 9690642082316 false 11310276995380 93902737792187 1 1 a7
    (arc 194896477400625 9690642082316 456538151 2 189200171567368 1 c21o10p40 c21o10p3 c21o10p39 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 93902737792188 true 1237940039285244689716224694 77071447627746 0 1 a8
    (arc 194896477400625 93902737792188 456538151 9 87164603965374 0 c21o9p31 c21o9p26 c21o9p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 77071447627746 false 1307535010540394 145456556510186 1 0 a9
    (arc 194896477400625 77071447627746 456538151 8 14719328846508 0 c21o4p30 c21o4p12 c21o4p24 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 145456556510187 true 1237940039275237975033612774 160259205351024 0 1 a10
    (arc 194896477400625 145456556510187 456538151 26 182794879853001 1 c21o6p49 c21o6p36 c21o6p14 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 160259205351024 false 63030812099294895 178235376012393 0 1 a11
    (arc 194896477400625 160259205351024 456538151 76 53833605433452 0 c21o5p49 c21o5p15 c21o5p46 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 178235376012394 true 1237940038974046631737733584 141267710209973 0 0 a12
    (arc 194896477400625 178235376012394 456538151 2 35803328183837 1 c21o16p58 c21o16p8 c21o16p55 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 141267710209973 false 1206647803780373359 14692219078580 0 0 a13
    (arc 194896477400625 141267710209973 456538151 3 136307208520429 0 c21o14p48 c21o14p43 c21o14p35 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 14692219078581 true 1237940035685400756951517024 48847431769137 1 0 a14
    (arc 194896477400625 14692219078581 456538151 26 50498947940463 1 c21o7p32 c21o7p26 c21o7p12 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 48847431769137 false 8037811822645051775 138483085939649 1 1 a15
    (arc 194896477400625 48847431769137 456538151 25 162258004088226 0 c21o12p23 c21o12p2 c21o12p15 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 138483085939650 true 1237940026414449029748135424 176005955875500 0 1 a16
    (arc 194896477400625 138483085939650 456538151 25881 69401403375075 0 c21o2p14 c21o2p6 c21o2p3 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 176005955875500 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 176005955875500 456538151 2875 156585065375250 0 c21o3p8 c21o3p1 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 456538151 181165 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 456538151 76089691 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 456538151 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_78 (x : ℕ) (hx : x=2^481032551) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 19035457995467 1 0 a0
    (arc 194896477400625 1 481032551 1 101941394006498 1 c21o18p44 c21o18p0 c21o18p18 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 19035457995467 false 20614 183151700601773 1 0 a1
    (arc 194896477400625 19035457995467 481032551 2 91534292163316 1 c21o19p68 c21o19p59 c21o19p29 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 183151700601774 true 1237940039285380274897867374 28043880152898 0 1 a2
    (arc 194896477400625 183151700601774 481032551 4 160985324613702 1 c21o17p55 c21o17p24 c21o17p48 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 28043880152898 false 53327945 65995357443641 0 1 a3
    (arc 194896477400625 28043880152898 481032551 9 101983460751204 0 c21o13p52 c21o13p23 c21o13p22 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 65995357443642 true 1237940039285380273226843404 121220335466064 1 0 a4
    (arc 194896477400625 65995357443642 481032551 27 129575055387591 0 c21o8p49 c21o8p46 c21o8p43 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 121220335466064 false 40171771629 137798653608207 1 0 a5
    (arc 194896477400625 121220335466064 481032551 27 62492779474497 1 c21o11p50 c21o11p42 c21o11p37 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 137798653608208 true 1237940039285379518787939724 37532995996691 1 0 a6
    (arc 194896477400625 137798653608208 481032551 3 90961627464959 1 c21o15p40 c21o15p14 c21o15p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 37532995996691 false 11310276995380 45642657673937 0 1 a7
    (arc 194896477400625 37532995996691 481032551 3 24002205008743 1 c21o10p40 c21o10p22 c21o10p21 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 45642657673938 true 1237940039285244689716224694 142036940094621 1 0 a8
    (arc 194896477400625 45642657673938 481032551 9 152130096432249 0 c21o9p31 c21o9p3 c21o9p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 142036940094621 false 1307535010540394 125038830306311 0 0 a9
    (arc 194896477400625 142036940094621 481032551 8 72260193602883 0 c21o4p30 c21o4p0 c21o4p28 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 125038830306312 true 1237940039275237975033612774 152834577640524 1 0 a10
    (arc 194896477400625 125038830306312 481032551 27 97411661182251 1 c21o6p49 c21o6p18 c21o6p16 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 152834577640524 false 63030812099294895 146680708242768 1 1 a11
    (arc 194896477400625 152834577640524 481032551 81 178196119584327 0 c21o5p49 c21o5p40 c21o5p35 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 146680708242769 true 1237940038974046631737733584 70733746960223 0 0 a12
    (arc 194896477400625 146680708242769 481032551 3 4248660414212 1 c21o16p58 c21o16p19 c21o16p18 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 70733746960223 false 1206647803780373359 137198576301830 0 0 a13
    (arc 194896477400625 70733746960223 481032551 3 180854974783429 0 c21o14p48 c21o14p10 c21o14p9 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 137198576301831 true 1237940035685400756951517024 143511435078012 1 1 a14
    (arc 194896477400625 137198576301831 481032551 27 67204360289088 0 c21o7p32 c21o7p30 c21o7p28 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 143511435078012 false 8037811822645051775 27113670282149 0 1 a15
    (arc 194896477400625 143511435078012 481032551 27 50888588430726 0 c21o12p23 c21o12p14 c21o12p12 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 27113670282150 true 1237940026414449029748135424 148163601961125 0 1 a16
    (arc 194896477400625 27113670282150 481032551 27269 41559049460700 0 c21o2p14 c21o2p4 c21o2p9 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 148163601961125 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 148163601961125 481032551 3030 156585065375250 0 c21o3p8 c21o3p7 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 481032551 190885 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 481032551 80172091 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 481032551 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_81 (x : ℕ) (hx : x=2^499403351) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 80288636607092 1 0 a0
    (arc 194896477400625 1 499403351 1 124215277137998 1 c21o18p44 c21o18p0 c21o18p20 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 80288636607092 false 20614 10529106332648 0 1 a1
    (arc 194896477400625 80288636607092 499403351 2 152787470774941 1 c21o19p68 c21o19p63 c21o19p35 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 10529106332649 true 1237940039285380274897867374 122707883461773 0 0 a2
    (arc 194896477400625 10529106332649 499403351 5 177690736962327 1 c21o17p55 c21o17p39 c21o17p25 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 122707883461773 false 53327945 77132299009391 1 0 a3
    (arc 194896477400625 122707883461773 499403351 9 35161811356704 1 c21o13p52 c21o13p25 c21o13p47 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 77132299009392 true 1237940039285380273226843404 98946452334564 1 1 a4
    (arc 194896477400625 77132299009392 499403351 28 68321876775966 0 c21o8p49 c21o8p42 c21o8p41 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 98946452334564 false 40171771629 171209478305457 1 1 a5
    (arc 194896477400625 98946452334564 499403351 28 56924308691622 1 c21o11p50 c21o11p39 c21o11p35 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 171209478305458 true 1237940039285379518787939724 9690642082316 1 1 a6
    (arc 194896477400625 171209478305458 499403351 3 63119273550584 1 c21o15p40 c21o15p30 c21o15p34 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 9690642082316 false 11310276995380 106895836285562 1 0 a7
    (arc 194896477400625 9690642082316 499403351 3 46276088140243 0 c21o10p40 c21o10p3 c21o10p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 106895836285563 true 1237940039285244689716224694 142036940094621 1 0 a8
    (arc 194896477400625 106895836285563 499403351 10 152130096432249 1 c21o9p31 c21o9p25 c21o9p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 142036940094621 false 1307535010540394 158449655003561 1 1 a9
    (arc 194896477400625 142036940094621 499403351 9 66691722820008 0 c21o4p30 c21o4p0 c21o4p10 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 158449655003562 true 1237940039275237975033612774 147266106857649 1 1 a10
    (arc 194896477400625 158449655003562 499403351 28 130822485879501 1 c21o6p49 c21o6p19 c21o6p17 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 147266106857649 false 63030812099294895 74290588065393 0 1 a11
    (arc 194896477400625 147266106857649 499403351 84 27847408446702 0 c21o5p49 c21o5p48 c21o5p43 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 74290588065394 true 1237940038974046631737733584 115281513223223 1 0 a12
    (arc 194896477400625 74290588065394 499403351 3 126755017637462 0 c21o16p58 c21o16p23 c21o16p28 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 115281513223223 false 1206647803780373359 131630105518955 1 0 a13
    (arc 194896477400625 115281513223223 499403351 3 19369322080054 1 c21o14p48 c21o14p19 c21o14p25 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 131630105518956 true 1237940035685400756951517024 165785318209512 0 1 a14
    (arc 194896477400625 131630105518956 499403351 28 128457538900713 1 c21o7p32 c21o7p3 c21o7p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 165785318209512 false 8037811822645051775 138483085939649 1 1 a15
    (arc 194896477400625 165785318209512 499403351 28 162258004088226 1 c21o12p23 c21o12p17 c21o12p15 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 138483085939650 true 1237940026414449029748135424 176005955875500 0 1 a16
    (arc 194896477400625 138483085939650 499403351 28311 69401403375075 0 c21o2p14 c21o2p6 c21o2p3 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 176005955875500 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 176005955875500 499403351 3145 156585065375250 0 c21o3p8 c21o3p1 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 499403351 198175 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 499403351 83233891 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 499403351 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_84 (x : ℕ) (hx : x=2^517774151) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 141541815218717 1 0 a0
    (arc 194896477400625 1 517774151 1 146489160269498 1 c21o18p44 c21o18p0 c21o18p23 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 141541815218717 false 20614 32802989464148 1 1 a1
    (arc 194896477400625 141541815218717 517774151 2 19144171985941 0 c21o19p68 c21o19p66 c21o19p42 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 32802989464149 true 1237940039285380274897867374 22475409370023 1 1 a2
    (arc 194896477400625 32802989464149 517774151 4 194396149310952 1 c21o17p55 c21o17p7 c21o17p49 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 22475409370023 false 53327945 88269240575141 0 1 a3
    (arc 194896477400625 22475409370023 517774151 10 163236639362829 0 c21o13p52 c21o13p26 c21o13p10 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 88269240575142 true 1237940039285380273226843404 76672569203064 1 0 a4
    (arc 194896477400625 88269240575142 517774151 29 7068698164341 0 c21o8p49 c21o8p39 c21o8p37 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 76672569203064 false 40171771629 9723825602082 1 1 a5
    (arc 194896477400625 76672569203064 517774151 29 51355837908747 0 c21o11p50 c21o11p34 c21o11p33 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 9723825602083 true 1237940039285379518787939724 176744765568566 1 0 a6
    (arc 194896477400625 9723825602083 517774151 3 35276919636209 0 c21o15p40 c21o15p10 c21o15p18 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 176744765568566 false 11310276995380 168149014897187 1 0 a7
    (arc 194896477400625 176744765568566 517774151 3 68549971271743 1 c21o10p40 c21o10p28 c21o10p36 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 168149014897188 true 1237940039285244689716224694 142036940094621 1 1 a8
    (arc 194896477400625 168149014897188 517774151 10 152130096432249 0 c21o9p31 c21o9p14 c21o9p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 142036940094621 false 1307535010540394 191860479700811 0 0 a9
    (arc 194896477400625 142036940094621 517774151 9 61123252037133 1 c21o4p30 c21o4p0 c21o4p20 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 191860479700812 true 1237940039275237975033612774 141697636074774 1 1 a10
    (arc 194896477400625 191860479700812 517774151 29 164233310576751 0 c21o6p49 c21o6p23 c21o6p21 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 141697636074774 false 63030812099294895 1900467888018 0 0 a11
    (arc 194896477400625 141697636074774 517774151 87 72395174709702 1 c21o5p49 c21o5p10 c21o5p8 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 1900467888019 true 1237940038974046631737733584 159829279486223 1 1 a12
    (arc 194896477400625 1900467888019 517774151 3 54364897460087 0 c21o16p58 c21o16p29 c21o16p41 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 159829279486223 false 1206647803780373359 126061634736080 1 1 a13
    (arc 194896477400625 159829279486223 517774151 3 52780146777304 1 c21o14p48 c21o14p31 c21o14p42 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 126061634736081 true 1237940035685400756951517024 188059201341012 1 0 a14
    (arc 194896477400625 126061634736081 517774151 29 189710717512338 0 c21o7p32 c21o7p6 c21o7p5 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 188059201341012 false 8037811822645051775 54956024196524 0 0 a15
    (arc 194896477400625 188059201341012 517774151 29 78730942345101 0 c21o12p23 c21o12p20 c21o12p19 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 54956024196525 true 1237940026414449029748135424 8951832389250 1 0 a16
    (arc 194896477400625 54956024196525 517774151 29352 97243757289450 1 c21o2p14 c21o2p8 c21o2p11 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 8951832389250 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 8951832389250 517774151 3261 156585065375250 1 c21o3p8 c21o3p3 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 517774151 205465 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 517774151 86295691 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 517774151 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_88 (x : ℕ) (hx : x=2^542268551) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 28316242633592 1 1 a0
    (arc 194896477400625 1 542268551 1 111222178644623 0 c21o18p44 c21o18p0 c21o18p26 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 28316242633592 false 20614 192432485239898 1 0 a1
    (arc 194896477400625 28316242633592 542268551 1 100815076801441 0 c21o19p68 c21o19p4 c21o19p51 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 192432485239899 true 1237940039285380274897867374 18763095514773 1 1 a2
    (arc 194896477400625 192432485239899 542268551 5 151704539975577 0 c21o17p55 c21o17p47 c21o17p51 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 18763095514773 false 53327945 103118495996141 1 1 a3
    (arc 194896477400625 18763095514773 542268551 10 139106599303704 1 c21o13p52 c21o13p27 c21o13p38 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 103118495996142 true 1237940039285380273226843404 111939550827939 0 0 a4
    (arc 194896477400625 103118495996142 542268551 30 120294270749466 1 c21o8p49 c21o8p15 c21o8p35 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 111939550827939 false 40171771629 119237084331957 0 0 a5
    (arc 194896477400625 111939550827939 542268551 30 43931210198247 0 c21o11p50 c21o11p13 c21o11p31 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 119237084331958 true 1237940039285379518787939724 9690642082316 1 0 a6
    (arc 194896477400625 119237084331958 542268551 3 63119273550584 1 c21o15p40 c21o15p20 c21o15p34 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 9690642082316 false 11310276995380 119888934778937 0 0 a7
    (arc 194896477400625 9690642082316 542268551 3 98248482113743 0 c21o10p40 c21o10p3 c21o10p19 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 119888934778938 true 1237940039285244689716224694 12105955160871 1 1 a8
    (arc 194896477400625 119888934778938 542268551 10 22199111498499 0 c21o9p31 c21o9p20 c21o9p24 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 12105955160871 false 1307535010540394 171442753496936 1 0 a9
    (arc 194896477400625 12105955160871 542268551 10 118664116793508 0 c21o4p30 c21o4p21 c21o4p22 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 171442753496937 true 1237940039275237975033612774 134273008364274 1 0 a10
    (arc 194896477400625 171442753496937 542268551 30 78850091906001 1 c21o6p49 c21o6p11 c21o6p24 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 134273008364274 false 63030812099294895 165242277519018 0 1 a11
    (arc 194896477400625 134273008364274 542268551 91 1861211459952 1 c21o5p49 c21o5p37 c21o5p39 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 165242277519019 true 1237940038974046631737733584 89295316236473 1 0 a12
    (arc 194896477400625 165242277519019 542268551 4 22810229690462 0 c21o16p58 c21o16p37 c21o16p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 89295316236473 false 1206647803780373359 53671514558705 1 0 a13
    (arc 194896477400625 89295316236473 542268551 4 97327913040304 1 c21o14p48 c21o14p46 c21o14p16 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 53671514558706 true 1237940035685400756951517024 87826727249262 1 0 a14
    (arc 194896477400625 53671514558706 542268551 30 11519652460338 1 c21o7p32 c21o7p8 c21o7p18 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 87826727249262 false 8037811822645051775 138483085939649 1 1 a15
    (arc 194896477400625 87826727249262 542268551 30 162258004088226 0 c21o12p23 c21o12p7 c21o12p15 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 138483085939650 true 1237940026414449029748135424 176005955875500 0 1 a16
    (arc 194896477400625 138483085939650 542268551 30741 69401403375075 0 c21o2p14 c21o2p6 c21o2p3 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 176005955875500 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 176005955875500 542268551 3415 156585065375250 0 c21o3p8 c21o3p1 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 542268551 215185 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 542268551 90378091 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 542268551 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_89 (x : ℕ) (hx : x=2^548392151) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 48733968837467 0 1 a0
    (arc 194896477400625 1 548392151 1 53681313888248 1 c21o18p44 c21o18p0 c21o18p28 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 48733968837467 false 20614 134891620483523 0 0 a1
    (arc 194896477400625 48733968837467 548392151 1 121232803005316 1 c21o19p68 c21o19p6 c21o19p53 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 134891620483524 true 1237940039285380274897867374 115283255751273 0 1 a2
    (arc 194896477400625 134891620483524 548392151 5 92307518291577 1 c21o17p55 c21o17p19 c21o17p27 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 115283255751273 false 53327945 106830809851391 1 0 a3
    (arc 194896477400625 115283255751273 548392151 10 181798208639079 0 c21o13p52 c21o13p28 c21o13p46 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 106830809851392 true 1237940039285380273226843404 169480415584314 1 0 a4
    (arc 194896477400625 106830809851392 548392151 30 99876544545591 1 c21o8p49 c21o8p0 c21o8p33 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 169480415584314 false 40171771629 443040963957 1 0 a5
    (arc 194896477400625 169480415584314 548392151 31 42075053270622 1 c21o11p50 c21o11p45 c21o11p30 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 443040963958 true 1237940039285379518787939724 65375349911066 1 1 a6
    (arc 194896477400625 443040963958 548392151 3 118803981379334 0 c21o15p40 c21o15p15 c21o15p28 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 65375349911066 false 11310276995380 10375676049062 1 0 a7
    (arc 194896477400625 65375349911066 548392151 3 105673109824243 0 c21o10p40 c21o10p0 c21o10p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 10375676049063 true 1237940039285244689716224694 77071447627746 0 1 a8
    (arc 194896477400625 10375676049063 548392151 10 87164603965374 1 c21o9p31 c21o9p6 c21o9p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 77071447627746 false 1307535010540394 117614202595811 1 1 a9
    (arc 194896477400625 77071447627746 548392151 10 181773452332758 1 c21o4p30 c21o4p12 c21o4p18 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 117614202595812 true 1237940039275237975033612774 132416851436649 0 0 a10
    (arc 194896477400625 117614202595812 548392151 31 154952525938626 1 c21o6p49 c21o6p45 c21o6p27 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 132416851436649 false 63030812099294895 11181252526143 1 1 a11
    (arc 194896477400625 132416851436649 548392151 92 81675959347827 0 c21o5p49 c21o5p7 c21o5p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 11181252526144 true 1237940038974046631737733584 169110064124348 0 0 a12
    (arc 194896477400625 11181252526144 548392151 4 63645682098212 1 c21o16p58 c21o16p40 c21o16p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 169110064124348 false 1206647803780373359 181746342564830 0 0 a13
    (arc 194896477400625 169110064124348 548392151 3 108464854606054 0 c21o14p48 c21o14p1 c21o14p20 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 181746342564831 true 1237940035685400756951517024 160216847426637 0 0 a14
    (arc 194896477400625 181746342564831 548392151 30 161868363597963 0 c21o7p32 c21o7p9 c21o7p31 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 160216847426637 false 8037811822645051775 110640732025274 1 0 a15
    (arc 194896477400625 160216847426637 548392151 31 134415650173851 1 c21o12p23 c21o12p16 c21o12p8 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 110640732025275 true 1237940026414449029748135424 120321248046750 1 0 a16
    (arc 194896477400625 110640732025275 548392151 31088 13716695546325 1 c21o2p14 c21o2p2 c21o2p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 120321248046750 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 120321248046750 548392151 3454 156585065375250 1 c21o3p8 c21o3p4 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 548392151 217615 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 548392151 91398691 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 548392151 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_91 (x : ℕ) (hx : x=2^560639351) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 89569421245217 1 1 a0
    (arc 194896477400625 1 560639351 1 133496061776123 0 c21o18p44 c21o18p0 c21o18p30 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 89569421245217 false 20614 19809890970773 1 1 a1
    (arc 194896477400625 89569421245217 560639351 1 162068255413066 1 c21o19p68 c21o19p9 c21o19p58 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 19809890970774 true 1237940039285380274897867374 113427098823648 1 1 a2
    (arc 194896477400625 19809890970774 560639351 5 168409952324202 1 c21o17p55 c21o17p12 c21o17p28 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 113427098823648 false 53327945 114255437561891 1 1 a3
    (arc 194896477400625 113427098823648 560639351 11 72284949909204 1 c21o13p52 c21o13p30 c21o13p3 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 114255437561892 true 1237940039285380273226843404 89665667696439 1 0 a4
    (arc 194896477400625 114255437561892 560639351 31 59041092137841 0 c21o8p49 c21o8p11 c21o8p32 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 89665667696439 false 40171771629 152647909029207 1 0 a5
    (arc 194896477400625 89665667696439 560639351 31 38362739415372 1 c21o11p50 c21o11p10 c21o11p29 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 152647909029208 true 1237940039285379518787939724 176744765568566 1 0 a6
    (arc 194896477400625 152647909029208 560639351 4 35276919636209 1 c21o15p40 c21o15p39 c21o15p18 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 176744765568566 false 11310276995380 181142113390562 0 1 a7
    (arc 194896477400625 176744765568566 560639351 4 120522365245243 1 c21o10p40 c21o10p28 c21o10p4 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 181142113390563 true 1237940039285244689716224694 12105955160871 1 0 a8
    (arc 194896477400625 181142113390563 560639351 10 22199111498499 0 c21o9p31 c21o9p10 c21o9p24 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 12105955160871 false 1307535010540394 9957100793561 0 1 a9
    (arc 194896477400625 12105955160871 560639351 11 113095646010633 1 c21o4p30 c21o4p21 c21o4p3 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 9957100793562 true 1237940039275237975033612774 128704537581399 0 0 a10
    (arc 194896477400625 9957100793562 560639351 31 112260916603251 1 c21o6p49 c21o6p12 c21o6p29 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 128704537581399 false 63030812099294895 92852157341643 1 0 a11
    (arc 194896477400625 128704537581399 560639351 95 46408977722952 1 c21o5p49 c21o5p44 c21o5p4 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 92852157341644 true 1237940038974046631737733584 133843082499473 1 1 a12
    (arc 194896477400625 92852157341644 560639351 4 145316586913712 0 c21o16p58 c21o16p45 c21o16p16 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 133843082499473 false 1206647803780373359 48103043775830 1 1 a13
    (arc 194896477400625 133843082499473 560639351 3 130738737737554 1 c21o14p48 c21o14p8 c21o14p33 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 48103043775831 true 1237940035685400756951517024 110100610380762 0 1 a14
    (arc 194896477400625 48103043775831 560639351 31 72772831071963 0 c21o7p32 c21o7p11 c21o7p22 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 110100610380762 false 8037811822645051775 54956024196524 0 0 a15
    (arc 194896477400625 110100610380762 560639351 31 78730942345101 1 c21o12p23 c21o12p10 c21o12p19 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 54956024196525 true 1237940026414449029748135424 8951832389250 1 0 a16
    (arc 194896477400625 54956024196525 560639351 31782 97243757289450 1 c21o2p14 c21o2p8 c21o2p11 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 8951832389250 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 8951832389250 560639351 3531 156585065375250 1 c21o3p8 c21o3p3 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 560639351 222475 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 560639351 93439891 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 560639351 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_96 (x : ℕ) (hx : x=2^591257351) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 191658052264592 0 1 a0
    (arc 194896477400625 1 591257351 1 40688215394873 1 c21o18p44 c21o18p0 c21o18p34 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 191658052264592 false 20614 121898521990148 0 0 a1
    (arc 194896477400625 191658052264592 591257351 2 69260409031816 1 c21o19p68 c21o19p15 c21o19p2 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 121898521990149 true 1237940039285380274897867374 11338467804273 0 0 a2
    (arc 194896477400625 121898521990149 591257351 5 66321321304827 0 c21o17p55 c21o17p29 c21o17p54 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 11338467804273 false 53327945 132817006838141 1 1 a3
    (arc 194896477400625 11338467804273 591257351 11 90846519185454 0 c21o13p52 c21o13p34 c21o13p37 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 132817006838142 true 1237940039285380273226843404 182473514077689 1 1 a4
    (arc 194896477400625 132817006838142 591257351 33 151848938519091 1 c21o8p49 c21o8p21 c21o8p29 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 182473514077689 false 40171771629 143367124391082 1 1 a5
    (arc 194896477400625 182473514077689 591257351 33 29081954777247 1 c21o11p50 c21o11p21 c21o11p27 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 143367124391083 true 1237940039285379518787939724 65375349911066 1 0 a6
    (arc 194896477400625 143367124391083 591257351 3 118803981379334 0 c21o15p40 c21o15p3 c21o15p28 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 65375349911066 false 11310276995380 23368774542437 1 1 a7
    (arc 194896477400625 65375349911066 591257351 3 157645503797743 0 c21o10p40 c21o10p0 c21o10p26 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 23368774542438 true 1237940039285244689716224694 142036940094621 1 0 a8
    (arc 194896477400625 23368774542438 591257351 12 152130096432249 0 c21o9p31 c21o9p30 c21o9p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 142036940094621 false 1307535010540394 130607301089186 0 0 a9
    (arc 194896477400625 142036940094621 591257351 11 38849368905633 0 c21o4p30 c21o4p0 c21o4p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 130607301089187 true 1237940039275237975033612774 119423752943274 1 1 a10
    (arc 194896477400625 130607301089187 591257351 33 102980131965126 0 c21o6p49 c21o6p28 c21o6p34 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 119423752943274 false 63030812099294895 102132941979768 0 1 a11
    (arc 194896477400625 119423752943274 591257351 100 55689762361077 0 c21o5p49 c21o5p42 c21o5p9 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 102132941979769 true 1237940038974046631737733584 143123867137598 1 1 a12
    (arc 194896477400625 102132941979769 591257351 4 154597371551837 1 c21o16p58 c21o16p54 c21o16p35 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 143123867137598 false 1206647803780373359 103787751604580 0 0 a13
    (arc 194896477400625 143123867137598 591257351 4 186423445566304 1 c21o14p48 c21o14p26 c21o14p14 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 103787751604581 true 1237940035685400756951517024 82258256466387 0 1 a14
    (arc 194896477400625 103787751604581 591257351 33 44930477157588 1 c21o7p32 c21o7p14 c21o7p17 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 82258256466387 false 8037811822645051775 110640732025274 1 0 a15
    (arc 194896477400625 82258256466387 591257351 33 134415650173851 0 c21o12p23 c21o12p6 c21o12p8 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 110640732025275 true 1237940026414449029748135424 120321248046750 1 0 a16
    (arc 194896477400625 110640732025275 591257351 33518 13716695546325 1 c21o2p14 c21o2p2 c21o2p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 120321248046750 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 120321248046750 591257351 3724 156585065375250 1 c21o3p8 c21o3p4 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 591257351 234625 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 591257351 98542891 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 591257351 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_99 (x : ℕ) (hx : x=2^609628151) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 58014753475592 1 0 a0
    (arc 194896477400625 1 609628151 1 62962098526373 1 c21o18p44 c21o18p0 c21o18p37 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 58014753475592 false 20614 144172405121648 0 0 a1
    (arc 194896477400625 58014753475592 609628151 2 130513587643441 0 c21o19p68 c21o19p21 c21o19p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 144172405121649 true 1237940039285380274897867374 106002471113148 0 1 a2
    (arc 194896477400625 144172405121649 609628151 6 83026733653452 1 c21o17p55 c21o17p43 c21o17p31 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 106002471113148 false 53327945 143953948403891 1 1 a3
    (arc 194896477400625 106002471113148 609628151 12 24024869790954 1 c21o13p52 c21o13p36 c21o13p2 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 143953948403892 true 1237940039285380273226843404 160199630946189 0 0 a4
    (arc 194896477400625 143953948403892 609628151 34 90595759907466 1 c21o8p49 c21o8p16 c21o8p25 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 160199630946189 false 40171771629 176777949088332 1 1 a5
    (arc 194896477400625 160199630946189 609628151 34 23513483994372 0 c21o11p50 c21o11p19 c21o11p24 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 176777949088333 true 1237940039285379518787939724 37532995996691 1 0 a6
    (arc 194896477400625 176777949088333 609628151 4 90961627464959 0 c21o15p40 c21o15p21 c21o15p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 37532995996691 false 11310276995380 84621953154062 1 0 a7
    (arc 194896477400625 37532995996691 609628151 4 179919386929243 1 c21o10p40 c21o10p22 c21o10p10 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 84621953154063 true 1237940039285244689716224694 142036940094621 1 1 a8
    (arc 194896477400625 84621953154063 609628151 12 152130096432249 0 c21o9p31 c21o9p23 c21o9p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 142036940094621 false 1307535010540394 164018125786436 0 0 a9
    (arc 194896477400625 142036940094621 609628151 11 33280898122758 1 c21o4p30 c21o4p0 c21o4p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 164018125786437 true 1237940039275237975033612774 113855282160399 1 1 a10
    (arc 194896477400625 164018125786437 609628151 34 136390956662376 0 c21o6p49 c21o6p31 c21o6p38 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 113855282160399 false 63030812099294895 29742821802393 0 1 a11
    (arc 194896477400625 113855282160399 609628151 102 100237528624077 0 c21o5p49 c21o5p2 c21o5p25 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 29742821802394 true 1237940038974046631737733584 187671633400598 1 1 a12
    (arc 194896477400625 29742821802394 609628151 3 82207251374462 1 c21o16p58 c21o16p5 c21o16p50 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 187671633400598 false 1206647803780373359 98219280821705 1 1 a13
    (arc 194896477400625 187671633400598 609628151 4 24937792862929 1 c21o14p48 c21o14p38 c21o14p27 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 98219280821706 true 1237940035685400756951517024 104532139597887 1 0 a14
    (arc 194896477400625 98219280821706 609628151 34 106183655769213 0 c21o7p32 c21o7p16 c21o7p20 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 104532139597887 false 8037811822645051775 27113670282149 0 1 a15
    (arc 194896477400625 104532139597887 609628151 34 50888588430726 1 c21o12p23 c21o12p9 c21o12p12 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 27113670282150 true 1237940026414449029748135424 148163601961125 0 1 a16
    (arc 194896477400625 27113670282150 609628151 34559 41559049460700 0 c21o2p14 c21o2p4 c21o2p9 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 148163601961125 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 148163601961125 609628151 3840 156585065375250 0 c21o3p8 c21o3p7 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 609628151 241915 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 609628151 101604691 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 609628151 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma cert21_104 (x : ℕ) (hx : x=2^640246151) :
    (Nat.digits 2 ((x*2^90).descFactorial 21 / 194896477400625)).count 1 % 2 = 0 := by
  have a0 : (0%194896477400625, (Nat.digits 2 (0/194896477400625)).count 1 % 2) = (0,0) := rfl
  have a1 := step x hx 1 true 1237940039285380274899124014 160103384494967 1 1 a0
    (arc 194896477400625 1 640246151 1 165050729545748 0 c21o18p44 c21o18p0 c21o18p42 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a2 := step x hx 160103384494967 false 20614 51364558740398 0 1 a1
    (arc 194896477400625 160103384494967 640246151 2 37705741262191 0 c21o19p68 c21o19p28 c21o19p27 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a3 := step x hx 51364558740399 true 1237940039285380274897867374 3913840093773 0 1 a2
    (arc 194896477400625 51364558740399 640246151 6 175834580034702 0 c21o17p55 c21o17p3 c21o17p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a4 := step x hx 3913840093773 false 53327945 162515517680141 0 1 a3
    (arc 194896477400625 3913840093773 640246151 12 42586439067204 0 c21o13p52 c21o13p40 c21o13p35 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a5 := step x hx 162515517680142 true 1237940039285380273226843404 58110999926814 1 1 a4
    (arc 194896477400625 162515517680142 640246151 36 183403606288716 1 c21o8p49 c21o8p30 c21o8p17 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a6 := step x hx 58110999926814 false 40171771629 167497164450207 1 0 a5
    (arc 194896477400625 58110999926814 640246151 36 14232699356247 0 c21o11p50 c21o11p32 c21o11p23 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a7 := step x hx 167497164450208 true 1237940039285379518787939724 121060057739816 1 0 a6
    (arc 194896477400625 167497164450208 640246151 4 174488689208084 1 c21o15p40 c21o15p26 c21o15p24 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a8 := step x hx 121060057739816 false 11310276995380 121745091706562 0 0 a7
    (arc 194896477400625 121060057739816 640246151 4 22146048081118 0 c21o10p40 c21o10p32 c21o10p31 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a9 := step x hx 121745091706563 true 1237940039285244689716224694 77071447627746 0 1 a8
    (arc 194896477400625 121745091706563 640246151 12 87164603965374 1 c21o9p31 c21o9p17 c21o9p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a10 := step x hx 77071447627746 false 1307535010540394 89771848681436 0 0 a9
    (arc 194896477400625 77071447627746 640246151 12 153931098418383 1 c21o4p30 c21o4p12 c21o4p7 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a11 := step x hx 89771848681437 true 1237940039275237975033612774 104574497522274 0 1 a10
    (arc 194896477400625 89771848681437 640246151 35 127110172024251 1 c21o6p49 c21o6p1 c21o6p44 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a12 := step x hx 104574497522274 false 63030812099294895 39023606440518 1 1 a11
    (arc 194896477400625 104574497522274 640246151 108 109518313262202 1 c21o5p49 c21o5p47 c21o5p32 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a13 := step x hx 39023606440519 true 1237940038974046631737733584 2055940638098 0 0 a12
    (arc 194896477400625 39023606440519 640246151 4 91488036012587 1 c21o16p58 c21o16p17 c21o16p15 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a14 := step x hx 2055940638098 false 1206647803780373359 153903988650455 0 0 a13
    (arc 194896477400625 2055940638098 640246151 4 80622500691679 0 c21o14p48 c21o14p7 c21o14p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a15 := step x hx 153903988650456 true 1237940035685400756951517024 76689785683512 0 0 a14
    (arc 194896477400625 153903988650456 640246151 36 78341301854838 0 c21o7p32 c21o7p21 c21o7p15 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a16 := step x hx 76689785683512 false 8037811822645051775 82798378110899 0 0 a15
    (arc 194896477400625 76689785683512 640246151 36 106573296259476 0 c21o12p23 c21o12p5 c21o12p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a17 := step x hx 82798378110900 true 1237940026414449029748135424 64636540218000 1 1 a16
    (arc 194896477400625 82798378110900 640246151 36295 152928465118200 0 c21o2p14 c21o2p12 c21o2p13 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a18 := step x hx 64636540218000 false 13803759753640703999 40896740075624 0 1 a17
    (arc 194896477400625 64636540218000 640246151 4032 156585065375250 0 c21o3p8 c21o3p0 c21o3p6 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a19 := step x hx 40896740075625 true 1237940030532432238137524224 176334908124375 1 0 a18
    (arc 194896477400625 40896740075625 640246151 254065 193430650218750 0 c21o1p2 c21o1p0 c21o1p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a20 := step x hx 176334908124375 false 2432902008176640000 0 1 0 a19
    (arc 194896477400625 176334908124375 640246151 106707691 185615692762500 1 c21o0p2 c21o0p0 c21o0p1 (by decide))
    (by decide) (by decide +kernel) (by decide)
  have a21 := step x hx 0 false 0 0 0 0 a20 (emptyRun 640246151 194896477400625) (by decide) (by decide +kernel) (by decide)
  rw [← unrolled21 x (2^90) (by rw [hx]; positivity) (by decide)]
  exact finish a21

def H1 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ ([2936, 12386, 21836, 31286, 40736, 50186, 78536, 116336, 125786, 144686, 163586, 191936] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2801)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2801)).choose k) = true

def H2 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ ([35066, 44516, 53966, 63416, 72866, 82316, 101216, 110666, 120116, 129566, 139016, 157916, 176816, 186266, 195716] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2801)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2801)).choose k) = true

def H3 : Prop :=
  ∀ q : ℕ, q % 198450 ∈ ([8606, 18056, 27506, 36956, 46406, 55856, 65306, 84206, 103106, 112556, 150356, 178706] : List ℕ) →
    ∃ k ∈ List.range' 1 (2 ^ (3240 * q + 2801)),
      OeisA249609.isEvil ((2 ^ (3240 * q + 2801)).choose k) = true

set_option maxRecDepth 4096 in
private lemma route (q : ℕ) (hq : q % 1890 = 1046) :
    q % 9450 ∈ ([1046, 4826] : List ℕ) ∨
    q % 198450 ∈ ([6716, 16166, 25616, 59636, 69086, 74756, 87986, 91766, 93656, 97436, 106886, 122006, 131456, 135236, 140906, 148466, 154136, 159806, 167366, 169256, 173036, 182486, 188156, 197606] : List ℕ) ∨
    q % 198450 ∈ ([2936, 12386, 21836, 31286, 40736, 50186, 78536, 116336, 125786, 144686, 163586, 191936] : List ℕ) ∨
    q % 198450 ∈ ([35066, 44516, 53966, 63416, 72866, 82316, 101216, 110666, 120116, 129566, 139016, 157916, 176816, 186266, 195716] : List ℕ) ∨
    q % 198450 ∈ ([8606, 18056, 27506, 36956, 46406, 55856, 65306, 84206, 103106, 112556, 150356, 178706] : List ℕ) := by
  have hf : ∀ j : Fin 105,
    ((1046 + 1890*j.val) % 9450) ∈ ([1046, 4826] : List ℕ) ∨
    (1046 + 1890*j.val) ∈ ([6716, 16166, 25616, 59636, 69086, 74756, 87986, 91766, 93656, 97436, 106886, 122006, 131456, 135236, 140906, 148466, 154136, 159806, 167366, 169256, 173036, 182486, 188156, 197606] : List ℕ) ∨
    (1046 + 1890*j.val) ∈ ([2936, 12386, 21836, 31286, 40736, 50186, 78536, 116336, 125786, 144686, 163586, 191936] : List ℕ) ∨
    (1046 + 1890*j.val) ∈ ([35066, 44516, 53966, 63416, 72866, 82316, 101216, 110666, 120116, 129566, 139016, 157916, 176816, 186266, 195716] : List ℕ) ∨
    (1046 + 1890*j.val) ∈ ([8606, 18056, 27506, 36956, 46406, 55856, 65306, 84206, 103106, 112556, 150356, 178706] : List ℕ) := by decide +kernel
  have h := hf ⟨(q/1890)%105, Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  rw [show 1046 + 1890 * (q/1890%105) = q%198450 by omega,
    show q%198450%9450 = q%9450 by omega] at h
  exact h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 q hq
  rcases route q hq with ha | hb | hc | hd | he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | ha
    · exact transfer20 q 3391751 (by omega) cert20_0
    · exact transfer20 q 15638951 (by omega) cert20_2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · exact transfer21 q 21762551 (by omega) cert21_3
    · exact transfer21 q 52380551 (by omega) cert21_8
    · exact transfer21 q 82998551 (by omega) cert21_13
    · exact transfer21 q 193223351 (by omega) cert21_31
    · exact transfer21 q 223841351 (by omega) cert21_36
    · exact transfer21 q 242212151 (by omega) cert21_39
    · exact transfer21 q 285077351 (by omega) cert21_46
    · exact transfer21 q 297324551 (by omega) cert21_48
    · exact transfer21 q 303448151 (by omega) cert21_49
    · exact transfer21 q 315695351 (by omega) cert21_51
    · exact transfer21 q 346313351 (by omega) cert21_56
    · exact transfer21 q 395302151 (by omega) cert21_64
    · exact transfer21 q 425920151 (by omega) cert21_69
    · exact transfer21 q 438167351 (by omega) cert21_71
    · exact transfer21 q 456538151 (by omega) cert21_74
    · exact transfer21 q 481032551 (by omega) cert21_78
    · exact transfer21 q 499403351 (by omega) cert21_81
    · exact transfer21 q 517774151 (by omega) cert21_84
    · exact transfer21 q 542268551 (by omega) cert21_88
    · exact transfer21 q 548392151 (by omega) cert21_89
    · exact transfer21 q 560639351 (by omega) cert21_91
    · exact transfer21 q 591257351 (by omega) cert21_96
    · exact transfer21 q 609628151 (by omega) cert21_99
    · exact transfer21 q 640246151 (by omega) cert21_104
  · exact h1 q hc
  · exact h2 q hd
  · exact h3 q he

end OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
