import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H3_R1_H3_R1
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.ModEq
-- Credit: @KoukiHama
/-
Conditional reduction for the ratio-four branch of Erdos 677, following PR 421834.
The sign tests were developed with Gemini and Codex. The Lean proof checks
the lists directly. In particular 71 occurs only in the second list (U).
The two small-prime lists for the two tests are disjoint. If both tests
fire, a prime >= 73 occurs or two distinct primes >= 41 occur, one >= 53.
When x and y are multiples of 3 and (x,y) is (2,3) or (23,22) modulo 25,
the first test fires unless both vanish modulo 7. Then the second fires.
The first test does not require the exceptional mod-7 symbol.
Here a sign is a product over primes >= 11 with odd valuation. The three
unstripped gcds have linear arguments 4x-y, 4x-y and 2x+y, respectively.
The two sign predictions are hypotheses. The local classifications and the
passage from the signs to lower bounds are proved below. No external table
or auxiliary assertion of local realizability is used in the proof.
-/
namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H3_R1_H3_R1_H3_R1

theorem rootAt {a b x l : ℕ} {y : ℤ}
    (h : l ∣ Int.gcd ((a:ℤ) * x^2 - b) y) :
    a * (x%l)^2 % l = b % l := by
  have h0 : (l:ℤ) ∣ (a:ℤ) * x^2 - b :=
    (Int.natCast_dvd_natCast.mpr h).trans (Int.gcd_dvd_left _ _)
  have h1 : b ≡ a*x^2 [MOD l] := by
    apply Int.natCast_modEq_iff.mp
    rw [Int.modEq_iff_dvd, Nat.cast_mul, Nat.cast_pow]
    exact h0
  exact (((Nat.mod_modEq x l).pow 2).mul_left a).trans h1.symm

theorem force {a b x : ℕ} {ps : List ℕ} {y c : ℤ}
    (small : ∀ l r : ℕ, l.Prime → 11 ≤ l → l < 73 → r < l →
      a*r^2 % l = b % l → l ∈ ps ∨ jacobiSym c l = 1)
    (j : ℕ) (hj : j = Int.gcd ((a:ℤ)*x^2-b) y)
    (hs : (∏ l ∈ j.primeFactors, if 11 ≤ l ∧ j.factorization l % 2 = 1
      then jacobiSym c l else 1) ≠ 1) :
    ∃ l : ℕ, l.Prime ∧ l ∣ j ∧ j.factorization l % 2 = 1 ∧ (73 ≤ l ∨ l ∈ ps) := by
  by_contra hn
  apply hs
  apply Finset.prod_eq_one
  intro l hl
  split
  · rename_i h
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hl
    have hn' : ¬ (73 ≤ l ∨ l ∈ ps) := fun hh => hn ⟨l,hp,hd,h.2,hh⟩
    have ub : l < 73 := lt_of_not_ge fun hB => hn' (Or.inl hB)
    exact (small l (x%l) hp h.1 ub (Nat.mod_lt _ hp.pos)
      (rootAt (a:=a) (b:=b) (x:=x) (y:=y) (hj ▸ hd))).resolve_left
        fun hm => hn' (Or.inr hm)
  · rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem table1 (l r : ℕ) (hp : l.Prime) (ll : 11 ≤ l)
    (ub : l < 73) (hr : r < l) (he : 13*r^2 % l = 7 % l) :
    l ∈ [53,67] ∨ jacobiSym (5) l = 1 := by
  have T : ∀ p : Fin 73, p.val.Prime → 11 ≤ p.val →
      ∀ z : Fin p.val, 13*z.val^2 % p.val = 7 % p.val →
      p.val = 11 ∨ p.val = 29 ∨ p.val = 41 ∨ p.val = 53 ∨ p.val = 67 ∨ p.val = 71 := by decide +kernel
  have h : l = 11 ∨ l = 29 ∨ l = 41 ∨ l = 53 ∨ l = 67 ∨ l = 71 := T ⟨l,ub⟩ hp ll ⟨r,hr⟩ he
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem table2 (l r : ℕ) (hp : l.Prime) (ll : 11 ≤ l)
    (ub : l < 73) (hr : r < l) (he : 3*r^2 % l = 1 % l) :
    l ∈ [61,71] ∨ jacobiSym (-10) l = 1 := by
  have T : ∀ p : Fin 73, p.val.Prime → 11 ≤ p.val →
      ∀ z : Fin p.val, 3*z.val^2 % p.val = 1 % p.val →
      p.val = 11 ∨ p.val = 13 ∨ p.val = 23 ∨ p.val = 37 ∨ p.val = 47 ∨ p.val = 59 ∨ p.val = 61 ∨ p.val = 71 := by decide +kernel
  have h : l = 11 ∨ l = 13 ∨ l = 23 ∨ l = 37 ∨ l = 47 ∨ l = 59 ∨ l = 61 ∨ l = 71 := T ⟨l,ub⟩ hp ll ⟨r,hr⟩ he
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem table3 (l r : ℕ) (hp : l.Prime) (ll : 11 ≤ l)
    (ub : l < 73) (hr : r < l) (he : 13*r^2 % l = 7 % l) :
    l ∈ [41] ∨ jacobiSym (-7) l = 1 := by
  have T : ∀ p : Fin 73, p.val.Prime → 11 ≤ p.val →
      ∀ z : Fin p.val, 13*z.val^2 % p.val = 7 % p.val →
      p.val = 11 ∨ p.val = 29 ∨ p.val = 41 ∨ p.val = 53 ∨ p.val = 67 ∨ p.val = 71 := by decide +kernel
  have h : l = 11 ∨ l = 29 ∨ l = 41 ∨ l = 53 ∨ l = 67 ∨ l = 71 := T ⟨l,ub⟩ hp ll ⟨r,hr⟩ he
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem table4 (l r : ℕ) (hp : l.Prime) (ll : 11 ≤ l)
    (ub : l < 73) (hr : r < l) (he : 1*r^2 % l = 2 % l) :
    l ∈ [47] ∨ jacobiSym (-21) l = 1 := by
  have T : ∀ p : Fin 73, p.val.Prime → 11 ≤ p.val →
      ∀ z : Fin p.val, 1*z.val^2 % p.val = 2 % p.val →
      p.val = 17 ∨ p.val = 23 ∨ p.val = 31 ∨ p.val = 41 ∨ p.val = 47 ∨ p.val = 71 := by decide +kernel
  have h : l = 17 ∨ l = 23 ∨ l = 31 ∨ l = 41 ∨ l = 47 ∨ l = 71 := T ⟨l,ub⟩ hp ll ⟨r,hr⟩ he
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

def H1 : Prop :=
  let Z := fun x : ℕ => x^2-4
  let Q := fun x : ℕ => x*(x^2-1)*(x^2-9)
  let tagged := fun (u v a b c d : ℕ) =>
    (u,v)∈[(0,1),(0,3),(0,13),(0,15),(8,5),(8,7),(8,9),(8,11)] ∧
    (((a,b)∈[(0,0),(0,3),(0,6),(1,7),(3,0),(3,3),(3,6),(6,0),(6,3),(6,6),(8,2)] ∧
      (c,d)∈[(2,3),(3,2),(7,18),(8,17),(17,8),(18,7),(22,23),(23,22)]) ∨
     ((a,b)∈[(1,8),(2,7),(2,8),(7,1),(7,2),(8,1)] ∧
      (c,d)∈[(0,0),(5,20),(10,15),(15,10),(20,5)]))
  let V := fun x y : ℕ => Int.gcd (13*(x:ℤ)^2-7) (4*(x:ℤ)-y)
  let R := fun x y : ℕ => if 3 ∣ x then 0 else (V x y).factorization 3
  let S := fun (c : ℤ) (j : ℕ) => (∏ l ∈ j.primeFactors, if 11 ≤ l ∧ j.factorization l % 2 = 1
      then jacobiSym c l else 1)
  ∀ x y p q : ℕ, 4≤x → x+7≤y → Nat.gcd q p=1 →
    Z x*p=Z y*q → Q y*p=4*Q x*q →
    tagged (x%16) (y%16) (x%9) (y%9) (x%25) (y%25) →
    ((if 3 ∣ x then 1 else 0) + (if ¬ (5 ∣ x) ∧ x%25 ∉ [2,23] then 1 else 0)
      + R x y + (if x%7=0 ∧ y%7=0 then 1 else 0))%2=1 → S 5 (V x y) = -1

def H2 : Prop :=
  let Z := fun x : ℕ => x^2-4
  let Q := fun x : ℕ => x*(x^2-1)*(x^2-9)
  let tagged := fun (u v a b c d : ℕ) =>
    (u,v)∈[(0,1),(0,3),(0,13),(0,15),(8,5),(8,7),(8,9),(8,11)] ∧
    (((a,b)∈[(0,0),(0,3),(0,6),(1,7),(3,0),(3,3),(3,6),(6,0),(6,3),(6,6),(8,2)] ∧
      (c,d)∈[(2,3),(3,2),(7,18),(8,17),(17,8),(18,7),(22,23),(23,22)]) ∨
     ((a,b)∈[(1,8),(2,7),(2,8),(7,1),(7,2),(8,1)] ∧
      (c,d)∈[(0,0),(5,20),(10,15),(15,10),(20,5)]))
  let U := fun x y : ℕ => Int.gcd (3*(x:ℤ)^2-1) (4*(x:ℤ)-y)
  let V := fun x y : ℕ => Int.gcd (13*(x:ℤ)^2-7) (4*(x:ℤ)-y)
  let W := fun x y : ℕ => Int.gcd (1*(x:ℤ)^2-2) (2*(x:ℤ)+y)
  let R := fun x y : ℕ => if 3 ∣ x then 0 else (V x y).factorization 3
  let S := fun (c : ℤ) (j : ℕ) => (∏ l ∈ j.primeFactors, if 11 ≤ l ∧ j.factorization l % 2 = 1
      then jacobiSym c l else 1)
  ∀ x y p q : ℕ, 4≤x → x+7≤y → Nat.gcd q p=1 →
    Z x*p=Z y*q → Q y*p=4*Q x*q →
    tagged (x%16) (y%16) (x%9) (y%9) (x%25) (y%25) →
    (x%7,y%7) ∉ [(3,1),(4,6)] ∧
    ((if (x%9,y%9) ∈ [(2,8),(7,1)] then 1 else 0) + R x y +
      (if (x%7,y%7) ∈ [(0,2),(0,3),(0,4),(0,5),(1,2),(1,6),(2,3),(2,5),(2,6),
        (3,0),(3,2),(3,3),(4,0),(4,4),(4,5),(5,1),(5,2),(5,4),(6,1),(6,5)]
       then 0 else 1))%2=1 →
    S (-10) (U x y) * S (-7) (V x y) * S (-21) (W x y) = -1

def H3 : Prop :=
  let Z := fun x : ℕ => x^2-4
  let Q := fun x : ℕ => x*(x^2-1)*(x^2-9)
  let tagged := fun (u v a b c d : ℕ) =>
    (u,v)∈[(0,1),(0,3),(0,13),(0,15),(8,5),(8,7),(8,9),(8,11)] ∧
    (((a,b)∈[(0,0),(0,3),(0,6),(1,7),(3,0),(3,3),(3,6),(6,0),(6,3),(6,6),(8,2)] ∧
      (c,d)∈[(2,3),(3,2),(7,18),(8,17),(17,8),(18,7),(22,23),(23,22)]) ∨
     ((a,b)∈[(1,8),(2,7),(2,8),(7,1),(7,2),(8,1)] ∧
      (c,d)∈[(0,0),(5,20),(10,15),(15,10),(20,5)]))
  let U := fun x y : ℕ => Int.gcd (3*(x:ℤ)^2-1) (4*(x:ℤ)-y)
  let V := fun x y : ℕ => Int.gcd (13*(x:ℤ)^2-7) (4*(x:ℤ)-y)
  let W := fun x y : ℕ => Int.gcd (1*(x:ℤ)^2-2) (2*(x:ℤ)+y)
  let R := fun x y : ℕ => if 3 ∣ x then 0 else (V x y).factorization 3
  let G := fun (j : ℕ) (ps : List ℕ) =>
    ∃ l : ℕ, l.Prime ∧ l ∣ j ∧ j.factorization l % 2 = 1 ∧ (73 ≤ l ∨ l ∈ ps)
  ∀ x y p q : ℕ, 4≤x → x+7≤y → Nat.gcd q p=1 →
    Z x*p=Z y*q → Q y*p=4*Q x*q →
    tagged (x%16) (y%16) (x%9) (y%9) (x%25) (y%25) →
    (∃ t : ℤ, 0<t ∧ (Nat.gcd x y:ℤ)*t=4*(x:ℤ)-y ∧
      ∀ n r : ℤ, ((n=p-(q:ℤ) ∧ r=1) ∨ (n=11*(p:ℤ)+4*q ∧ r=7) ∨
          (n=3*(p:ℤ)+4*q ∧ r=15)) →
        (∀ P : ℕ, Nat.Prime P → ∀ j : ℕ, n≠(P:ℤ)^j) ∧
        ∃ d e : ℤ, d=(Int.gcd (n*r) t:ℤ) ∧ n*r=d*e ∧ 0<d ∧
          (x:ℤ)^270<d^1000 ∧ d^1000<(x:ℤ)^292 ∧ 0<e ∧ (x:ℤ)^133<e^1000) →
    (((if 3 ∣ x then 1 else 0) + (if ¬ (5 ∣ x) ∧ x%25 ∉ [2,23] then 1 else 0)
      + R x y + (if x%7=0 ∧ y%7=0 then 1 else 0))%2=1 → G (V x y) [53,67]) →
    ((x%7,y%7) ∉ [(3,1),(4,6)] ∧
    ((if (x%9,y%9) ∈ [(2,8),(7,1)] then 1 else 0) + R x y +
      (if (x%7,y%7) ∈ [(0,2),(0,3),(0,4),(0,5),(1,2),(1,6),(2,3),(2,5),(2,6),
        (3,0),(3,2),(3,3),(4,0),(4,4),(4,5),(5,1),(5,2),(5,4),(6,1),(6,5)]
       then 0 else 1))%2=1 →
      G (U x y) [61,71] ∨ G (V x y) [41] ∨ G (W x y) [47]) →
    x≤2^251840000+4

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H3_R1_H3_R1.H3 := by
  intro signV signP exclude k hok x y p q hx hy cop hz hq hit sizes
  obtain ⟨⟨hx2,hy2,_⟩,⟨hx3,hy3,_⟩,⟨hx5,hy5,_⟩⟩ := hit
  have tag := hok.1
  rw [hx2, hy2, hx3, hy3, hx5, hy5] at tag
  refine exclude x y p q hx hy cop hz hq tag sizes ?_ ?_
  · intro hv
    have hs := signV x y p q hx hy cop hz hq tag hv
    exact force (x:=x) (y:=4*(x:ℤ)-y) table1 _ rfl
      (fun h => (by decide : (-1:ℤ) ≠ 1) (hs.symm.trans h))
  · intro ht
    have hs := signP x y p q hx hy cop hz hq tag ht
    have factors (a b c : ℤ) (h : a*b*c = -1) : a ≠ 1 ∨ b ≠ 1 ∨ c ≠ 1 := by
      by_cases ha : a = 1
      · by_cases hb : b = 1
        · right
          right
          intro hc
          rw [ha,hb,hc] at h
          norm_num at h
        · exact Or.inr (Or.inl hb)
      · exact Or.inl ha
    rcases factors _ _ _ hs with hu|hv|hw
    · exact Or.inl (force (x:=x) (y:=4*(x:ℤ)-y) table2 _ rfl hu)
    · exact Or.inr (Or.inl (force (x:=x) (y:=4*(x:ℤ)-y) table3 _ rfl hv))
    · exact Or.inr (Or.inr (force (x:=x) (y:=2*(x:ℤ)+y) table4 _ rfl hw))

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H3_R1_H3_R1_H3_R1

