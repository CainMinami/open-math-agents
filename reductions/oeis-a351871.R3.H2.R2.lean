import OMAReductions.R_oeis_a351871_R3

-- Reduction oeis-a351871.R3.H2.R2 of step oeis-a351871.R3.H2
-- Credit: @Kaylar469

/-!
# A351871 mixed branch. Effective periods and bounded tests

An escaping orbit with periodic smaller factors has positive arithmetic
increments over the same period p. Normalize each pair sum by the
sum of its increments. The smallest increment is at most p 2^(p+1).
At each phase either the smaller divisor or the new increment
divides every increment. The R3 rounding mesh applied at just the
small divisors gives an explicit bound of order 2^(p^2+O(p log p))
for every effective divisor.
Extending the arithmetic progressions through zero gives a true mixed
orbit that crosses the top of that finite box in its first step.
A determinant test on the affine rows is exact, even for proportional
inputs with unbounded ordinary gcd. The last theorem proves necessity.

The displacement argument is from R1.H2.R1, and the mesh construction
and the finite-prefix weight criterion are from the parent R3.
-/

namespace OMA.R_oeis_a351871_R3_H2_R2
open Finset OMA.S_oeis_a351871 OMA.R_oeis_a351871_R3

/-- The smaller factors eventually repeat, even if the true gcds grow. -/
def H1 : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → ¬ (Odd x ∧ Odd y) →
    let X := term x y
    let d := fun i => min ((X i).gcd (X (i+1))) ((X i+X (i+1))/(X i).gcd (X (i+1)))
    ∃ N p : ℕ, 0 < p ∧ ∀ i ≥ N, d (i+p) = d i

/-- Everything after the quantifier over p is bounded or explicitly
computed from p and the starting pair. Test only upward crossings. -/
def H2 : Prop :=
  ∀ p : ℕ, 0 < p →
    let B := (8*(p*2^(p+1)))^(p+2)
    ∀ x ≤ B, ∀ y ≤ B, 0 < x → 0 < y → ¬ (Odd x ∧ Odd y) →
      let X := term x y
      let L := p
      let v := fun i => X (i+L) - X i
      B < X 2 → 0 < v 0 → 0 < v 1 → v L = v 0 → v (L+1) = v 1 →
      (∀ i < L, ∀ k ≤ 2*((X i:ℤ)*v (i+1)-(X (i+1):ℤ)*v i).natAbs+2,
        let a := X i + k*v i
        let b := X (i+1) + k*v (i+1)
        let g := a.gcd b
        g + (a+b)/g = X (i+2) + k*v (i+2)) → False

theorem all_positive {X d Z : ℕ → ℕ} {p : ℕ} (hp : 0 < p)
    (pos : ∀ i, 0 < X i) (per : Function.Periodic X p)
    (e : ∀ i, d i * X (i+2) = X i + X (i+1)) (nz : ∃ i, 0 < Z (X i))
    (sub : ∀ i < p, d i * Z (X (i+2)) ≤ Z (X i) + Z (X (i+1))) :
    ∀ n, 0 < Z (X n) := by
  let R (x : ℕ) : ℚ := (Z x : ℚ) / x
  obtain ⟨i,hi,top⟩ := exists_max_image (range p) (fun k => R (X (k+2)))
    ⟨0,mem_range.mpr hp⟩
  have bound (n : ℕ) : Z (X n) * X (i+2) ≤ Z (X (i+2)) * X n := by
    obtain ⟨k,hk,h⟩ := shifted_cover hp per n
    have le : R (X n) ≤ R (X (i+2)) := by rw [h]; exact top k (mem_range.mpr hk)
    have h₁ : 0 < (X n : ℚ) := by exact_mod_cast pos n
    have h₂ : 0 < (X (i+2) : ℚ) := by exact_mod_cast pos (i+2)
    exact_mod_cast (div_le_div_iff₀ h₁ h₂).mp le
  obtain ⟨m,hm⟩ := nz
  have high : 0 < Z (X (i+2)) := Nat.pos_of_mul_pos_right
    ((Nat.mul_pos hm (pos (i+2))).trans_le (bound m))
  let good (j : ℕ) := Z (X j) * X (i+2) = Z (X (i+2)) * X j
  have back (n : ℕ) (h : good (n+2)) : good (n+1) := by
    let k := n%p
    have small : k < p := Nat.mod_lt _ hp
    have same (t : ℕ) : X (n+t) = X (k+t) := by
      have h' := per.nsmul (n/p) (k+t)
      rw [smul_eq_mul,show k+t+n/p*p=n+t by
        have := Nat.mod_add_div n p
        unfold k
        rw [mul_comm (n/p)]
        omega] at h'
      exact h'
    unfold good at *
    rw [same 2] at h
    rw [same 1]
    linarith only [bound k,bound (k+1),Nat.mul_le_mul_right (X (i+2)) (sub k small),
      congrArg (Z (X (i+2)) * ·) (e k),congrArg (d k * ·) h]
  have reach (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hb : good b) : good a := by
    induction b,hab using Nat.le_induction with
    | base => exact hb
    | succ b le ih =>
      apply ih
      have := back (b-1)
      rw [show b-1+2=b+1 by omega,show b-1+1=b by omega] at this
      exact this hb
  intro n
  have g : good (n+p) := by
    have hn : n+p ≤ i+2+(n+p)*p := by
      have := Nat.le_mul_of_pos_right (n+p) hp
      omega
    apply reach _ _ (by omega) hn
    unfold good
    have h := per.nsmul (n+p) (i+2)
    rw [smul_eq_mul] at h
    rw [h]
  unfold good at g
  rw [per] at g
  exact Nat.pos_of_mul_pos_right (show 0 < Z (X n)*X (i+2) by rw [g]; exact Nat.mul_pos high (pos n))

/-- A large divisor is allowed only if its output is small. Such
    outputs need no grid coordinate, whatever the divisor size. -/
theorem label_bound {X d : ℕ → ℕ} {p B : ℕ} (pb : 0<B) (hp : 0 < p)
    (pos : ∀ i, 0 < X i) (per : Function.Periodic X p) (hd : ∀ i, 0 < d i)
    (e : ∀ i, d i * X (i+2) = X i + X (i+1))
    (small : ∀ i, d i ≤ B ∨ X (i+2) ≤ B) :
    ∀ i, d i < (8*B)^(p+2) := by
  obtain ⟨m,_,top⟩ := exists_max_image (range p) (fun k => X (k+2)) ⟨0,mem_range.mpr hp⟩
  let M := X (m+2)
  have hm : 0 < M := pos _
  have bound (n : ℕ) : X n ≤ M := by
    obtain ⟨i,hi,h⟩ := shifted_cover hp per n
    rw [h]
    exact top _ (mem_range.mpr hi)
  intro h
  by_contra! bad
  let S := (range p).filter fun i => d i ≤ B
  let K := ∏ i ∈ S, 8*d i
  have hK : K = ∏ i ∈ S, 8*d i := rfl
  have size : K ≤ (8*B)^p := by
    have cs : S.card ≤ p := by
      simpa only [card_range] using card_le_card (filter_subset (fun i => d i ≤ B) (range p))
    calc
      K ≤ ∏ _i ∈ S, (8*B) := prod_le_prod' (fun i hi =>
          Nat.mul_le_mul_left 8 (mem_filter.mp hi).2)
      _ = (8*B)^S.card := prod_const _
      _ ≤ (8*B)^p := Nat.pow_le_pow_right (by omega) cs
  have huge : 8*K*B < M := by
    have low := Nat.le_mul_of_pos_right (d h) (pos (h+2))
    rw [e h] at low
    rw [pow_succ,pow_succ] at bad
    have sq : 8≤8*B := by omega
    have v := Nat.mul_le_mul_left ((8*B)^p*(8*B)) sq
    have w := Nat.mul_le_mul_right (8*B) size
    linarith only [bad,sq,v,w,low,bound h,bound (h+1),hm]

  obtain ⟨j,l,hl,hj,matchBox⟩ := boxes X d hd M hm S K hK
  let Z (x : ℕ) := j*x/M - l*x/M
  have nonzero : 0 < Z (X (m+2)) := by
    change 0 < j*M/M - l*M/M
    rw [Nat.mul_div_cancel _ hm, Nat.mul_div_cancel _ hm]
    omega
  have zeroCase (i : ℕ) (hi : i < p) (hs : i ∉ S) :
      Z (X (i+2)) = 0 ∧ 8*(j-l)*X (i+2) < 8*M*Z (X (i+2)) + M := by
    have xe := (small i).resolve_left (fun l => hs (mem_filter.mpr ⟨mem_range.mpr hi,l⟩))
    have z : 8*j*X (i+2) < M := lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hj) xe) huge
    have z' : j*X (i+2)/M = 0 := Nat.div_eq_of_lt (by linarith only [z])
    simp only [Z,z',Nat.zero_sub,mul_zero,zero_add]
    exact ⟨trivial, lt_of_le_of_lt (by gcongr;exact Nat.sub_le j l) z⟩
  have lower (k : ℕ) : 8*(j-l)*X k < 8*M*Z (X k) + M := by
    obtain ⟨i,hi,h⟩ := shifted_cover hp per k
    rw [h]
    by_cases hs : i ∈ S
    · exact (round_active hl hm (hd i) (matchBox i hs)).2
    · exact (zeroCase i hi hs).2
  have sub (i : ℕ) (hi : i < p) : d i * Z (X (i+2)) ≤ Z (X i) + Z (X (i+1)) := by
    by_cases hs : i ∈ S
    · have up : 8*M*d i*Z (X (i+2)) < 8*(j-l)*d i*X (i+2)+M :=
        (round_active hl hm (hd i) (matchBox i hs)).1
      by_contra! bad
      have bad' : Z (X i)+Z (X (i+1))+1 ≤ d i*Z (X (i+2)) := bad
      linarith only [up,lower i,lower (i+1),hm,congrArg (8*(j-l)* ·) (e i),
        Nat.mul_le_mul_left (8*M) bad']
    · rw [(zeroCase i hi hs).1,mul_zero]
      exact Nat.zero_le _
  have good := all_positive hp pos per e ⟨m+2,nonzero⟩ sub
  have sm (i : ℕ) (hi : i<p) : d i ≤ B := by
    by_contra! big
    have hs : i ∉ S := fun s => big.not_ge (mem_filter.mp s).2
    exact (good (i+2)).ne' (zeroCase i hi hs).1
  have e' := e (h%p)
  have s (j : ℕ) : X (h%p+j) = X (h+j) := by
    have w := per.nsmul (h/p) (h%p+j)
    rw [smul_eq_mul,show h%p+j+h/p*p=h+j by
      rw [mul_comm (h/p)]
      have := Nat.mod_add_div h p
      omega] at w
    exact w.symm
  rw [s 2,s 1,show X (h%p) = X h from s 0] at e'
  have eq := Nat.eq_of_mul_eq_mul_right (pos (h+2)) (e'.trans (e h).symm)
  have ab := sm (h%p) (Nat.mod_lt _ hp)
  have big : B < (8*B)^(p+2) := by
    have w := Nat.pow_le_pow_right (show 0<8*B by omega) (show 1 ≤ p+2 by omega)
    rw [pow_one] at w
    omega
  omega

theorem extend {a b u v z w : ℕ} (ha : 0<a)
    (check : ∀ k ≤ 2*((a:ℤ)*v-(b:ℤ)*u).natAbs+2,
      let c := a+k*u
      let d := b+k*v
      let g := c.gcd d
      g+(c+d)/g = z+k*w) :
    ∀ k, let c := a+k*u
         let d := b+k*v
         let g := c.gcd d
         g+(c+d)/g = z+k*w := by
  let M := ((a:ℤ)*v-(b:ℤ)*u).natAbs
  let G k := (a+k*u).gcd (b+k*v)
  let F k := G k + ((a+k*u)+(b+k*v))/G k
  have spec (k : ℕ) : G k * F k = G k^2+(a+k*u)+(b+k*v) := by
    have e : G k ∣ (a+k*u)+(b+k*v) := Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    unfold F
    rw [mul_add,Nat.mul_div_cancel' e]
    ring
  have pos (k : ℕ) : 0 < G k := Nat.gcd_pos_of_pos_left _ (by omega)
  change ∀ k ≤ 2*M+2, F k = z+k*w at check
  change ∀ k, F k = z+k*w
  intro k
  by_cases zero : (a:ℤ)*v-(b:ℤ)*u=0
  · have eq : a*v=b*u := by exact_mod_cast sub_eq_zero.mp zero
    have scale (j) : a * F j = (a+j*u)*a.gcd b + a*((a+b)/a.gcd b) := by
      have cross : a*(b+j*v)=(a+j*u)*b := by linear_combination (norm := ring) j*eq
      have ge : a * G j = (a+j*u)*a.gcd b := by
        unfold G
        rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, cross, mul_comm a (a+j*u)]
      have q : ((a+j*u)+(b+j*v))/G j = (a+b)/a.gcd b := by
        apply Nat.eq_of_mul_eq_mul_left (pos j)
        apply Nat.eq_of_mul_eq_mul_left ha
        rw [Nat.mul_div_cancel' (Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) :
            G j ∣ _),← mul_assoc,ge,mul_assoc,
            Nat.mul_div_cancel' (Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))]
        rw [mul_add,cross]; ring
      unfold F
      rw [mul_add,ge,q]
    have e₀ := scale 0
    have e₁ := scale 1
    rw [check 0 (by omega)] at e₀
    rw [check 1 (by omega)] at e₁
    apply Nat.eq_of_mul_eq_mul_left ha
    linear_combination (norm := ring) scale k - k*e₁ + k*e₀ - e₀
  have pm : 0 < M := Int.natAbs_pos.mpr zero
  have dvd (j) : G j ∣ M := by
    apply Int.natCast_dvd.mp
    have h₁ : (G j : ℤ) ∣ (a+j*u : ℕ) := by exact_mod_cast Nat.gcd_dvd_left (a+j*u) (b+j*v)
    have h₂ : (G j : ℤ) ∣ (b+j*v : ℕ) := by exact_mod_cast Nat.gcd_dvd_right (a+j*u) (b+j*v)
    have e : (a:ℤ)*v-b*u = ((a+j*u : ℕ):ℤ)*v - ((b+j*v : ℕ):ℤ)*u := by push_cast; ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)
  have cycle (i j : ℕ) : G (i+j*M) = G i := by
    have d₁ : G (i+j*M) ∣ j*M := dvd_mul_of_dvd_right (dvd _) _
    have d₂ : G i ∣ j*M := dvd_mul_of_dvd_right (dvd _) _
    apply Nat.dvd_antisymm
    · have l : G (i+j*M) ∣ a+(i+j*M)*u := Nat.gcd_dvd_left _ _
      have r : G (i+j*M) ∣ b+(i+j*M)*v := Nat.gcd_dvd_right _ _
      rw [add_mul,← add_assoc] at l r
      exact Nat.dvd_gcd ((Nat.dvd_add_left (dvd_mul_of_dvd_left d₁ u)).mp l)
        ((Nat.dvd_add_left (dvd_mul_of_dvd_left d₁ v)).mp r)
    · apply Nat.dvd_gcd
      · rw [add_mul,← add_assoc]
        exact dvd_add (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left d₂ _)
      · rw [add_mul,← add_assoc]
        exact dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_left d₂ _)
  let r := k%M
  have lo : r < M := Nat.mod_lt _ pm
  have f := spec r
  have g := spec (r+1*M)
  rw [check r (by omega)] at f
  rw [check _ (by omega),cycle] at g
  have slope : G r * w = u+v := by
    apply Nat.eq_of_mul_eq_mul_left pm
    linear_combination (norm := ring) g - f
  have ge : G k = G r := by
    have h := cycle r (k/M)
    rwa [mul_comm (k/M), show r+M*(k/M)=k from Nat.mod_add_div k M] at h
  have affine : G r * z = G r^2+a+b := by
    linear_combination (norm := ring) f - r*slope
  apply Nat.eq_of_mul_eq_mul_left (pos k)
  rw [spec,ge]
  linear_combination (norm := ring) -affine - k*slope

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c8da13c586e6b126724d83a49188db976fd7f65/reductions/oeis-a351871.R1.H2.R1.lean#L40-L44 (via LTS Wiki)
theorem plateau (f : ℕ → ℕ) (h : Antitone f) : ∃ i, ∀ j ≥ i, f j = f i := by
  classical
  have found : ∃ m, ∃ i, f i = m := ⟨_, 0, rfl⟩
  obtain ⟨i, hi⟩ := Nat.find_spec found
  exact ⟨i, fun j hj => le_antisymm (h hj) (hi ▸ Nat.find_min' found ⟨j,rfl⟩)⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c8da13c586e6b126724d83a49188db976fd7f65/reductions/oeis-a351871.R1.H2.R1.lean#L47-L72 (via LTS Wiki)
private theorem parallel_sign {a b c d : ℤ} (h : a*d = b*c)
    (hc : Int.gcd a b = Int.gcd c d) :
    ∃ k : ℤ, k*k = 1 ∧ c = k*a ∧ d = k*b := by
  by_cases hz : Int.gcd a b = 0
  · obtain ⟨ha,hb⟩ := Int.gcd_eq_zero_iff.mp hz
    obtain ⟨hc',hd⟩ := Int.gcd_eq_zero_iff.mp (hc ▸ hz)
    exact ⟨1, rfl, by simp [ha,hc'], by simp [hb,hd]⟩
  let s := Int.gcdA a b
  let t := Int.gcdB a b
  have bez : (Int.gcd a b : ℤ) = a*s+b*t := Int.gcd_eq_gcd_ab a b
  have hc' : (Int.gcd a b : ℤ) ∣ c := hc ▸ Int.gcd_dvd_left c d
  have hd' : (Int.gcd a b : ℤ) ∣ d := hc ▸ Int.gcd_dvd_right c d
  obtain ⟨k,hk⟩ := dvd_add (dvd_mul_of_dvd_left hc' s) (dvd_mul_of_dvd_left hd' t)
  have hn : (Int.gcd a b : ℤ) ≠ 0 := by exact_mod_cast hz
  have h₁ : c = k*a := by
    apply mul_left_cancel₀ hn
    linear_combination c*bez + a*hk - t*h
  have h₂ : d = k*b := by
    apply mul_left_cancel₀ hn
    linear_combination d*bez + b*hk + s*h
  have hh := hc.symm
  rw [h₁,h₂,Int.gcd_mul_left] at hh
  have habs := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hz)
    (show k.natAbs * Int.gcd a b = 1 * Int.gcd a b by simpa using hh)
  refine ⟨k, ?_, h₁, h₂⟩
  rcases Int.natAbs_eq_iff.mp habs with hk | hk <;> rw [hk] <;> decide
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c8da13c586e6b126724d83a49188db976fd7f65/reductions/oeis-a351871.R1.H2.R1.lean#L75-L91 (via LTS Wiki)
private theorem propagate {g : ℕ → ℕ} (pos : ∀ n, 0 < g n) {u v : ℕ → ℤ}
    (hu : ∀ n, (g n : ℤ)*u (n+2) = u n + u (n+1))
    (hv : ∀ n, (g n : ℤ)*v (n+2) = v n + v (n+1))
    (k : ℤ) (i : ℕ) (h : v i = k*u i ∧ v (i+1) = k*u (i+1)) : ∀ n, v n = k*u n := by
  have back (n : ℕ) (h₁ : v (n+1) = k*u (n+1)) (h₂ : v (n+2) = k*u (n+2)) : v n = k*u n := by
    linear_combination k*hu n - hv n + (g n : ℤ)*h₂ - h₁
  have zero : v 0 = k*u 0 ∧ v 1 = k*u 1 := by
    induction i with
    | zero => exact h
    | succ i ih => exact ih ⟨back i h.1 h.2, h.1⟩
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact zero.1
  | one => exact zero.2
  | more n ih jh =>
    apply mul_left_cancel₀ (show (g n : ℤ) ≠ 0 by exact_mod_cast (pos n).ne')
    linear_combination hv n - k*hu n + ih + jh
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c8da13c586e6b126724d83a49188db976fd7f65/reductions/oeis-a351871.R1.H2.R1.lean#L95-L143 (via LTS Wiki)
theorem displacement_sign {g : ℕ → ℕ} {p : ℕ} (pos : ∀ n, 0 < g n)
    (period : ∀ n, g (n+p) = g n) (nonunit : ∀ i, ∃ j ≥ i, 1 < g j)
    {u : ℕ → ℤ} (hu : ∀ n, (g n : ℤ)*u (n+2) = u n + u (n+1)) :
    ∃ k : ℤ, k*k=1 ∧ ∀ n, u (n+p)=k*u n := by
  let v n := u (n+p)
  have hv (n) : (g n : ℤ)*v (n+2) = v n + v (n+1) := by
    simpa only [v, Nat.add_right_comm n _ p, period] using hu (n+p)
  let W n := u n * v (n+1) - u (n+1) * v n
  have det (n) : (g n : ℤ)*W (n+1) = -W n := by
    dsimp [W]
    linear_combination u (n+1)*hv n - v (n+1)*hu n
  have area (n) : g n * (W (n+1)).natAbs = (W n).natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] using congrArg Int.natAbs (det n)
  have down : Antitone (fun n => (W n).natAbs) := antitone_nat_of_succ_le fun n => by
    rw [← area n]
    exact Nat.le_mul_of_pos_left _ (pos n)
  let C n := Int.gcd (u n) (u (n+1))
  have content : Antitone C := antitone_nat_of_succ_le fun n => by
    have ha : (C (n+1) : ℤ) ∣ u (n+1) := Int.gcd_dvd_left ..
    have hb : (C (n+1) : ℤ) ∣ u (n+2) := Int.gcd_dvd_right ..
    have hd : (C (n+1) : ℤ) ∣ u n := by
      have := dvd_sub (dvd_mul_of_dvd_right hb (g n : ℤ)) ha
      simpa only [hu n, add_sub_cancel_right] using this
    have hdvd : C (n+1) ∣ C n := Int.ofNat_dvd.mp (Int.dvd_coe_gcd hd ha)
    by_cases h0 : C n = 0
    · obtain ⟨hx,hy⟩ := Int.gcd_eq_zero_iff.mp h0
      have hgz : (g n : ℤ) ≠ 0 := by exact_mod_cast (pos n).ne'
      have hz := hu n
      rw [hx,hy,add_zero,mul_eq_zero] at hz
      simp [C,hy,hz.resolve_left hgz]
    · exact Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd
  obtain ⟨i,hi⟩ := plateau _ down
  obtain ⟨j,hj⟩ := plateau _ content
  obtain ⟨n,hn,hg⟩ := nonunit (max i j)
  have aa := area n
  rw [hi n (by omega), hi (n+1) (by omega)] at aa
  have small : W n = 0 := by
    apply Int.natAbs_eq_zero.mp
    rw [hi n (by omega)]
    nlinarith [Nat.mul_le_mul_right (W i).natAbs (show 2 ≤ g n by omega)]
  obtain ⟨k,hk,ha,hb⟩ := parallel_sign (sub_eq_zero.mp small)
    (by simpa only [v, C, Nat.add_right_comm n 1 p] using
          (show C n = C (n+p) by rw [hj n (by omega),hj (n+p) (by omega)]))
  exact ⟨k,hk,propagate pos hu hv k n ⟨ha,hb⟩⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c8da13c586e6b126724d83a49188db976fd7f65/reductions/oeis-a351871.R1.H2.R1.lean#L147-L164 (via LTS Wiki)
theorem phase_affine {a : ℕ → ℤ} {g : ℕ → ℕ} {p : ℕ} (pos : ∀ n, 0 < g n)
    (period : ∀ n, g (n+p) = g n) (nonunit : ∀ i, ∃ j ≥ i, 1 < g j)
    (rec : ∀ n, (g n : ℤ)*a (n+2) = (g n : ℤ)^2 + a n + a (n+1)) :
    Function.Periodic a (p+p) ∨ ∀ n, a (n+p+p) + a n = 2*a (n+p) := by
  let u n := a (n+p) - a n
  have hu (n) : (g n : ℤ)*u (n+2) = u n + u (n+1) := by
    have he := rec (n+p)
    rw [period n] at he
    dsimp [u]
    simp only [Nat.add_right_comm n _ p]
    linear_combination he - rec n
  obtain ⟨k,hk,ratio⟩ := displacement_sign pos period nonunit hu
  rcases (show k = -1 ∨ k = 1 by
    have : (k+1)*(k-1)=0 := by linear_combination hk
    rcases mul_eq_zero.mp this with h|h <;> omega) with h|h
  · left
    intro n
    have a := ratio n
    unfold u at a
    rw [← Nat.add_assoc]
    rw [h] at a
    omega
  · right
    intro n
    have a := ratio n
    unfold u at a
    rw [h] at a
    omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c8da13c586e6b126724d83a49188db976fd7f65/reductions/oeis-a351871.R1.H2.R1.lean#L168-L194 (via LTS Wiki)
private theorem arithmetic_rows {a : ℕ → ℕ} {L : ℕ}
    (aff : ∀ n, (a (n+L+L) : ℤ) + a n = 2*a (n+L)) :
    ∃ v : ℕ → ℕ, ∀ i k, a (i+k*L) = a i + k*v i := by
  let d i := (a (i+L) : ℤ) - a i
  have step (i) : d (i+L) = d i := by dsimp [d]; linarith [aff i]
  have same (i k) : d (i+k*L) = d i := by
    induction k with
    | zero => simp
    | succ k ih => rwa [Nat.succ_mul, ← Nat.add_assoc, step]
  have row (i k) : (a (i+k*L) : ℤ) = a i + (k:ℤ)*d i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := same i k
      change (a (i+k*L+L) : ℤ) - a (i+k*L) = d i at h
      rw [Nat.succ_mul, ← Nat.add_assoc, Nat.cast_succ, add_mul, one_mul]
      linarith
  have pos (i) : 0 ≤ d i := by
    by_contra! hn
    have h := row i (a i+1)
    push_cast at h
    have h₁ : d i ≤ -1 := by omega
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show (0 : ℤ) ≤ (a i : ℤ)+1 by positivity),
      Int.natCast_nonneg (a (i+(a i+1)*L))]
  refine ⟨fun i => (d i).toNat, fun i k => ?_⟩
  exact_mod_cast (by simpa only [Int.toNat_of_nonneg (pos i)] using row i k :
    (a (i+k*L) : ℤ) = a i + (k:ℤ)*((d i).toNat : ℤ))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c8da13c586e6b126724d83a49188db976fd7f65/reductions/oeis-a351871.R1.H2.R1.lean#L196-L205 (via LTS Wiki)
private theorem term_rec (x y n : ℕ) :
    let a := term x y
    let g := (a n).gcd (a (n+1))
    g * a (n+2) = g^2 + a n + a (n+1) := by
  let A := (st x y n).1
  let B := (st x y n).2
  let g := A.gcd B
  change g * (g+(A+B)/g) = g^2 + A + B
  rw [Nat.mul_add, Nat.mul_div_cancel' (Nat.dvd_add (Nat.gcd_dvd_left A B) (Nat.gcd_dvd_right A B))]
  ring
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c8da13c586e6b126724d83a49188db976fd7f65/reductions/oeis-a351871.R1.H2.R1.lean#L207-L226 (via LTS Wiki)
theorem invariants {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hm : ¬ (Odd x ∧ Odd y)) (n) :
    0 < term x y n ∧ 0 < term x y (n+1) ∧ ¬ (Odd (term x y n) ∧ Odd (term x y (n+1))) := by
  induction n with
  | zero => exact ⟨hx,hy,hm⟩
  | succ n ih =>
    let a := term x y n
    let b := term x y (n+1)
    let c := term x y (n+2)
    let g := a.gcd b
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ih.1
    refine ⟨ih.2.1, Nat.add_pos_left hg _, ?_⟩
    rintro ⟨hb,hc⟩
    change Odd b at hb
    change Odd c at hc
    have ho : Odd g := hb.of_dvd_nat (Nat.gcd_dvd_right a b)
    have heq : g*c = g^2 + a + b := term_rec x y n
    have h := Nat.odd_iff.mp (show Odd (g^2 + a + b) from heq ▸ ho.mul hc)
    have h₂ := Nat.odd_iff.mp (ho.pow (n := 2))
    have h₃ := Nat.odd_iff.mp hb
    exact ih.2.2 ⟨Nat.odd_iff.mpr (show a%2=1 by omega),hb⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c8da13c586e6b126724d83a49188db976fd7f65/reductions/oeis-a351871.R1.H2.R1.lean#L229-L254 (via LTS Wiki)
private theorem nonunits {a : ℕ → ℕ} (pos : ∀ n, 0 < a n)
    (mix : ∀ n, ¬ (Odd (a n) ∧ Odd (a (n+1))))
    (rec : ∀ n, let g := (a n).gcd (a (n+1)); g*a (n+2) = g^2 + a n + a (n+1))
    (i : ℕ) : ∃ j ≥ i, 1 < (a j).gcd (a (j+1)) := by
  by_contra! h
  have unit (j) (hj : i ≤ j) : (a j).gcd (a (j+1)) = 1 := by
    have := Nat.gcd_pos_of_pos_left (a (j+1)) (pos j); exact le_antisymm (h j hj) this
  have next (j) (hj : i ≤ j) : a (j+2) = 1+a j+a (j+1) := by
    simpa only [unit j hj, one_mul,one_pow] using rec j
  have oddEntry (j) (hj : i ≤ j) : a j % 2 = 1 ∨ a (j+1) % 2 = 1 := by
    by_contra! he
    have dvd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero (show a j%2=0 by omega))
      (Nat.dvd_of_mod_eq_zero (show a (j+1)%2=0 by omega))
    rw [unit j hj] at dvd
    omega
  have h₁ := next i le_rfl
  have h₂ := next (i+1) (by omega)
  have h₃ := oddEntry i le_rfl
  have h₄ := oddEntry (i+1) (by omega)
  have h₅ := oddEntry (i+2) (by omega)
  have m := mix i
  simp only [Nat.odd_iff] at m
  change a (i+3) = 1+a (i+1)+a (i+2) at h₂
  change a (i+1)%2=1 ∨ a (i+2)%2=1 at h₄
  change a (i+2)%2=1 ∨ a (i+3)%2=1 at h₅
  omega

theorem factor_props {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    0 < (fun a b : ℕ => min (a.gcd b) ((a+b)/a.gcd b)) x y ∧
    ((fun a b : ℕ => min (a.gcd b) ((a+b)/a.gcd b)) x y = x.gcd y ∨ (fun a b : ℕ => min (a.gcd b) ((a+b)/a.gcd b)) x y * x.gcd y = x+y) ∧
    ((fun a b : ℕ => min (a.gcd b) ((a+b)/a.gcd b)) x y = 1 → x.gcd y = 1) := by
  let g := x.gcd y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have ex : (x+y)/g * g = x+y :=
    Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have hq : 2 ≤ (x+y)/g := by
    apply (Nat.le_div_iff_mul_le hg).mpr
    have a : g ≤ x := Nat.le_of_dvd hx (Nat.gcd_dvd_left _ _)
    have b : g ≤ y := Nat.le_of_dvd hy (Nat.gcd_dvd_right _ _)
    omega
  change 0 < min g ((x+y)/g) ∧ (min g ((x+y)/g) = g ∨ min g ((x+y)/g) * g = x+y) ∧
    (min g ((x+y)/g) = 1 → g = 1)
  refine ⟨by omega, ?_, by omega⟩
  rcases le_total g ((x+y)/g) with h|h
  · exact Or.inl (min_eq_left h)
  · rw [min_eq_right h]
    exact Or.inr ex

-- Adapted from finite_gcd_probe in R1.H2.R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c8da13c586e6b126724d83a49188db976fd7f65/reductions/oeis-a351871.R1.H2.R1.lean#L303-L338 (via LTS Wiki)
theorem factor_choice {a b u v d N : ℕ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u)
    (lab : ∀ k ≥ N, (fun a b : ℕ => min (a.gcd b) ((a+b)/a.gcd b)) (a+k*u) (b+k*v) = d) :
    ((a:ℤ)*v-b*u ≠ 0 ∧ d = a.gcd b) ∨
    ((a:ℤ)*v-b*u = 0 ∧ d * a.gcd b = a+b) := by
  let D := (a : ℤ)*v - (b : ℤ)*u
  let M := D.natAbs
  let s k := (a+k*u).gcd (b+k*v)
  have divisor (k) : s k ∣ M := by
    apply Int.natCast_dvd.mp
    have h₁ : (s k : ℤ) ∣ (a+k*u : ℕ) := by exact_mod_cast Nat.gcd_dvd_left (a+k*u) (b+k*v)
    have h₂ : (s k : ℤ) ∣ (b+k*v : ℕ) := by exact_mod_cast Nat.gcd_dvd_right (a+k*u) (b+k*v)
    have e : D = ((a+k*u : ℕ):ℤ)*v - ((b+k*v : ℕ):ℤ)*u := by dsimp [D]; ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)
  have either (k) (hk : N ≤ k) : d = s k ∨ d * s k = (a+k*u)+(b+k*v) := by
    rw [← lab k hk]
    exact (factor_props (x := a+k*u) (y := b+k*v) (by omega) (by omega)).2.1
  by_cases zero : D = 0
  · let k := N + d*(a+b)+1
    have big : d*(a+b) < a+k*u := by
      have := Nat.le_mul_of_pos_right k hu
      unfold k at *
      omega
    have cross : a*(b+k*v) = (a+k*u)*b := by
      have eq : a*v = b*u := by exact_mod_cast sub_eq_zero.mp zero
      linear_combination (norm := ring) k * eq
    have gcdscale : a * s k = (a+k*u) * a.gcd b := by
      unfold s
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, cross, mul_comm a (a+k*u)]
    have scale : (a+b)*s k = ((a+k*u)+(b+k*v))*a.gcd b := by
      apply Nat.eq_of_mul_eq_mul_left ha
      calc
        _ = (a+b)*(a*s k) := by ring
        _ = _ := by rw [gcdscale]; linear_combination (norm := ring) (a.gcd b) * cross.symm
    have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_left _ ha
    have lt : d < s k := by
      by_contra! bad
      have lo := Nat.le_mul_of_pos_right (a+k*u) hg
      have hi := Nat.mul_le_mul_left a bad
      nlinarith
    have hd := (either k (by unfold k;omega)).resolve_left (Nat.ne_of_lt lt)
    refine Or.inr ⟨zero,?_⟩
    apply Nat.eq_of_mul_eq_mul_right (show 0 < s k from by omega)
    rw [scale, mul_right_comm, hd]
  · let k := (N+d*a.gcd b+1)*M
    have hM : 0 < M := Int.natAbs_pos.mpr zero
    have big := Nat.le_mul_of_pos_right (N+d*a.gcd b+1) hM
    have hkm : M ∣ k := dvd_mul_left _ _
    have equal : s k = a.gcd b := by
      have h := (divisor k).trans hkm
      have h' : a.gcd b ∣ k := by simpa [s] using (divisor 0).trans hkm
      apply Nat.dvd_antisymm
      · exact Nat.dvd_gcd
          ((Nat.dvd_add_left (dvd_mul_of_dvd_left h u)).mp (Nat.gcd_dvd_left _ _))
          ((Nat.dvd_add_left (dvd_mul_of_dvd_left h v)).mp (Nat.gcd_dvd_right _ _))
      · exact Nat.dvd_gcd (dvd_add (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left h' _))
          (dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_left h' _))
    change N+d*a.gcd b+1 ≤ k at big
    refine Or.inl ⟨zero,?_⟩
    have hh := either k (by omega)
    rw [equal] at hh
    have := Nat.le_mul_of_pos_right k hu
    omega

/-- At a unit step with an input zero, the other input cannot exceed one. -/
theorem zero_neighbor {a b : ℤ} {u v N : ℕ}
    (lift : ∀ k : ℕ, N ≤ k → ∃ x y : ℕ,
      (x:ℤ) = a + k*(u:ℤ) ∧ (y:ℤ) = b + k*(v:ℤ) ∧ x.gcd y = 1)
    (ha : a = 0) : b ≤ 1 := by
  by_contra! hb
  let g := b.toNat
  have big : 1 < g := by unfold g;omega
  obtain ⟨x,y,hx,hy,hg⟩ := lift (N*g) (Nat.le_mul_of_pos_right _ (by omega))
  have hx' : x = N*g*u := by
    rw [ha,zero_add] at hx
    exact_mod_cast hx
  have hy' : y = g+N*g*v := by
    have bg : b = (g:ℤ) := by unfold g;omega
    rw [bg] at hy
    exact_mod_cast hy
  have dv : g ∣ x.gcd y := by
    rw [hx',hy']
    exact Nat.dvd_gcd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
      (dvd_add dvd_rfl (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
  rw [hg] at dv
  exact big.ne' (Nat.eq_one_of_dvd_one dv)

theorem crossing_step {a b c : ℤ} {d D : ℕ}
    (hd : 0 < d) (cap : d ≤ D) (rec : (d:ℤ)*c = (d:ℤ)^2+a+b)
    (ca : a ≤ (D:ℤ)+1) (cb : b ≤ (D:ℤ)+1) (big : (D:ℤ)+1 < c)
    (unit : d=1 → (a=0 → b≤1) ∧ (b=0 → a≤1)) : 0 < a ∧ 0 < b := by
  by_contra! h
  have low : a ≤ 0 ∨ b ≤ 0 := by omega
  by_cases one : d=1
  · obtain ⟨u,v⟩ := unit one
    rw [one] at rec
    norm_num at rec
    omega
  · have hs : a+b ≤ (D:ℤ)+1 := by omega
    have hc : (D:ℤ)+2 ≤ c := by omega
    have hd2 : (2:ℤ) ≤ d := by omega
    have dle : (d:ℤ) ≤ D := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr dle) (show (0:ℤ) ≤ (d:ℤ)-1 by omega)]

theorem transfer {a d v : ℕ → ℕ} {L D : ℕ}
    (pos : ∀ n, 0 < a n) (mix : ∀ n, ¬ (Odd (a n) ∧ Odd (a (n+1))))
    (lab : ∀ n, d n = (fun a b : ℕ => min (a.gcd b) ((a+b)/a.gcd b)) (a n) (a (n+1))) (cap : ∀ n, d n ≤ D)
    (per : ∀ n, d (n+L) = d n)
    (rec : ∀ n, (d n:ℤ)*a (n+2) = (d n:ℤ)^2 + a n + a (n+1))
    (row : ∀ i k, a (i+k*L) = a i + k*v i)
    (vp : ∀ n, 0 < v n) (esc : (∀ B : ℕ, ∃ N, ∀ n ≥ N, B ≤ a n)) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ D+1 ∧ 0 < y ∧ y ≤ D+1 ∧
      ¬ (Odd x ∧ Odd y) ∧ (∀ B : ℕ, ∃ N, ∀ n ≥ N, B ≤ term x y n) ∧
      (∀ n, (fun a b : ℕ => min (a.gcd b) ((a+b)/a.gcd b)) (term x y n) (term x y (n+1)) ≤ D) ∧
      D+1 < term x y 2 ∧
      ∃ w : ℕ → ℕ, (∀ n, 0 < w n) ∧ ∀ n k, term x y (n+k*L) = term x y n + k*w n := by
  let m := a 0 + a 1
  let X (i : ℕ) : ℤ := a i - (m:ℤ)*v i
  have dp (i) : 0 < d i := by rw [lab];exact (factor_props (pos i) (pos _)).1
  have shift (i k : ℕ) (hk : m ≤ k) :
      (a (i+(k-m)*L):ℤ) = X i + k*(v i:ℤ) := by
    rw [row]
    dsimp [X]
    push_cast [Nat.cast_sub hk]
    ring
  have same (i k : ℕ) : d (i+k*L) = d i := by
    induction k with
    | zero => simp
    | succ k ih => rwa [Nat.succ_mul, ← Nat.add_assoc, per]
  have labels (i k : ℕ) :
      (fun a b : ℕ => min (a.gcd b) ((a+b)/a.gcd b)) (a (i+k*L)) (a (i+1+k*L)) = d i := by
    rw [show i+1+k*L = i+k*L+1 by omega, ← lab, same]
  have eqn (i : ℕ) : (d i:ℤ)*X (i+2) = (d i:ℤ)^2 + X i + X (i+1) := by
    have h := rec (i+1*L)
    rw [same, show i+1*L+2=i+2+1*L by omega, show i+1*L+1=i+1+1*L by omega,
        row (i+2) 1,row i 1,row (i+1) 1] at h
    dsimp [X]
    push_cast at h
    linear_combination ((m:ℤ)+1)*rec i - (m:ℤ)*h
  have phase (i k) : v (i+k*L)=v i := by
    have hh := row i (k+1)
    rw [Nat.succ_mul, ← Nat.add_assoc, show i+k*L+L=i+k*L+1*L by omega,
        row (i+k*L) 1, row i k, Nat.succ_mul k (v i)] at hh
    omega
  have tail (i) : X (i+m*L) = a i := by
    unfold X
    rw [phase,row]
    push_cast
    ring
  have unit (i : ℕ) (one : d i = 1) :
      (X i=0 → X (i+1)≤1) ∧ (X (i+1)=0 → X i≤1) := by
    have get (k : ℕ) (hk : m ≤ k) :
        ∃ x y : ℕ, (x:ℤ) = X i+k*(v i:ℤ) ∧ (y:ℤ) = X (i+1)+k*(v (i+1):ℤ) ∧
          x.gcd y=1 := by
      refine ⟨_,_,shift i k hk,shift (i+1) k hk,?_⟩
      exact (factor_props (pos _) (pos _)).2.2 ((labels i (k-m)).trans one)
    refine ⟨zero_neighbor get,zero_neighbor (N:=m) (u:=v (i+1)) (v:=v i) ?_⟩
    intro k hk
    obtain ⟨x,y,hx,hy,hg⟩ := get k hk
    exact ⟨y,x,hy,hx,(Nat.gcd_comm _ _).trans hg⟩
  have large : ∃ n, (D:ℤ)+1 < X n := by
    obtain ⟨N,hN⟩ := esc (D+2)
    exact ⟨N+m*L,by rw [tail];have := hN N le_rfl;omega⟩
  have first := Nat.find_spec large
  have start : 2 ≤ Nat.find large := by
    have h0 : X 0 ≤ 0 := by
      have hh := Nat.le_mul_of_pos_right m (vp 0)
      unfold X
      exact sub_nonpos.mpr (by exact_mod_cast (show a 0 ≤ m*v 0 by unfold m at *;omega))
    have h1 : X 1 ≤ 0 := by
      have hh := Nat.le_mul_of_pos_right m (vp 1)
      unfold X
      exact sub_nonpos.mpr (by exact_mod_cast (show a 1 ≤ m*v 1 by unfold m at *;omega))
    by_contra! bad
    rcases (show Nat.find large = 0 ∨ Nat.find large = 1 by omega) with h|h <;>
      rw [h] at first <;> omega
  let j := Nat.find large - 2
  have idx : Nat.find large = j+2 := by unfold j;omega
  have l₀ : X j ≤ (D:ℤ)+1 := le_of_not_gt (Nat.find_min large (show j < Nat.find large by omega))
  have l₁ : X (j+1) ≤ (D:ℤ)+1 := le_of_not_gt (Nat.find_min large (show j+1 < Nat.find large by omega))
  rw [idx] at first
  obtain ⟨pj,pj'⟩ := crossing_step (dp j) (cap j) (eqn j) l₀ l₁ first (unit j)
  let x := (X j).toNat
  let y := (X (j+1)).toNat
  have hx : 0 < x := by unfold x;omega
  have hy : 0 < y := by unfold y;omega
  have choice (n : ℕ) (A B : ℕ) (hA : 0 < A) (hB : 0 < B)
      (h₀ : (A:ℤ) = X (j+n)) (h₁ : (B:ℤ) = X (j+n+1)) :
      d (j+n) = A.gcd B ∨ d (j+n) * A.gcd B = A+B := by
    refine (factor_choice (N := m) hA hB (vp (j+n)) (v := v (j+n+1)) (d:=d (j+n)) ?_).imp And.right And.right
    intro k hk
    have ha : A+k*v (j+n) = a (j+n+(k-m)*L) := by
      apply Int.ofNat_inj.mp
      rw [shift _ k hk]
      push_cast
      rw [show (A:ℤ) = X (j+n) from h₀]
    have hb : B+k*v (j+n+1) = a (j+n+1+(k-m)*L) := by
      apply Int.ofNat_inj.mp
      rw [shift _ k hk]
      push_cast
      rw [show (B:ℤ) = X (j+n+1) from h₁]
    rw [ha,hb,labels]
  have matchX (n : ℕ) : (term x y n : ℤ) = X (j+n) := by
    induction n using Nat.twoStepInduction with
    | zero => change ((X j).toNat : ℤ) = X j;omega
    | one => change ((X (j+1)).toNat : ℤ) = X (j+1);omega
    | more n h₀ h₁ =>
      let A := term x y n
      let B := term x y (n+1)
      let g := A.gcd B
      have hA : 0 < A := term_pos hx hy _
      have hB : 0 < B := term_pos hx hy _
      have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hA
      have test := choice n A B hA hB h₀ h₁
      have r : d (j+n) * term x y (n+2) = d (j+n)^2 + A+B := by
        rcases test with eq|eq
        · rw [eq]
          exact term_rec x y n
        · change d (j+n) * (g + (A+B)/g) = _
          rw [← eq,Nat.mul_div_cancel _ hg]
          linear_combination (norm := ring) eq
      apply mul_left_cancel₀ (show (d (j+n) : ℤ) ≠ 0 by exact_mod_cast (dp _).ne')
      rw [show j+(n+2)=j+n+2 by omega,eqn,← h₀,← show (B:ℤ) = X (j+n+1) from h₁]
      exact_mod_cast r
  have late (i) : term x y (i+m*L) = a (j+i) := by
    apply Int.ofNat_inj.mp
    rw [matchX, ← Nat.add_assoc, tail]
  refine ⟨x,y,hx,by unfold x;omega,hy,by unfold y;omega,?_,?_,?_,?_,?_⟩
  · rintro ⟨ox,oy⟩
    apply mix j
    have h₀ := term_odd ox oy (0+m*L)
    have h₁ := term_odd ox oy (1+m*L)
    rw [late] at h₀ h₁
    exact ⟨h₀,h₁⟩
  · intro B
    obtain ⟨N,hN⟩ := esc B
    refine ⟨N+m*L,fun n hn => ?_⟩
    rw [show n=n-m*L+m*L by omega,late]
    exact hN _ (by omega)
  · intro n
    have gpos := Nat.gcd_pos_of_pos_left (term x y (n+1)) (term_pos hx hy n)
    apply le_trans _ (cap (j+n))
    dsimp only
    rcases choice n _ _ (term_pos hx hy n) (term_pos hx hy (n+1))
      (matchX n) (matchX (n+1)) with h|h
    · rw [h]
      exact min_le_left _ _
    · rw [← h,Nat.mul_div_cancel _ gpos]
      exact min_le_right _ _

  · have h := matchX 2
    omega
  · refine ⟨fun n => v (j+n), fun n => vp (j+n),fun n k => ?_⟩
    apply Int.ofNat_inj.mp
    rw [Nat.cast_add,matchX,matchX,← Nat.add_assoc]
    unfold X
    rw [phase,row]
    push_cast
    ring

/-- A repeated label tail of an escaping orbit gives positive periodic
slopes and a crossing of any box one larger than a label bound. -/
theorem drift {x y N p : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hm : ¬ (Odd x ∧ Odd y)) (esc : (∀ B : ℕ, ∃ N, ∀ n ≥ N, B ≤ term x y n)) (hp : 0 < p)
    (periodic : ∀ i ≥ N, let d := fun j => (fun a b : ℕ => min (a.gcd b) ((a+b)/a.gcd b)) (term x y j) (term x y (j+1))
                         d (i+p) = d i) :
    let a := fun n => term x y (N+n)
    let d := fun i => (fun a b : ℕ => min (a.gcd b) ((a+b)/a.gcd b)) (a i) (a (i+1))
    (∀ i, 0 < d i) ∧ Function.Periodic d p ∧
    (∃ u : ℕ → ℕ, (∀ i, 0 < u i) ∧ Function.Periodic u p ∧
      (∀ i, d i * u (i+2) = u i + u (i+1)) ∧
      ∀ i k, a (i+k*p) = a i + k*u i) ∧
    ∀ D, (∀ i, d i ≤ D) →
    ∃ x y : ℕ, 0 < x ∧ x ≤ D+1 ∧ 0 < y ∧ y ≤ D+1 ∧
      ¬ (Odd x ∧ Odd y) ∧ (∀ B : ℕ, ∃ N, ∀ n ≥ N, B ≤ term x y n) ∧
      (∀ n, (fun a b : ℕ => min (a.gcd b) ((a+b)/a.gcd b)) (term x y n) (term x y (n+1)) ≤ D) ∧
      D+1 < term x y 2 ∧
      ∃ w : ℕ → ℕ, (∀ n, 0 < w n) ∧ ∀ n k, term x y (n+k*p) = term x y n + k*w n := by
  let a := fun n => term x y (N+n)
  let d := fun i => (fun a b : ℕ => min (a.gcd b) ((a+b)/a.gcd b)) (a i) (a (i+1))
  have pos (n) : 0 < a n := (invariants hx hy hm (N+n)).1
  have mix (n) : ¬(Odd (a n) ∧ Odd (a (n+1))) := (invariants hx hy hm (N+n)).2.2
  have recurrence (n) : (d n:ℤ)*a (n+2) = (d n:ℤ)^2+a n+a (n+1) := by
    have h : d n * a (n+2) = a n+a (n+1)+d n^2 :=
      (trajectory hx hy).2.1 (N+n)
    rw [add_assoc ((d n : ℤ)^2), add_comm ((d n : ℤ)^2)]
    exact_mod_cast h
  have dp (n) : 0 < d n := (factor_props (pos n) (pos _)).1
  have per (n) : d (n+p) = d n := by
    unfold d a
    simpa only [Nat.add_assoc] using periodic (N+n) (by omega)
  have nonunit (i) : ∃ j ≥ i, 1 < d j := by
    obtain ⟨j,hj,hg⟩ := nonunits pos mix (fun n => term_rec x y (N+n)) i
    have h := (factor_props (pos j) (pos (j+1))).2.2
    change d j = 1 → _ at h
    have := dp j
    exact ⟨j,hj,by omega⟩
  have aff := phase_affine (a := fun n => (a n : ℤ)) dp per nonunit recurrence
  have ea : (∀ B : ℕ, ∃ N, ∀ n ≥ N, B ≤ a n) := by
    intro B
    obtain ⟨i,h⟩ := esc B
    exact ⟨i,fun n hn => h (N+n) (by omega)⟩
  rcases aff with same|aff
  · obtain ⟨i,h⟩ := ea (a 0+1)
    have e := same.nsmul i 0
    rw [smul_eq_mul,zero_add] at e
    have := h (i*(p+p)) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  obtain ⟨v,row⟩ := arithmetic_rows (a:=a) aff
  have vp (n) : 0 < v n := by
    obtain ⟨i,h⟩ := ea (a n+1)
    have hh := h (n+i*p) (by have := Nat.le_mul_of_pos_right i (show 0<p by omega);omega)
    rw [row] at hh
    by_contra! h0
    rw [show v n = 0 by omega,mul_zero] at hh
    omega
  have vper (n) : v (n+p)=v n := by
    have h := row n 2
    have t := row (n+p) 1
    have l := row n 1
    rw [one_mul] at t l
    rw [two_mul p,← Nat.add_assoc,t,l] at h
    omega
  have vh (n) : d n * v (n+2) = v n + v (n+1) := by
    have h := recurrence (n+p)
    rw [show d (n+p)=d n by rw [per],
      show n+p+2=n+2+1*p by omega,
      show n+p+1=n+1+1*p by omega,show n+p=n+1*p by omega,
      row (n+2) 1,row (n+1) 1,row n 1] at h
    push_cast at h
    have e : (d n:ℤ)*v (n+2) = (v n:ℤ)+v (n+1) := by
      linear_combination h - recurrence n
    exact_mod_cast e
  exact ⟨dp,per,⟨v,vp,vper,vh,row⟩,fun D cap =>
    transfer pos mix (fun n => rfl : ∀ n, d n = (fun a b : ℕ => min (a.gcd b) ((a+b)/a.gcd b)) (a n) (a (n+1))) cap
      per recurrence row vp ea⟩

/-- One lap cannot grow a homogeneous pair sum by more than 2^p
    even if its divisors are arbitrarily large. -/
theorem compare_sums {W : ℕ → ℕ} {p : ℕ} (hp : 0<p) (per : Function.Periodic W p)
    (step : ∀ i, W (i+1) ≤ 2 * W i) (i j : ℕ) : W j ≤ 2^p * W i := by
  have grow (k) : W (i+k) ≤ 2^k * W i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      exact (step _).trans (Nat.mul_le_mul_left _ ih)
  let t := j+i*p-i
  have left : i ≤ j+i*p := by have := Nat.le_mul_of_pos_right i hp; omega
  have eq : W (i+t%p)=W j := by
    have a := per.nsmul (t/p) (i+t%p)
    rw [smul_eq_mul,mul_comm (t/p),add_assoc,Nat.mod_add_div] at a
    rw [← a,show i+t=j+i*p by unfold t;omega]
    simpa only [smul_eq_mul] using per.nsmul i j
  rw [← eq]
  exact (grow _).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (Nat.mod_lt _ hp).le))

/-- On any positive arithmetic drift every common lower bound for the
    term increments is at most p times 2^(p+1). -/
theorem floor_bound {X u d : ℕ → ℕ} {p m : ℕ}
    (hp : 0 < p) (dp : ∀ i, 0 < d i) (up : ∀ i, 0 < u i)
    (per : Function.Periodic u p) (lin : ∀ i, d i * u (i+2) = u i + u (i+1))
    (inc : ∀ i, X (i+p) = X i + u i)
    (rec : ∀ i, d i * X (i+2) = X i + X (i+1) + d i ^ 2)
    (low : ∀ i, m ≤ u i) : m ≤ p*2^(p+1) := by
  by_contra! bad
  have mp : 0 < m := by omega
  let W i := u i + u (i+1)
  have wp (i) : 0 < W i := Nat.add_pos_left (up i) _
  have wper : Function.Periodic W p := by
    intro i
    unfold W
    rw [per,show i+p+1=i+1+p by omega,per]
  have growth (i) : W (i+1) ≤ 2*W i := by
    have h := Nat.le_mul_of_pos_left (u (i+2)) (dp i)
    rw [lin] at h
    unfold W
    rw [show i+1+1=i+2 by omega]
    omega
  have scaled (i j) : m*d j ≤ 2^p*W i := by
    refine le_trans (Nat.mul_le_mul_right (d j) (low (j+2))) ?_
    rw [mul_comm,lin]
    exact compare_sums hp wper growth i j
  let T i : ℚ := ((X i:ℚ)+X (i+1))/W i
  have out (i) : (X (i+2):ℚ) = T i * u (i+2) + d i := by
    have h : (d i:ℚ) * X (i+2) = (X i:ℚ) + X (i+1) + (d i:ℚ)^2 := by exact_mod_cast rec i
    have b : (d i:ℚ) * u (i+2) = W i := by unfold W;exact_mod_cast lin i
    have q : T i * W i = (X i:ℚ) + X (i+1) :=
      div_mul_cancel₀ _ (by exact_mod_cast (wp i).ne')
    apply mul_left_cancel₀ (show (d i:ℚ) ≠ 0 by exact_mod_cast (dp i).ne')
    linear_combination h - q - T i * b
  let R i := max (T i) (T (i+1))
  let c : ℚ := 2^(p+1)/(m:ℚ)
  have cp : 0 ≤ c := by unfold c;positivity
  have step (i) : R (i+1) ≤ R i + c := by
    have w : (W (i+2):ℚ) = (u (i+2):ℚ) + u (i+3) := by unfold W; push_cast; rfl
    have err : (d i:ℚ)+d (i+1) ≤ c*W (i+2) := by
      unfold c
      rw [div_mul_eq_mul_div,le_div_iff₀ (by exact_mod_cast mp : (0:ℚ) < m)]
      norm_cast
      rw [pow_succ',mul_assoc]
      nlinarith only [scaled (i+2) i,scaled (i+2) (i+1)]
    refine max_le ((le_max_right _ _).trans (le_add_of_nonneg_right cp)) ?_
    unfold T
    rw [div_le_iff₀ (show 0 < (W (i+2):ℚ) by exact_mod_cast wp _),out i,out (i+1)]
    have a := mul_le_mul_of_nonneg_right (show T i ≤ R i from le_max_left _ _) (Nat.cast_nonneg (α:=ℚ) (u (i+2)))
    have b := mul_le_mul_of_nonneg_right (show T (i+1) ≤ R i from le_max_right _ _) (Nat.cast_nonneg (α:=ℚ) (u (i+3)))
    linear_combination a + b + err - R i * w
  have bound (n) : R n ≤ R 0 + n*c := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      linarith only [step n,ih]
  have changeT (i) : T (i+p) = T i + 1 := by
    unfold T
    rw [wper,inc i,show i+p+1=i+1+p by omega,inc (i+1)]
    have w : (W i:ℚ) ≠ 0 := by exact_mod_cast (wp i).ne'
    have e : (W i:ℚ) = (u i:ℚ) + u (i+1) := by unfold W; push_cast; rfl
    push_cast
    field_simp
    linarith
  have endR : R p = R 0 + 1 := by
    unfold R
    rw [← max_add_add_right,← changeT 0,← changeT (0+1),zero_add,zero_add,add_comm p 1]
  have last := bound p
  rw [endR] at last
  have f := le_of_add_le_add_left last
  unfold c at f
  rw [← mul_div_assoc,le_div_iff₀ (by exact_mod_cast mp : (0:ℚ) < m),one_mul] at f
  exact (not_lt_of_ge (by exact_mod_cast f : m ≤ p*2^(p+1))) bad



private theorem common {u d : ℕ → ℕ} {p m i : ℕ} (hp : 0<p) (per : Function.Periodic u p)
    (lin : ∀ i, d i * u (i+2) = u i + u (i+1))
    (h : m ∣ u i) (g : m ∣ u (i+1)) (j : ℕ) : m ∣ u j := by
  have back (a b : ℕ) (le : a ≤ b) (x : m ∣ u b) (y : m ∣ u (b+1)) : m ∣ u a := by
    induction b,le using Nat.le_induction with
    | base => exact x
    | succ b le ih =>
      have sum : m ∣ u b + u (b+1) := by rw [← lin]; exact dvd_mul_of_dvd_right y _
      exact ih ((Nat.dvd_add_left x).mp sum) x
  have w := per.nsmul j i
  have v := per.nsmul j (i+1)
  simp only [smul_eq_mul] at w v
  rw [show i+1+j*p=i+j*p+1 by omega] at v
  have le : j ≤ i+j*p := by have := Nat.le_mul_of_pos_right j hp; omega
  exact back _ _ le (by rwa [w]) (by rwa [v])

private theorem branch {a b u v w d : ℕ} (pa : 0<a) (pb : 0<b)
    (pu : 0<u) (pd : 0<d) (eq : d*w = u+v)
    (lab : ∀ k, (fun a b : ℕ => min (a.gcd b) ((a+b)/a.gcd b)) (a+k*u) (b+k*v) = d) :
    (d ∣ u ∧ d ∣ v) ∨ (w ∣ u ∧ w ∣ v) := by
  rcases factor_choice (N:=0) pa pb pu (fun k _ => lab k) with ⟨nz,g⟩|⟨zero,c⟩
  · have next := factor_choice (N:=0) (show 0<a+u by omega) (show 0<b+v by omega) pu
      (d:=d) (v:=v) (fun k _ => by
        simpa only [Nat.succ_mul,add_assoc,add_comm,add_left_comm] using lab (k+1))
    have n : d=(a+u).gcd (b+v) := by
      rcases next with h|h
      · exact h.2
      exfalso
      apply nz
      have h := h.1
      push_cast at h
      linear_combination h
    left
    have l : d ∣ a := g.symm ▸ Nat.gcd_dvd_left _ _
    have r : d ∣ b := g.symm ▸ Nat.gcd_dvd_right _ _
    constructor
    · exact (Nat.dvd_add_right l).mp (n.symm ▸ Nat.gcd_dvd_left _ _)
    · exact (Nat.dvd_add_right r).mp (n.symm ▸ Nat.gcd_dvd_right _ _)
  · have cross : a*v=b*u := by exact_mod_cast sub_eq_zero.mp zero
    have scale : a*u.gcd v = u*a.gcd b := by
      rw [← Nat.gcd_mul_left,← Nat.gcd_mul_left,cross,mul_comm a u,mul_comm b u]
    have s : w=u.gcd v := by
      apply Nat.eq_of_mul_eq_mul_left pa
      apply Nat.eq_of_mul_eq_mul_left pd
      rw [scale,mul_left_comm d a,eq,mul_left_comm d u,c]
      linear_combination (norm := ring) cross
    exact Or.inr (by rw [s];exact ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩)

/-- Each phase has a small effective divisor or produces a small increment.
    The bound is independent of every input coordinate. -/
theorem shift_split {X u d : ℕ → ℕ} {p : ℕ}
    (hp : 0<p) (xp : ∀ i, 0 < X i) (dp : ∀ i, 0 < d i) (up : ∀ i, 0 < u i)
    (per : Function.Periodic u p) (pd : Function.Periodic d p)
    (lin : ∀ i, d i * u (i+2) = u i + u (i+1))
    (row : ∀ i k, X (i+k*p) = X i + k*u i)
    (rec : ∀ i, d i * X (i+2) = X i + X (i+1) + d i ^ 2)
    (lab : ∀ i, d i = (fun a b : ℕ => min (a.gcd b) ((a+b)/a.gcd b)) (X i) (X (i+1))) (i : ℕ) :
    d i ≤ p*2^(p+1) ∨ u (i+2) ≤ p*2^(p+1) := by
  have inc (j) : X (j+p) = X j + u j := by simpa only [one_mul] using row j 1
  have labels (k) : (fun a b : ℕ => min (a.gcd b) ((a+b)/a.gcd b)) (X i+k*u i) (X (i+1)+k*u (i+1)) = d i := by
    rw [← row,← row,show i+1+k*p=i+k*p+1 by omega,← lab]
    simpa only [smul_eq_mul] using pd.nsmul k i
  have low (m) (h : m ∣ u i ∧ m ∣ u (i+1)) : m ≤ p*2^(p+1) :=
    floor_bound hp dp up per lin inc rec (fun j => Nat.le_of_dvd (up j) (common hp per lin h.1 h.2 j))
  exact (branch (xp i) (xp (i+1)) (up i) (dp i) (lin i) labels).imp (low _) (low _)

private theorem test_suffices {x y N p : ℕ} (test : H2) (hx : 0<x) (hy : 0<y)
    (hm : ¬ (Odd x ∧ Odd y)) (hp : 0<p)
    (periodic : ∀ i ≥ N, let d := fun j => (fun a b : ℕ => min (a.gcd b) ((a+b)/a.gcd b)) (term x y j) (term x y (j+1))
                         d (i+p) = d i) (esc : (∀ B : ℕ, ∃ N, ∀ n ≥ N, B ≤ term x y n)) : False := by
  let d := fun i => (fun a b : ℕ => min (a.gcd b) ((a+b)/a.gcd b)) (term x y (N+i)) (term x y (N+i+1))
  let Y := fun n => term x y (N+n)
  obtain ⟨hd,per,⟨u,up,uper,eq,row⟩,get⟩ := drift hx hy hm esc hp periodic
  let B := (8*(p*2^(p+1)))^(p+2)
  have xp (i) : 0 < Y i := term_pos hx hy _
  have recX (i) : d i * Y (i+2) = Y i + Y (i+1) + d i ^ 2 :=
    (trajectory hx hy).2.1 (N+i)
  have sm := shift_split hp xp hd up uper per eq row recX (fun _ => rfl)
  have cap (i : ℕ) : d i ≤ B-1 :=
    Nat.le_sub_one_of_lt (label_bound (by positivity) hp up uper hd eq sm i)
  obtain ⟨a,b,pa,la,pb,lb,mix,_,_,big,w,pw,row⟩ := get (B-1) cap
  have e : B-1+1=B := Nat.sub_add_cancel (show 0 < B by unfold B; positivity)
  rw [e] at la lb big
  let X := term a b
  let L := p
  have step (i) : X (i+L) = X i + w i := by simpa only [one_mul] using row i 1
  have v (i) : X (i+L)-X i = w i := by rw [step];omega
  have wp (i : ℕ) : w (i+L) = w i := by
    have h : X (i+2*L) = X i+2*w i := row i 2
    rw [two_mul,← Nat.add_assoc,step,step] at h
    omega
  apply test p hp a la b lb pa pb mix big
  · exact (pw 0).trans_eq (v 0).symm
  · exact (pw 1).trans_eq (v 1).symm
  · exact (v L).trans (by simpa only [zero_add] using (wp 0).trans (v 0).symm)
  · exact (v (L+1)).trans (by rw [Nat.add_comm L 1,wp,← v 1])
  · intro i _ k _
    change (X i+k*(X (i+L)-X i)).gcd (X (i+1)+k*(X (i+1+L)-X (i+1))) +
      (X i+k*(X (i+L)-X i)+(X (i+1)+k*(X (i+1+L)-X (i+1)))) /
      ((X i+k*(X (i+L)-X i)).gcd (X (i+1)+k*(X (i+1+L)-X (i+1)))) =
        X (i+2)+k*(X (i+2+L)-X (i+2))
    have r (j) : X (j+k*L) = X j+k*w j := row j k
    rw [v,v,v,← r,← r,← r,show i+1+k*L=i+k*L+1 by omega,show i+2+k*L=i+k*L+2 by omega]
    rfl

theorem main : H1 → H2 → OMA.R_oeis_a351871_R3.H2 := by
  intro first second x y hx hy hm
  obtain ⟨N,p,hp,per⟩ := first x y hx hy hm
  have bounded : ∃ B, ∀ i, term x y i ≤ B := by
    by_contra! bad
    rcases orbit_dichotomy x y with esc|⟨n,L,hL,cyc⟩
    · exact test_suffices (N:=N) second hx hy hm hp per esc
    obtain ⟨m,_,top⟩ := Finset.exists_max_image (Finset.range (n+L)) (term x y)
      ⟨0,Finset.mem_range.mpr (by omega)⟩
    have all (i) : term x y i ≤ term x y m := by
      induction i using Nat.strong_induction_on with
      | h i ih =>
        by_cases lt : i<n+L
        · exact top i (Finset.mem_range.mpr lt)
        have e := cyc (i-L) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at e
        rw [e]
        exact ih _ (by omega)
    obtain ⟨i,h⟩ := bad (term x y m)
    exact (all i).not_gt h
  obtain ⟨B,hB⟩ := bounded
  obtain ⟨hd,e,_⟩ := trajectory hx hy
  refine ⟨B,fun L => ⟨term x y,fun i _ => ⟨term_pos hx hy i,hB i,fun _ => ?_⟩⟩⟩
  dsimp only
  rw [e i]
  gcongr
  exact Nat.le_self_pow (by decide) _

theorem necessary (h : OMA.R_oeis_a351871_R3.H2) : H1 ∧ H2 := by
  have bounded (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hm : ¬ (Odd x ∧ Odd y)) :
      ∃ B, ∀ i, term x y i ≤ B := by
    obtain ⟨B,w⟩ := h x y hx hy hm
    obtain ⟨hd,e,s⟩ := trajectory hx hy
    exact weight_bound hd e s w
  constructor
  · intro x y hx hy hm
    obtain ⟨B,bound⟩ := bounded x y hx hy hm
    obtain ⟨N,p,hp,per⟩ := cycle_of_bounded_visits x y B (fun n => ⟨n,le_rfl,bound n⟩)
    refine ⟨N,p,hp,fun i hi => ?_⟩
    dsimp only
    rw [show i+p+1=i+1+p by omega,per i hi,per (i+1) (by omega)]
  intro p _ B x _ y _ hx hy hm X L v _ pv pv1 end0 end1 check
  have step (i : ℕ) (hi : i < L) := extend (term_pos hx hy i) (check i hi)
  have all (k i : ℕ) (lim : i ≤ L+1) : X (i+k*L)=X i+k*v i := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      induction i using Nat.twoStepInduction with
      | zero =>
        rw [Nat.succ_mul,Nat.zero_add,add_comm (k*L),ih L (by omega),end0,Nat.succ_mul]
        have : X L = X 0+v 0 := by unfold v at pv ⊢; rw [Nat.zero_add] at pv ⊢; omega
        omega
      | one =>
        rw [Nat.succ_mul,show 1+(k*L+L)=L+1+k*L by omega,ih (L+1) le_rfl,end1,Nat.succ_mul]
        have : X (L+1) = X 1+v 1 := by
          unfold v at pv1 ⊢
          rw [Nat.add_comm L 1]
          omega
        omega
      | more i hi hj =>
        have prev := hi (by omega)
        have next := hj (by omega)
        have a := step i (by omega) (k+1)
        dsimp only at a
        rw [← prev,← next,show i+1+(k+1)*L=i+(k+1)*L+1 by omega] at a
        rw [show i+2+(k+1)*L=i+(k+1)*L+2 by omega]
        exact a
  obtain ⟨C,bd⟩ := bounded x y hx hy hm
  have lo := all (C+1) 0 (by omega)
  have big : C+1 ≤ (C+1)*v 0 := Nat.le_mul_of_pos_right _ pv
  exact (bd _).not_gt (show C < X (0+(C+1)*L) by omega)

end OMA.R_oeis_a351871_R3_H2_R2
