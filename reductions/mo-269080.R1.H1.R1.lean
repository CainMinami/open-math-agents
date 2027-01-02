import OMAReductions.R_mo_269080_R1
import Mathlib.NumberTheory.Pell
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify

/-!
# Bounded positive seeds and unit orbits for square inputs

Source: https://mathoverflow.net/questions/269080
Credit: @retiredrats
Uses @ordinarybob's normal form and primitivity lemmas from R1.
The starting point is @Antamansid's fixed example (17, kernel 2)
on the board, note #2204589. No bound on the kernel is fixed here.

Fix D = k^3. For each prime p and each positive unit A+B sqrt(D),
the positive solutions of r^2 = p + D*s^2 come from seeds (u,v)
with v^2 < B^2*p and u^2 < A^2*p. The descent takes place entirely
in positive integers. Its inverse reconstructs both coordinates.
An arbitrary positive solution can also be enlarged while preserving
both coordinates modulo ANY prescribed positive integer. In particular
it gives unbounded genuine instances of the nonprime-gap branch.

For k=2 we also give the exact prime criterion p=1 modulo 8, by a
small-box pigeonhole argument and the supplementary law for two.
H1 supplies congruence units. H2 is the open coverage property of
the bounded seed sets. The descent proves that H2 loses no solution.
-/

namespace OMA.R_mo_269080_R1_H1_R1

def H1 : Prop :=
  ∀ k M : ℕ, 1 < k → Squarefree k → 0 < M →
    ∃ A B : ℕ, M < A ∧ M < B ∧ A^2 = 1 + k^3*B^2 ∧ M ∣ A-1 ∧ M ∣ B

def H2 : Prop :=
  ∀ r : ℕ, 256 < r → ¬ (2*r-1).Prime →
    ∃ k : ℕ, 1 < k ∧ Squarefree k ∧ k^3 < r^2 ∧
      ∀ A B : ℕ, 1 < A → 0 < B → A^2 = 1 + k^3*B^2 →
      ∃ p u v a b : ℕ, p.Prime ∧ p < r^2 ∧ 0 < u ∧ 0 < v ∧
        u^2 = p + k^3*v^2 ∧ v^2 < B^2*p ∧ u^2 < A^2*p ∧
        a^2 = 1 + k^3*b^2 ∧ r = a*u + k^3*b*v

theorem preserve (D a b u v : ℕ) (h : a^2 = 1+D*b^2) :
    (a*u+D*b*v)^2 + D*v^2 = u^2 + D*(b*u+a*v)^2 := by
  zify at h ⊢
  linear_combination ((u:ℤ)^2 - D*v^2) * h

theorem descend (D p A B : ℕ) (hp : p.Prime)
    (hA : 1 < A) (unitEq : A^2 = 1+D*B^2)
    (r s : ℕ) (hs : 0 < s) (norm : r^2 = p+D*s^2) :
    ∃ u v a b : ℕ, 0 < u ∧ 0 < v ∧ u^2 = p+D*v^2 ∧
      v^2 < B^2*p ∧ u^2 < A^2*p ∧ a^2 = 1+D*b^2 ∧
      r = a*u+D*b*v ∧ s = b*u+a*v := by
  induction r using Nat.strong_induction_on generalizing s with
  | h r ih =>
    have hr : 0 < r := by
      by_contra! small
      have zero : r = 0 := by omega
      rw [zero] at norm
      have := hp.pos
      simp at norm
      omega
    by_cases reduced : s^2 < B^2*p
    · refine ⟨r,s,1,0,hr,hs,norm,reduced,?_,by simp,by simp,by simp⟩
      have hD : 0 < D := by
        by_contra! hzero
        rw [show D=0 by omega] at unitEq
        nlinarith
      rw [unitEq,norm]
      have := Nat.mul_lt_mul_of_pos_left reduced hD
      nlinarith only [this]
    have first : (D*B*s)^2 < (A*r)^2 := by
      have e : (A*r)^2 = (D*B*s)^2 + r^2 + D*B^2*p := by
        rw [mul_pow,unitEq,norm]
        ring
      have rr : 0 < r^2 := by positivity
      omega
    have second : (B*r)^2 ≤ (A*s)^2 := by
      rw [mul_pow, mul_pow,unitEq,norm]
      nlinarith only [Nat.le_of_not_lt reduced]
    have l := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp first
    have g := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp second
    let t := A*r - D*B*s
    let w := A*s - B*r
    have ht : 0 < t := Nat.sub_pos_of_lt l
    have eqr : r = A*t + D*B*w := by
      dsimp only [t,w]
      zify [l.le,g] at unitEq ⊢
      linear_combination -(r:ℤ) * unitEq
    have eqs : s = B*t + A*w := by
      dsimp only [t,w]
      zify [l.le,g] at unitEq ⊢
      linear_combination -(s:ℤ) * unitEq
    have pre : t^2 = p + D*w^2 := by
      have saved := preserve D A B t w unitEq
      rw [← eqr,← eqs] at saved
      omega
    have hw : 0 < w := by
      by_contra! bad
      rw [show w=0 by omega] at pre
      simp only [sq, mul_zero, add_zero] at pre
      have dv : t ∣ p := ⟨t,pre.symm⟩
      have pp := hp.two_le
      rcases (Nat.dvd_prime hp).mp dv with ht1|htp
      · rw [ht1] at pre
        omega
      · rw [htp] at pre
        nlinarith
    have smaller : t < r := by
      have step : t < A*t := lt_mul_of_one_lt_left ht hA
      omega
    obtain ⟨u,v,a,b,hu,hv,old,lv,lu,one,et,ew⟩ := ih t smaller w hw pre
    refine ⟨u,v,A*a+D*B*b,B*a+A*b,hu,hv,old,lv,lu,?_,?_,?_⟩
    · have c := preserve D A B a b unitEq
      omega
    · rw [eqr,et,ew]
      ring
    · rw [eqs,et,ew]
      ring

theorem multiply_point (D a b u v p : ℕ)
    (one : a^2 = 1+D*b^2) (norm : u^2 = p+D*v^2) :
    (a*u+D*b*v)^2 = p + D*(b*u+a*v)^2 := by
  have h := preserve D a b u v one
  omega

/-- The proposed bounded seed search is also necessary. -/
theorem to_seeds (all : OMA.R_mo_269080_R1.H1) : H2 := by
  intro r hr gap
  obtain ⟨s,k,hs,hk,sf,_,lt,prime⟩ := all r hr gap
  let p := r^2-s^2*k^3
  have hp : p.Prime := prime
  have key : r^2 = p + k^3*s^2 := by
    rw [mul_comm (k^3)]; exact (Nat.sub_add_cancel lt.le).symm
  have len : k^3 < r^2 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (pow_pos hs _)) lt
  refine ⟨k,hk,sf,len,?_⟩
  intro A B upper _ unitEq
  obtain ⟨u,v,a,b,hu,hv,h,sv,su,one,eq,_⟩ := descend (k^3) p A B hp upper unitEq r s hs key
  have strict : p < r^2 := by
    have pos : 0 < k^3*s^2 := by positivity
    omega
  exact ⟨p,u,v,a,b,hp,strict,hu,hv,h,sv,su,one,eq⟩

/-- The same kernel and prime work at arbitrarily large roots in the same
residue class, including the scale coordinate. The gap at each new root
is composite even if the gap at the original root was prime. -/
theorem lifts (units : H1) (k r s p M N : ℕ)
    (hk : 1 < k) (sf : Squarefree k) (hr : 1 < r) (hs : 0 < s)
    (hp : p.Prime) (norm : r^2 = p+k^3*s^2) (hM : 0 < M) :
    ∃ R S : ℕ, N < R ∧ 256 < R ∧ r < R ∧ 0 < S ∧
      M ∣ R-r ∧ M ∣ S-s ∧ ¬ (2*R-1).Prime ∧
      R^2 = p + k^3*S^2 ∧ (R^2).Coprime (S^2*k^3) := by
  let J := M*(2*r-1)*(N+257)
  have gap : 1 < 2*r-1 := by omega
  have bound : N+257 ≤ J := Nat.le_mul_of_pos_left _ (Nat.mul_pos hM (by omega))
  obtain ⟨A,B,hA,hB,unitEq,hjA,hjB⟩ := units k J hk sf (by omega)
  let R := A*r+k^3*B*s
  let S := B*r+A*s
  have hR : r < R := lt_of_lt_of_le (lt_mul_of_one_lt_left (by omega) (by omega : 1 < A))
    (Nat.le_add_right _ _)
  have large : A ≤ R := le_trans (Nat.le_mul_of_pos_right A (by omega : 0 < r)) (Nat.le_add_right _ _)
  have hS : 0 < S := by
    have hb : 0 < B := by omega
    have ha : 0 < A := by omega
    dsimp only [S]; positivity
  obtain ⟨a,ea⟩ := hjA
  obtain ⟨b,eb⟩ := hjB
  have ea' : A = 1 + J*a := by omega
  have er : R = r + J*(a*r+k^3*b*s) := by dsimp only [R]; rw [ea',eb]; ring
  have es : S = s + J*(b*r+a*s) := by dsimp only [S]; rw [ea',eb]; ring
  have jr : J ∣ R-r := ⟨a*r+k^3*b*s, by omega⟩
  have js : J ∣ S-s := ⟨b*r+a*s, by omega⟩
  have mj : M ∣ J := dvd_mul_of_dvd_left (dvd_mul_right M _) _
  have gj : 2*r-1 ∣ J := dvd_mul_of_dvd_left (dvd_mul_left _ M) _
  have out : R^2 = p+k^3*S^2 := multiply_point _ _ _ _ _ _ unitEq norm
  refine ⟨R,S,by omega,by omega,hR,hS,mj.trans jr,mj.trans js,?_,out,?_⟩
  · have delta := gj.trans jr
    have divides : 2*r-1 ∣ 2*R-1 := by
      rw [show 2*R-1 = (2*r-1) + 2*(R-r) by omega]
      exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right delta _)
    intro prim
    rcases (Nat.dvd_prime prim).mp divides with h|h <;> omega
  · exact OMA.R_mo_269080_R1.primitive
      (OMA.R_mo_269080_R1.positive_square (by omega))
      (OMA.R_mo_269080_R1.form_powerful hS (by omega)) hp (by rw [out]; ring)

namespace PrimeSeeds

private theorem floor_below_prime {p : ℕ} (hp : p.Prime) : p.sqrt^2 < p := by
  have bound : p.sqrt^2 ≤ p := by simpa [sq] using Nat.sqrt_le p
  by_contra! bad
  have eq := Nat.le_antisymm bound bad
  have dv : p.sqrt ∣ p := ⟨p.sqrt, by simpa [sq] using eq.symm⟩
  have pp := hp.two_le
  rcases (Nat.dvd_prime hp).mp dv with h|h
  · rw [h] at eq
    omega
  · rw [h] at eq
    nlinarith

private theorem no_double_square (x y : ℕ) (ne : x ≠ 0 ∨ y ≠ 0) : x^2 ≠ 2*y^2 := by
  intro e
  have hy : y ≠ 0 := by
    intro z
    rw [z] at e
    norm_num at e
    exact ne.elim (fun h => h e) (fun h => h z)
  have h := congrArg (fun n : ℕ => n.factorization 2) e
  change (x^2).factorization 2 = (2*y^2).factorization 2 at h
  rw [Nat.factorization_mul (by decide : 2 ≠ 0) (pow_ne_zero 2 hy),
      Finsupp.add_apply,Nat.factorization_pow,Nat.factorization_pow,
      Nat.prime_two.factorization_self,Finsupp.smul_apply,Finsupp.smul_apply] at h
  simp only [nsmul_eq_mul] at h
  omega

private theorem box (p : ℕ) (hp : p.Prime) (res : p % 8 = 1) :
    ∃ a b : ℕ, a^2 < p ∧ b^2 < p ∧ a^2 + p = 2*b^2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v,hv⟩ := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mpr (Or.inl res)
  let f : Fin (p.sqrt+1) × Fin (p.sqrt+1) → ZMod p :=
    fun a => a.1.val + v * a.2.val
  have card : Fintype.card (ZMod p) <
      Fintype.card (Fin (p.sqrt+1) × Fin (p.sqrt+1)) := by
    rw [ZMod.card,Fintype.card_prod,Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  obtain ⟨u,w,diff,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f card
  let x : ℤ := (u.1.val:ℤ)-w.1.val
  let y : ℤ := (w.2.val:ℤ)-u.2.val
  have rel : (x : ZMod p) = v * (y : ZMod p) := by
    dsimp [f] at eq
    dsimp [x,y]
    push_cast
    linear_combination eq
  have dv : (p:ℤ) ∣ x^2-2*y^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [rel,mul_pow,sq v,← hv,sub_self]
  have inx : x.natAbs ≤ p.sqrt := by dsimp [x]; omega
  have iny : y.natAbs ≤ p.sqrt := by dsimp [y]; omega
  have sa := lt_of_le_of_lt (Nat.pow_le_pow_left inx 2) (floor_below_prime hp)
  have sb := lt_of_le_of_lt (Nat.pow_le_pow_left iny 2) (floor_below_prime hp)
  have nz : x.natAbs ≠ 0 ∨ y.natAbs ≠ 0 := by
    by_contra! h
    apply diff
    apply Prod.ext <;> apply Fin.ext <;> dsimp [x,y] at * <;> omega
  have hn := no_double_square x.natAbs y.natAbs nz
  refine ⟨x.natAbs,y.natAbs,sa,sb,?_⟩
  zify at sa sb hn ⊢
  simp only [sq_abs] at sa sb hn ⊢
  obtain ⟨k,hk⟩ := dv
  have hpz : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have hi : k < 1 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h hpz.le, sq_nonneg y]
  have lo : -2 < k := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h hpz.le, sq_nonneg x]
  have he : k = -1 := by
    by_contra! h
    rw [show k=0 by omega, mul_zero] at hk
    omega
  rw [he,mul_neg_one] at hk
  omega

private theorem parity (x : ℕ) : x^2 % 4 = x % 2 := by
  have check : ∀ i : Fin 4, i.val^2 % 4 = i.val % 2 := by decide
  rw [Nat.pow_mod, check ⟨x%4,by omega⟩]
  change x%4%2 = x%2
  omega

theorem seed (p : ℕ) (hp : p.Prime) (res : p % 8 = 1) :
    ∃ r s : ℕ, 1 < r ∧ 0 < s ∧ r^2 = p + 2^3*s^2 ∧ s^2 < p := by
  obtain ⟨a,b,sa,sb,eq⟩ := box p hp res
  let r := a + 2*b
  have hp2 := hp.two_le
  have bp : 0 < b := by nlinarith
  have key : r^2 = p + 2*(a+b)^2 := by dsimp [r]; nlinarith only [eq]
  have h := congrArg (fun n : ℕ => n % 4) key
  change r^2 % 4 = (p + 2*(a+b)^2)%4 at h
  rw [parity r, Nat.add_mod p (2*(a+b)^2) 4, Nat.mul_mod 2 ((a+b)^2) 4, parity (a+b)] at h
  let s := (a+b)/2
  have he : a+b = 2*s := by dsimp [s]; omega
  refine ⟨r,s,by dsimp [r]; omega,by omega,?_,?_⟩
  · rw [key,he]; ring
  · have ab : (a+b)^2 < 4*p := by nlinarith [sq_nonneg ((a:ℤ)-b)]
    rw [he] at ab
    nlinarith

end PrimeSeeds

theorem kernel_two_exact (p : ℕ) (hp : p.Prime) :
    p%8=1 ↔ ∃ r s : ℕ, 1 < r ∧ 0 < s ∧ r^2 = p+2^3*s^2 := by
  constructor
  · intro h
    obtain ⟨r,s,hr,hs,eq,_⟩ := PrimeSeeds.seed p hp h
    exact ⟨r,s,hr,hs,eq⟩
  · rintro ⟨r,s,_,_,eq⟩
    have eq8 : r^2%8 = p%8 := by
      rw [eq, show (2:ℕ)^3=8 by decide, Nat.add_mul_mod_self_left]
    have residues : r^2%8 = 0 ∨ r^2%8 = 1 ∨ r^2%8 = 4 := by
      have check : ∀ a : Fin 8, a.val^2%8 = 0 ∨ a.val^2%8 = 1 ∨ a.val^2%8 = 4 := by decide
      rw [Nat.pow_mod r 2 8]
      exact check ⟨r%8,by omega⟩
    have hpmod := hp.eq_two_or_odd
    omega

/-- Every prime equal to one modulo eight occurs on an unbounded set of
roots where the adjacent square alone cannot answer the question. -/
theorem unbounded_kernel_two (units : H1) (p : ℕ) (hp : p.Prime) (h : p%8=1)
    (N : ℕ) : ∃ R S : ℕ, N < R ∧ 256 < R ∧ 0 < S ∧ ¬ (2*R-1).Prime ∧
      R^2 = p+8*S^2 ∧ (R^2).Coprime (8*S^2) := by
  obtain ⟨r,s,hr,hs,eq⟩ := (kernel_two_exact p hp).mp h
  obtain ⟨R,S,large,gt,_,pos,_,_,gap,norm,cop⟩ :=
    lifts units 2 r s p 1 N (by decide) Nat.prime_two.squarefree hr hs hp eq (by decide)
  exact ⟨R,S,large,gt,pos,gap,norm,by rw [mul_comm 8]; exact cop⟩

theorem main : H1 → H2 → OMA.R_mo_269080_R1.H1 := by
  intro units cover r hr gap
  obtain ⟨k,hk,sf,_,test⟩ := cover r hr gap
  obtain ⟨A,B,hA,hB,unitEq,_,_⟩ := units k 1 hk sf (by decide)
  obtain ⟨p,u,v,a,b,hp,_,hu,hv,norm,_,_,one,coord⟩ := test A B hA (by omega) unitEq
  let s := b*u+a*v
  have ha : 0 < a := by
    by_contra! bad
    rw [show a=0 by omega] at one
    simp only [zero_pow (by decide : 2 ≠ 0)] at one
    omega
  have hs : 0 < s := by dsimp only [s]; positivity
  have eq : r^2 = s^2*k^3 + p := by
    rw [coord, multiply_point _ _ _ _ _ _ one norm]
    dsimp only [s]; ring
  have pos := hp.pos
  refine ⟨s,k,hs,hk,sf,?_,by omega,?_⟩
  · exact OMA.R_mo_269080_R1.primitive
      (OMA.R_mo_269080_R1.positive_square (by omega))
      (OMA.R_mo_269080_R1.form_powerful hs (by omega)) hp eq
  · rwa [eq,Nat.add_sub_cancel_left]

end OMA.R_mo_269080_R1_H1_R1
