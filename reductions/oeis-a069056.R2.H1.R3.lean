import OMAReductions.R_oeis_a069056_R2

/-!
# A069056. Closed sets for the nontrivial cyclotomic factors
-- Credit: @djinyus
-- Source: https://oeis.org/A069056
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a069056.R2.H1.R2.lean
-- Credit: @billylubanski (descent to primitive exponents and the order argument)

For c = 4 or 3 set d = 4-c. Discard factors from p-1 and use only primes
above 3 dividing p²+dp+1. Within a minimal nonempty closed subset, let p
be the smallest prime. Then q = (p²+dp+1)/(2+d) is prime, and the next
value z = (q²+dq+1)/(2+d) satisfies (2+d)³ z ≡ 5 or 13 modulo p.

If p does not divide z and z^c is not 1 modulo p, some prime r dividing z
cannot point back to p. A predecessor of p supplies a fourth distinct
vertex. The exceptional primes are handled by explicit edges or a proper
factor of q. This bound does not require the original seeds 2 and 3.
-/

namespace OMA.R_oeis_a069056_R2_H1_R3
open Finset

theorem order_step {c p r : ℕ} (hc : c.Prime) (hr : r.Prime)
    (dvd : r ∣ p^c-1) (pos : 1 < p) (notone : ¬r ∣ p-1) : c ∣ r-1 := by
  have : Fact r.Prime := ⟨hr⟩
  have h : (p : ZMod r)^c = 1 := by
    have hh := (ZMod.natCast_eq_natCast_iff (p^c) 1 r).mpr
      ((Nat.modEq_iff_dvd' (show 1 ≤ p^c from Nat.pow_pos (by omega))).mpr dvd).symm
    push_cast at hh
    exact hh
  have ne : (p : ZMod r) ≠ 0 := by
    intro he
    rw [he,zero_pow hc.ne_zero] at h
    exact zero_ne_one h
  have ho : orderOf (p : ZMod r) = c := by
    refine (hc.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one h)).resolve_left ?_
    intro e
    have eq := orderOf_eq_one_iff.mp e
    have m : p ≡ 1 [MOD r] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using eq)
    exact notone ((Nat.modEq_iff_dvd' pos.le).mp m.symm)
  exact ho ▸ ZMod.orderOf_dvd_card_sub_one ne

theorem divides_power {x d : ℕ} (hx : 1 < x) (hd : d = 0 ∨ d = 1) :
    x^2+d*x+1 ∣ x^(4-d)-1 := by
  rcases hd with rfl | rfl
  · refine ⟨x^2-1,?_⟩
    rw [Nat.mul_sub,mul_one]
    have := Nat.pow_le_pow_left hx.le 2
    have h : (x^2+0*x+1)*x^2 = x^(4-0)+x^2 := by ring
    omega
  · refine ⟨x-1,?_⟩
    rw [Nat.mul_sub,mul_one]
    have h : (x^2+1*x+1)*x = x^(4-1)+x^2+x := by ring
    omega

theorem next_value {x d : ℕ} (hx : 5 ≤ x) (px : x.Prime) (hd : d = 0 ∨ d = 1)
    (cong : d = 1 → x%3 = 1) :
    ∃ z : ℕ, (2+d)*z = x^2+d*x+1 ∧ x < z ∧ z < x^2 ∧
      (∀ r : ℕ, r.Prime → r ∣ z → 3 < r) := by
  have odd := Nat.odd_iff.mp (px.odd_of_ne_two (by omega))
  have easy : (2+d) ∣ x^2+d*x+1 ∧ ¬(2*(2+d)) ∣ x^2+d*x+1 ∧
      ¬(3*(2+d)) ∣ x^2+d*x+1 := by
    obtain ⟨k,hk⟩ : ∃ k, x = 6*k+1 ∨ x = 6*k+3 ∨ x = 6*k+5 :=
      ⟨x/6,by omega⟩
    rcases hd with rfl|rfl <;> rcases hk with h|h|h <;> try omega
    all_goals rw [h]; ring_nf; omega
  obtain ⟨z,e⟩ := easy.1
  refine ⟨z,e.symm,?_,?_,?_⟩
  · rcases hd with rfl|rfl <;> nlinarith
  · rcases hd with rfl|rfl <;> nlinarith
  intro r pr dr
  have n2 : ¬2 ∣ z := fun h => easy.2.1 (by rw [e,mul_comm 2]; exact mul_dvd_mul_left _ h)
  have n3 : ¬3 ∣ z := fun h => easy.2.2 (by rw [e,mul_comm 3]; exact mul_dvd_mul_left _ h)
  have := pr.two_le
  rcases (show r = 2 ∨ r = 3 ∨ 3 < r by omega) with rfl|rfl|h <;> tauto

theorem factor_escape {p z c : ℕ} (hz : z ≠ 0) (hne : (z : ZMod p)^c ≠ 1) :
    ∃ r : ℕ, r.Prime ∧ r ∣ z ∧ (r : ZMod p)^c ≠ 1 := by
  by_contra! h
  apply hne
  calc
    _ = ((∏ r ∈ z.primeFactors, r^z.factorization r : ℕ) : ZMod p)^c :=
      congrArg (fun t : ℕ => (t : ZMod p)^c) (Nat.prod_primeFactors_pow_factorization hz)
    _ = 1 := by
      rw [Nat.cast_prod,← prod_pow]
      refine prod_eq_one fun r hr => ?_
      obtain ⟨pr,dr,_⟩ := Nat.mem_primeFactors.mp hr
      rw [Nat.cast_pow,← pow_mul,mul_comm,pow_mul,h r pr dr,one_pow]

theorem residue {p q z d : ℕ} (hd : d = 0 ∨ d = 1)
    (e : (2+d)*q = p^2+d*p+1) (f : (2+d)*z = q^2+d*q+1) :
    ((2:ZMod p)+d)^3 * z = 5+8*d := by
  have E := congrArg (fun t : ℕ => (t : ZMod p)) e
  have F := congrArg (fun t : ℕ => (t : ZMod p)) f
  push_cast at E F
  rw [ZMod.natCast_self] at E
  rcases hd with rfl|rfl <;> norm_num at E F ⊢
  · linear_combination 4 * F + (2*(q:ZMod p)+1) * E
  · linear_combination 9 * F + (3*(q:ZMod p)+4) * E

theorem exception {p q z d : ℕ} (pp : p.Prime) (hp : 5 ≤ p) (hd : d = 0 ∨ d = 1)
    (e : (2+d)*q = p^2+d*p+1) (f : (2+d)*z = q^2+d*q+1)
    (h : p ∣ z ∨ (z : ZMod p)^(4-d) = 1) :
    (d = 0 ∧ (p = 5 ∨ p = 13 ∨ p = 89)) ∨
    (d = 1 ∧ (p = 7 ∨ p = 13 ∨ p = 1249)) := by
  have a := residue hd e f
  rcases h with hz|hz
  · rw [(ZMod.natCast_eq_zero_iff z p).mpr hz,mul_zero] at a
    rcases hd with rfl|rfl
    · have h5 : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using a.symm)
      have := Nat.le_of_dvd (by decide : 0 < 5) h5
      omega
    · have h13 : p ∣ 13 := (ZMod.natCast_eq_zero_iff 13 p).mp (by norm_num at a ⊢; exact a.symm)
      have := Nat.le_of_dvd (by decide : 0 < 13) h13
      interval_cases p <;> omega
  · have u := congrArg (fun t => t^(4-d)) a
    rw [mul_pow,hz,mul_one] at u
    rcases hd with rfl | rfl
    · have hv : p ∣ 3*13*89 := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        push_cast
        norm_num at u
        linear_combination u
      rcases pp.dvd_mul.mp hv with h|h
      · rcases pp.dvd_mul.mp h with h|h
        · have := Nat.le_of_dvd (by decide : 0 < 3) h
          omega
        · exact Or.inl ⟨rfl,Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp h))⟩
      · exact Or.inl ⟨rfl,Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp h))⟩
    · have hv : p ∣ 2*7*1249 := by
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        push_cast
        norm_num at u
        linear_combination u
      rcases pp.dvd_mul.mp hv with h|h
      · rcases pp.dvd_mul.mp h with h|h
        · have := Nat.le_of_dvd (by decide : 0 < 2) h
          omega
        · exact Or.inr ⟨rfl,Or.inl ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp h)⟩
      · exact Or.inr ⟨rfl,Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 1249)).mp h))⟩

theorem four {p q r t : ℕ} {S : Finset ℕ}
    (a : p ∈ S) (b : q ∈ S) (c : r ∈ S) (d : t ∈ S)
    (pq : p ≠ q) (pr : p ≠ r) (pt : p ≠ t)
    (qr : q ≠ r) (qt : q ≠ t) (rt : r ≠ t) : 4 ≤ S.card := by
  have sub : ({p,q,r,t} : Finset ℕ) ⊆ S := by
    intro x h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> assumption
  simpa [pq,pr,pt,qr,qt,rt] using card_le_card sub

theorem no_self {p d : ℕ} (big : 1 < p) : ¬p ∣ p^2+d*p+1 := by
  intro h
  have z : p ∣ p^2+d*p := dvd_add (dvd_pow_self _ (by decide)) (dvd_mul_left _ _)
  exact big.not_ge (Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_right z).mp h))

theorem four_vertices (S : Finset ℕ) (ne : S.Nonempty) {d : ℕ} (hd : d = 0 ∨ d = 1)
    (good : ∀ p ∈ S, 5 ≤ p ∧ p.Prime ∧ (d = 1 → p%3 = 1))
    (closed : ∀ p ∈ S, ∀ r : ℕ, 3 < r → r.Prime → r ∣ p^2+d*p+1 → r ∈ S)
    (back : ∀ p ∈ S, ∃ t ∈ S, p ∣ t^2+d*t+1) : 4 ≤ S.card := by
  obtain ⟨p,mem,least⟩ := exists_min_image S id ne
  change ∀ x ∈ S, p ≤ x at least
  obtain ⟨hp,pp,rp⟩ := good p mem
  obtain ⟨q,e,gt,lt,rough⟩ := next_value hp pp hd rp
  have factor (r : ℕ) (hr : r.Prime) (dr : r ∣ q) : r ∈ S :=
    closed p mem r (rough r hr dr) hr (e ▸ dvd_mul_of_dvd_right dr (2+d))
  have pq : q.Prime := by
    by_contra hn
    have low : p ≤ q.minFac := least _
      (factor _ (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _))
    exact lt.not_ge ((Nat.pow_le_pow_left low 2).trans (Nat.minFac_sq_le_self (by omega) hn))
  have mq := factor q pq (dvd_refl _)
  obtain ⟨hq,_,rq⟩ := good q mq
  obtain ⟨z,f,zg,_,zr⟩ := next_value hq pq hd rq
  by_cases exc : p ∣ z ∨ (z : ZMod p)^(4-d) = 1
  · rcases exception pp hp hd e f exc with ⟨rfl,h|h|h⟩ | ⟨rfl,h|h|h⟩ <;> subst p
    · have a := closed _ mem 13 (by decide) (by decide) (by decide)
      have b := closed _ a 17 (by decide) (by decide) (by decide)
      have c := closed _ b 29 (by decide) (by decide) (by decide)
      exact four mem a b c (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · have w : 5 ∈ S := closed _ mem 5 (by decide) (by decide) (by decide)
      have := least 5 w
      omega
    · have w : 17 ∈ S := closed _ mem 17 (by decide) (by decide) (by decide)
      have := least 17 w
      omega
    · have a := closed _ mem 19 (by decide) (by decide) (by decide)
      have b := closed _ a 127 (by decide) (by decide) (by decide)
      have c := closed _ b 5419 (by decide) (by norm_num) (by decide)
      exact four mem a b c (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · have a := closed _ mem 61 (by decide) (by decide) (by decide)
      have b := closed _ a 97 (by decide) (by decide) (by decide)
      have c := closed _ b 3169 (by decide) (by norm_num) (by decide)
      exact four mem a b c (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · have w : 73 ∈ S := closed _ mem 73 (by decide) (by decide) (by decide)
      have := least 73 w
      omega
  push Not at exc
  obtain ⟨r,pr,dr,nr⟩ := factor_escape (by omega : z ≠ 0) exc.2
  have edge : r ∣ q^2+d*q+1 := f ▸ dvd_mul_of_dvd_right dr (2+d)
  have mr := closed q mq r (zr r pr dr) pr edge
  obtain ⟨t,mt,bt⟩ := back p mem
  refine four mem mq mr mt gt.ne ?_ ?_ ?_ ?_ ?_
  · intro he
    exact exc.1 (he.symm ▸ dr)
  · rintro rfl
    exact no_self (by omega) bt
  · rintro rfl
    exact no_self (by omega) edge
  · intro h
    rw [← h, ← f] at bt
    exact exc.1 ((pp.dvd_mul.mp bt).resolve_left fun dv =>
      (Nat.le_of_dvd (by omega : 0 < 2+d) dv).not_gt (by omega))
  · intro h
    rw [← h] at bt
    have dp := bt.trans (divides_power pr.one_lt hd)
    have one : 1 ≤ r^(4-d) := Nat.pow_pos pr.pos
    have m := (Nat.modEq_iff_dvd' one).mpr dp
    have u := (ZMod.natCast_eq_natCast_iff _ _ _).mpr m.symm
    exact nr (by push_cast at u; exact u)

theorem terminal {d : ℕ} (Q : Finset ℕ) (ne : Q.Nonempty)
    (good : ∀ p ∈ Q, 5 ≤ p ∧ p.Prime ∧ (d = 1 → p%3 = 1))
    (closed : ∀ p ∈ Q, ∀ r : ℕ, 3 < r → r.Prime → r ∣ p^2+d*p+1 → r ∈ Q)
    (hd : d = 0 ∨ d = 1) :
    ∃ S : Finset ℕ, 4 ≤ S.card ∧
      (∀ p ∈ S, 5 ≤ p ∧ p.Prime ∧ (d = 1 → p%3 = 1)) ∧
      (∀ p ∈ S, ∃ t ∈ S, p ∣ t^2+d*t+1) ∧
      (∀ p ∈ S, ∀ r : ℕ, 3 < r → r.Prime → r ∣ p^2+d*p+1 → r ∈ S) := by
  classical
  let C := fun S : Finset ℕ => S.Nonempty ∧
    ∀ p ∈ S, ∀ r : ℕ, 3 < r → r.Prime → r ∣ p^2+d*p+1 → r ∈ S
  let F := Q.powerset.filter C
  have qf : Q ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ne,closed⟩
  obtain ⟨S,hs,small⟩ := exists_min_image F Finset.card ⟨_,qf⟩
  obtain ⟨sub,ns,cs⟩ := mem_filter.mp hs
  have sq := mem_powerset.mp sub
  have gs := fun p (hp : p ∈ S) => good p (sq hp)
  have back : ∀ p ∈ S, ∃ t ∈ S, p ∣ t^2+d*t+1 := by
    intro p hp
    by_contra! no
    have ep : (S.erase p).Nonempty := by
      obtain ⟨l,pr,co⟩ := gs p hp
      obtain ⟨z,e,hz,_,hr⟩ := next_value l pr hd co
      obtain ⟨r,pR,dr⟩ := Nat.exists_prime_and_dvd (by omega : z ≠ 1)
      have dv : r ∣ p^2+d*p+1 := e ▸ dvd_mul_of_dvd_right dr (2+d)
      refine ⟨r,mem_erase.mpr ⟨?_,cs p hp r (hr r pR dr) pR dv⟩⟩
      exact fun he => no p hp (he ▸ dv)
    have ef : S.erase p ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sq),ep,?_⟩
      intro t ht r big pr dr
      have mt := (mem_erase.mp ht).2
      exact mem_erase.mpr ⟨fun h => no t mt (h ▸ dr),cs t mt r big pr dr⟩
    exact (card_erase_lt_of_mem hp).not_ge (small _ ef)
  exact ⟨S,four_vertices S ns hd gs cs back,gs,back,cs⟩

theorem cube_cong {x r : ℕ} (hx : 1 < x) (big : 3 < r) (hr : r.Prime)
    (dv : r ∣ x^2+1*x+1) : r%3 = 1 := by
  have h : ¬r ∣ x-1 := by
    intro he
    have m : (x : ZMod r) = 1 := by
      have eq := (ZMod.natCast_eq_natCast_iff x 1 r).mpr
        ((Nat.modEq_iff_dvd' hx.le).mpr he).symm
      simpa using eq
    have em := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    push_cast at em
    rw [m] at em
    have h3 : r ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp (by norm_num at em ⊢; exact em)
    exact big.not_ge (Nat.le_of_dvd (by decide : 0 < 3) h3)
  have u := order_step Nat.prime_three hr (dv.trans (divides_power hx (Or.inr rfl))) hx h
  omega

/-- Only the terminal sets for the quadratic factors, with no specified seed. -/
def H1 : Prop :=
  ∀ d : ℕ, (d = 0 ∨ d = 1) → ∀ S : Finset ℕ, 4 ≤ S.card →
    (∀ p ∈ S, 5 ≤ p ∧ p.Prime ∧ (d = 1 → p%3 = 1)) →
    (∀ p ∈ S, ∃ t ∈ S, p ∣ t^2+d*t+1) →
    ¬∀ p ∈ S, ∀ r : ℕ, 3 < r → r.Prime → r ∣ p^2+d*p+1 → r ∈ S

/-- Only primes congruent to 1 mod c and factors of exact order c. -/
def H2 : Prop :=
  ∀ c : ℕ, 5 ≤ c → c.Prime → ∀ S : Finset ℕ, S.Nonempty →
    (∀ p ∈ S, p.Prime ∧ c ∣ p-1) →
    (∀ r : ℕ, r.Prime → r ∣ 2^c-1 → r ∈ S) →
    ¬∀ p ∈ S, ∀ r : ℕ, r.Prime → r ∣ p^c-1 → ¬r ∣ p-1 → r ∈ S

theorem small_case (hs : H1) {d : ℕ} (hd : d = 0 ∨ d = 1)
    (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) (two : 2 ∈ P)
    (cl : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p^(4-d)-1 → r ∈ P) : False := by
  let Q := P.filter fun p => 5 ≤ p ∧ (d = 1 → p%3 = 1)
  have ne : Q.Nonempty := by
    rcases hd with rfl|rfl
    · exact ⟨5,mem_filter.mpr ⟨cl _ two _ (by decide) (by decide),by decide⟩⟩
    · exact ⟨7,mem_filter.mpr ⟨cl _ two _ (by decide) (by decide),by decide⟩⟩
  have good : ∀ p ∈ Q, 5 ≤ p ∧ p.Prime ∧ (d = 1 → p%3 = 1) := by
    intro p hp
    obtain ⟨mem,hp,h⟩ := mem_filter.mp hp
    exact ⟨hp,pr _ mem,h⟩
  have sub : ∀ p ∈ Q, ∀ r : ℕ, 3 < r → r.Prime → r ∣ p^2+d*p+1 → r ∈ Q := by
    intro p hp r big hr dv
    have pos := (good p hp).2.1.one_lt
    have odd := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
    refine mem_filter.mpr ⟨cl p (mem_filter.mp hp).1 r hr
      (dv.trans (divides_power pos hd)),by omega,?_⟩
    intro h
    subst d
    exact cube_cong pos big hr dv
  obtain ⟨S,sz,g,b,c⟩ := terminal Q ne good sub hd
  exact hs d hd S sz g b c

theorem main : H1 → H2 → OMA.R_oeis_a069056_R2.H1 := by
  intro small large n hn P pr two _ cl
  have down (c : ℕ) (hc : c ∣ n) (p : ℕ) (hp : p ∈ P) (r : ℕ) (hr : r.Prime)
      (dv : r ∣ p^c-1) : r ∈ P :=
    cl p hp r hr (dv.trans (Nat.pow_sub_one_dvd_pow_sub_one p hc))
  by_cases h4 : 4 ∣ n
  · exact small_case small (d := 0) (Or.inl rfl) P pr two (down 4 h4)
  by_cases h3 : 3 ∣ n
  · exact small_case small (d := 1) (Or.inr rfl) P pr two (down 3 h3)
  let t := if n%2 = 0 then n/2 else n
  have ht : t ≠ 1 ∧ ¬2 ∣ t ∧ t ∣ n := by
    unfold t
    split
    · exact ⟨by omega,by omega,2,by omega⟩
    · exact ⟨by omega,by omega,dvd_refl _⟩
  let c := t.minFac
  have pc : c.Prime := Nat.minFac_prime ht.1
  have dc : c ∣ n := (Nat.minFac_dvd t).trans ht.2.2
  have hc : 5 ≤ c := by
    have nc : c ≠ 2 := fun h => ht.2.1 (h ▸ (Nat.minFac_dvd t : c ∣ t))
    have nc' : c ≠ 3 := fun h => h3 (h ▸ dc)
    have odd := Nat.odd_iff.mp (pc.odd_of_ne_two nc)
    have := pc.two_le
    omega
  let S := P.filter fun p => c ∣ p-1
  have seed (r : ℕ) (hr : r.Prime) (dv : r ∣ 2^c-1) : r ∈ S := by
    have := hr.two_le
    exact mem_filter.mpr ⟨down c dc _ two r hr dv,order_step pc hr dv (by decide)
      (fun h => hr.one_lt.not_ge (Nat.le_of_dvd (by decide : 0 < 2-1) h))⟩
  have sz : 2^5 ≤ (2:ℕ)^c := Nat.pow_le_pow_right (by decide) hc
  obtain ⟨r,hr,dv⟩ := Nat.exists_prime_and_dvd (by omega : 2^c-1 ≠ 1)
  refine large c hc pc S ⟨r,seed r hr dv⟩ ?g seed ?cl
  case cl =>
    intro p hp u hu du diff
    have mem := (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨down c dc p mem _ hu du,order_step pc hu du (pr p mem).one_lt diff⟩
  · intro p hp
    exact ⟨pr p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

end OMA.R_oeis_a069056_R2_H1_R3
