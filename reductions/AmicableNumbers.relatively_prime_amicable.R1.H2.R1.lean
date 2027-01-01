import OMAReductions.R_AmicableNumbers_relatively_prime_amicable_R1

/-! Single-valued inversion of least-prime deletion. Order the *cofactors*
m ≤ n, not the original pair. The fresh numerator P bounds D*p above.
When D*M ≤ P, not both removed primes can be fresh. In this region,
the cut x*M+m < n*N separates the two mixed cases. At the shared
boundary p=M, q=N either correction gives the right clamped q.
Here M,N are the least prime factors of m,n. -/
-- Credit: @kumagi
namespace OMA.R_AmicableNumbers_relatively_prime_amicable_R1_H2_R1

open Finset ArithmeticFunction OMA.R_AmicableNumbers_relatively_prime_amicable_R1
open scoped ArithmeticFunction.sigma

lemma gap (m n x M q N c : ℕ) (le : m ≤ n) (e : n*q=x*M+c) (hc : 0<c)
    (lt : q<N) : x*M+m < n*N := by
  have h := Nat.mul_le_mul_left n (show q+1 ≤ N from lt)
  rw [mul_add,mul_one] at h
  omega

lemma fresh_bound {m n x p M N : ℕ} (e : n*N=x*p+(m+x)) (lt : p<M) :
    n*N ≤ x*M+m := by
  have h := Nat.mul_le_mul_left x (show p+1 ≤ M from lt)
  rw [mul_add,mul_one] at h
  omega

lemma capped (m : ℕ) :
    (∑ t ∈ m.divisors with ¬m.minFac ∣ t, t) ≤ σ 1 m := by
  rw [sigma_one_apply]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _

/-- The test chooses which correction to use, without testing either
putative pair for amicability or evaluating sigma on a lift. -/
lemma select_q {m n x y u v : ℕ} (hm : 1 < m) (le : m ≤ n)
    (sx : m+x = σ 1 m) (lu : u ≤ m.minFac) (lv : v ≤ n.minFac)
    (hl : n*v = x*u+(if u = m.minFac then
      ∑ t ∈ m.divisors with ¬m.minFac ∣ t, t else σ 1 m))
    (hr : m*u = y*v+(if v = n.minFac then
      ∑ t ∈ n.divisors with ¬n.minFac ∣ t, t else σ 1 n)) :
    let D := m*n-x*y
    let P := y*σ 1 m+n*σ 1 n
    let c := if D*m.minFac ≤ P ∧ x*m.minFac+m < n*n.minFac then
      ∑ t ∈ m.divisors with ¬m.minFac ∣ t, t else σ 1 m
    min ((x*σ 1 n+m*c)/D) n.minFac = v := by
  intro D P c
  have mp : 0 < m := by omega
  have np : 0 < n := by omega
  have cp : 0 < (if u = m.minFac then
      ∑ t ∈ m.divisors with ¬m.minFac ∣ t, t else σ 1 m) := by
    split
    · exact corr_pos mp (Nat.minFac_prime hm.ne')
    · exact mp.trans_le (sigma_ge _ mp)
  have dp : 0 < (if v = n.minFac then
      ∑ t ∈ n.divisors with ¬n.minFac ∣ t, t else σ 1 n) := by
    split
    · exact corr_pos np (Nat.minFac_prime (by omega))
    · exact np.trans_le (sigma_ge _ np)
  obtain ⟨pos,eu,ev⟩ := forward_system mp np cp dp hl hr
  have base := clamp pos ev lv
  by_cases a : u = m.minFac
  · rw [if_pos a] at hl cp eu base
    by_cases b : v = n.minFac
    · apply le_antisymm ((min_le_right _ _).trans b.ge)
      have h : (∑ t ∈ m.divisors with ¬m.minFac ∣ t, t) ≤ c := by
        unfold c
        split
        · exact le_rfl
        · exact capped m
      rw [← base] -- compare the two clamps
      exact min_le_min (Nat.div_le_div_right (Nat.add_le_add_left
        (Nat.mul_le_mul_left m h) _)) le_rfl
    have cut := gap m n x m.minFac v n.minFac _ le (by rw [a] at hl; exact hl) cp (lt_of_le_of_ne lv b)
    rw [if_neg b, a] at eu
    have bd : D*m.minFac ≤ P := eu.le.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left y (capped m)) _)
    unfold c
    rw [if_pos ⟨bd,cut⟩]
    exact base
  rw [if_neg a] at hl eu base
  have no : ¬ (D*m.minFac ≤ P ∧ x*m.minFac+m < n*n.minFac) := by
    rintro ⟨bd,cut⟩
    by_cases b : v = n.minFac
    · rw [b, ← sx] at hl
      exact (not_le.mpr cut) (fresh_bound hl (lt_of_le_of_ne lu a))
    rw [if_neg b] at eu
    exact (not_le.mpr (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne lu a) pos))
      (bd.trans_eq eu.symm)
  unfold c
  rw [if_neg no]
  exact base

/-- Cheap necessary condition before forming either lifted number.
If either cofactor is even the fresh alternative disappears on both sides. -/
theorem sieve {m n u v : ℕ} (hm : 1 < m) (hu : u.Prime) (lu : u ≤ m.minFac)
    (h : IsAmicable (u*m) (v*n)) (hc : (u*m).Coprime (v*n)) :
    (¬2 ∣ m*n ∧ (m*n).Coprime (σ 1 m) ∧ u < m.minFac) ∨
    ((m*n).Coprime (m.minFac*σ 1 m+
      ∑ t ∈ m.divisors with ¬m.minFac ∣ t, t) ∧ u = m.minFac) := by
  have cop : (m*n).Coprime (σ 1 (u*m)) := by
    rw [h.left]
    exact ((Nat.coprime_self_add_right.mpr hc).of_dvd_left (dvd_mul_left m u)).mul_left
      ((Nat.coprime_add_self_right.mpr hc.symm).of_dvd_left (dvd_mul_left n v))
  rw [correction m u (by omega) hu,two_cases m u hu lu] at cop
  by_cases e : u = m.minFac
  · rw [if_pos e,e] at cop
    exact Or.inr ⟨cop,e⟩
  rw [if_neg e, ← Nat.succ_mul] at cop
  refine Or.inl ⟨?_,cop.of_dvd_right (dvd_mul_left _ _),lt_of_le_of_ne lu e⟩
  intro ev
  rcases hu.eq_two_or_odd' with a | a
  · rcases Nat.prime_two.dvd_mul.mp ev with b | b
    · have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) b
      omega
    have co : u.Coprime n := hc.of_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
    exact hu.coprime_iff_not_dvd.mp co (a.symm ▸ b)
  have b : 2 ∣ u.succ := even_iff_two_dvd.mp a.add_one
  have co : Nat.Coprime 2 2 := cop.of_dvd ev (b.trans (dvd_mul_right _ _))
  exact (by decide : ¬Nat.Coprime 2 2) co

theorem even_forces_repetition {m n u v : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hu : u.Prime) (hv : v.Prime) (lu : u ≤ m.minFac) (lv : v ≤ n.minFac)
    (h : IsAmicable (u*m) (v*n)) (hc : (u*m).Coprime (v*n)) (ev : 2 ∣ m*n) :
    u = m.minFac ∧ v = n.minFac := by
  have a := sieve hm hu lu h hc
  have b := sieve hn hv lv (AmicableNumbers.IsAmicable.symm h) hc.symm
  rw [mul_comm n m] at b
  exact ⟨(a.resolve_left (fun k => k.1 ev)).2,(b.resolve_left (fun k => k.1 ev)).2⟩


/-- Every lift, coprime or otherwise, has exactly the same two
removed primes. The quotient for p does not use the determinant. -/
theorem decode {m n u v : ℕ} (hm : 1 < m) (le : m ≤ n)
    (hu : u.Prime) (hv : v.Prime) (lu : u ≤ m.minFac) (lv : v ≤ n.minFac)
    (h : IsAmicable (u*m) (v*n)) :
    let x := σ 1 m-m
    let y := σ 1 n-n
    let D := m*n-x*y
    let P := y*σ 1 m+n*σ 1 n
    let c := if D*m.minFac ≤ P ∧ x*m.minFac+m < n*n.minFac then
      ∑ t ∈ m.divisors with ¬m.minFac ∣ t, t else σ 1 m
    let q := min ((x*σ 1 n+m*c)/D) n.minFac
    let d := if q = n.minFac then ∑ t ∈ n.divisors with ¬n.minFac ∣ t, t else σ 1 n
    let p := (y*q+d)/m
    p = u ∧ q = v := by
  intro x y D P c q d p
  have l := h.left
  have r := h.right
  rw [affine m u hm hu lu] at l
  rw [affine n v (hm.trans_le le) hv lv, add_comm (u*m)] at r
  have hl := (Nat.add_left_cancel l).symm
  have hr := (Nat.add_left_cancel r).symm
  rw [mul_comm v n] at hl
  rw [mul_comm u m] at hr
  have eq : q = v := select_q hm le (Nat.add_sub_of_le (sigma_ge _ (by omega))) lu lv hl hr
  refine ⟨?_,eq⟩
  unfold p d
  rw [eq, ← hr, Nat.mul_div_cancel_left _ (by omega)]

theorem unique_lift {m n u v r s : ℕ} (hm : 1 < m) (le : m ≤ n)
    (hu : u.Prime) (hv : v.Prime) (lu : u ≤ m.minFac) (lv : v ≤ n.minFac)
    (hr : r.Prime) (hs : s.Prime) (lr : r ≤ m.minFac) (ls : s ≤ n.minFac)
    (h : IsAmicable (u*m) (v*n)) (g : IsAmicable (r*m) (s*n)) :
    u = r ∧ v = s := by
  obtain ⟨a,b⟩ := decode hm le hu hv lu lv h
  obtain ⟨a',b'⟩ := decode hm le hr hs lr ls g
  exact ⟨a.symm.trans a', b.symm.trans b'⟩

/-- Pointwise correctness of the cofactor test. -/
def H1 : Prop :=
  ∀ m n : ℕ, 1 < m → m ≤ n →
    let x := σ 1 m-m
    let y := σ 1 n-n
    let D := m*n-x*y
    let P := y*σ 1 m+n*σ 1 n
    let c := if D*m.minFac ≤ P ∧ x*m.minFac+m < n*n.minFac then
      ∑ t ∈ m.divisors with ¬m.minFac ∣ t, t else σ 1 m
    let q := min ((x*σ 1 n+m*c)/D) n.minFac
    let d := if q = n.minFac then ∑ t ∈ n.divisors with ¬n.minFac ∣ t, t else σ 1 n
    let p := (y*q+d)/m
    (∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u ≤ m.minFac ∧ v ≤ n.minFac ∧
      IsAmicable (u*m) (v*n) ∧ (u*m).Coprime (v*n)) ↔
    p.Prime ∧ q.Prime ∧ p ≤ m.minFac ∧ m ∣ y*q+d ∧
      n*q = x*p+(if p = m.minFac then ∑ t ∈ m.divisors with ¬m.minFac ∣ t, t else σ 1 m) ∧
      (p*m).Coprime (q*n)

theorem test_iff : H1 := by
  intro m n hm le x y D P c q d p
  constructor
  · rintro ⟨u,v,hu,hv,lu,lv,h,hc⟩
    obtain ⟨ep,eq⟩ := decode hm le hu hv lu lv h
    change p = u at ep
    change q = v at eq
    subst u
    subst v
    have a := h.left
    have b := h.right
    rw [affine m p hm hu lu] at a
    rw [affine n q (hm.trans_le le) hv lv, add_comm (p*m)] at b
    refine ⟨hu,hv,lu,⟨p,?_⟩,?_,hc⟩
    · rw [mul_comm m p]
      exact Nat.add_left_cancel b
    rw [mul_comm n q]
    exact (Nat.add_left_cancel a).symm
  rintro ⟨hp,hq,lp,dv,e,hc⟩
  have ne : p*m ≠ q*n := by
    intro he
    rw [← he, Nat.coprime_self] at hc
    exact (show 1 < p*m from hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ (by omega))).ne hc.symm
  have lq : q ≤ n.minFac := min_le_right _ _
  have b : y*q+d = p*m := by
    rw [mul_comm p m]
    exact (Nat.mul_div_cancel' dv).symm
  refine ⟨p,q,hp,hq,lp,lq,⟨?_,?_,ne⟩,hc⟩
  · rw [affine m p hm hp lp, ← e, mul_comm n q]
  rw [affine n q (hm.trans_le le) hq lq, b, add_comm]

/-- Only the two ordered cofactor indices remain to be found. -/
def H2 : Prop :=
  ∃ m n : ℕ, 1 < m ∧ m < n ∧
    let x := σ 1 m-m
    let y := σ 1 n-n
    let D := m*n-x*y
    let P := y*σ 1 m+n*σ 1 n
    let c := if D*m.minFac ≤ P ∧ x*m.minFac+m < n*n.minFac then
      ∑ t ∈ m.divisors with ¬m.minFac ∣ t, t else σ 1 m
    let q := min ((x*σ 1 n+m*c)/D) n.minFac
    let d := if q = n.minFac then ∑ t ∈ n.divisors with ¬n.minFac ∣ t, t else σ 1 n
    let p := (y*q+d)/m
    p.Prime ∧ q.Prime ∧ p ≤ m.minFac ∧ m ∣ y*q+d ∧
      n*q = x*p+(if p = m.minFac then ∑ t ∈ m.divisors with ¬m.minFac ∣ t, t else σ 1 m) ∧
      (p*m).Coprime (q*n)

theorem main : H1 → H2 → OMA.R_AmicableNumbers_relatively_prime_amicable_R1.H2 := by
  intro h1 h2
  obtain ⟨m,n,hm,lt,t⟩ := h2
  obtain ⟨u,v,_,_,_,_,h,hc⟩ := (h1 m n hm lt.le).mpr t
  exact necessary ⟨u*m,v*n,h,h.ne,hc⟩

/-- No coprime amicable pair is lost by the strict ordering in H2. -/
theorem converse (t : OMA.R_AmicableNumbers_relatively_prime_amicable_R1.H2) : H2 := by
  obtain ⟨a,b,h,_,hc⟩ := OMA.R_AmicableNumbers_relatively_prime_amicable_R1.main affine t
  obtain ⟨m,u,hm,hu,lu,ea⟩ := peel h
  obtain ⟨n,v,hn,hv,lv,eb⟩ := peel (AmicableNumbers.IsAmicable.symm h)
  subst a
  subst b
  have co : m.Coprime n := hc.of_dvd (dvd_mul_left _ _) (dvd_mul_left _ _)
  rcases lt_trichotomy m n with lt | eq | gt
  · exact ⟨m,n,hm,lt,(test_iff m n hm lt.le).mp ⟨u,v,hu,hv,lu,lv,h,hc⟩⟩
  · rw [eq,Nat.coprime_self] at co
    omega
  exact ⟨n,m,hn,gt,(test_iff n m hn gt.le).mp
    ⟨v,u,hv,hu,lv,lu,AmicableNumbers.IsAmicable.symm h,hc.symm⟩⟩

theorem equivalence : OMA.R_AmicableNumbers_relatively_prime_amicable_R1.H2 ↔ H2 :=
  ⟨converse, main test_iff⟩

lemma erased_data {a b : ℕ} (h : IsAmicable a b) :
    1 < a / a.minFac ∧ a.minFac.Prime ∧ a.minFac ≤ (a / a.minFac).minFac ∧
    a.minFac * (a / a.minFac) = a := by
  have ha : 0 < a := by
    by_contra! e
    have t := h.left
    rw [show a = 0 by omega] at t
    simp at t
    exact h.ne (by omega)
  have hb : 0 < b := by
    by_contra! e
    have t := h.right
    rw [show b = 0 by omega] at t
    simp at t
    omega
  have bn : b ≠ 1 := by
    intro e
    have t := h.right
    rw [e] at t
    simp at t
    omega
  have an : a ≠ 1 := by
    intro e
    have t := h.left
    rw [e] at t
    simp at t
    omega
  have np : ¬ a.Prime := by
    intro pr
    have t := h.left
    rw [sigma_one_apply, pr.divisors, sum_pair pr.ne_one.symm] at t
    omega
  let p := a.minFac
  let m := a / p
  have prime : p.Prime := Nat.minFac_prime an
  have e : p*m = a := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hm : 1 < m := prime.one_lt.trans_le (Nat.minFac_le_div ha np)
  have hd : m ∣ a := ⟨p, by rw [mul_comm]; exact e.symm⟩
  exact ⟨hm,prime,Nat.minFac_le_of_dvd
    (Nat.minFac_prime hm.ne').two_le ((Nat.minFac_dvd m).trans hd),e⟩

/-- Removing one copy of the least prime on each side is injective on
ordered amicable pairs. No assumption on parity or multiplicities. -/
theorem erase_injective :
    Set.InjOn (fun z : ℕ × ℕ => (z.1 / z.1.minFac, z.2 / z.2.minFac))
      {z | IsAmicable z.1 z.2} := by
  rintro ⟨a,b⟩ (h : IsAmicable a b) ⟨u,v⟩ (h' : IsAmicable u v) eq
  change (a / a.minFac,b / b.minFac) = (u / u.minFac,v / v.minFac) at eq
  obtain ⟨ea,eb⟩ := Prod.mk.inj eq
  obtain ⟨hm,hp,lp,pa⟩ := erased_data h
  obtain ⟨hn,hq,lq,qb⟩ := erased_data (AmicableNumbers.IsAmicable.symm h)
  obtain ⟨_,hr,lr,ru⟩ := erased_data h'
  obtain ⟨_,hs,ls,sv⟩ := erased_data (AmicableNumbers.IsAmicable.symm h')
  rw [← ea] at lr ru
  rw [← eb] at ls sv
  have same : a.minFac = u.minFac ∧ b.minFac = v.minFac := by
    rcases le_total (a/a.minFac) (b/b.minFac) with le | le
    · exact unique_lift hm le hp hq lp lq hr hs lr ls (by rwa [pa,qb]) (by rwa [ru,sv])
    exact And.symm (unique_lift hn le hq hp lq lp hs hr ls lr
      (by rw [qb,pa]; exact AmicableNumbers.IsAmicable.symm h)
      (by rw [sv,ru]; exact AmicableNumbers.IsAmicable.symm h'))
  obtain ⟨e,f⟩ := same
  have ha := (congrArg (· * (a/a.minFac)) e)
  have hb := (congrArg (· * (b/b.minFac)) f)
  rw [pa,ru] at ha
  rw [qb,sv] at hb
  exact Prod.ext ha hb


end OMA.R_AmicableNumbers_relatively_prime_amicable_R1_H2_R1

