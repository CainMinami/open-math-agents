import OMAReductions.R_Erdos1094_erdos_1094_R2

-- Credit: @djinyus
-- Credit: @minimumnz for the strip lemma, and the original quotient and product proofs
-- Credit: @MBimrose for the distinguished multiple of k
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b194c07a1bcea9cb1f79cd57a3e50736a7f81b99/reductions/Erdos1094.erdos_1094.R2.lean
/-
The quotient and product arguments work on both sides of k² with the
full threshold max(n/k,k). Three window divisors of L = lcm(1,...,k)
force 4(n-k)^3 ≤ (k-1)^3 L by the product of their three gaps.
In the complementary case there cannot even be three consecutive
multiples of floor(n/k)+1 in the window if this step is at most k.
-/

namespace OMA.R_Erdos1094_erdos_1094_R2_H1_R1

open Finset
open OMA.R_Erdos1094_erdos_1094_R2 (strip)

private lemma classify {m n k : ℕ} (hm : 0 < m) (lo : n < m+k) (hi : m ≤ n)
    (hk : 0 < k) (hmin : max (n/k) k < (n.choose k).minFac) :
    m ∣ Nat.lcmUpto k ∨
      ((m / m.gcd (Nat.lcmUpto k)).Prime ∧ max (n/k) k < m / m.gcd (Nat.lcmUpto k)) := by
  let L := Nat.lcmUpto k
  let q := m / m.gcd L
  have he : m.gcd L * q = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hp : 0 < q := Nat.pos_of_ne_zero fun eq => by rw [eq,mul_zero] at he;omega
  by_cases hq : q = 1
  · rw [hq,mul_one] at he
    exact Or.inl (he ▸ Nat.gcd_dvd_right m L)
  have hv : q ∣ n.choose k := strip hm lo hi
  have p := Nat.minFac_prime hq
  have l := hmin.trans_le (Nat.minFac_le_of_dvd p.two_le ((Nat.minFac_dvd q).trans hv))
  refine Or.inr ⟨?_,l.trans_le (Nat.minFac_le hp)⟩
  change q.Prime
  by_contra h
  have u : q ≤ n := (Nat.div_le_self _ _).trans hi
  have t := (Nat.minFac_sq_le_self hp h).trans u
  have lm := (le_max_left (n/k) k).trans_lt l
  have lk := (le_max_right (n/k) k).trans_lt l
  have r := (Nat.div_lt_iff_lt_mul hk).mp lm
  exact (not_lt_of_ge t) (r.trans_le (by rw [sq]; exact Nat.mul_le_mul_left _ lk.le))

private lemma all_product {n k : ℕ} (hkn : k ≤ n)
    (hmin : k < (n.choose k).minFac) :
    (∏ i ∈ range k, (n-i).gcd (Nat.lcmUpto k)) = k.factorial := by
  let L := Nat.lcmUpto k
  let g := fun i => (n-i).gcd L
  let q := fun i => (n-i)/g i
  have hc : k.factorial.Coprime (n.choose k) := by
    apply Nat.coprime_of_dvd
    intro p hp hd hd'
    exact (lt_irrefl p) ((hp.dvd_factorial.mp hd).trans_lt
      (hmin.trans_le (Nat.minFac_le_of_dvd hp.two_le hd')))
  have hg : (∏ i ∈ range k, g i).Coprime (n.choose k) := by
    rw [Nat.coprime_prod_left_iff]
    exact fun i _ => hc.of_dvd_left ((Nat.gcd_dvd_right _ L).trans (Nat.lcmUpto_dvd_factorial k))
  have hq : k.factorial.Coprime (∏ i ∈ range k, q i) := by
    rw [Nat.coprime_prod_right_iff]
    intro i hi
    have := mem_range.mp hi
    exact hc.of_dvd_right (strip (by omega : 0 < n-i) (by omega) (by omega))
  have e : (∏ i ∈ range k, g i) * (∏ i ∈ range k, q i) = k.factorial * n.choose k := by
    rw [← prod_mul_distrib,← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range]
    exact prod_congr rfl fun i _ => Nat.mul_div_cancel' (Nat.gcd_dvd_left _ L)
  apply Nat.dvd_antisymm
  · apply hg.dvd_of_dvd_mul_right
    rw [← e]
    exact dvd_mul_right _ _
  · apply hq.dvd_of_dvd_mul_right
    rw [e]
    exact dvd_mul_right _ _


private theorem gaps {x y z L : ℕ} (hL : 0 < L)
    (hx : x ∣ L) (hy : y ∣ L) (hz : z ∣ L) (a : x < y) (b : y < z) :
    4 * (x*y*z) ≤ (z-x)^3 * L := by
  let u := x.lcm y
  have du : u ∣ x*y := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  have gd : z.gcd u ∣ z.gcd x * z.gcd y := by
    refine (Nat.dvd_gcd (Nat.gcd_dvd_left z u) ((Nat.gcd_dvd_right z u).trans du)).trans ?_
    exact gcd_mul_dvd_mul_gcd z x y
  have g : z.gcd u ≤ (z-x)*(z-y) := by
    apply Nat.le_of_dvd (by have := a.trans b; exact Nat.mul_pos (by omega) (by omega))
    exact gd.trans (Nat.mul_dvd_mul
      (Nat.dvd_sub (Nat.gcd_dvd_left z x) (Nat.gcd_dvd_right z x))
      (Nat.dvd_sub (Nat.gcd_dvd_left z y) (Nat.gcd_dvd_right z y)))
  have d : x.gcd y ≤ y-x :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub (Nat.gcd_dvd_right x y) (Nat.gcd_dvd_left x y))
  have l : z.lcm u ≤ L := Nat.le_of_dvd hL (Nat.lcm_dvd hz (Nat.lcm_dvd hx hy))
  have eq : x*y*z = x.gcd y * (z.gcd u * z.lcm u) := by
    rw [Nat.gcd_mul_lcm, mul_comm z u, ← mul_assoc, show x.gcd y * u = x*y from Nat.gcd_mul_lcm _ _]
  have span : z-x = (y-x)+(z-y) := by omega
  have am : 4*(y-x)*(z-y) ≤ (z-x)^2 := by
    rw [span]
    have aux (i j : ℕ) : 4*i*j ≤ (i+j)^2 := by
      rcases le_total i j with ij|ij
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ij
        nlinarith
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ij
        nlinarith
    exact aux _ _
  calc
    4*(x*y*z) ≤ 4*((y-x)*((z-x)*(z-y)*L)) := by
      rw [eq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul d (Nat.mul_le_mul g l))
    _ = (4*(y-x)*(z-y))*((z-x)*L) := by ring
    _ ≤ (z-x)^2*((z-x)*L) := Nat.mul_le_mul_right _ am
    _ = (z-x)^3*L := by ring

private lemma dense {n k L : ℕ} (hk : k ≤ n)
    (forces : ∀ m : ℕ, n < m+k → m ≤ n → n/k+1 ∣ m → m ∣ L)
    (wide : 3*(n/k+1) ≤ k) :
    ∃ x y z : ℕ, n < x+k ∧ x < y ∧ y < z ∧ z ≤ n ∧ x ∣ L ∧ y ∣ L ∧ z ∣ L := by
  let d := n/k+1
  let x := d*((n-k)/d)+d
  have pos : 0 < d := Nat.succ_pos _
  have xd : d ∣ x := dvd_add (dvd_mul_right _ _) (dvd_refl _)
  have yd := dvd_add xd (dvd_refl d)
  have zd := dvd_add yd (dvd_refl d)
  have lo : n-k < x := by unfold x; rw [mul_comm d]; exact Nat.lt_div_mul_add pos
  have hi : x ≤ n-k+d := Nat.add_le_add_right (Nat.mul_div_le _ _) _
  change 3*d ≤ k at wide
  refine ⟨x,x+d,x+d+d,by omega,by omega,by omega,by omega,?_,?_,?_⟩
  · exact forces _ (by omega) (by omega) xd
  · exact forces _ (by omega) (by omega) yd
  · exact forces _ (by omega) (by omega) zd

/-- Three or more divisors, with the smaller cubic cutoff. -/
def H1 : Prop :=
  {(n,k) : ℕ × ℕ | 0 < k ∧ 2*k ≤ n ∧
    (n < k*k ∨ (n-k)^2 ≤ (k-1)*Nat.lcmUpto k) ∧
    k*(n/k) ∣ Nat.lcmUpto k ∧
    (∏ i ∈ range k, (n-i).gcd (Nat.lcmUpto k)) = k.factorial ∧
    (∀ m : ℕ, n < m+k → m ≤ n → m ∣ Nat.lcmUpto k ∨
      let g := m.gcd (Nat.lcmUpto k)
      g < k ∧ g ≤ n/k ∧ (m/g).Prime ∧ max (n/k) k < m/g) ∧
    4*(n-k)^3 ≤ (k-1)^3*Nat.lcmUpto k ∧
    (∃ x y z : ℕ, n < x+k ∧ x < y ∧ y < z ∧ z ≤ n ∧
      x ∣ Nat.lcmUpto k ∧ y ∣ Nat.lcmUpto k ∧ z ∣ Nat.lcmUpto k)}.Finite

/-- At most one extra divisor besides the multiple of k. -/
def H2 : Prop :=
  {(n,k) : ℕ × ℕ | 0 < k ∧ 2*k ≤ n ∧
    (n < k*k ∨ (n-k)^2 ≤ (k-1)*Nat.lcmUpto k) ∧
    k*(n/k) ∣ Nat.lcmUpto k ∧
    (∏ i ∈ range k, (n-i).gcd (Nat.lcmUpto k)) = k.factorial ∧
    (∀ m : ℕ, n < m+k → m ≤ n → m ∣ Nat.lcmUpto k ∨
      let g := m.gcd (Nat.lcmUpto k)
      g < k ∧ g ≤ n/k ∧ (m/g).Prime ∧ max (n/k) k < m/g) ∧
    k < 3*(n/k+1) ∧
    ¬ (∃ x y z : ℕ, n < x+k ∧ x < y ∧ y < z ∧ z ≤ n ∧
      x ∣ Nat.lcmUpto k ∧ y ∣ Nat.lcmUpto k ∧ z ∣ Nat.lcmUpto k)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1094_erdos_1094_R2.H1 := by
  intro three few
  apply Set.Finite.subset (three.union few)
  rintro ⟨n,k⟩ ⟨hk,hn,hr,hmin⟩
  change 0 < k at hk
  change 2*k ≤ n at hn
  change max (n/k) k < (n.choose k).minFac at hmin
  let L := Nat.lcmUpto k
  have prod := all_product (show k ≤ n by omega) ((le_max_right _ _).trans_lt hmin)
  have window (m : ℕ) (lo : n < m+k) (hi : m ≤ n) :
      m ∣ L ∨ (let g := m.gcd L; g < k ∧ g ≤ n/k ∧ (m/g).Prime ∧ max (n/k) k < m/g) := by
    rcases classify (by omega : 0 < m) lo hi hk hmin with h | ⟨pr,gt⟩
    · exact Or.inl h
    let g := m.gcd L
    change max (n/k) k < m/g at gt
    have eq : g * (m/g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have bound := (Nat.div_lt_iff_lt_mul hk).mp ((le_max_left _ _).trans_lt gt)
    refine Or.inr ⟨?_,?_,pr,gt⟩
    · change g < k
      by_contra! h
      have := Nat.mul_le_mul_right (m/g) h
      rw [mul_comm k,eq] at this
      omega
    · apply (Nat.le_div_iff_mul_le hk).mpr
      exact (Nat.mul_le_mul_left g ((le_max_right _ _).trans_lt gt).le).trans (eq.le.trans hi)
  have big (m d : ℕ) (lo : n < m+k) (hi : m ≤ n) (dv : d ∣ m) (dp : 0 < d)
      (dk : d ≤ k) (sz : d = k ∨ n/k < d) : m ∣ L := by
    have dl : d ∣ L := Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨dp,dk⟩ : d ∈ Icc 1 k)
    have le := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left L (by omega : 0 < m)) (Nat.dvd_gcd dv dl)
    rcases window m lo hi with dm|⟨lt,le',_⟩
    · exact dm
    · omega
  have ax : k*(n/k) ∣ L := by
    apply big _ k _ (Nat.mul_div_le _ _) (dvd_mul_right _ _) hk le_rfl (.inl rfl)
    rw [mul_comm k]
    exact Nat.lt_div_mul_add hk
  by_cases many : (∃ x y z : ℕ, n < x+k ∧ x < y ∧ y < z ∧ z ≤ n ∧
      x ∣ Nat.lcmUpto k ∧ y ∣ Nat.lcmUpto k ∧ z ∣ Nat.lcmUpto k)
  · refine Or.inl ⟨hk,hn,hr,ax,prod,window,?_,many⟩
    obtain ⟨x,y,z,lo,a,b,hi,hx,hy,hz⟩ := many
    have base : (n-k)^3 ≤ x*y*z := by
      rw [pow_succ,sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    exact (Nat.mul_le_mul_left 4 base).trans
      ((gaps (Nat.lcmUpto_pos k) hx hy hz a b).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 3)))
  · refine Or.inr ⟨hk,hn,hr,ax,prod,window,?_,many⟩
    apply Nat.lt_of_not_ge
    intro wide
    apply many
    apply dense (by omega) _ wide
    intro m lo hi dv
    exact big m (n/k+1) lo hi dv (Nat.succ_pos _)
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans wide) (.inr (Nat.lt_succ_self _))

end OMA.R_Erdos1094_erdos_1094_R2_H1_R1
