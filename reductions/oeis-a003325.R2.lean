import OMAStatements.S_oeis_a003325

-- Credit: @retiredrats
-- Sources: https://oeis.org/A003325 and https://oeis.org/A052276.
-- The large numerical check at the end uses Booker and Sutherland's
-- solution reported in https://arxiv.org/abs/2007.01209.
--
-- For a <= b, put h=c-b, u=c-a and k=(a+b-c)/3. The cubic
-- difference becomes 27*k^3 - 3*h*u*(6*k+h+u). After fixing k, we
-- need only inspect divisors h of 9*k^3 plus or minus one, and test
-- a square discriminant. Both directions are proved below.

namespace OMA.R_oeis_a003325_R2
open OMA.S_oeis_a003325

lemma cube_mod_six (x : ℕ) : x^3 % 6 = x % 6 := by
  rw [Nat.pow_mod]
  generalize e : x%6 = z
  have hz : z < 6 := by omega
  interval_cases z <;> decide

lemma square_mod_four (x : ℕ) : x^2%4 = x%2 := by
  rw [Nat.pow_mod]
  have hh : x%2 = (x%4)%2 := by omega
  rw [hh]
  generalize e : x%4 = z
  have hz : z < 4 := by omega
  interval_cases z <;> decide

lemma cubic_identity (k h u : ℕ) :
    (3*k+h)^3 + (3*k+u)^3 + 3*(h*u*(6*k+h+u)) = (3*k+h+u)^3 + 27*k^3 := by
  ring

lemma triangle {a b c : ℕ} (ha : 0<a) (hab : a≤b)
    (he : a^3+b^3=c^3+3 ∨ a^3+b^3+3=c^3) : b<c ∧ c<a+b := by
  have hb : 0 < b := by omega
  have a1 := Nat.pow_le_pow_left (show 1 ≤ a by omega) 3
  have b1 := Nat.pow_le_pow_left (show 1 ≤ b by omega) 3
  have eq : (a+b)^3 = a^3+b^3+3*(a*b)*(a+b) := by ring
  have ht : 3*(1*1)*2 ≤ 3*(a*b)*(a+b) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb)) (by omega)
  constructor
  · by_contra! h
    have hle := Nat.pow_le_pow_left h 3
    have htwo : a < 2 := by
      by_contra! h2
      have h8 := Nat.pow_le_pow_left h2 3
      omega
    have ea : a=1 := by omega
    subst a
    have hc : 0 < c := by
      by_contra! he0
      have ec : c=0 := by omega
      subst c
      by_cases bb : 2 ≤ b
      · have := Nat.pow_le_pow_left bb 3
        omega
      have eb : b=1 := by omega
      subst b
      omega
    have lt : c < b := by
      by_contra! h'
      have := Nat.pow_le_pow_left h' 3
      omega
    have hgap := Nat.pow_le_pow_left (show c+1 ≤ b by omega) 3
    have e : (c+1)^3 = c^3+3*c^2+3*c+1 := by ring
    omega
  · by_contra! hl
    have := Nat.pow_le_pow_left hl 3
    omega

lemma small_divisor {k h u t : ℕ} (hk : 0<k) (hkodd : Odd k) (hhu : h≤u)
    (ht : t=h*u*(6*k+h+u)) (ht' : t+1=9*k^3 ∨ t=9*k^3+1) :
    18*h < 19*k := by
  have hlo : h^2*(6*k+2*h) ≤ t := by
    rw [ht,pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hhu) (by omega)
  by_contra! hn
  have squeeze : 52706*k^3 ≤ 5832*t := by
    calc 52706*k^3 = (19*k)^2*(108*k+2*(19*k)) := by ring
      _ ≤ (18*h)^2*(108*k+2*(18*h)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hn 2) (by omega)
      _ = 5832*(h^2*(6*k+2*h)) := by ring
      _ ≤ 5832*t := Nat.mul_le_mul_left _ hlo
  have ksmall : k < 3 := by
    by_contra! h3
    have h27 := Nat.pow_le_pow_left h3 3
    omega
  have ke : k=1 := by have := Nat.odd_iff.mp hkodd;omega
  subst k
  have h2 : 2 ≤ h := by omega
  have hmin := Nat.mul_le_mul (Nat.pow_le_pow_left h2 2)
    (show 10 ≤ 6*1+2*h by omega)
  omega

lemma residue_sign {k h u t : ℕ} (ht : t=h*u*(6*k+h+u))
    (he : t+1=9*k^3 ∨ t=9*k^3+1) :
    (h%3=1 ∧ t+1=9*k^3) ∨ (h%3=2 ∧ t=9*k^3+1) := by
  have r : t%3 = ((h%3)*(u%3)*((h%3)+(u%3)))%3 := by
    rw [ht]
    calc _ = (((h*u)%3)*((6*k+h+u)%3))%3 := Nat.mul_mod _ _ _
      _ = _ := by
        rw [Nat.mul_mod h u,show (6*k+h+u)%3=(h%3+u%3)%3 by omega]
        exact (Nat.mul_mod _ _ _).symm
  have f : ∀ i j : Fin 3, i.val*j.val*(i.val+j.val)%3=0 ∨
      i.val+j.val=i.val+i.val ∧
        (i.val=1 ∧ i.val*j.val*(i.val+j.val)%3=2 ∨
         i.val=2 ∧ i.val*j.val*(i.val+j.val)%3=1) := by decide +kernel
  have b := f ⟨h%3,by omega⟩ ⟨u%3,by omega⟩
  dsimp only at b
  omega


lemma reduce_pair {a b c n : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hn : n = a^3+b^3) (he : n=c^3+3 ∨ n+3=c^3) :
    ∃ k h t : ℕ, 0<k ∧ Odd k ∧ 0<h ∧ 18*h < 19*k ∧
      h.Coprime k ∧ ((h%3=1 ∧ t+1=9*k^3) ∨ (h%3=2 ∧ t=9*k^3+1)) ∧
      h ∣ t ∧ h^2*(6*k+2*h) ≤ t ∧ IsSquare ((6*k+h)^2+4*(t/h)) ∧
      n ≤ 2*(3*k+(9*k^3+1))^3 := by
  have hsum : a^3+b^3=c^3+3 ∨ a^3+b^3+3=c^3 := by rw [← hn];exact he
  obtain ⟨bc,ct⟩ := triangle ha hab hsum
  let k := (a+b-c)/3
  let h := c-b
  let u := c-a
  let t := h*u*(6*k+h+u)
  have ra := cube_mod_six a
  have rb := cube_mod_six b
  have rc := cube_mod_six c
  have hk : 0 < k := by unfold k;omega
  have odd : Odd k := Nat.odd_iff.mpr (by unfold k;omega)
  have hh : 0 < h := by unfold h;omega
  have hu : h ≤ u := by unfold h u;omega
  have p : 0 < u := by omega
  have aa : a = 3*k+h := by unfold k h;omega
  have bb : b = 3*k+u := by unfold k u;omega
  have cc : c = 3*k+h+u := by unfold k h u;omega
  have eq : a^3+b^3 + 3*t = c^3 + 27*k^3 := by
    rw [aa,bb,cc]
    exact cubic_identity k h u
  have sign : t+1=9*k^3 ∨ t=9*k^3+1 := by omega
  have fact : t=h*(u*(6*k+h+u)) := by unfold t;ring
  have hd : h ∣ t := ⟨_,fact⟩
  have cop : h.Coprime k := by
    let d := Nat.gcd h k
    have dt : d ∣ t := (Nat.gcd_dvd_left _ _).trans hd
    have de : d ∣ 9*k^3 := dvd_mul_of_dvd_right
      ((Nat.gcd_dvd_right h k).trans (dvd_pow_self _ (by decide))) _
    have d1 : d ∣ 1 := by
      rcases sign with s | s
      · exact (Nat.dvd_add_iff_right dt).mpr (s.symm ▸ de)
      · exact (Nat.dvd_add_iff_right de).mpr (s ▸ dt)
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one d1)
  have ht : t=h*u*(6*k+h+u) := rfl
  refine ⟨k,h,t,hk,odd,hh,small_divisor hk odd hu ht sign,cop,
    residue_sign ht sign,hd,?_,?_,?_⟩
  · rw [ht,pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) (by omega)
  · have div : t/h = u*(6*k+h+u) := by rw [fact,Nat.mul_div_cancel_left _ hh]
    refine ⟨6*k+h+2*u,?_⟩
    rw [div]
    ring
  · have pt : 0 < t := by unfold t;positivity
    have ud : u ∣ t := dvd_mul_of_dvd_left (dvd_mul_left u h) _
    have ut := Nat.le_of_dvd pt ud
    let x := 3*k+(9*k^3+1)
    have ax : a ≤ x := by unfold x;omega
    have bx : b ≤ x := by unfold x;omega
    have h := Nat.add_le_add (Nat.pow_le_pow_left ax 3) (Nat.pow_le_pow_left bx 3)
    rw [← hn,← two_mul] at h
    exact h

/-- The remaining arithmetic assertion. Each fixed odd parameter
requires a finite search using divisibility and one integer square test. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k h t : ℕ, K<k ∧ Odd k ∧ 0<h ∧ 18*h < 19*k ∧
    h.Coprime k ∧ ((h%3=1 ∧ t+1=9*k^3) ∨ (h%3=2 ∧ t=9*k^3+1)) ∧
    h ∣ t ∧ h^2*(6*k+2*h) ≤ t ∧ IsSquare ((6*k+h)^2+4*(t/h))

/-- Reconstruct a common term from a square test. This is proved below
even without the residue, coprimality and search-range restrictions. -/
def H2 : Prop :=
  ∀ k h t : ℕ, 0<k → 0<h → (t+1=9*k^3 ∨ t=9*k^3+1) → h ∣ t →
    IsSquare ((6*k+h)^2+4*(t/h)) → ∃ n : ℕ, k ≤ n ∧ IsCommonTerm n

theorem sound_certificate : H2 := by
  intro k h t hk hh sign hd sq
  have pc := Nat.pow_le_pow_left (show 1 ≤ k by omega) 3
  have pt : 0 < t := by omega
  let d := t/h
  have td : h*d=t := Nat.mul_div_cancel' hd
  have pd : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0,mul_zero] at td
    omega
  let b := 6*k+h
  obtain ⟨z,hz⟩ := sq
  have eq : b^2+4*d = z^2 := by rw [pow_two z];exact hz
  have bz : b < z := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  have par : z%2=b%2 := by
    have := square_mod_four z
    have := square_mod_four b
    omega
  let u := (z-b)/2
  have uz : z=b+2*u := by unfold u;omega
  have de : d = u*(6*k+h+u) := by
    rw [uz] at eq
    change d = u*(b+u)
    nlinarith only [eq]
  have ht : t=h*u*(6*k+h+u) := by rw [← td,de];ring
  let n := (3*k+h)^3+(3*k+u)^3
  have hle : k ≤ (3*k+h)^3 := (show k ≤ 3*k+h by omega).trans
    (Nat.le_self_pow (by decide) _)
  refine ⟨n,by unfold n;omega,⟨3*k+h,3*k+u,by omega,by omega,rfl⟩,3*k+h+u,?_⟩
  have identity := cubic_identity k h u
  rw [← ht] at identity
  unfold n
  omega

lemma necessary (hinf : {n : ℕ | IsCommonTerm n}.Infinite) : H1 := by
  intro K
  let limit := 2*(3*K+(9*K^3+1))^3
  have big : ∃ n : ℕ, IsCommonTerm n ∧ limit < n := by
    by_contra! h
    exact hinf ((Set.finite_Iic limit).subset (fun _ hn => h _ hn))
  obtain ⟨n,⟨⟨a,b,ha,hb,hn⟩,c,he⟩,hlt⟩ := big
  have sorted : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n=x^3+y^3 := by
    rcases le_total a b with h|h
    · exact ⟨a,b,ha,h,hn⟩
    · exact ⟨b,a,hb,h,hn.trans (Nat.add_comm _ _)⟩
  obtain ⟨x,y,hx,hxy,hN⟩ := sorted
  obtain ⟨k,h,t,_,odd,hh,bd,cop,sign,div,lower,sq,ub⟩ := reduce_pair hx hxy hN he
  refine ⟨k,h,t,?_,odd,hh,bd,cop,sign,div,lower,sq⟩
  by_contra! kle
  have cube := Nat.pow_le_pow_left kle 3
  have hsmall : 3*k+(9*k^3+1) ≤ 3*K+(9*K^3+1) := by omega
  exact hlt.not_ge (ub.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsmall 3)))

lemma sufficient (growth : H1) (rebuild : H2) :
    {n : ℕ | IsCommonTerm n}.Infinite := by
  intro finite
  obtain ⟨K,bound⟩ := finite.bddAbove
  obtain ⟨k,h,t,hk,_,hh,_,_,hs,hd,_,sq⟩ := growth K
  have hsign : t+1=9*k^3 ∨ t=9*k^3+1 := by omega
  obtain ⟨n,hn,hm⟩ := rebuild k h t (by omega) hh hsign hd sq
  exact (hk.trans_le hn).not_ge (bound (show n ∈ {j : ℕ | IsCommonTerm j} from hm))

theorem exact_criterion : {n : ℕ | IsCommonTerm n}.Infinite ↔ H1 :=
  ⟨necessary,fun h => sufficient h sound_certificate⟩


/-- The first reported common term, with k=h=u=1. -/
lemma first_example : IsCommonTerm 128 := by
  exact ⟨⟨4,4,by decide,by decide,by decide⟩,5,Or.inl (by decide)⟩

/-- The Booker--Sutherland example, expressed in the divisor test.
This one uses the other sign. -/
lemma large_example :
    let k : ℕ := 157571795018146607
    let h : ℕ := 108398887211
    let t := 9*k^3+1
    Odd k ∧ h%3=2 ∧ 18*h < 19*k ∧ h ∣ t ∧
      h^2*(6*k+2*h) ≤ t ∧ IsSquare ((6*k+h)^2+4*(t/h)) := by
  dsimp only
  refine ⟨Nat.odd_iff.mpr (by decide +kernel),by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,1139873642335525874229,by decide +kernel⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a003325.main := by
  exact sufficient

end OMA.R_oeis_a003325_R2
