import OMAReductions.R_oeis_a248597_c2_R1

-- Credit: @thatoneguy006 for the progression strategy in the parent reduction.
-- Refine one residue class at a time. Take the new prime so large that
-- the two unequal cross-products remain unequal after reduction.
private lemma refineClass {a b d r s u : ℕ} (ha : 0 < a) (hu : 0 < u) (hus : u < s)
    (hne : d*s ≠ r*(b*s+u)) :
    ∃ p k : ℕ, 0 < p ∧ p.Coprime (b+a*k) ∧ p.Coprime (d+a*k*r) ∧
      ∀ t : ℕ, ¬ ((a*p*t+(b+a*k))*s+u).Prime := by
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (a+s+d*s+r*(b*s+u)+1)
  let _ : Fact p.Prime := ⟨hpr⟩
  have nz (n : ℕ) (hn : 0 < n) (hlt : n < p) : (n : ZMod p) ≠ 0 :=
    fun h => hlt.not_ge (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp h))
  have hs : 0 < s := hu.trans hus
  let z : ZMod p := -((b : ZMod p)*s+u)/(a*s)
  let k := z.val+p
  have hz : (k : ZMod p) = z := by simp [k]
  have hroot : ((b : ZMod p)+a*k)*s+u = 0 := by
    rw [hz]
    have hn := mul_ne_zero (nz a ha (by omega)) (nz s hs (by omega))
    have hz' : z * (a*s : ZMod p) = -(b*s+u : ZMod p) := div_mul_cancel₀ _ hn
    linear_combination hz'
  refine ⟨p,k,hpr.pos,hpr.coprime_iff_not_dvd.mpr ?_,hpr.coprime_iff_not_dvd.mpr ?_,?_⟩
  · intro h
    have H := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at H
    rw [H, zero_mul, zero_add] at hroot
    exact nz u hu (by omega) hroot
  · intro h
    have H := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at H
    apply hne
    refine Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ p).mp ?_)
      (by omega) (by omega)
    push_cast
    linear_combination (s : ZMod p) * H - (r : ZMod p) * hroot
  · intro t
    refine Nat.not_prime_of_dvd_of_ne (m := p) ?_ hpr.ne_one (ne_of_lt ?_)
    · rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      simpa only [ZMod.natCast_self, mul_zero, zero_mul, zero_add] using hroot
    · have hpk : p ≤ k := Nat.le_add_left _ _
      have hka := Nat.le_mul_of_pos_left k ha
      have hst := Nat.le_mul_of_pos_right (a*p*t+(b+a*k)) hs
      omega

private lemma initialCoprime {r d : ℕ} {m : ℤ} (hr : r.Prime) (hm : m ≠ 0)
    (hlt : m.natAbs < r) (hd : (d : ℤ) - r = m) : r.Coprime d := by
  apply hr.coprime_iff_not_dvd.mpr
  intro h
  have H : (r : ℤ) ∣ m := hd ▸ dvd_sub (Int.natCast_dvd_natCast.mpr h) (dvd_refl _)
  have he : r ∣ m.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr H
  exact hlt.not_ge (Nat.le_of_dvd (by omega) he)

private lemma distinctProducts {b d r s u : ℕ} {m : ℤ} (hr : r.Prime) (hs : s.Prime)
    (hd : (d : ℤ) - b*r = m) (hrd : r.Coprime d) (he : s < r ∨ (u : ℤ) < m) :
    d*s ≠ r*(b*s+u) := by
  intro h
  have hrs : r ∣ s := (hr.dvd_mul.mp (show r ∣ d*s from ⟨_,h⟩)).resolve_left
    (hr.coprime_iff_not_dvd.mp hrd)
  have hrs' := ((Nat.dvd_prime hs).mp hrs).resolve_left hr.ne_one
  subst s
  rw [mul_comm d r] at h
  have heq := Nat.eq_of_mul_eq_mul_left hr.pos h
  rw [heq, Nat.cast_add, Nat.cast_mul] at hd
  omega

private lemma sieve {m : ℤ} {r : ℕ} (hm : m ≠ 0) (hr : r.Prime) (hlt : m.natAbs < r)
    (F : Finset (ℕ × ℕ))
    (ok : ∀ x ∈ F, x.1.Prime ∧ 0 < x.2 ∧ x.2 < x.1 ∧ (x.1 < r ∨ (x.2 : ℤ) < m)) :
    ∃ a b d : ℕ, 0 < a ∧ (d : ℤ) - b*r = m ∧ a.Coprime (b*d) ∧ r.Coprime d ∧
      ∀ t : ℕ, ∀ x ∈ F, ¬ ((a*t+b)*x.1+x.2).Prime := by
  induction F using Finset.induction_on with
  | empty =>
    let d := (m+r).toNat
    have hd : (d : ℤ) - r = m := by unfold d; omega
    refine ⟨1,1,d,by decide,by simpa using hd,by simp,initialCoprime hr hm hlt hd,?_⟩
    simp
  | @insert x F _ ih =>
    obtain ⟨a,b,d,ha,hd,hab,hrd,hprev⟩ := ih (fun y hy => ok y (Finset.mem_insert_of_mem hy))
    obtain ⟨hs,hu,hus,he⟩ := ok x (Finset.mem_insert_self _ _)
    obtain ⟨p,k,hp,hb,hc,hnew⟩ :=
      refineClass ha hu hus (distinctProducts hr hs hd hrd he)
    refine ⟨a*p,b+a*k,d+a*k*r,mul_pos ha hp,?_,?_,?_,?_⟩
    · push_cast
      linear_combination hd
    · obtain ⟨h₁,h₂⟩ := Nat.coprime_mul_iff_right.mp hab
      rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right,
        Nat.coprime_add_mul_left_right, mul_assoc a k r, Nat.coprime_add_mul_left_right]
      exact ⟨⟨h₁,h₂⟩,hb,by rwa [← mul_assoc]⟩
    · exact (Nat.coprime_add_mul_right_right _ _ _).mpr hrd
    · intro t y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hnew t
      · rw [show a*p*t+(b+a*k) = a*(p*t+k)+b by ring]
        exact hprev _ y hy

theorem OMA.solution : OMA.R_oeis_a248597_c2_R1.H2 := by
  intro m hm r hr hlt
  let F := ((Finset.range (r+1)) ×ˢ (Finset.range r)).filter fun x =>
    x.1.Prime ∧ 0 < x.2 ∧ x.2 < x.1 ∧ (x.1 < r ∨ (x.2 : ℤ) < m)
  obtain ⟨a,b,d,ha,hd,hab,hrd,h⟩ :=
    sieve hm hr hlt F (fun _ hx => (Finset.mem_filter.mp hx).2)
  refine ⟨a,b,d,ha,hd,hab,hrd,?_⟩
  intro t s u hs hsr hu hus he
  exact h t (s,u) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hsr), Finset.mem_range.mpr (hus.trans_le hsr)⟩,
    hs,hu,hus,he⟩)

