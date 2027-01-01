import OMAStatements.S_mo_235529_c2

open OMA.S_mo_235529_c2

private def Good (p a b n v : ℤ) : Prop :=
  (∃ x : ℤ, 0 ≤ x ∧ x ≤ n ∧ v = (a*x+b)%p) ∧
  ∀ x : ℤ, 0 ≤ x → x ≤ n → v ≤ (a*x+b)%p

private theorem reduceStep (F : ℤ → ℤ → ℤ → ℤ → ℤ)
    (p a b n : ℤ) (hp : 0 < p) (ha : 0 ≤ a) (hs : a < p)
    (hb : 0 ≤ b) (ht : b < p) (hn : 0 ≤ n)
    (ih : 0 < a → ∀ l : ℤ, 0 ≤ l → Good a (-p) (b-p) l (F a (-p) (b-p) l)) :
    Good p a b n (step F p a b n) := by
  let q := (a*n+b)/p
  have hq : q*p ≤ a*n+b := Int.ediv_mul_le _ hp.ne'
  have bound (x : ℤ) (hx : x ≤ n) : (a*x+b)/p ≤ q := by
    apply (Int.le_ediv_iff_mul_le hp).2
    exact (Int.ediv_mul_le _ hp.ne').trans (by gcongr)
  have first : b = (a*0+b)%p := by simp [Int.emod_eq_of_lt hb ht]
  unfold step
  dsimp only
  split
  · rename_i h
    refine ⟨⟨0, le_rfl, hn, first⟩, ?_⟩
    intro x hx hxn
    have hz : (a*x+b)/p = 0 :=
      le_antisymm ((bound x hxn).trans h) (Int.ediv_nonneg (by positivity) hp.le)
    have e := Int.emod_add_mul_ediv (a*x+b) p
    rw [hz] at e
    nlinarith
  · rename_i h
    have hpos : 1 ≤ q := by unfold q; omega
    have apos : 0 < a := by
      by_contra! he
      have : a = 0 := by omega
      rw [this] at hq
      nlinarith
    obtain ⟨⟨z,hz,hzn,ez⟩,low⟩ := ih apos (q-1) (by omega)
    constructor
    · rw [ez]
      rcases le_total b ((-p*z+(b-p))%a) with hl | hl
      · rw [min_eq_left hl]
        exact ⟨0, le_rfl, hn, first⟩
      rw [min_eq_right hl]
      let d := -p*z+(b-p)
      have e := Int.emod_add_mul_ediv d a
      have lo := Int.emod_nonneg d apos.ne'
      have hi := Int.emod_lt_of_pos d apos
      have dn : d < 0 := by unfold d; nlinarith
      have en : 0 ≤ d+a*n := by
        unfold d
        nlinarith [mul_le_mul_of_nonneg_left (show z+1 ≤ q by omega) hp.le]
      refine ⟨-(d/a), ?_, ?_, ?_⟩
      · nlinarith
      · by_contra! hh
        nlinarith [mul_le_mul_of_nonneg_left (show n+1 ≤ -(d/a) by omega) apos.le]
      · have eq : a * -(d/a)+b = d%a + (z+1)*p := by
          unfold d at e ⊢
          linear_combination -e
        rw [eq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt lo (hi.trans hs)]
    · intro x hx hxn
      let y := (a*x+b)/p
      have e : (a*x+b)%p+p*y = a*x+b := Int.emod_add_mul_ediv _ _
      have hy : 0 ≤ y := Int.ediv_nonneg (by positivity) hp.le
      by_cases h0 : y = 0
      · apply min_le_of_left_le
        rw [h0] at e
        nlinarith
      apply min_le_of_right_le
      have hyq : y ≤ q := bound x hxn
      apply (low (y-1) (by omega) (by omega)).trans
      have eq : -p*(y-1)+(b-p) = (a*x+b)%p + (-x)*a := by linear_combination -e
      rw [eq, Int.add_mul_emod_self_right]
      have hr := Int.emod_nonneg (a*x+b) hp.ne'
      have he := Int.emod_add_mul_ediv ((a*x+b)%p) a
      have hd := Int.ediv_nonneg hr apos.le
      nlinarith

private theorem correct (f : ℕ) (p a b n : ℤ) (hp : 0 < p)
    (hf : p ≤ f) (hn : 0 ≤ n) : Good p a b n (solve f p a b n) := by
  induction f generalizing p a b n with
  | zero => omega
  | succ f ih =>
    have hr := Int.emod_nonneg a hp.ne'
    have ht := Int.emod_lt_of_pos a hp
    rw [solve]
    split
    · rename_i h
      have g := reduceStep (solve f) p (a%p) (b%p) n hp hr ht
        (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp) hn
        (fun ha l hl => ih _ _ _ _ ha (by omega) hl)
      have norm (u : ℤ) : (a%p*u+b%p)%p = (a*u+b)%p := by
        apply Int.modEq_iff_dvd.mpr
        refine ⟨a/p*u+b/p, ?_⟩
        linear_combination -(u * Int.emod_add_mul_ediv a p) - Int.emod_add_mul_ediv b p
      simp only [Good, norm] at g
      exact g
    · rename_i h
      obtain ⟨⟨x,hx,hxn,ex⟩,low⟩ := reduceStep (solve f) p (p-a%p) ((a*n+b)%p) n
        hp (by omega) (by omega) (Int.emod_nonneg _ hp.ne') (Int.emod_lt_of_pos _ hp) hn
        (fun ha l hl => ih _ _ _ _ ha (by omega) hl)
      have rev (u : ℤ) : ((p-a%p)*u+(a*n+b)%p)%p = (a*(n-u)+b)%p := by
        apply Int.modEq_iff_dvd.mpr
        refine ⟨(a*n+b)/p - (a/p+1)*u, ?_⟩
        linear_combination u * Int.emod_add_mul_ediv a p - Int.emod_add_mul_ediv (a*n+b) p
      refine ⟨⟨n-x, by omega, by omega, ex.trans (rev x)⟩, ?_⟩
      intro u hu hun
      have hh := low (n-u) (by omega) (by omega)
      rwa [rev, sub_sub_cancel] at hh

private theorem remEq {p x j : ℤ} (hj : 1 ≤ j) (hjp : j < p)
    (e : x ≡ j [ZMOD p]) : x%p = j :=
  Eq.trans (show x%p = j%p from e) (Int.emod_eq_of_lt (by omega) hjp)

theorem OMA.solution : type_of% @OMA.S_mo_235529_c2.main := by
  intro P prime m hm
  have hp : 2 ≤ (P : ℤ) := by exact_mod_cast prime.two_le
  refine ⟨?_, ?_, ?_⟩
  · intro k t a _ _
    obtain ⟨⟨x,hx,hxn,ex⟩,low⟩ := correct P P a (a*(1-t)) (m-1) (by omega) le_rfl (by omega)
    constructor
    · refine ⟨x+1, by omega, by omega, ex.trans ?_⟩
      ring_nf
    · rintro i ⟨j,hj,hjm,rfl⟩
      have h := low (j-1) (by omega) (by omega)
      rwa [show a*(j-1)+a*(1-t) = a*(j-t) by ring] at h
  · intro hmp
    constructor
    · have odd := prime.eq_two_or_odd
      let k := max (m+1) ((P : ℤ)/2+1)
      refine ⟨by omega, by omega, k, k*2-P, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try (unfold k; omega)
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-1, by ring⟩
    · rintro i ⟨hi,_,k,j,hk,hkp,hj,hjm,e⟩
      have eq := remEq hj (by omega) e
      by_contra! hlt
      interval_cases i
      · simp at eq
        omega
      · rw [mul_one, Int.emod_eq_of_lt (by omega) hkp] at eq
        omega
  · let k := m*(P : ℤ)+1
    have hk : m < k := by unfold k; nlinarith
    have inv : k*1 ≡ 1 [ZMOD (P : ℤ)] := by
      exact Int.modEq_iff_dvd.mpr ⟨-m, by unfold k; ring⟩
    split
    · rename_i h
      exact ⟨⟨le_rfl, by omega, k, P, hk, ⟨1, inv⟩, by omega, h,
        Int.modEq_iff_dvd.mpr ⟨1, by ring⟩⟩, fun _ hi => hi.1⟩
    · rename_i h
      refine ⟨⟨by omega, by omega, k, 1, hk, ⟨1, inv⟩, le_rfl, hm, inv⟩, ?_⟩
      rintro i ⟨hi,_,u,j,_,_,hj,hjm,e⟩
      have eq := remEq hj (by omega) e
      by_contra! hlt
      rw [show i = 0 by omega, mul_zero, Int.zero_emod] at eq
      omega

