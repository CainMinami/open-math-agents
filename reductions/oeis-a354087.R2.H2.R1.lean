import OMAReductions.R_oeis_a354087_R2

-- Reduction oeis-a354087.R2.H2.R1 of step oeis-a354087.R2.H2
-- Credit: @kumagi

/-!
Source: Scott R. Shannon, OEIS A354087 (seeds 1 and 3).
We work with Cameron-Lyons's auxiliary composite-start question, not the
original greedy recurrence. The missing-position argument and the idea
of looking at first crossings of large primes are inspired by @vavo's
notes on the root board. Here we use one progression of positions on
which all the powers reduce to one modulo the common prime. The joint
bound here is chosen for simplicity, not as an improvement on the
numerical strength of the sumset bounds in those notes.

H1 is proved below. H2 is an equivalent remaining question.
-/

namespace OMA.R_oeis_a354087_R2_H2_R1

open OMA.S_oeis_a354087 Finset

-- Adapted from the private tools in R2 by @Cameron-Lyons, including the
-- earlier R1 contributions of @jh005479-sudo and @KagariLinghuasdo.
lemma two_part (x : ℕ) (hx : 0 < x) :
    ∃ s u : ℕ, x = 2^s*u ∧ u%2 = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases odd : x%2 = 1
    · exact ⟨0, x, by simp, odd⟩
    · obtain ⟨s, u, he, hu⟩ := ih (x/2) (by omega) (by omega)
      refine ⟨s+1, u, ?_, hu⟩
      rw [Nat.pow_succ, Nat.mul_right_comm, ← he]; omega

lemma count_power (s : ℕ) : popcount (2^s) = 1 := by
  have h := Nat.digits_base_pow_mul (b := 2) (k := s) (m := 1) (by decide) (by decide)
  rw [Nat.mul_one] at h
  have one : Nat.digits 2 1 = [1] := by decide
  rw [popcount, h, one, List.count_append, List.count_replicate]
  rfl

lemma bit_of_mask (S : Finset ℕ) (k : ℕ) :
    (∑ i ∈ S, (2:ℕ)^i).testBit k = true ↔ k ∈ S := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset]
  simp

lemma mask_one_intersection {S : Finset ℕ} {x a : ℕ}
    (one : ∀ k : ℕ, (k ∈ S ∧ x.testBit k = true) ↔ k = a) :
    popcount ((∑ i ∈ S, (2:ℕ)^i) &&& x) = 1 := by
  have h : (∑ i ∈ S, (2:ℕ)^i) &&& x = 2^a := by
    apply Nat.eq_of_testBit_eq
    intro k
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_and, Bool.and_eq_true, bit_of_mask, Nat.testBit_two_pow, decide_eq_true_eq]
    exact (one k).trans eq_comm
  rw [h, count_power]

lemma opposite {L x i : ℕ} (hx : x < 2^L) (odd : x%2=1)
    (pos : 0 < i) (hi : i < L) :
    (2^L-x).testBit i = !(x.testBit i) := by
  have h := Nat.testBit_two_pow_sub_succ (show x-1 < 2^L by omega) i
  rw [Nat.sub_add_cancel (by omega : 1 ≤ x)] at h
  have eq : (x-1).testBit i = x.testBit i := by
    cases i with
    | zero => omega
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ, show (x-1)/2 = x/2 by omega]
  simpa [hi,eq] using h

lemma even_power {k : ℕ} (hk : 0 < k) : 2 ∣ 2^k :=
  dvd_pow_self 2 hk.ne'

lemma complement_mod {D x L i : ℕ} (odd : x%2=1) (sum : 2^L ∣ D+x)
    (h : 0 < i) (hi : i < L) : D.testBit i = !(x.testBit i) := by
  let r := x%2^L
  have hr : r < 2^L := Nat.mod_lt _ (Nat.two_pow_pos _)
  have ro : r%2=1 := (Nat.mod_mod_of_dvd x (even_power (show 0 < L by omega))).trans odd
  have rm : r ≡ x [MOD 2^L] := by simp [Nat.ModEq,r]
  have hm : D ≡ 2^L-r [MOD 2^L] := by
    have u : D+x ≡ 2^L-r+r [MOD 2^L] := by
      rw [Nat.sub_add_cancel hr.le]
      simpa [Nat.ModEq] using Nat.mod_eq_zero_of_dvd sum
    exact Nat.ModEq.add_right_cancel rm.symm u
  have sm := Nat.mod_eq_of_modEq hm (by omega : 2^L-r < 2^L)
  have bit := opposite hr ro h hi
  rw [← sm] at bit
  simpa [r,Nat.testBit_mod_two_pow,hi] using bit

lemma rise_bound {x : ℕ} (odd : x%2=1) (big : 1 < x) :
    0 < x*2^x.log2 ∧ 2 ∣ x*2^x.log2 ∧
    1 < (x*2^x.log2).gcd x ∧ popcount ((x*2^x.log2) &&& x) = 1 := by
  have nx := (Nat.zero_lt_one.trans big).ne'
  have k0 : 0 < x.log2 := by
    by_contra! h
    have hl := Nat.lt_log2_self (n:=x)
    rw [show x.log2=0 by omega] at hl
    norm_num at hl
    omega
  refine ⟨Nat.mul_pos (by omega) (Nat.two_pow_pos _),
    dvd_mul_of_dvd_right (even_power k0) _,?_,?_⟩
  · rw [Nat.gcd_eq_right_iff_dvd.mpr (dvd_mul_right ..)]
    exact big
  have eq : (x*2^x.log2) &&& x = 2^x.log2 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow]
    rcases lt_trichotomy i x.log2 with lt|eq|gt
    · simp [lt.not_ge,lt.ne']
    · subst i
      simp [Nat.testBit_log2 nx,Nat.testBit_zero,odd]
    · simp [Nat.testBit_eq_false_of_lt ((Nat.log2_lt nx).mp gt),gt.ne]
  rw [eq,count_power]

/-- At every threshold above the initial value, the first new
prime above that threshold must enter from a composite predecessor
and lie strictly below its leading binary place. -/
def H1 : Prop := ∀ u : ℕ → ℕ,
    (∀ i, 1 < u i ∧ Odd (u i)) →
    (∀ i j, i < j → u i ≠ u j ∧
      (1 < (u j).gcd (u i) → popcount (u j &&& u i) = 1 → u (i+1) ≤ u j)) →
    (∀ i, 1 < (u (i+1)).gcd (u i) ∧ u (i+1) &&& u i = 1 ∧
      ∀ e < u (i+1), 0 < e → 2 ∣ e → 1 < e.gcd (u i) → popcount (e &&& u i) ≠ 1) →
    ∀ B ≥ u 0, ∃ i q : ℕ, q.Prime ∧ B < q ∧ q ∣ u (i+1) ∧
      (∀ j ≤ i, ∀ p : ℕ, p.Prime → p ∣ u j → p ≤ B) ∧
      ¬ (u i).Prime ∧ q < 2^(u i).log2

/-- Remaining question on a single infinite path. Both starting
roughness and an initial rise follow from absence of descent. -/
def H2 : Prop := ∃ C : ℕ, ∀ u : ℕ → ℕ, ¬ (u 0).Prime →
    (∀ i, 1 < u i ∧ Odd (u i)) →
    (∀ i j, i < j → u i ≠ u j ∧
      (1 < (u j).gcd (u i) → popcount (u j &&& u i) = 1 → u (i+1) ≤ u j)) →
    (∀ i, 1 < (u (i+1)).gcd (u i) ∧ u (i+1) &&& u i = 1 ∧
      ∀ e < u (i+1), 0 < e → 2 ∣ e → 1 < e.gcd (u i) → popcount (e &&& u i) ≠ 1) →
    (∀ i, ∀ d ≤ C, 1 < d →
      (d ∣ u i → u (i+2) < u i) ∧ (d ∣ u (i+1) → 2^C * u (i+2) < u i)) →
    (∀ B ≥ u 0, ∃ i q : ℕ, q.Prime ∧ B < q ∧ q ∣ u (i+1) ∧
      (∀ j ≤ i, ∀ p : ℕ, p.Prime → p ∣ u j → p ≤ B) ∧
      ¬ (u i).Prime ∧ q < 2^(u i).log2) →
    ∃ i, u i < u 0

/-- If the larger mask is blank above bit zero through the leading
bit of x, the even difference overlaps x at exactly one bit. -/
lemma difference {x y H : ℕ} (big : 1 < x) (ox : x%2=1) (xy : x < y)
    (top : x < 2^H) (blank : y % 2^H = 1) :
    popcount ((y-x) &&& x) = 1 := by
  obtain ⟨a,m,eq,om⟩ := two_part (x-1) (by omega)
  have ap : 0 < a := by
    by_contra! e
    rw [show a = 0 by omega, pow_zero, one_mul] at eq
    omega
  have ah : a < H := by
    have l : 2^a ≤ x-1 := eq.symm ▸ Nat.le_mul_of_pos_right _ (show 0 < m by omega)
    by_contra! ge
    have := Nat.pow_le_pow_right (by decide : 0 < 2) ge
    omega
  have hd : 2^H ∣ y-1 := by
    exact ⟨y / 2^H, by have := Nat.mod_add_div y (2^H); omega⟩
  have factor : 2^H = 2^a * 2^(H-a) := by rw [← pow_add, Nat.add_sub_of_le ah.le]
  rw [factor] at hd
  obtain ⟨r,hr⟩ : 2^a ∣ y-x := by
    rw [show y-x = (y-1)-(x-1) by omega,eq]
    exact Nat.dvd_sub (dvd_trans (dvd_mul_right ..) hd) (dvd_mul_right ..)
  have sum : 2^(H-a) ∣ r+m := by
    rw [show y-1 = 2^a * (r+m) by rw [Nat.mul_add]; omega] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos a) hd
  have ro : r%2=1 := by
    have e := Nat.mod_eq_zero_of_dvd ((even_power (show 0 < H-a by omega)).trans sum)
    omega
  have shift (i : ℕ) (hi : 0 < i) : x.testBit i = (x-1).testBit i := by
    cases i with
    | zero => omega
    | succ j =>
      rw [Nat.testBit_succ,Nat.testBit_succ,show (x-1)/2=x/2 by omega]
  suffices h : (y-x) &&& x = 2^a by rw [h,count_power]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_two_pow]
  by_cases hi : i < H
  · rw [hr,Nat.mul_comm,Nat.testBit_mul_two_pow]
    by_cases ai : a ≤ i
    · rw [shift i (by omega),eq,Nat.mul_comm,Nat.testBit_mul_two_pow]
      rcases ai.eq_or_lt with e|lt
      · subst i
        simp [Nat.testBit_zero,om,ro]
      · have e : r.testBit (i-a) = !(m.testBit (i-a)) :=
          complement_mod om sum (by omega) (by omega)
        simp [ai,lt.ne,e]
    · simp [ai,show a ≠ i by omega]
  · have off := Nat.testBit_eq_false_of_lt (top.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi)))
    simp [off,show a ≠ i by omega]

/-- At most p-2 free positions whose powers equal 1 modulo p can
coexist below an unbeaten threshold with a single occupied bit. -/
lemma scarce {w v H p a : ℕ} (hp : p.Prime) (pd : p ∣ w)
    (beat : ∀ e < v, 0 < e → 2 ∣ e → 1 < e.gcd w → popcount (e &&& w) ≠ 1)
    (hv : 2^H ≤ v) (ha : 0 < a) (ah : a < H) (on : w.testBit a = true)
    (F : Finset ℕ) (good : ∀ i ∈ F, 0 < i ∧ i < H ∧ w.testBit i = false ∧
        2^i ≡ 1 [MOD p]) : F.card < p-1 := by
  by_contra! many
  let r := 2^a % p
  let k := (p-r)%p
  have small : r < p := Nat.mod_lt _ hp.pos
  have klt : k < p := Nat.mod_lt _ hp.pos
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show k ≤ F.card by omega)
  have off i (h : i ∈ T) := good i (sub h)
  have na : a ∉ T := fun h => by have := (off _ h).2.2.1; rw [on] at this; contradiction
  let U := insert a T
  let e := ∑ i ∈ U, (2:ℕ)^i
  have bd (i) (h : i ∈ U) : 0 < i ∧ i < H := by
    rcases mem_insert.mp h with rfl|t
    · exact ⟨ha,ah⟩
    · exact ⟨(off _ t).1,(off _ t).2.1⟩
  have pe : 0 < e := sum_pos (fun i _ => Nat.two_pow_pos i) (insert_nonempty ..)
  have ev : 2 ∣ e := dvd_sum fun i h => even_power (bd i h).1
  have le : e < v := by
    have h : e ≤ ∑ i ∈ range H, (2:ℕ)^i :=
      sum_le_sum_of_subset (fun i hi => mem_range.mpr (bd i hi).2)
    have aux : ∀ n : ℕ, (∑ i ∈ range n, (2:ℕ)^i) + 1 = 2^n := by
      intro n
      induction n with
      | zero => simp
      | succ m ih => rw [sum_range_succ,pow_succ]; omega
    have := aux H
    omega
  have div : p ∣ e := by
    have h : (∑ i ∈ T, (2:ℕ)^i) ≡ ∑ _i ∈ T, 1 [MOD p] :=
      Nat.ModEq.sum fun i hi => (off _ hi).2.2.2
    simp only [sum_const,smul_eq_mul,mul_one,sz] at h
    have hr : 2^a ≡ r [MOD p] := by simp [Nat.ModEq,r]
    have hk : k ≡ p-r [MOD p] := by simp [Nat.ModEq,k]
    have hm := hr.add (h.trans hk)
    rw [Nat.add_sub_of_le small.le] at hm
    unfold e U
    rw [sum_insert na]
    exact (hm.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have g := hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left w pe) (Nat.dvd_gcd div pd))
  apply beat e le pe ev g
  apply mask_one_intersection (a := a)
  intro i
  constructor
  · rintro ⟨hi,bit⟩
    exact (mem_insert.mp hi).resolve_right fun h => by rw [(off _ h).2.2.1] at bit; contradiction
  · rintro rfl; exact ⟨mem_insert_self ..,on⟩

/-- Any common prime is large at a strict rise whose next two
steps beat every compatible even number and stay above the start. -/
theorem joint {x y z p : ℕ} (big : 1 < x) (ox : Odd x) (oy : Odd y)
    (xy : x < y) (xz : x ≤ z) (one : y &&& x = 1)
    (hp : p.Prime) (px : p ∣ x) (py : p ∣ y)
    (first : ∀ e < y, 0 < e → 2 ∣ e → 1 < e.gcd x → popcount (e &&& x) ≠ 1)
    (second : ∀ e < z, 0 < e → 2 ∣ e → 1 < e.gcd y → popcount (e &&& y) ≠ 1) :
    x.log2 ≤ (p-1) * (2*(p-1)) := by
  let h := x.log2
  have nx : x ≠ 0 := by omega
  have ht : x < 2^(h+1) := Nat.lt_log2_self
  have hl : 2^h ≤ x := Nat.log2_self_le nx
  have pos : 0 < h := by
    by_contra! bad
    rw [show h = 0 by omega] at ht
    norm_num at ht
    omega
  have bit : x.testBit h = true := Nat.testBit_log2 nx
  have unit (i : ℕ) (hi : 0 < i) : Nat.testBit 1 i = false :=
    Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow hi.ne')
  have sep (i : ℕ) (hi : 0 < i) (b : x.testBit i = true) : y.testBit i = false := by
    have e := congrArg (fun v : ℕ => v.testBit i) one
    simp [Nat.testBit_and,b,unit i hi] at e
    exact e
  have off := sep h pos bit
  have yl : 2^(h+1) ≤ y := by
    by_contra! small
    have eq := (Nat.log2_eq_iff (by omega : y ≠ 0)).mpr ⟨hl.trans xy.le,small⟩
    have e := Nat.testBit_log2 (by omega : y ≠ 0)
    rw [eq,off] at e
    contradiction
  have active : ∃ a, 0 < a ∧ a < h ∧ y.testBit a = true := by
    by_contra! no
    have blank : y % 2^(h+1) = 1 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow]
      by_cases e : i = 0
      · subst i
        simp [Nat.testBit_zero,Nat.odd_iff.mp oy]
      · rw [unit i (by omega)]
        rcases lt_trichotomy i h with l|rfl|g
        · simp [no i (by omega) l]
        · simp [off]
        · simp [show ¬i < h+1 by omega]
    have ev : 2 ∣ y-x := by
      have := Nat.odd_iff.mp ox
      have := Nat.odd_iff.mp oy
      omega
    have gm := hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left x
      (show 0 < y-x by omega)) (Nat.dvd_gcd (Nat.dvd_sub py px) px))
    exact first _ (by omega : y-x < y) (by omega) ev gm (difference big (Nat.odd_iff.mp ox) xy ht blank)
  obtain ⟨a,pa,ah,on⟩ := active
  have cp : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (ox.of_dvd_nat px)
  have pp := hp.one_lt
  by_contra! many
  change (p-1)*(2*(p-1)) < h at many
  let F := (Icc 1 (2*(p-1))).image fun i => (p-1)*i
  have size : F.card = 2*(p-1) := by
    unfold F
    rw [card_image_of_injective _ (mul_right_injective₀ (by omega : p-1 ≠ 0)),Nat.card_Icc]
    omega
  have good (i) (hi : i ∈ F) : 0 < i ∧ i < h ∧ 2^i ≡ 1 [MOD p] := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨lo,up⟩ := mem_Icc.mp hj
    refine ⟨Nat.mul_pos (by omega) lo,(Nat.mul_le_mul_left _ up).trans_lt many,?_⟩
    rw [pow_mul]
    simpa using (Nat.ModEq.pow_card_sub_one_eq_one hp cp).pow j
  let A := F.filter fun i => x.testBit i = false
  have ca : A.card < p-1 := by
    apply scarce hp px first yl pos (Nat.lt_succ_self _) bit
    intro i hi
    obtain ⟨fi,bi⟩ := mem_filter.mp hi
    obtain ⟨li,ri,m⟩ := good i fi
    exact ⟨li,by omega,bi,m⟩
  have cb : (F \ A).card < p-1 := by
    apply scarce hp py second (hl.trans xz) pa ah on
    intro i hi
    obtain ⟨fi,bi⟩ := mem_sdiff.mp hi
    obtain ⟨li,ri,m⟩ := good i fi
    have b : x.testBit i = true := by
      by_contra! bad
      exact bi (mem_filter.mpr ⟨fi,by simpa using bad⟩)
    exact ⟨li,ri,sep i li b,m⟩
  rw [card_sdiff_of_subset (show A ⊆ F from filter_subset _ _)] at cb
  omega

/-- Distinct natural numbers eventually leave any prescribed interval. -/
lemma escape (u : ℕ → ℕ) (inj : ∀ i j, i < j → u i ≠ u j) (b : ℕ) :
    ∃ k, ∀ i ≥ k, b ≤ u i := by
  induction b with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨k,hk⟩ := ih
    by_cases hit : ∃ i, u i = b
    · obtain ⟨i,rfl⟩ := hit
      refine ⟨k+i+1,fun j hj => ?_⟩
      have := hk j (by omega)
      have ne := inj i j (by omega)
      omega
    · refine ⟨k,fun j hj => ?_⟩
      have := hk j hj
      have ne : u j ≠ b := fun e => hit ⟨j,e⟩
      omega

/-- Apply the joint obstruction at a minimum of an arbitrarily late
suffix. This gives unbounded common primes without any drop assumption. -/
theorem crossings : H1 := by
  classical
  intro u odd distinct edge B hB
  have hit : ∃ j, ∃ p : ℕ, p.Prime ∧ p ∣ u j ∧ B < p := by
    obtain ⟨k,hk⟩ := escape u (fun i j h => (distinct i j h).1) (2^(B*(2*B)+1))
    have ex : ∃ t, ∃ i ≥ k, u i = t := ⟨u k,k,le_rfl,rfl⟩
    obtain ⟨i,ki,eq⟩ := Nat.find_spec ex
    have mn (j) (hj : k ≤ j) : u i ≤ u j := eq ▸ Nat.find_min' ex ⟨j,hj,rfl⟩
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (edge i).1)
    obtain ⟨py,px⟩ := Nat.dvd_gcd_iff.mp pd
    refine ⟨i,p,hp,px,?_⟩
    have xy := lt_of_le_of_ne (mn (i+1) (by omega)) (distinct i (i+1) (by omega)).1
    have bound := joint (odd i).1 (odd i).2 (odd (i+1)).2 xy
      (mn (i+2) (by omega)) (edge i).2.1 hp px py (edge i).2.2 (edge (i+1)).2.2
    by_contra! le
    have sm : (u i).log2 < B*(2*B)+1 := Nat.lt_succ_of_le
      (bound.trans (Nat.mul_le_mul (by omega) (by omega)))
    exact (hk i ki).not_gt ((Nat.log2_lt (by have := (odd i).1; omega)).mp sm)
  obtain ⟨q,hq,qd,qB⟩ := Nat.find_spec hit
  have prev (j) (hj : j < Nat.find hit) (p : ℕ) (hp : p.Prime) (pd : p ∣ u j) : p ≤ B :=
    le_of_not_gt fun gt => Nat.find_min hit hj ⟨p,hp,pd,gt⟩
  cases pos : Nat.find hit with
  | zero =>
    rw [pos] at qd
    exact (qB.not_ge ((Nat.le_of_dvd (by have := (odd 0).1; omega) qd).trans hB)).elim
  | succ i =>
    rw [pos] at qd
    have before (j) (hj : j ≤ i) := prev j (by omega)
    refine ⟨i,q,hq,qB,qd,before,?_⟩
    have fresh : ¬ q ∣ u i := fun h => qB.not_ge (before i le_rfl q hq h)
    let d := (u (i+1)).gcd (u i)
    have dx : d ∣ u i := Nat.gcd_dvd_right ..
    have dy : d ∣ u (i+1) := Nat.gcd_dvd_left ..
    have big : 1 < d := (edge i).1
    have cop := hq.coprime_iff_not_dvd.mpr (show ¬ q ∣ d from fun h => fresh (h.trans dx))
    have mult := cop.mul_dvd_of_dvd_of_dvd qd dy
    have xy := Nat.le_of_dvd (by have := (odd (i+1)).1; omega : 0 < u (i+1)) mult
    have od : Odd d := (odd i).2.of_dvd_nat dx
    have l := (odd i).1
    have cap : u (i+1) ≤ d*2^(u i).log2 := by
      by_contra! lt
      have k0 : 0 < (u i).log2 := by
        by_contra! e
        have ht := Nat.lt_log2_self (n := u i)
        rw [show (u i).log2 = 0 by omega] at ht
        norm_num at ht
        omega
      have pe := Nat.mul_pos (show 0 < d by omega) (Nat.two_pow_pos (u i).log2)
      have gm := big.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (u i) pe)
        (Nat.dvd_gcd (dvd_mul_right ..) dx))
      apply (edge i).2.2 _ lt pe (dvd_mul_of_dvd_right (even_power k0) _) gm
      suffices h : (d*2^(u i).log2) &&& u i = 2^(u i).log2 by rw [h,count_power]
      have nx : u i ≠ 0 := by omega
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow]
      rcases lt_trichotomy j (u i).log2 with b|e|g
      · simp [b.not_ge,b.ne']
      · subst j; simp [Nat.testBit_log2 nx,Nat.testBit_zero,Nat.odd_iff.mp od]
      · simp [Nat.testBit_eq_false_of_lt ((Nat.log2_lt nx).mp g),g.ne]
    have le : q ≤ 2^(u i).log2 := by
      rw [Nat.mul_comm d] at cap
      exact Nat.le_of_mul_le_mul_right (xy.trans cap) (by omega)
    have lt : q < 2^(u i).log2 := by
      refine lt_of_le_of_ne le ?_
      intro eq
      have k0 : (u i).log2 ≠ 0 := by
        intro e
        rw [e,pow_zero] at eq
        exact hq.ne_one eq
      exact Nat.not_even_iff_odd.mpr ((odd (i+1)).2.of_dvd_nat qd)
        (even_iff_two_dvd.mpr (eq.symm ▸ even_power (Nat.pos_of_ne_zero k0)))
    exact ⟨fun prime => qB.not_ge ((lt.le.trans (Nat.log2_self_le (by omega))).trans
      (before i le_rfl _ prime (dvd_refl _))),lt⟩

open Filter

/-- Finite branching in ultrafilter form. No topology on the
set of infinite paths is needed. -/
lemma freeze (F : Ultrafilter ℕ) (f : ℕ → ℕ) (b : ℕ)
    (bd : ∀ᶠ n in (F : Filter ℕ), f n ≤ b) :
    ∃ k, ∀ᶠ n in (F : Filter ℕ), f n = k := by
  induction b with
  | zero => exact ⟨0,bd.mono (fun _ h => Nat.eq_zero_of_le_zero h)⟩
  | succ b ih =>
    have h : ∀ᶠ n in (F : Filter ℕ), f n ≤ b ∨ f n = b+1 :=
      bd.mono fun n le => by omega
    rcases Ultrafilter.eventually_or.mp h with h|h
    · exact ih h
    · exact ⟨_,h⟩

/-- The length quantifier is uniform over finite paths with fixed
initial pair. To pass from arbitrarily long counterpaths to a single
infinite path, freeze each next coordinate using an even competitor
for the preceding coordinate. -/
theorem main : H1 → H2 → OMA.R_oeis_a354087_R2.H2 := by
  classical
  rintro crossing ⟨C,desc⟩
  refine ⟨C,?_⟩
  intro x y _ comp _ _
  by_contra no
  simp only [not_exists,not_and,not_forall,not_lt] at no
  have bad := fun n : ℕ => no (n+2) (by omega)
  choose f hf using bad
  let F := Ultrafilter.of (atTop : Filter ℕ)
  have late (i : ℕ) : ∀ᶠ n in (F : Filter ℕ), i ≤ n :=
    (eventually_ge_atTop i).filter_mono (Ultrafilter.of_le _)
  have pick (i : ℕ) : ∃ k, ∀ᶠ n in (F : Filter ℕ), f n i = k := by
    induction i with
    | zero => exact ⟨x,Eventually.of_forall (fun n => (hf n).1)⟩
    | succ i ih =>
      obtain ⟨w,hw⟩ := ih
      apply freeze F (fun n => f n (i+1)) (w*2^w.log2)
      filter_upwards [hw,late i] with n eq le
      rw [← eq]
      obtain ⟨_,_,odd,_,edge,_⟩ := hf n
      have h := odd i (by omega)
      obtain ⟨pe,ev,gm,one⟩ := rise_bound (Nat.odd_iff.mp h.2) h.1
      exact le_of_not_gt fun lt => (edge i (by omega)).2.2 _ lt pe ev gm one
  choose u hu using pick
  have ux : u 0 = x := by
    obtain ⟨n,e⟩ := (hu 0).exists
    exact e.symm.trans (hf n).1
  have above (i) : x ≤ u i := by
    obtain ⟨n,e,l⟩ := ((hu i).and (late i)).exists
    rw [← e]
    exact (hf n).2.2.2.2.2.2 i (by omega)
  have odd (i) : 1 < u i ∧ Odd (u i) := by
    obtain ⟨n,e,l⟩ := ((hu i).and (late i)).exists
    rw [← e]
    exact (hf n).2.2.1 i (by omega)
  have distinct (i j) (ij : i < j) : u i ≠ u j ∧
      (1 < (u j).gcd (u i) → popcount (u j &&& u i) = 1 → u (i+1) ≤ u j) := by
    obtain ⟨n,ei,ej,es,l⟩ := ((hu i).and ((hu j).and ((hu (i+1)).and (late j)))).exists
    rw [← ei,← ej,← es]
    exact (hf n).2.2.2.1 i j ij (by omega)
  have edge (i) : 1 < (u (i+1)).gcd (u i) ∧ u (i+1) &&& u i = 1 ∧
      ∀ e < u (i+1), 0 < e → 2 ∣ e → 1 < e.gcd (u i) → popcount (e &&& u i) ≠ 1 := by
    obtain ⟨n,ei,es,l⟩ := ((hu i).and ((hu (i+1)).and (late i))).exists
    rw [← ei,← es]
    exact (hf n).2.2.2.2.1 i (by omega)
  have drop (i) : ∀ d ≤ C, 1 < d →
      (d ∣ u i → u (i+2) < u i) ∧ (d ∣ u (i+1) → 2^C * u (i+2) < u i) := by
    obtain ⟨n,ei,es,et,l⟩ := ((hu i).and ((hu (i+1)).and ((hu (i+2)).and (late i)))).exists
    rw [← ei,← es,← et]
    exact (hf n).2.2.2.2.2.1 i (by omega)
  obtain ⟨i,lt⟩ := desc u (by rw [ux]; exact comp) odd distinct edge drop
    (crossing u odd distinct edge)
  exact (above i).not_gt (lt.trans_eq ux)

/-- The original finite statement also implies the remaining
infinite one, at the same cutoff. -/
theorem necessary (sol : OMA.R_oeis_a354087_R2.H2) : H2 := by
  obtain ⟨C,h⟩ := sol
  refine ⟨C,?_⟩
  intro u comp odd distinct edge drop _
  by_contra! above
  have xy := lt_of_le_of_ne (above 1) (distinct 0 1 (by decide)).1
  have rough (d) (dc : d ≤ C) (big : 1 < d) : ¬ d ∣ u 0 ∧ ¬ d ∣ u 1 := by
    obtain ⟨a,b⟩ := drop 0 d dc big
    exact ⟨fun t => (above _).not_gt (a t),fun t => (above _).not_gt
      ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos C)).trans_lt (b t))⟩
  obtain ⟨L,_,test⟩ := h _ _ (odd 0).1 comp xy rough
  obtain ⟨i,_,lt⟩ := test u rfl rfl (fun i _ => odd i)
    (fun i j ij _ => distinct i j ij) (fun i _ => edge i) (fun i _ => drop i)
  exact (above i).not_gt lt

end OMA.R_oeis_a354087_R2_H2_R1

