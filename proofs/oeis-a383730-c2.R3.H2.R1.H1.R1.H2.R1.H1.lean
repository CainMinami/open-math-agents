import OMAReductions.R_oeis_a383730_c2_R3_H2_R1_H1_R1_H2_R1

-- Problem: oeis-a383730-c2.R3.H2.R1.H1.R1.H2.R1.H1
-- Credit: @al5ar8
/-!
A383730 by Markel Zubia, https://oeis.org/A383730.
Proof of the bound for row starts near a hole. During each relevant row
a geometric sequence of time intervals forces either many new sites or
a first visit surrounded by an occupied annulus. The former are charged
to distinct values, the latter by spacing. Based on our earlier lemmas.
-/

namespace Occupancy
open OMA.S_oeis_a383730_c2 OMA.R_oeis_a383730_c2_R3 Finset

def T (m : ℕ) := m*(m+1)/2

lemma next (m : ℕ) : T (m+1) = T m + (m+1) := tri_step m
lemma inc : StrictMono T := tri_inc

lemma in_row (m r : ℕ) (h : r ≤ m) : t (m*(m+1)/2+r+1) = r+1 := by
  let T := fun m : ℕ => m*(m+1)/2
  have inc : StrictMono T := tri_inc
  have tstep (k : ℕ) : T (k+1) = T k + (k+1) := tri_step k
  have e : Nat.findGreatest (fun k => k*(k+1)/2 < T m+r+1) (T m+r+1) = m := by
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨le_trans (inc.id_le m) (by omega), fun _ => ?_, ?_⟩
    · change T m < _
      omega
    intro k hk _ bad
    change T k < _ at bad
    have u := inc.monotone (show m+1 ≤ k by omega)
    rw [tstep] at u
    omega
  unfold t
  rw [e]
  change T m+r+1-T m = r+1
  omega

lemma lens (m i : ℕ) (hi : i ≤ m) : t (T m+i+1) = i+1 := in_row m i hi

noncomputable def Used (D n : ℕ) : Finset ℤ :=
  (Icc (-(3*(D : ℤ))) (3*(D : ℤ))).filter fun z => z ∈ pre n

lemma used_mono (D : ℕ) : Monotone (Used D) := by
  intro n m h z hz
  obtain ⟨hg,hv⟩ := mem_filter.mp hz
  obtain ⟨i,hi,he⟩ := (mem_pre _ _).mp hv
  exact mem_filter.mpr ⟨hg,(mem_pre _ _).mpr ⟨i,hi.trans h,he⟩⟩

lemma grow (D n : ℕ) (h : a (n+1) ∉ pre n) (hD : |a (n+1)| ≤ 3*(D : ℤ)) :
    #(Used D n)+1 ≤ #(Used D (n+1)) := by
  have hh : a (n+1) ∈ Used D (n+1) :=
    mem_filter.mpr ⟨mem_Icc.mpr (abs_le.mp hD),(mem_pre _ _).mpr ⟨_,le_rfl,rfl⟩⟩
  exact card_lt_card ⟨used_mono D (Nat.le_succ _),fun sub => h (mem_filter.mp (sub hh)).2⟩

/-- Displacement under fallback is determined by the left endpoint and parity. -/
lemma travel (m i j : ℕ) (hij : i+j ≤ m+1)
    (ho : ∀ k < j, a (T m+i+k+1) ∈ pre (T m+i+k)) :
    4*(a (T m+i+j)-a (T m+i)) =
      (-1 : ℤ)^(T m+i+j)*(2*((i : ℤ)+j)+1) - (-1 : ℤ)^(T m+i)*(2*(i : ℤ)+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ht : t (T m+i+j+1) = i+j+1 := by rw [add_assoc (T m) i j]; exact lens m _ (by omega)
    have e := ih (by omega) (fun k hk => ho k (by omega))
    rw [← Nat.add_assoc, fallback _ (ho j (by omega)), ht, pow_succ]
    push_cast
    linear_combination e

lemma short (m i j : ℕ) (hij : i+j ≤ m+1)
    (ho : ∀ k < j, a (T m+i+k+1) ∈ pre (T m+i+k)) :
    |a (T m+i+j)-a (T m+i)| ≤ (i : ℤ)+j := by
  have h := travel m i j hij ho
  rw [abs_le]
  rcases neg_one_pow_eq_or ℤ (T m+i+j) with s|s <;>
    rcases neg_one_pow_eq_or ℤ (T m+i) with t|t <;>
      rw [s,t] at h <;> simp only [one_mul,neg_one_mul] at h <;> omega

lemma shift (m i j : ℕ) (hij : i+j+1 ≤ m+1)
    (ho : ∀ l < j, a (T m+i+l+1) ∈ pre (T m+i+l)) :
    |a (T m+i+j+1)-a (T m+i)| ≤ 2*((i : ℤ)+j+1) := by
  have h := abs_le.mp (short m i j (by omega) ho)
  have ht : t (T m+i+j+1) = i+j+1 := by rw [add_assoc (T m) i j]; exact lens m _ (by omega)
  rw [step, ht, abs_le]
  push_cast
  split <;> rcases neg_one_pow_eq_or ℤ (T m+i+j) with s|s <;>
    rw [s] <;> simp only [mul_one,mul_neg_one] <;> omega

end Occupancy

namespace Core383730
open OMA.R_oeis_a383730_c2_R3 Occupancy
lemma T_succ (m : ℕ) : T (m+1) = T m + (m+1) := tri_step m
lemma T_mono : StrictMono T := tri_inc

lemma same_bucket {x y k : ℕ} (hk : 0 < k) (h : x/k = y/k) :
    x < y+k ∧ y < x+k := by
  have h1 := Nat.mod_add_div x k
  have h2 := Nat.mod_add_div y k
  rw [h] at h1
  have := Nat.mod_lt x hk
  have := Nat.mod_lt y hk
  omega
end Core383730

/-!
Counting first visits for which both sides have been swept, even when
large fully occupied intervals are present. Local work by @al5ar8.
-/
namespace Core383730
open OMA.S_oeis_a383730_c2 OMA.R_oeis_a383730_c2_R3 Occupancy Finset

def Guarded (D k L m : ℕ) (y : ℤ) : Prop :=
  |y| ≤ 4*(D : ℤ) ∧ y ∉ pre (T m) ∧ y ∈ pre (T (m+1)) ∧
    ∀ w : ℤ, L < |w-y| → |w-y| ≤ (k : ℤ) → w ∈ pre (T (m+1))

lemma history_le {y : ℤ} {m n : ℕ} (h : y ∈ pre m) (hm : m ≤ n) : y ∈ pre n := by
  obtain ⟨i,hi,he⟩ := (mem_pre _ _).mp h
  exact (mem_pre _ _).mpr ⟨i,hi.trans hm,he⟩

lemma guarded_spacing {D k L m n : ℕ} {y z : ℤ}
    (h : Guarded D k L m y) (h' : Guarded D k L n z)
    (hmn : m < n) (hc : |z-y| ≤ (k : ℤ)) : 0 < |z-y| ∧ |z-y| ≤ (L : ℤ) := by
  have hn : z ∉ pre (T (m+1)) := fun hz => h'.2.1 (history_le hz (T_mono.monotone hmn))
  refine ⟨abs_pos.mpr (sub_ne_zero.mpr ?_),le_of_not_gt fun hl => hn (h.2.2.2 z hl hc)⟩
  rintro rfl
  exact hn h.2.2.1

lemma mod_gap {x y L : ℕ} (h : x%(L+1) = y%(L+1)) (hxy : y ≤ x+L) : y ≤ x := by
  have a := Nat.mod_add_div x (L+1)
  have b := Nat.mod_add_div y (L+1)
  rw [h] at a
  rcases le_or_gt (y/(L+1)) (x/(L+1)) with l|l
  · have := Nat.mul_le_mul_left (L+1) l
    omega
  · have hh := Nat.mul_le_mul_left (L+1) (show x/(L+1)+1 ≤ y/(L+1) from l)
    rw [Nat.mul_add,Nat.mul_one] at hh
    omega

theorem guarded_count {D k L : ℕ} {S : Finset ℕ}
    (h : ∀ m ∈ S, ∃ y : ℤ, Guarded D k L m y) :
    #S ≤ (8*D/(k+1)+1)*(L+1) := by
  classical
  choose! y hy using h
  let x := fun m => (y m+4*(D : ℤ)).toNat
  let f := fun m => (x m/(k+1),x m%(L+1))
  have hx (m : ℕ) (hm : m ∈ S) : (x m : ℤ) = y m+4*(D : ℤ) ∧ x m ≤ 8*D := by
    have hw := abs_le.mp (hy m hm).1
    unfold x; omega
  have different (m n : ℕ) (hm : m ∈ S) (hn : n ∈ S) (hf : f m = f n) (hmn : m < n) :
      False := by
    have b := same_bucket (show 0 < k+1 by omega)
      (show x m/(k+1) = x n/(k+1) from congrArg Prod.fst hf)
    have e : x m%(L+1) = x n%(L+1) := congrArg Prod.snd hf
    have em := (hx m hm).1
    have en := (hx n hn).1
    obtain ⟨h0,h1⟩ := guarded_spacing (hy m hm) (hy n hn) hmn (by rw [abs_le]; omega)
    rw [abs_le] at h1
    have hi := mod_gap e (by omega)
    have hj := mod_gap e.symm (by omega)
    have eql : y n - y m = 0 := by omega
    rw [eql,abs_zero] at h0
    omega
  have card : #S ≤ #((range (8*D/(k+1)+1)) ×ˢ (range (L+1))) := by
    apply card_le_card_of_injOn f
    · intro m hm
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hx m hm).2)),
        mem_range.mpr (Nat.mod_lt _ (by omega))⟩
    · intro m hm n hn e
      exact le_antisymm (le_of_not_gt (different n m hn hm e.symm))
        (le_of_not_gt (different m n hm hn e))
  simpa only [card_product,card_range] using card

end Core383730

/-! A383730, by Markel Zubia. Local proofs by @al5ar8.
    When a row has only repeats from a given point, they sweep
    all distances beyond its current column on both sides. -/
namespace Core383730.Sparse
open OMA.S_oeis_a383730_c2 OMA.R_oeis_a383730_c2_R3 Occupancy Finset

lemma two_rays {m i k : ℕ} (cap : i + 2*k ≤ m+1)
    (old : ∀ j < 2*k, a (T m+i+j+1) ∈ pre (T m+i+j)) :
    ∀ z : ℤ, (i : ℤ) < |z-a (T m+i)| → |z-a (T m+i)| ≤ k →
      z ∈ pre (T m+i+2*k) := by
  intro z lo hi
  let s := (-1 : ℤ)^(T m+i)
  have one : s=1 ∨ s= -1 := neg_one_pow_eq_or ℤ _
  have v (j : ℕ) (hj : j ≤ k) :
      a (T m+i)+s*j ∈ pre (T m+i+2*k) := by
    have h := travel m i (2*j) (by omega) (fun l hl => old l (by omega))
    rw [pow_add (-1 : ℤ) (T m+i) (2*j), pow_mul] at h
    norm_num at h
    refine (mem_pre _ _).mpr ⟨T m+i+2*j, by omega, ?_⟩
    unfold s
    apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
    linear_combination h
  have w (j : ℕ) (hj : j < k) :
      a (T m+i)-s*((i : ℤ)+j+1) ∈ pre (T m+i+2*k) := by
    have h := travel m i (2*j+1) (by omega) (fun l hl => old l (by omega))
    rw [pow_add (-1 : ℤ) (T m+i) (2*j+1),pow_succ (-1 : ℤ) (2*j),pow_mul] at h
    norm_num at h
    refine (mem_pre _ _).mpr ⟨T m+i+(2*j+1), by omega, ?_⟩
    unfold s
    apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
    linear_combination h
  by_cases pos : 0 ≤ s*(z-a (T m+i))
  · let j := (s*(z-a (T m+i))).toNat
    have e : (j : ℤ)=s*(z-a (T m+i)) := Int.toNat_of_nonneg pos
    rw [abs_le] at hi
    have l : j ≤ k := by rcases one with g|g <;> rw [g] at e <;> norm_num at e <;> omega
    have eq : a (T m+i)+s*j = z := by
      rw [e];rcases one with g|g <;> rw [g] <;> ring
    rw [←eq]
    exact v j l
  · let j := (-(s*(z-a (T m+i)))-i-1).toNat
    rw [abs_le] at hi
    rw [lt_abs] at lo
    have e : (j : ℤ)=-(s*(z-a (T m+i)))-i-1 := by
      apply Int.toNat_of_nonneg
      rcases one with g|g <;> rw [g] at pos ⊢ <;> norm_num at pos ⊢ <;> omega
    have l : j < k := by rcases one with g|g <;> rw [g] at e <;> norm_num at e <;> omega
    have eq : a (T m+i)-s*((i : ℤ)+j+1)=z := by
      rw [e];rcases one with g|g <;> rw [g] <;> ring
    exact eq ▸ w j l

lemma first_charge {m b : ℕ} (cap : 2*b ≤ m+1)
    (hole : ∃ z : ℤ, z ∉ pre (T m) ∧ |z-a (T m)| ≤ b) :
    ∃ j < 2*b, a (T m+j+1) ∉ pre (T m+j) ∧ |a (T m+j+1)-a (T m)| ≤ 2*((j : ℤ)+1) := by
  have ex : ∃ j < 2*b, a (T m+j+1) ∉ pre (T m+j) := by
    by_contra! old
    obtain ⟨z,miss,bound⟩ := hole
    have mx : 0 < |z-a (T m)| := abs_pos.mpr (sub_ne_zero.mpr (by
      rintro rfl
      exact miss ((mem_pre _ _).mpr ⟨T m,le_rfl,rfl⟩)))
    have e := two_rays (m:=m) (i:=0) (k:=b) (by omega) (by simpa using old) z (by simpa using mx) (by simpa using bound)
    have recover (u : ℕ) (up : u ≤ 2*b) (hz : z ∈ pre (T m+u)) : z ∈ pre (T m) := by
      induction u with
      | zero => simpa using hz
      | succ j ih =>
        apply ih (by omega)
        obtain ⟨n,hn,hv⟩ := (mem_pre _ _).mp hz
        rcases le_or_gt n (T m+j) with le|gt
        · exact (mem_pre _ _).mpr ⟨n,le,hv⟩
        rw [show n=T m+j+1 by omega] at hv
        rw [←hv]
        exact old j (by omega)
    exact miss (recover _ le_rfl (by simpa using e))
  let j := Nat.find ex
  obtain ⟨u,g⟩ : j < 2*b ∧ a (T m+j+1) ∉ pre (T m+j) := Nat.find_spec ex
  refine ⟨j,u,g,?_⟩
  have h := shift m 0 j (by omega) (by
    intro l hl
    simp only [add_zero]
    by_contra bad
    exact Nat.find_min ex hl ⟨hl.trans u,bad⟩)
  simpa using h

end Core383730.Sparse

/-! A geometric progression of column cutoffs for A383730.
    Original recurrence by Markel Zubia. Local proof by @al5ar8. -/
namespace Core383730.Sparse
open OMA.S_oeis_a383730_c2 OMA.R_oeis_a383730_c2_R3 Occupancy Finset

def rad (b K j : ℕ) := 2*b*(2*K+1)^j

lemma rad_next (b K j : ℕ) : rad b K (j+1) = rad b K j + 2*(K * rad b K j) := by
  unfold rad
  rw [pow_succ]
  ring

lemma rad_mono (b K : ℕ) : Monotone (rad b K) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [rad_next]
  omega

lemma rad_start (b K : ℕ) : rad b K 0=2*b := by simp [rad]

def Trapped (D b K j m : ℕ) : Prop :=
  ∃ y, Guarded D (K * rad b K j) (rad b K j) m y

lemma advance {D m b K j i : ℕ} (cap : rad b K (j+1) ≤ m+1)
    (limit : i ≤ rad b K j) (sz : |a (T m+i)| ≤ 3*(D : ℤ))
    (new : a (T m+i) ∉ pre (T m)) (notrap : ¬Trapped D b K j m) :
    ∃ n, i<n ∧ n ≤ rad b K (j+1) ∧ a (T m+n) ∉ pre (T m+n-1) ∧
      |a (T m+n)-a (T m+i)| ≤ 2*(n : ℤ) := by
  let k := K * rad b K j
  have eq : rad b K (j+1) = rad b K j+2*k := rad_next b K j
  have up : i+2*k ≤ m+1 := by omega
  have endtime := T_succ m
  have ex : ∃ l < 2*k, a (T m+i+l+1) ∉ pre (T m+i+l) := by
    by_contra! old
    apply notrap
    refine ⟨a (T m+i), by omega, new, (mem_pre _ _).mpr ⟨_,by omega,rfl⟩,?_⟩
    intro z l u
    exact history_le (two_rays up old z (by omega) u) (by omega)
  let l := Nat.find ex
  obtain ⟨u,fr⟩ : l < 2*k ∧ a (T m+i+l+1) ∉ pre (T m+i+l) := Nat.find_spec ex
  have moved := shift m i l (by omega) (by
    intro t lt
    by_contra bad
    exact Nat.find_min ex lt ⟨lt.trans u,bad⟩)
  refine ⟨i+l+1,by omega,by omega,?_,?_⟩
  · rw [show T m+(i+l+1)-1=T m+i+l by omega,show T m+(i+l+1)=T m+i+l+1 by omega]
    exact fr
  rw [show T m+(i+l+1)=T m+i+l+1 by omega]
  push_cast
  exact moved

end Core383730.Sparse


/-! A383730. Counting gains in the absence of empty annuli.
    Local proofs by @al5ar8. Recurrence by Markel Zubia. -/
namespace Core383730.Sparse
open OMA.S_oeis_a383730_c2 OMA.R_oeis_a383730_c2_R3 Occupancy Finset

lemma gain_at {D m i : ℕ} (hi : 0 < i)
    (fr : a (T m+i) ∉ pre (T m+i-1)) (sz : |a (T m+i)| ≤ 3*(D : ℤ)) :
    #(Used D (T m+i-1))+1 ≤ #(Used D (T m+i)) := by
  have eq : T m+i-1+1=T m+i := by omega
  have h := grow D (T m+i-1) (by rwa [eq]) (by rwa [eq])
  rwa [eq] at h

lemma chain {D b K r m : ℕ} (cap : rad b K r ≤ m+1) (lim : (r+1)*(2*rad b K r) ≤ D)
    (start : |a (T m)| ≤ 2*(D : ℤ)) (hole : ∃ z : ℤ, z ∉ pre (T m) ∧ |z-a (T m)| ≤ b)
    (notrap : ∀ j < r, ¬Trapped D b K j m) :
    #(Used D (T m))+r+1 ≤ #(Used D (T (m+1))) := by
  let L := 2*rad b K r
  have ub (j : ℕ) (hj : j ≤ r) : (j+1)*L ≤ D :=
    (Nat.mul_le_mul_right L (by omega : j+1 ≤ r+1)).trans lim
  have series (j : ℕ) (hj : j ≤ r) :
      ∃ i, 0 < i ∧ i ≤ rad b K j ∧ a (T m+i) ∉ pre (T m+i-1) ∧
      |a (T m+i)| ≤ 2*(D : ℤ)+((j+1)*L : ℕ) ∧
      #(Used D (T m))+j+1 ≤ #(Used D (T m+i)) := by
    induction j with
    | zero =>
      have rb := rad_mono b K (Nat.zero_le r)
      rw [rad_start] at rb
      obtain ⟨l,ll,f,h⟩ := first_charge (m:=m) (b:=b) (by omega) hole
      rw [rad_start]
      refine ⟨l+1,by omega,by omega,?_,?_,?_⟩
      · rwa [← Nat.add_assoc,Nat.add_sub_cancel]
      · rw [←Nat.add_assoc]
        rw [abs_le] at start h ⊢
        unfold L
        simp only [zero_add,one_mul]
        omega
      · have u := ub 0 hj
        simp only [zero_add,one_mul] at u
        unfold L at u
        rw [← Nat.add_assoc]
        have h1 := card_le_card (used_mono D (show T m ≤ T m+l by omega))
        have h2 := grow D _ f (by rw [abs_le] at start h ⊢;omega)
        omega
    | succ j ih =>
      obtain ⟨i,ip,iu,f,sz,ct⟩ := ih (by omega)
      have u := ub j (by omega)
      have f0 : a (T m+i) ∉ pre (T m) := fun t => f (history_le t (by omega))
      have bnd := (rad_mono b K hj)
      obtain ⟨n,lt,nu,fn,d⟩ := advance (D:=D) (bnd.trans cap) iu (by omega) f0 (notrap j hj)
      have sn : |a (T m+n)| ≤ 2*(D : ℤ)+((j+1+1)*L : ℕ) := by
        rw [Nat.succ_mul (j+1)]
        rw [abs_le] at d sz ⊢
        have le : 2*n ≤ L := Nat.mul_le_mul_left _ (nu.trans bnd)
        omega
      refine ⟨n,by omega,nu,fn,sn,?_⟩
      have h1 := card_le_card (used_mono D (show T m+i ≤ T m+n-1 by omega))
      have h2 := gain_at (D:=D) (by omega : 0 < n) fn (by have := ub (j+1) hj;omega)
      omega
  obtain ⟨i,_,up,_,_,u⟩ := series r le_rfl
  exact u.trans (card_le_card (used_mono D (by rw [T_succ];omega)))

end Core383730.Sparse



/-! A383730. Sum the costs over finitely many geometric scales.
    Local work by @al5ar8. Recurrence by Markel Zubia. -/
namespace Core383730.Sparse
open OMA.S_oeis_a383730_c2 OMA.R_oeis_a383730_c2_R3 Occupancy Finset

lemma payment {D r : ℕ} (S : Finset ℕ)
    (memb : ∀ m ∈ S, m ≤ D ∧ #(Used D (T m))+r ≤ #(Used D (T (m+1)))) :
    r * #S ≤ 6*D+1 := by
  have induction_step (n : ℕ) : r * #(S ∩ range n) ≤ #(Used D (T n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [range_add_one]
      by_cases h : n ∈ S
      · have e : S ∩ insert n (range n) = insert n (S ∩ range n) := by
          ext m
          by_cases b : m=n <;> simp [b,h]
        rw [e,card_insert_of_notMem (by simp),Nat.mul_add,Nat.mul_one]
        exact (Nat.add_le_add_right ih r).trans (memb n h).2
      have e : S ∩ insert n (range n) = S ∩ range n := by
        ext m
        by_cases b : m=n <;> simp [b,h]
      rw [e]
      exact ih.trans (card_le_card (used_mono D (inc.monotone (by omega))))
  have final := induction_step (D+1)
  have sub : S ⊆ range (D+1) := fun m hm => mem_range.mpr (Nat.lt_succ_of_le (memb m hm).1)
  rw [inter_eq_left.mpr sub] at final
  refine final.trans ((card_le_card (filter_subset _ _)).trans ?_)
  rw [Int.card_Icc]
  omega

lemma bucket_price {D K L : ℕ} (l : 0 < L) (h : K*L ≤ D) :
    K*((8*D/(K*L+1)+1)*(L+1)) ≤ 18*D := by
  let n := 8*D/(K*L+1)
  have a : n*(K*L+1) ≤ 8*D := Nat.div_mul_le_self _ _
  have t : (n+1)*(K*L) ≤ 9*D := by
    rw [Nat.mul_add] at a
    rw [Nat.add_mul,one_mul]
    omega
  calc
    _ ≤ K*((n+1)*(2*L)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = 2*((n+1)*(K*L)) := by ring
    _ ≤ 18*D := by omega

lemma trap_total {D K b r : ℕ} (pos : 0 < b) (lim : rad b K r ≤ D)
    (S : Finset ℕ) (pay : ∀ m ∈ S, ∃ j < r, Trapped D b K j m) :
    K * #S ≤ r * (18*D) := by
  classical
  induction r generalizing S with
  | zero =>
    have emp : S=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro m hm
      obtain ⟨j,hj,_⟩ := pay m hm
      omega)
    simp [emp]
  | succ r ih =>
    let R := S.filter (Trapped D b K r)
    let Q := S.filter (fun m => ¬Trapped D b K r m)
    have hq : K * #Q ≤ r*(18*D) := by
      apply ih ((rad_mono b K (Nat.le_succ _)).trans lim)
      intro m hm
      obtain ⟨mS,h⟩ := mem_filter.mp hm
      obtain ⟨j,hj,hp⟩ := pay m mS
      exact ⟨j,by by_contra! bad;apply h; rwa [show r=j by omega],hp⟩
    have hr : K * #R ≤ 18*D := by
      have a := rad_mono b K (Nat.zero_le r)
      rw [rad_start] at a
      have h := guarded_count (D:=D) (k:=K*rad b K r) (L:=rad b K r)
        (S:=R) (fun _ hm => (mem_filter.mp hm).2)
      rw [rad_next] at lim
      exact (Nat.mul_le_mul_left K h).trans (bucket_price (by omega) (by omega))
    have c : #S ≤ #Q+#R := by
      refine (card_le_card ?_).trans (card_union_le Q R)
      intro m hm
      by_cases h : Trapped D b K r m
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hm,h⟩))
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hm,h⟩))
    rw [Nat.succ_mul]
    exact (Nat.mul_le_mul_left K c).trans (by rw [Nat.mul_add];omega)

end Core383730.Sparse

/-! A383730. A finite bound on endpoints near missing sites.
    Original recurrence by Markel Zubia. Proof by @al5ar8. -/
namespace Core383730.Sparse
open OMA.S_oeis_a383730_c2 OMA.R_oeis_a383730_c2_R3 Occupancy Finset

def Close (D b m : ℕ) : Prop :=
  m ≤ D ∧ |a (T m)| ≤ 2*(D : ℤ) ∧ ∃ z : ℤ, z ∉ pre (T m) ∧ |z-a (T m)| ≤ b

lemma close_sum {D b K r : ℕ} (pos : 0 < b) (lim : (r+1)*(2*rad b K r) ≤ D)
    (S : Finset ℕ) (valid : ∀ m ∈ S, Close D b m) :
    ∃ A B : ℕ, #S ≤ rad b K r+A+B ∧ (r+1)*A ≤ 6*D+1 ∧ K*B ≤ r*(18*D) := by
  classical
  let U := S.filter (fun m => ∃ j < r, Trapped D b K j m)
  let V := S.filter (fun m => rad b K r ≤ m+1 ∧ ∀ j < r, ¬Trapped D b K j m)
  refine ⟨#V,#U,?_,?_,?_⟩
  · have sub : S ⊆ (range (rad b K r) ∪ V) ∪ U := by
      intro m hm
      by_cases small : m < rad b K r
      · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_range.mpr small))))
      by_cases h : ∃ j < r, Trapped D b K j m
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hm,h⟩))
      push Not at h
      exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨hm,by omega,h⟩))))
    have c := (card_le_card sub).trans (card_union_le _ _)
    have h := card_union_le (range (rad b K r)) V
    rw [card_range] at h
    omega
  · apply payment
    intro m hm
    obtain ⟨mS,cap,none⟩ := mem_filter.mp hm
    obtain ⟨bound,start,hole⟩ := valid m mS
    exact ⟨bound,by rw [←Nat.add_assoc];exact chain cap lim start hole none⟩
  · have h : rad b K r ≤ D := by rw [Nat.succ_mul] at lim; omega
    exact trap_total pos h U (fun _ hm => (mem_filter.mp hm).2)

def factor (p : ℕ) := 72*(28*p)*p
def scale (p : ℕ) := (28*p+1)*(4*(2*factor p+1)^(28*p))

theorem close_count {D b p : ℕ} (pp : 0 < p) (pos : 0 < b) (h : scale p*b ≤ D)
    (S : Finset ℕ) (valid : ∀ m ∈ S, Close D b m) : p * #S ≤ D := by
  let r := 28*p
  let K := factor p
  let L := rad b K r
  have rp : 0 < r := by unfold r;omega
  have lim : (r+1)*(2*L) ≤ D := by
    rw [show (r+1)*(2*L)=scale p*b by unfold L rad scale K r;ring]
    exact h
  obtain ⟨A,B,c,ca,cb⟩ := close_sum (K:=K) (r:=r) pos lim S valid
  have priceA : 4*(p*A) ≤ D := by
    rw [Nat.succ_mul,show r*A=28*(p*A) by unfold r;ring] at ca
    omega
  have priceB : 4*(p*B) ≤ D := by
    rw [show K*B=r*(18*(4*(p*B))) by unfold K factor r;ring] at cb
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left cb rp) (by omega)
  have priceL : 4*(p*L) ≤ D := by
    rw [Nat.succ_mul,show r*(2*L)=56*(p*L) by unfold r;ring] at lim
    omega
  change #S ≤ L+A+B at c
  have f := Nat.mul_le_mul_left p c
  rw [Nat.mul_add,Nat.mul_add] at f
  omega

end Core383730.Sparse

open OMA.S_oeis_a383730_c2 Core383730.Sparse Finset

theorem OMA.solution : OMA.R_oeis_a383730_c2_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro p hp
  let L := 4*scale (2*p)+1
  have lp : 0 < L := Nat.succ_pos _
  refine ⟨L,lp,L,?_⟩
  intro D hD S hS
  have positive : 0 < 4*(D/L) := Nat.mul_pos (by decide) (Nat.div_pos hD lp)
  have v : scale (2*p)*(4*(D/L)) ≤ 2*D := by
    have bound := Nat.mul_le_mul_right (D/L) (show 4*scale (2*p) ≤ L from Nat.le_succ _)
    have f := bound.trans (Nat.mul_div_le D L)
    rw [show scale (2*p)*(4*(D/L))=4*scale (2*p)*(D/L) by ring]
    exact f.trans (by omega)
  have z : 2*p * #S ≤ 2*D := by
    apply close_count (by omega : 0 < 2*p) positive v
    intro m hm
    obtain ⟨small,cen,y,free,r⟩ := hS m hm
    refine ⟨by omega,?_,y,free,?_⟩
    · rw [Nat.cast_mul,Nat.cast_ofNat,show 2*(2*(D:ℤ))=4*(D:ℤ) by ring]
      exact cen
    · rw [Nat.cast_mul,Nat.cast_ofNat]
      exact r
  rw [Nat.mul_assoc] at z
  omega
