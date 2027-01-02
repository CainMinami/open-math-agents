import OMAStatements.S_oeis_a378419_c2

/-!
# A378419 的完整性与首次出现顺序

本文件改编自 Marco Ripà 与 Aldo Roberto Pessolano 的 PhaseShifts
(Phase shifts of integer tetration in squarefree radices, Decimal 目录，
https://hexagonmath.org/src/2612.12723v1)。原证明及本改编遵循 Apache-2.0
(见仓库 LICENSE)。其中赋值论证来自 Left to Solve 的 A376842，
@NOELOO6 与 @cdev9 (chimeric-potato, PR 218026)。
Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.

这里合并所需引理，改用题面中的幂塔和相移定义，适配 Mathlib 的赋值接口，
并从周期词的分类与最小底数推导十进制编码的值域、基数和首次出现次序。
-/

namespace OMA.S_oeis_a378419_c2

/-! ## 相邻幂塔差的分解与局部赋值 -/

instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
def delta (n k : ℕ) := tet n (k+1) - tet n k
def val (p n k : ℕ) := padicValNat p (delta n k)

set_option maxHeartbeats 5000000 in
lemma tet_pos {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 0 < tet n k := by
  induction k with
  | zero => simp [tet]
  | succ k ih => exact pow_pos (by omega) _

set_option maxHeartbeats 5000000 in
lemma tet_lt {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : tet n k < tet n (k+1) := by
  induction k with
  | zero => simpa [tet] using (show 1 < n by omega)
  | succ k ih => exact Nat.pow_lt_pow_right (by omega) ih

set_option maxHeartbeats 5000000 in
lemma dpos {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 0 < delta n k := Nat.sub_pos_of_lt (tet_lt hn k)

set_option maxHeartbeats 5000000 in
lemma delta_step {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    delta n (k+1) = n^(tet n k) * (n^delta n k-1) := by
  unfold delta
  change n^(tet n (k+1)) - n^(tet n k) = _
  have h : tet n (k+1) = tet n k + (tet n (k+1)-tet n k) := by have := tet_lt hn k; omega
  conv_lhs => rw [h,pow_add]
  rw [Nat.mul_sub,Nat.mul_one]

set_option maxHeartbeats 5000000 in
lemma delta_zero (n : ℕ) : delta n 0 = n-1 := by simp [delta,tet]

set_option maxHeartbeats 5000000 in
lemma st_eq (n k : ℕ) : stableDigits n k = min (val 2 n k) (val 5 n k) := rfl

set_option maxHeartbeats 5000000 in
lemma pow_expansion (P c u : ℕ) : ∃ w, (1+P*c)^u = 1+P*(u*c+P*w) := by
  induction u with
  | zero => exact ⟨0,by simp⟩
  | succ u ih =>
    obtain ⟨w,hw⟩ := ih
    exact ⟨w+u*c*c+P*w*c,by rw [pow_succ,hw]; ring⟩

set_option maxHeartbeats 5000000 in
lemma raise_one (p s c : ℕ) (hs : 2 ≤ s ∨ (p=5 ∧ 1 ≤ s)) :
    ∃ w, (1+p^s*c)^p = 1+p^(s+1)*w ∧ w ≡ c [MOD p] := by
  by_cases h : 2 ≤ s
  · obtain ⟨j,rfl⟩ : ∃ j, s=j+2 := ⟨s-2,by omega⟩
    obtain ⟨w,hw⟩ := pow_expansion (p^(j+2)) c p
    refine ⟨c + p * (p^j*w),?_,by simp [Nat.ModEq]⟩
    rw [hw]; ring
  · obtain ⟨rfl,hh⟩ := hs.resolve_left h
    have : s=1 := by omega
    subst s
    refine ⟨c+5*(2*c^2+10*c^3+25*c^4+25*c^5),?_,by simp [Nat.ModEq]⟩
    ring

set_option maxHeartbeats 5000000 in
lemma raise_many (p s c d u : ℕ) (hs : 2 ≤ s ∨ (p=5 ∧ 1 ≤ s)) :
    ∃ w, (1+p^s*c)^(p^d*u) = 1+p^(s+d)*w ∧ w ≡ c*u [MOD p] := by
  have H (d : ℕ) : ∃ w, (1+p^s*c)^(p^d) = 1+p^(s+d)*w ∧ w ≡ c [MOD p] := by
    induction d with
    | zero => exact ⟨c,by simp,Nat.ModEq.refl _⟩
    | succ d ih =>
      obtain ⟨v,hv,hv'⟩ := ih
      obtain ⟨w,hw,hw'⟩ := raise_one p (s+d) v (by rcases hs with hh | ⟨rfl,hh⟩ <;> omega)
      exact ⟨w,by rw [pow_succ, pow_mul,hv,hw]; congr 2,hw'.trans hv'⟩
  obtain ⟨v,hv,hv'⟩ := H d
  obtain ⟨w,hw⟩ := pow_expansion (p^(s+d)) v u
  refine ⟨u*v+p^(s+d)*w,by rw [pow_mul,hv,hw],?_⟩
  have hpos : 0 < s+d := by rcases hs with h | ⟨_,h⟩ <;> omega
  have hzero : p^(s+d)*w ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_left (dvd_pow_self p (by omega : s+d≠0)) _)
  simpa only [add_zero,mul_comm c] using (hv'.mul_left u).add hzero

set_option maxHeartbeats 5000000 in
lemma split_val {p x : ℕ} [Fact p.Prime] (hx : x ≠ 0) :
    ∃ u, x=p^(padicValNat p x)*u ∧ ¬ p ∣ u := by
  obtain ⟨u,hu⟩ := pow_padicValNat_dvd (p:=p) (n:=x)
  refine ⟨u,hu,?_⟩
  rintro ⟨z,rfl⟩
  apply pow_succ_padicValNat_not_dvd (p:=p) hx
  exact ⟨z,by calc
    x = p^padicValNat p x*(p*z) := hu
    _ = p^(padicValNat p x + 1)*z := by ring⟩

set_option maxHeartbeats 5000000 in
lemma val_of_mul {p x u k : ℕ} [Fact p.Prime] (_hx : x≠0) (hh : x=p^k*u) (hu : ¬ p∣u) :
    padicValNat p x = k := by
  have hp := (Fact.out : p.Prime)
  have hu' : u≠0 := by intro h; simp [h] at hu
  rw [hh,padicValNat.mul (pow_ne_zero _ hp.ne_zero) hu',padicValNat.pow,padicValNat.self hp.one_lt,
    padicValNat.eq_zero_of_not_dvd hu]; simp

set_option maxHeartbeats 5000000 in
lemma decimal_unit {n s u : ℕ} (hs : 2 ≤ s) (hn : n=1+10^s*u) (hu2 : ¬ 2∣u) (_hu5 : ¬ 5∣u) (k : ℕ) :
    ∃ w, delta n k=10^((k+1)*s)*w ∧ w ≡ u^(k+1) [MOD 10] := by
  have hs' : 0 < s := by omega
  have hu : 0 < u := by omega
  have hn' : 2 ≤ n := by rw [hn]; have := pow_pos (by decide : 0 < 10) s; nlinarith
  have hn10 : n ≡ 1 [MOD 10] := by
    have hh : 10^s*u ≡ 0 [MOD 10] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : s≠0)) _)
    simpa only [hn,add_zero] using hh.add_left 1
  induction k with
  | zero => exact ⟨u,by simp [delta_zero,hn],by simp [Nat.ModEq]⟩
  | succ k ih =>
    obtain ⟨v,hv,hv'⟩ := ih
    obtain ⟨w,hw,hw'⟩ := raise_many 10 s u ((k+1)*s) v (Or.inl hs)
    refine ⟨n^(tet n k)*w,?_,?_⟩
    · rw [← hn] at hw
      rw [delta_step hn',hv,hw]; simp only [Nat.add_sub_cancel_left]
      have he : s + (k+1)*s = (k+1+1)*s := by ring
      rw [he]; ring
    · have hm := (hn10.pow (tet n k)).mul (hw'.trans (hv'.mul_left u))
      simpa only [one_pow,one_mul,pow_succ u (k+1),mul_comm u] using hm
def unit (p n k : ℕ) := delta n k / p^(val p n k)

set_option maxHeartbeats 5000000 in
lemma unit_spec {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n) (k : ℕ) :
    delta n k=p^(val p n k)*unit p n k ∧ ¬p∣unit p n k := by
  obtain ⟨u,hu,hu'⟩ := split_val (p:=p) (dpos hn k).ne'
  have H : unit p n k=u := by
    unfold unit; change delta n k / p ^ padicValNat p (delta n k) = _
    conv_lhs => lhs; rw [hu]
    exact Nat.mul_div_cancel_left _ (pow_pos (Fact.out : p.Prime).pos _)
  exact ⟨by rw [H]; exact hu,by rwa [H]⟩

set_option maxHeartbeats 5000000 in
lemma tet_mod_odd {n : ℕ} (hn : n%2=1) (k : ℕ) : tet n k % 2 = 1 := by
  cases k with
  | zero => rfl
  | succ k => rw [tet,Nat.pow_mod,hn,one_pow]; decide

set_option maxHeartbeats 5000000 in
lemma tet_four_odd {n : ℕ} (hn : n%2=1) (k : ℕ) : tet n (k+1) ≡ n [MOD 4] := by
  have hsq : n^2 ≡ 1 [MOD 4] := by
    change n^2%4=1
    rw [Nat.pow_mod]; have h : n%4=1 ∨ n%4=3 := by omega
    rcases h with h | h <;> rw [h]
  have ht := tet_mod_odd hn k
  obtain ⟨v,hv⟩ : ∃ v, tet n k = 2*v+1 := ⟨tet n k/2,by omega⟩
  rw [tet,hv,pow_succ,pow_mul]
  simpa only [one_pow,one_mul] using (hsq.pow v).mul_right n

set_option maxHeartbeats 5000000 in
lemma tet_four_even {n : ℕ} (hn : 2 ≤ n) (he : n%2=0) (k : ℕ) : 4 ∣ tet n (k+2) := by
  have htwo : 2 ≤ tet n (k+1) := by have := tet_pos hn k; have := tet_lt hn k; omega
  obtain ⟨v,hv⟩ : 2∣n := Nat.dvd_of_mod_eq_zero he
  change 4 ∣ n^(tet n (k+1))
  exact dvd_trans (show 4 ∣ n^2 by exact ⟨v^2,by rw [hv]; ring⟩) (pow_dvd_pow n htwo)

set_option maxHeartbeats 5000000 in
lemma four_delta_odd {n : ℕ} (hn : 2 ≤ n) (ho : n%2=1) (k : ℕ) : 4 ∣ delta n (k+1) := by
  have h := (tet_four_odd ho (k+1)).trans (tet_four_odd ho k).symm
  exact (Nat.modEq_iff_dvd' (tet_lt hn (k+1)).le).mp h.symm

set_option maxHeartbeats 5000000 in
lemma four_delta_even {n : ℕ} (hn : 2 ≤ n) (he : n%2=0) (k : ℕ) : 4 ∣ delta n (k+2) :=
  Nat.dvd_sub (tet_four_even hn he (k+1)) (tet_four_even hn he k)

set_option maxHeartbeats 5000000 in
lemma scale {p n e s c j u : ℕ} (hn : 2 ≤ n) (k : ℕ) (hs : 2 ≤ s ∨ (p=5 ∧ 1 ≤ s))
    (hbase : n^e=1+p^s*c) (hd : delta n k=e*(p^j*u)) :
    ∃ w, delta n (k+1)=p^(s+j)*w ∧ w ≡ n^(tet n k)*(c*u) [MOD p] := by
  obtain ⟨w,hw,hw'⟩ := raise_many p s c j u hs
  rw [← hbase] at hw
  exact ⟨n^(tet n k)*w,by rw [delta_step hn,hd,pow_mul,hw]; simp; ring,hw'.mul_left _⟩
def s5 (n : ℕ) := padicValNat 5 (n^4-1)
def c5 (n : ℕ) := (n^4-1)/5^(s5 n)

set_option maxHeartbeats 5000000 in
lemma data5 {n : ℕ} (hn : 2 ≤ n) (hp : ¬5∣n) :
    0 < s5 n ∧ n^4=1+5^(s5 n)*c5 n ∧ ¬5∣c5 n := by
  have hgt : 1 < n^4 := one_lt_pow₀ (by omega) (by decide)
  have h5 : 5∣n^4-1 := by
    have hh : n^4%5=1 := by
      rw [Nat.pow_mod]; have h : n%5=1 ∨ n%5=2 ∨ n%5=3 ∨ n%5=4 := by omega
      rcases h with h | h | h | h <;> rw [h]
    omega
  obtain ⟨v,hv,hv'⟩ := split_val (p:=5) (show n^4-1≠0 by omega)
  have hc : c5 n=v := by
    unfold c5; rw [show n^4-1=5^(s5 n)*v from hv]; exact Nat.mul_div_cancel_left _ (by positivity)
  refine ⟨Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero (p:=5) (n:=n^4-1) (by omega)).mp h5),?_,by rwa [hc]⟩
  rw [hc]; change n^4=1+5^padicValNat 5 (n^4-1)*v; omega

set_option maxHeartbeats 5000000 in
lemma next5 {n : ℕ} (hn : 2 ≤ n) (hp : ¬5∣n) (k : ℕ) (he : 4∣delta n k) :
    val 5 n (k+1) = val 5 n k+s5 n ∧
    unit 5 n (k+1)*4 ≡ n^(tet n k)*c5 n*unit 5 n k [MOD 5] := by
  obtain ⟨hg,HB,hc⟩ := data5 hn hp
  obtain ⟨v,hv⟩ := he
  have hv0 : v≠0 := by have := dpos hn k; omega
  obtain ⟨u,hu,hu'⟩ := split_val (p:=5) hv0
  have hj : val 5 n k = padicValNat 5 v := by
    unfold val; rw [hv,padicValNat.mul (by decide) hv0,padicValNat.eq_zero_of_not_dvd (by decide : ¬5∣4),zero_add]
  have HU : unit 5 n k = 4*u := by
    unfold unit; rw [hj,hv]
    conv_lhs => lhs; rw [hu]
    rw [show 4*(5^(padicValNat 5 v)*u)=5^(padicValNat 5 v)*(4*u) by ring,Nat.mul_div_cancel_left _ (by positivity)]
  obtain ⟨w,hw,hw'⟩ := scale hn k (Or.inr ⟨rfl,hg⟩) HB (hv.trans (congrArg (4*·) hu))
  have hnu : ¬ 5 ∣ n^(tet n k)*(c5 n*u) := by
    intro h; rcases Nat.prime_five.dvd_mul.mp h with hh | hh
    · exact hp (Nat.prime_five.dvd_of_dvd_pow hh)
    · exact (Nat.prime_five.dvd_mul.mp hh).elim hc hu'
  have hwu : ¬ 5∣w := fun h => hnu ((hw'.dvd_iff (dvd_refl 5)).mp h)
  have hv' : val 5 n (k+1)=s5 n+padicValNat 5 v := val_of_mul (dpos hn _).ne' hw hwu
  have H : unit 5 n (k+1)=w := by unfold unit; rw [hv',hw,Nat.mul_div_cancel_left _ (by positivity)]
  refine ⟨by omega,?_⟩
  rw [H,HU]; convert hw'.mul_right 4 using 1; ring


set_option maxHeartbeats 5000000 in
lemma power_val {p s c m : ℕ} [Fact p.Prime] (hs : 2 ≤ s ∨ (p=5 ∧ 1 ≤ s)) (hc : ¬p∣c)
    (hm : m≠0) : padicValNat p ((1+p^s*c)^m-1) = s+padicValNat p m := by
  obtain ⟨u,hu,hu'⟩ := split_val (p:=p) hm
  obtain ⟨w,hw,hw'⟩ := raise_many p s c (padicValNat p m) u hs
  rw [← hu] at hw
  have hwu : ¬p∣w := fun h => ((Fact.out : p.Prime).dvd_mul.mp ((hw'.dvd_iff (dvd_refl p)).mp h)).elim hc hu'
  have H : (1+p^s*c)^m-1=p^(s+padicValNat p m)*w := by omega
  exact val_of_mul (by rw [H]; exact mul_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (fun hz => hwu (hz ▸ dvd_zero _))) H hwu

set_option maxHeartbeats 5000000 in
lemma valstep_unit {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n) (hp : ¬p∣n) (k : ℕ) :
    val p n (k+1) = padicValNat p (n^(delta n k)-1) := by
  have h : 1 < n^(delta n k) := one_lt_pow₀ (by omega) (dpos hn k).ne'
  unfold val; rw [delta_step hn,padicValNat.mul (pow_ne_zero _ (by omega)) (by omega),
    padicValNat.pow,padicValNat.eq_zero_of_not_dvd hp,mul_zero,zero_add]

set_option maxHeartbeats 5000000 in
lemma valstep_nonunit {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n) (hp : p∣n) (k : ℕ) :
    val p n (k+1)=tet n k*padicValNat p n := by
  have hs : 1 < n^(delta n k) := one_lt_pow₀ (by omega) (dpos hn k).ne'
  have hd := hp.trans (dvd_pow_self n (dpos hn k).ne')
  have H : ¬p∣n^(delta n k)-1 := by
    intro h; have := Nat.dvd_sub hd h
    rw [show n^delta n k-(n^delta n k-1)=1 by omega] at this
    exact (Fact.out : p.Prime).not_dvd_one this
  unfold val; rw [delta_step hn,padicValNat.mul (pow_ne_zero _ (by omega)) (by omega),padicValNat.pow,padicValNat.eq_zero_of_not_dvd H,add_zero]
def start2 (n : ℕ) := padicValNat 2 (n-1)
def s2 (n : ℕ) := padicValNat 2 (n^2-1)-1

set_option maxHeartbeats 5000000 in
lemma odd2 {n : ℕ} (hn : 2 ≤ n) (ho : n%2=1) :
    0 < start2 n ∧ 2 ≤ s2 n ∧ ∀ k, val 2 n k=start2 n+k*s2 n := by
  have hsq : 1 < n^2 := one_lt_pow₀ (by omega) (by decide)
  have h8 : 2^3 ∣ n^2-1 := by
    have h : n^2%8=1 := by
      rw [Nat.pow_mod]; have H : n%8=1 ∨ n%8=3 ∨ n%8=5 ∨ n%8=7 := by omega
      rcases H with H | H | H | H <;> rw [H]
    omega
  have hs := (padicValNat_dvd_iff_le (by omega : n^2-1≠0)).mp h8
  have hodd : ¬2∣n := by omega
  obtain ⟨c,hc,hc'⟩ := split_val (p:=2) (by omega : n^2-1≠0)
  have H : n^2=1+2^padicValNat 2 (n^2-1)*c := by omega
  refine ⟨Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero (p:=2) (by omega : n-1≠0)).mp (by omega)),by unfold s2; omega,?_⟩
  intro k; induction k with
  | zero => simp [val,delta_zero,start2]
  | succ k ih =>
    have hd : 2∣delta n k := by have := tet_mod_odd ho k; have := tet_mod_odd ho (k+1); unfold delta; omega
    obtain ⟨u,hu⟩ := hd
    have hune : u≠0 := by have := dpos hn k; omega
    have hval : val 2 n k=1+padicValNat 2 u := by unfold val; rw [hu,padicValNat.mul (by decide) hune,padicValNat.self (by decide)]
    rw [valstep_unit hn hodd,hu,pow_mul,H,power_val (Or.inl (by omega)) hc' hune, Nat.succ_mul]
    unfold s2 at *; omega

set_option maxHeartbeats 5000000 in
lemma init5_le {n : ℕ} (hn : 2 ≤ n) (hp : ¬5∣n) :
    val 5 n 1 ≤ s5 n + padicValNat 5 (n-1) := by
  obtain ⟨hs,hbase,hc⟩ := data5 hn hp
  rw [valstep_unit hn hp 0,delta_zero]
  have hh := power_val (Or.inr ⟨rfl,hs⟩) hc (m:=n-1) (by omega)
  rw [← hbase, ← pow_mul] at hh
  rw [← hh]
  apply (padicValNat_dvd_iff_le (p:=5) (by have := one_lt_pow₀ (a:=n) (n:=4*(n-1)) (by omega) (by omega); omega)).mp
  exact (pow_padicValNat_dvd (p:=5)).trans (Nat.pow_sub_one_dvd_pow_sub_one n (dvd_mul_left _ _))

set_option maxHeartbeats 5000000 in
lemma init5_one {n : ℕ} (hn : 2 ≤ n) (hp : 5∣n-1) :
    s5 n = padicValNat 5 (n-1) ∧ val 5 n 1=2*s5 n := by
  have hp' : ¬5∣n := by omega
  let d := padicValNat 5 (n-1)
  have hd : 0 < d := Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero (by omega : n-1≠0)).mp hp)
  obtain ⟨c,hc,hc'⟩ := split_val (p:=5) (by omega : n-1≠0)
  have he : n=1+5^d*c := by dsimp [d]; omega
  have H (k : ℕ) (hk : k≠0) : padicValNat 5 (n^k-1)=d+padicValNat 5 k := by
    conv_lhs => rw [he]; exact power_val (Or.inr ⟨rfl,hd⟩) hc' hk
  have hs : s5 n=d := by unfold s5; rw [H 4 (by decide),padicValNat.eq_zero_of_not_dvd (by decide : ¬5∣4),add_zero]
  rw [hs,valstep_unit hn hp' 0,delta_zero,H (n-1) (by omega)]; dsimp [d]; omega

noncomputable def tag (n k : ℕ) := delta n k / 10^(stableDigits n k)

set_option maxHeartbeats 5000000 in
lemma tag_data {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    delta n k=10^(stableDigits n k)*tag n k ∧ tag n k≠0 ∧
    val 2 n k=stableDigits n k+padicValNat 2 (tag n k) ∧
    val 5 n k=stableDigits n k+padicValNat 5 (tag n k) := by
  let d := stableDigits n k
  have h2 : 2^d∣delta n k := (padicValNat_dvd_iff_le (dpos hn k).ne').mpr (min_le_left ..)
  have h5 : 5^d∣delta n k := (padicValNat_dvd_iff_le (dpos hn k).ne').mpr (min_le_right ..)
  have hc : Nat.Coprime (2^d) (5^d) := ((show Nat.Coprime 2 5 by decide).pow_left _).pow_right _
  have H := hc.mul_dvd_of_dvd_of_dvd h2 h5
  rw [← mul_pow] at H
  have h : delta n k=10^d*tag n k := (Nat.mul_div_cancel' H).symm
  have ht : tag n k≠0 := by intro hz; rw [hz,mul_zero] at h; exact (dpos hn k).ne' h
  refine ⟨h,ht,?_,?_⟩
  · have hh : padicValNat 2 10=1 := val_of_mul (u:=5) (by decide) (by decide) (by decide)
    unfold val; conv_lhs => rw [h,padicValNat.mul (by positivity) ht,padicValNat.pow,hh,mul_one]
  · have hh : padicValNat 5 10=1 := val_of_mul (u:=2) (by decide) (by decide) (by decide)
    unfold val; conv_lhs => rw [h,padicValNat.mul (by positivity) ht,padicValNat.pow,hh,mul_one]

set_option maxHeartbeats 5000000 in
lemma pow4mod {n : ℕ} (hn : 2 ≤ n) (hp : ¬5∣n) {a b : ℕ} (hab : a ≡ b [MOD 4]) :
    n^a ≡ n^b [MOD 5] := by
  have hs := (data5 hn hp).1
  have H : n^4 ≡ 1 [MOD 5] := by
    have h := (data5 hn hp).2.1
    exact (Nat.modEq_iff_dvd' (by have := one_lt_pow₀ (a:=n) (n:=4) (by omega) (by decide); omega)).mpr
      (show 5∣n^4-1 by rw [h,Nat.add_sub_cancel_left]; exact dvd_mul_of_dvd_left (dvd_pow_self _ hs.ne') _) |>.symm
  have hh (a : ℕ) : n^a ≡ n^(a%4) [MOD 5] := by
    conv_lhs => rw [← Nat.mod_add_div a 4,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using (H.pow (a/4)).mul_left (n^(a%4))
  have he : a%4=b%4 := hab
  exact (hh a).trans (he ▸ (hh b).symm)

set_option maxHeartbeats 5000000 in
lemma double_tet {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 2*tet n k ≤ tet n (k+1) := by
  have H (m : ℕ) (hm : 0 < m) : 2*m ≤ n^m := by
    induction m with
    | zero => omega
    | succ m ih =>
      rw [pow_succ]; by_cases he : m=0
      · subst m; simpa using hn
      · have h := ih (by omega); have := Nat.mul_le_mul (show 2*m ≤ n^m from h) hn; omega
  exact H _ (tet_pos hn k)

set_option maxHeartbeats 5000000 in
lemma nonunit_double {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n) (hp : p∣n) (k : ℕ) (hk : 1 ≤ k) :
    2*val p n k ≤ val p n (k+1) := by
  obtain ⟨j,rfl⟩ : ∃j,k=j+1 := ⟨k-1,by omega⟩
  rw [valstep_nonunit hn hp,valstep_nonunit hn hp,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (double_tet hn j)

set_option maxHeartbeats 5000000 in
lemma fifth_bound {n : ℕ} (hn : 2 ≤ n) : n^4 < 5^n := by
  by_cases h:n=2
  · subst n; decide
  obtain ⟨j,rfl⟩ : ∃j,n=j+3 := ⟨n-3,by omega⟩
  clear hn h
  induction j with
  | zero => decide
  | succ j ih =>
    have he : j+1+3=(j+3)+1 := by omega
    rw [he,pow_succ 5]; have := Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 5)
    nlinarith [Nat.zero_le (j^2),Nat.zero_le (j^3),Nat.zero_le (j^4)]

set_option maxHeartbeats 5000000 in
lemma bound5 {n : ℕ} (hn : 2 ≤ n) : s5 n < n := by
  have hp := Nat.le_of_dvd (show 0 < n^4-1 by have := one_lt_pow₀ (a:=n) (n:=4) (by omega) (by decide); omega)
    (pow_padicValNat_dvd (p:=5) (n:=n^4-1))
  by_contra! hh
  have hl := Nat.pow_le_pow_right (by decide : 0 < 5) hh
  have := fifth_bound hn; unfold s5 at *; omega

set_option maxHeartbeats 5000000 in
lemma upper5 {n : ℕ} (hn : 2 ≤ n) (hp : ¬5∣n) (k : ℕ) : val 5 n (k+1) ≤ s5 n+val 5 n k := by
  obtain ⟨hs,hbase,hc⟩ := data5 hn hp
  have hh := power_val (Or.inr ⟨rfl,hs⟩) hc (m:=delta n k) (dpos hn k).ne'
  rw [← hbase,← pow_mul] at hh
  rw [valstep_unit hn hp]; change _ ≤ s5 n+padicValNat 5 (delta n k); rw [← hh]
  have hgt := one_lt_pow₀ (a:=n) (n:=4*delta n k) (by omega) (mul_ne_zero (by decide) (dpos hn _).ne')
  exact (padicValNat_dvd_iff_le (by omega : n^(4*delta n k)-1≠0)).mp
    ((pow_padicValNat_dvd (p:=5)).trans (Nat.pow_sub_one_dvd_pow_sub_one n (dvd_mul_left _ _)))

set_option maxHeartbeats 5000000 in
lemma even_initial {n : ℕ} (hn : 2 ≤ n) (he : n%2=0) (hp : ¬5∣n) :
    val 5 n 2 < n ∧ (val 5 n 1=0 ∨ val 5 n 2=3*s5 n) := by
  by_cases h : 5∣n-1
  · obtain ⟨hs,hv⟩ := init5_one hn h
    obtain ⟨c,hc,hc'⟩ := split_val (p:=5) (show n-1≠0 by omega)
    have heq : n=1+5^(s5 n)*c := by rw [hs]; omega
    have hv2 : val 5 n 2=3*s5 n := by
      rw [valstep_unit hn hp 1]
      conv_lhs => arg 2; lhs; lhs; rw [heq]
      rw [power_val (Or.inr ⟨rfl,(data5 hn hp).1⟩) hc' (dpos hn 1).ne']
      change s5 n+val 5 n 1=_; omega
    have H (s : ℕ) : 3*s < 5^s := by
      induction s with
      | zero => decide
      | succ s ih => rw [pow_succ]; omega
    have hle := Nat.le_of_dvd (show 0 < n-1 by omega) (pow_padicValNat_dvd (p:=5) (n:=n-1))
    exact ⟨by have := H (s5 n); rw [← hs] at hle; omega,Or.inr hv2⟩
  · have hres : ¬5∣n^(n-1)-1 := by
      have ht : 1 ≤ n^(n-1) := Nat.one_le_pow _ _ (by omega)
      have ha : n-1 ≡ 1 [MOD 4] ∨ n-1 ≡ 3 [MOD 4] := by unfold Nat.ModEq; omega
      have hh : n%5=2 ∨ n%5=3 ∨ n%5=4 := by omega
      intro hd
      have hpow := (Nat.modEq_iff_dvd' ht).mpr hd
      rcases ha with ha | ha
      · have H := hpow.trans (pow4mod hn hp ha); rw [pow_one] at H; exact h ((Nat.modEq_iff_dvd' (by omega)).mp H)
      · have H : 1%5=(n^3)%5 := hpow.trans (pow4mod hn hp ha)
        rw [Nat.pow_mod] at H
        rcases hh with hh | hh | hh <;> rw [hh] at H <;> norm_num at H
    have hv : val 5 n 1=0 := by rw [valstep_unit hn hp 0,delta_zero,padicValNat.eq_zero_of_not_dvd hres]
    have hbound : val 5 n 2 ≤ s5 n+val 5 n 1 := upper5 hn hp 1
    have := bound5 hn; exact ⟨by omega,Or.inl hv⟩

/-! ## 最早恒速高度与最短周期词的唯一性 -/

set_option maxHeartbeats 5000000 in
lemma first_of {a h v : ℕ} (st : Stable a h v)
    (bad : ∀ k, h=k+2 → S a (k+1) ≠ S a k + v) : FirstStable a h := by
  refine ⟨⟨v,st⟩,?_⟩
  intro i u hi
  by_contra! hlt
  have := hi.1
  have hu := hi.2 h (by omega)
  have hv := st.2 h (by omega)
  exact bad (h-2) (by omega) (by have := hi.2 (h-2) (by omega); omega)

set_option maxHeartbeats 5000000 in
lemma FirstStable.pos {a b} (h : FirstStable a b) : 1 ≤ b := by
  obtain ⟨v,hv⟩ := h.1
  exact hv.1

set_option maxHeartbeats 5000000 in
lemma FirstStable.unique {a b c} (h : FirstStable a b) (g : FirstStable a c) : b=c := by
  obtain ⟨v,hv⟩ := h.1
  obtain ⟨u,hu⟩ := g.1
  exact le_antisymm (h.2 c u hu) (g.2 b v hv)
abbrev Word := List ℕ
def readAt (w : Word) (j : ℕ) := w[j % w.length]?.getD 0
def Period (f : ℕ → ℕ) (p : ℕ) := ∀ j, f (j+p) = f j
def Spells (f : ℕ → ℕ) (w : Word) := 0 < w.length ∧ (∀ j, f j = readAt w j) ∧
  ∀ p, 0 < p → Period f p → w.length ≤ p
def APS (a : ℕ) (w : Word) := ∃ h, FirstStable a h ∧ Spells (fun j => phaseDigit a (h+j)) w
def E14 : List Word := [[2],[4],[6],[8],[2,8],[8,2],[4,6],[6,4],[4,2,6,8],
  [8,4,2,6],[6,8,4,2],[2,4,8,6],[6,2,4,8],[4,8,6,2]]
def W21 : List Word := E14 ++ [[2,6,8,4],[8,6,2,4],[5],[9],[1,9],[3,9,7,1],[7,9,3,1]]

set_option maxHeartbeats 5000000 in
lemma Spells.period {f w} (h : Spells f w) : Period f w.length := by
  intro j
  rw [h.2.1,h.2.1 j]; simp [readAt]

set_option maxHeartbeats 5000000 in
lemma APS.unique {a w u} (h : APS a w) (g : APS a u) : w=u := by
  obtain ⟨b,hb,h⟩ := h
  obtain ⟨c,hc,g⟩ := g
  obtain rfl := hb.unique hc
  have e := le_antisymm (h.2.2 _ g.1 g.period) (g.2.2 _ h.1 h.period)
  apply List.ext_getElem e
  intro i hi hj
  have eq := (h.2.1 i).symm.trans (g.2.1 i)
  simpa [readAt,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,hi,hj] using eq

def pack (f : ℕ → ℕ) : Word :=
  if f 0=f 2 ∧ f 1=f 3 then
    if f 0=f 1 then [f 0] else [f 0,f 1]
  else [f 0,f 1,f 2,f 3]
def code (w : Word) := w.foldl (fun x y => 10*x+y) 0
def Checked (f : ℕ → ℕ) (w : Word) : Prop :=
  0 < w.length ∧ w.length ∣ 4 ∧
  (∀ i : Fin 4, f i = readAt w i ∧ (0 < i.val → i.val < w.length → f i ≠ f 0)) ∧
  pack f = w ∧ compressDigits (f 0) (f 1) (f 2) (f 3) = code w
instance (f w) : Decidable (Checked f w) := by unfold Checked; infer_instance


set_option maxHeartbeats 5000000 in
lemma certify {a b f w} (hb : FirstStable a b) (hf : ∀ j, phaseDigit a (b+j)=f (j%4))
    (ok : Checked f w) : APS a w := by
  obtain ⟨hp,hd,hi,_⟩ := ok
  refine ⟨b,hb,hp,?_,?_⟩
  · intro j
    change phaseDigit a (b+j) = _
    rw [hf,(hi ⟨j%4,by omega⟩).1]
    simp [readAt,Nat.mod_mod_of_dvd j hd]
  · intro p hpos hper
    by_contra! hlt
    have := Nat.le_of_dvd (by decide : 0 < 4) hd
    apply (hi ⟨p,by omega⟩).2 hpos hlt
    have eq := hper 0
    simp only [zero_add,hf,Nat.mod_eq_of_lt (by omega : p<4)] at eq
    exact eq


set_option maxHeartbeats 5000000 in
theorem packed {a w} (hw : APS a w) (hm : w ∈ W21) {h} (hh : FirstStable a h) :
    let f := fun j => phaseDigit a (h+j)
    pack f = w ∧ compressDigits (f 0) (f 1) (f 2) (f 3) = code w := by
  obtain ⟨b,hb,hs⟩ := hw
  obtain rfl := hb.unique hh
  have hx : ∀ u ∈ W21, Checked (readAt u) u := by decide +kernel
  have e : (fun j => phaseDigit a (b+j)) = readAt w := funext hs.2.1
  change _ ∧ _
  simpa only [e,hs.2.1] using (show pack (readAt w) = w ∧ _ from (hx w hm).2.2.2)

/-! ## 5 进单位部分在模 5 下的递推与相移 -/

set_option maxHeartbeats 5000000 in
lemma jump {d s c : ℕ} (hg : 0<s) (hc : ¬5∣c) (hd : ¬5∣d) {n : ℕ} (hn : 2 ≤ n) (hp : ¬5∣n) (HB : n^d=1+5^s*c) (k : ℕ) (he : d∣delta n k) :
    val 5 n (k+1) = val 5 n k+s ∧
    unit 5 n (k+1)*d ≡ n^(tet n k)*c*unit 5 n k [MOD 5] := by
  obtain ⟨v,hv⟩ := he
  have hv0 : v≠0 := by intro h; rw [h,mul_zero] at hv; exact (dpos hn k).ne' hv
  obtain ⟨u,hu,hu'⟩ := split_val (p:=5) hv0
  have hj : val 5 n k = padicValNat 5 v := by
    unfold val; rw [hv,padicValNat.mul (by omega) hv0,padicValNat.eq_zero_of_not_dvd hd,zero_add]
  have HU : unit 5 n k = d*u := by
    unfold unit; rw [hj,hv]
    conv_lhs => lhs; rw [hu]
    rw [show d*(5^(padicValNat 5 v)*u)=5^(padicValNat 5 v)*(d*u) by ring,Nat.mul_div_cancel_left _ (by positivity)]
  obtain ⟨w,hw,hw'⟩ := scale hn k (Or.inr ⟨rfl,hg⟩) HB (hv.trans (congrArg (d*·) hu))
  have hnu : ¬ 5 ∣ n^(tet n k)*(c*u) := by
    intro h; rcases Nat.prime_five.dvd_mul.mp h with hh | hh
    · exact hp (Nat.prime_five.dvd_of_dvd_pow hh)
    · exact (Nat.prime_five.dvd_mul.mp hh).elim hc hu'
  have hwu : ¬ 5∣w := fun h => hnu ((hw'.dvd_iff (dvd_refl 5)).mp h)
  have hv' : val 5 n (k+1)=s+padicValNat 5 v := val_of_mul (dpos hn _).ne' hw hwu
  have H : unit 5 n (k+1)=w := by unfold unit; rw [hv',hw,Nat.mul_div_cancel_left _ (by positivity)]
  refine ⟨by omega,?_⟩
  rw [H,HU]; convert hw'.mul_right d using 1; ring


abbrev F := ZMod 5
def mu (d s c : ℕ) : F := c / ((2:F)^s*d)
def z (n k : ℕ) : F := -(unit 5 n k : F) / 2^val 5 n k
def digit (x : F) : ℕ := 6*x.val%10
def orbit (x m : F) (i : ℕ) : ℕ := digit (x*m^i)
def cycle (x m : F) : Word := pack (orbit x m)

set_option maxHeartbeats 5000000 in
lemma mu_ne {d s c : ℕ} (hc : ¬5∣c) (hd : ¬5∣d) : mu d s c ≠ 0 :=
  div_ne_zero ((ZMod.natCast_eq_zero_iff _ _).not.mpr hc)
    (mul_ne_zero (pow_ne_zero _ (by decide)) ((ZMod.natCast_eq_zero_iff _ _).not.mpr hd))

set_option maxHeartbeats 5000000 in
lemma z_ne {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : z n k ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr ((ZMod.natCast_eq_zero_iff _ _).not.mpr (unit_spec (p:=5) hn k).2))
    (pow_ne_zero _ (by decide))

set_option maxHeartbeats 5000000 in
lemma flow {n d s c : ℕ} (hn : 2 ≤ n) (hp : ¬5∣n) (hg : 0<s) (hc : ¬5∣c)
    (hd : ¬5∣d) (HB : n^d=1+5^s*c) (k : ℕ) (he : d∣delta n k) :
    val 5 n (k+1)=val 5 n k+s ∧ z n (k+1)=z n k * (tet n (k+1) * mu d s c) := by
  obtain ⟨hv,hu⟩ := jump hg hc hd hn hp HB k he
  have H := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hu
  push_cast at H
  have hd' : (d:F) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr hd
  refine ⟨hv,?_⟩
  unfold z mu
  rw [hv,pow_add,tet,Nat.cast_pow]
  field_simp [show (2:F) ≠ 0 by decide]
  linear_combination -H

/- The tag calculation adapts good5 from the same PR, with a signed residue. -/

set_option maxHeartbeats 5000000 in
lemma phase_z {n k : ℕ} (hn : 2 ≤ n) (hl : val 5 n k < val 2 n k) :
    phaseDigit n k = digit (z n k) := by
  obtain ⟨hu,ht,h2,h5⟩ := tag_data hn k
  have he : stableDigits n k=val 5 n k := min_eq_right hl.le
  have htwo : 2∣tag n k := dvd_of_one_le_padicValNat (by omega)
  have heq : unit 5 n k=2^(val 5 n k)*tag n k := by
    rw [he] at hu
    unfold unit
    conv_lhs => lhs; rw [hu]
    rw [show 10^(val 5 n k)*tag n k=5^(val 5 n k)*(2^(val 5 n k)*tag n k) by rw [← mul_assoc,← mul_pow]; norm_num,
        Nat.mul_div_cancel_left _ (by positivity)]
  have eq : z n k = -(tag n k : F) := by
    rw [z,heq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; field_simp [show (2:F) ≠ 0 by decide]
  rw [eq,digit]
  change (10-tag n k%10)%10=_
  have h : ∀ x : F, 6*(-x).val%10=(10-(6*x.val)%10)%10 := by decide +kernel
  rw [h,ZMod.val_natCast]; omega


set_option maxHeartbeats 5000000 in
lemma by_orbit {a b : ℕ} {m : F} (hn : 2 ≤ a) (hb : FirstStable a b)
    (hl : ∀ k, b ≤ k → val 5 a k < val 2 a k) (hm : m≠0)
    (hr : ∀ k, b ≤ k → z a (k+1)=z a k*m) :
    APS a (cycle (z a b) m) := by
  have tab : ∀ x m : F, x≠0 → m≠0 → Checked (orbit x m) (cycle x m) := by decide +kernel
  apply certify hb _ (tab _ _ (z_ne hn b) hm)
  intro j
  have hz : z a (b+j)=z a b*m^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.add_succ,hr _ (by omega),ih,pow_succ,mul_assoc]
  have h4 : ∀ y : F, y≠0 → y^4=1 := by decide +kernel
  have mp : m^j=m^(j%4) := by
    conv_lhs => rw [← Nat.mod_add_div j 4,pow_add,pow_mul,h4 _ hm,one_pow,mul_one]
  rw [phase_z hn (hl _ (by omega)),hz,mp]; rfl


set_option maxHeartbeats 5000000 in
lemma permitted : ∀ m r : F, m≠0 → r≠0 → (m^2 = -1 → r≠4) → cycle (m*r) m ∈ E14 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
lemma general : ∀ x m : F, x≠0 → m≠0 → cycle x m ∈ W21 := by decide +kernel

/-! ## 偶数底数的相移和起始高度 -/

set_option maxHeartbeats 5000000 in
lemma domination {n : ℕ} (hn : 2 ≤ n) (he : n%2=0) (hp : ¬5∣n) : ∀ k, 2 ≤ k → val 5 n k < val 2 n k := by
  have hd : 2∣n := Nat.dvd_of_mod_eq_zero he
  have hs := (data5 hn hp).1
  obtain ⟨hi,hcases⟩ := even_initial hn he hp
  have H : n ≤ val 2 n 2 := by
    rw [valstep_nonunit hn hd 1]; simp only [tet,pow_one]
    have hh : 1 ≤ padicValNat 2 n := Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero (by omega)).mp hd)
    simpa using Nat.mul_le_mul_left n hh
  have hfour (k : ℕ) (hk : 2 ≤ k) : 4∣delta n k := by
    obtain ⟨i,rfl⟩ : ∃i,k=i+2 := ⟨k-2,by omega⟩; exact four_delta_even hn he _
  have hstep (k : ℕ) (hk : 2 ≤ k) := (next5 hn hp k (hfour k hk)).1
  have HH (k : ℕ) (hk : 2 ≤ k) : n ≤ val 2 n k ∧ val 5 n k < val 2 n k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : 2 ≤ k
      · obtain ⟨h1,h2⟩ := ih h
        have := nonunit_double hn hd k (by omega); have := hstep k h; have := bound5 hn; omega
      · have heq : k=1 := by omega
        subst k; exact ⟨H,hi.trans_le H⟩
  exact fun k hk => (HH k hk).2

def ord (n : ℕ) := if n%5=1 then 1 else if n%5=4 then 2 else 4
def mid (n : ℕ) := (n%5)^(n%4)%5
def anchor (n s : ℕ) := if n%5=1 then (if 2^(2*s) ∣ n then 2 else 3)
  else if mid n=1 then 2 else 3
def ratio (n s : ℕ) (m : F) : F := if n%5=1 then -m^anchor n s
  else if mid n=1 then (n%5:ℕ)- (1:F) else 3
def prediction (n s c : ℕ) : Word :=
  let m := mu (ord n) s c
  cycle (m*ratio n s m) m


set_option maxHeartbeats 5000000 in
lemma modT {n} (hn : 2 ≤ n) (hp : ¬5∣n) (he : n%2=0) :
    tet n 2 % 5 = mid n ∧ ∀ k, 3 ≤ k → tet n k % 5 = 1 := by
  constructor
  · have e := pow4mod hn hp (Nat.mod_modEq n 4).symm
    simp only [tet,pow_one]
    exact Eq.trans (show n^n%5=n^(n%4)%5 from e) (Nat.pow_mod ..)
  · intro k hk
    obtain ⟨i,rfl⟩ : ∃ i,k=i+3 := ⟨k-3,by omega⟩
    exact pow4mod hn hp (Nat.modEq_zero_iff_dvd.mpr (tet_four_even hn he i))


set_option maxHeartbeats 5000000 in
lemma z_raw {n k} (hn : 2 ≤ n) (h : tet n k%5 ≠ tet n (k+1)%5) :
    val 5 n k=0 ∧ z n k=(tet n k:F)-tet n (k+1) := by
  have hd : ¬5∣delta n k := by unfold delta; have := tet_lt hn k; omega
  have hv : val 5 n k=0 := padicValNat.eq_zero_of_not_dvd hd
  refine ⟨hv,?_⟩
  rw [z,unit,hv,pow_zero,pow_zero,Nat.div_one,div_one,delta,Nat.cast_sub (tet_lt hn k).le]
  ring


set_option maxHeartbeats 5000000 in
lemma cast5 (t : ℕ) : (t:F)=((t%5:ℕ):F) :=
  (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.mod_modEq t 5).symm

set_option maxHeartbeats 5000000 in
lemma cast1 {t : ℕ} (ht : t%5=1) : (t:F)=1 := by rw [cast5 t,ht,Nat.cast_one]


set_option maxHeartbeats 5000000 in
lemma eData {n} (he : n%2=0) (hp : ¬5∣n) :
    ord n ∣ 4 ∧ ¬5∣ord n ∧ n^(ord n)%5=1 ∧
    (n%5≠1 → n%5≠mid n ∧ (mid n=1 → ord n∣n) ∧ (mid n≠1 → mid n=4)) := by
  rw [Nat.pow_mod]; unfold ord mid
  have h : n%5=1 ∨ n%5=2 ∨ n%5=3 ∨ n%5=4 := by omega
  have g : n%4=0 ∨ n%4=2 := by omega
  rcases h with h|h|h|h <;> rcases g with g|g <;> simp [h,g] <;> omega


set_option maxHeartbeats 5000000 in
lemma pre {n s c} (hn : 2 ≤ n) (he : n%2=0) (hp : ¬5∣n)
    (hs : 0<s) (hc : ¬5∣c) (hb : n^ord n=1+5^s*c) :
    let m := mu (ord n) s c
    let h := anchor n s
    FirstStable n h ∧ 2≤h ∧ z n h=m*ratio n s m ∧ ∀ k, h≤k → z n (k+1)=z n k*m := by
  obtain ⟨hd,h5,_,hx⟩ := eData he hp
  obtain ⟨ht2,ht3⟩ := modT hn hp he
  let m := mu (ord n) s c
  have H (k : ℕ) (hk : 2 ≤ k) :
      S n (k+1)=S n k+s ∧ z n (k+1)=z n k*m := by
    obtain ⟨i,rfl⟩ : ∃ i,k=i+2 := ⟨k-2,by omega⟩
    obtain ⟨v,u⟩ := flow hn hp hs hc h5 hb _ (hd.trans (four_delta_even hn he i))
    rw [cast1 (ht3 _ (by omega)),one_mul] at u
    have e (j) (hj : 2 ≤ j) : S n j=val 5 n j := by
      rw [S,if_neg (by omega),st_eq,min_eq_right (domination hn he hp j hj).le]
    exact ⟨by rw [e _ (by omega),e _ (by omega),v],u⟩
  have s2eq : S n 2=val 5 n 2 := min_eq_right (domination hn he hp 2 le_rfl).le
  have s1eq : S n 1=min (padicValNat 2 n) (val 5 n 1) := by
    change min (val 2 n (0+1)) (val 5 n 1) = _
    rw [valstep_nonunit hn (by omega : 2∣n)]; simp [tet]
  have first2 (eq : S n 2=S n 1+s) (bad : S n 1≠s) : FirstStable n 2 := by
    apply first_of (v:=s)
    · refine ⟨by decide,fun k hk => ?_⟩
      by_cases h : k=1
      · subst k; exact eq
      exact (H k (by omega)).1
    · intro k hk; obtain rfl : k=0 := by omega
      simpa [S] using bad
  have first3 (bad : S n 2≠S n 1+s) : FirstStable n 3 := by
    apply first_of (v:=s) ⟨by decide,fun k hk => (H k (by omega)).1⟩
    intro k hk; obtain rfl : k=1 := by omega
    exact bad
  have ht1 : tet n 1=n := by simp [tet]
  have z3 := (H 2 le_rfl).2
  have end2 := fun k hk => (H k hk).2
  have end3 := fun k (hk : 3≤k) => (H k (by omega)).2
  by_cases hx1 : n%5=1
  · have od : ord n=1 := by simp [ord,hx1]
    have hn1 : n=1+5^s*c := by simpa [od] using hb
    have h0 : delta n 0=5^s*c := by rw [delta_zero]; omega
    have v0 : val 5 n 0=s := val_of_mul (dpos hn 0).ne' h0 hc
    have u0 : z n 0 = -m := by
      unfold z unit
      rw [v0,h0,Nat.mul_div_cancel_left _ (by positivity)]
      simp [m,mu,od,neg_div]
    have ht : tet n 2%5=1 := by rw [ht2,mid,hx1,one_pow]; decide
    obtain ⟨v1,u1⟩ := flow hn hp hs hc h5 hb 0 (by rw [od]; simp)
    obtain ⟨v2,u2⟩ := flow hn hp hs hc h5 hb 1 (by rw [od]; simp)
    norm_num at v1 v2
    rw [cast1 (show tet n 1%5=1 by rw [ht1,hx1]),one_mul,u0] at u1
    rw [cast1 ht,one_mul,u1] at u2
    have hh : 2^(2*s)∣n ↔ 2*s≤padicValNat 2 n := padicValNat_dvd_iff_le (by omega)
    by_cases h : 2^(2*s)∣n
    · have := hh.mp h
      simp only [ratio,anchor,if_pos hx1,if_pos h]
      exact ⟨first2 (by omega) (by omega),by decide,by rw [u2]; dsimp [m]; ring,end2⟩
    · have := mt hh.mpr h
      simp only [ratio,anchor,if_pos hx1,if_neg h]
      exact ⟨first3 (by omega),by decide,by rw [z3,u2]; dsimp [m]; ring,end3⟩
  · obtain ⟨hne,hdn,hfour⟩ := hx hx1
    obtain ⟨v1,u1⟩ := z_raw hn (k:=1) (by rw [ht1,ht2]; exact hne)
    by_cases ht : mid n=1
    · have dv : ord n∣delta n 1 := Nat.dvd_sub (hd.trans (tet_four_even hn he 0)) (by rw [ht1]; exact hdn ht)
      obtain ⟨v2,u2⟩ := flow hn hp hs hc h5 hb 1 dv
      norm_num at v2
      rw [cast1 (ht2.trans ht),one_mul,u1,cast1 (ht2.trans ht),ht1,cast5 n] at u2
      simp only [ratio,anchor,if_neg hx1,if_pos ht]
      exact ⟨first2 (by omega) (by omega),by decide,by rw [u2,mul_comm],end2⟩
    · have t4 := ht2.trans (hfour ht)
      obtain ⟨v2,u2⟩ := z_raw hn (k:=2) (by rw [t4,ht3 _ le_rfl]; decide)
      rw [cast5 (tet n 2),t4,cast1 (ht3 _ le_rfl)] at u2
      simp only [ratio,anchor,if_neg hx1,if_neg ht]
      exact ⟨first3 (by omega),by decide,by rw [z3,u2]; dsimp [m]; ring,end3⟩


set_option maxHeartbeats 5000000 in
lemma even_formula {n s c} (hn : 2 ≤ n) (he : n%2=0) (hp : ¬5∣n)
    (hs : 0<s) (hc : ¬5∣c) (hb : n^ord n=1+5^s*c) :
    APS n (prediction n s c) ∧ prediction n s c ∈ E14 := by
  obtain ⟨hf,hh,hz,hr⟩ := pre hn he hp hs hc hb
  let m := mu (ord n) s c
  have hm : m≠0 := mu_ne hc (eData he hp).2.1
  have ha := by_orbit hn hf (fun k hk => domination hn he hp k (by omega)) hm hr
  rw [hz] at ha
  refine ⟨ha, permitted m _ hm ?_ ?_⟩
  · intro h
    exact z_ne hn _ (hz.trans (by rw [h,mul_zero]))
  intro h
  unfold ratio
  split
  · have h23 : anchor n s=2 ∨ anchor n s=3 := by unfold anchor; split_ifs <;> omega
    have t : ∀ x : F, x^2 = -1 → -x^2≠4 ∧ -x^3≠4 := by decide +kernel
    rcases h23 with e|e <;> rw [e]
    · exact (t m h).1
    · exact (t m h).2
  · split
    · have t : n%5=2 ∨ n%5=3 ∨ n%5=4 := by omega
      rcases t with t|t|t <;> rw [t] <;> decide
    · decide


set_option maxHeartbeats 5000000 in
lemma params {n} (hn : 2 ≤ n) (he : n%2=0) (hp : ¬5∣n) :
    ∃ s c, 0<s ∧ ¬5∣c ∧ n^ord n=1+5^s*c := by
  have h : 1 < n^ord n := one_lt_pow₀ (by omega) (by unfold ord; split_ifs <;> decide)
  obtain ⟨c,eq,hc⟩ := split_val (p:=5) (show n^ord n-1≠0 by omega)
  refine ⟨_,c,?_,hc,show n^ord n=1+5^padicValNat 5 (n^ord n-1)*c by omega⟩
  have ht := (eData he hp).2.2.1
  exact Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero (by omega : n^ord n-1≠0)).mp (by omega))


set_option maxHeartbeats 5000000 in
theorem even_all {n} (hn : Dom n) (he : Even n) : ∃ w, APS n w ∧ w ∈ E14 := by
  obtain ⟨ha,ht⟩ := hn
  have h := Nat.even_iff.mp he
  have hp : ¬5∣n := by omega
  obtain ⟨s,c,hs,hc,hb⟩ := params ha h hp
  exact ⟨_,even_formula ha h hp hs hc hb⟩

/-! ## 奇数底数的分类与较晚出现的周期词的底数下界 -/

def lateBound (w : Word) : ℕ :=
  if w=[9] then 101 else if w=[3,9,7,1] then 301 else
  if w=[7,9,3,1] then 701 else if w=[1,9] then 901 else 0
def good (n : ℕ) := ∃ w, APS n w ∧ w ∈ W21 ∧ lateBound w ≤ n
def bf (u j : ℕ) := (10-(u%10)^(2+j+1)%10)%10

set_option maxHeartbeats 5000000 in
lemma balanced {n s u : ℕ} (hs : 2 ≤ s) (hn : n=1+10^s*u) (hu2 : ¬ 2∣u) (hu5 : ¬ 5∣u) :
    APS n (pack (bf u)) ∧ pack (bf u) ∈ W21 ∧ lateBound (pack (bf u)) ≤ n := by
  have H (k : ℕ) := decimal_unit (k:=k) hs hn hu2 hu5
  have Hs (k : ℕ) : stableDigits n k = (k+1)*s := by
    obtain ⟨w,hw,hm⟩ := H k
    have hlen (p : ℕ) [Fact p.Prime] (hp : p=2 ∨ p=5) (hu : ¬ p∣u) : val p n k = (k+1)*s := by
      have hwp : ¬ p∣w := by
        have hd : p∣10 := by rcases hp with rfl | rfl <;> decide
        have hmod := hm.of_dvd hd
        exact fun h => hu ((Fact.out : p.Prime).dvd_of_dvd_pow ((hmod.dvd_iff (dvd_refl p)).mp h))
      have hwp0 : w ≠ 0 := by rintro rfl; simp at hwp
      have hp' : padicValNat p 10 = 1 := by
        rcases hp with rfl | rfl
        · exact val_of_mul (u:=5) (by decide) (by decide) (by decide)
        · exact val_of_mul (u:=2) (by decide) (by decide) (by decide)
      unfold val
      rw [hw,padicValNat.mul (by positivity) hwp0,padicValNat.pow,hp',padicValNat.eq_zero_of_not_dvd hwp]; simp
    rw [st_eq,hlen 2 (Or.inl rfl) hu2,hlen 5 (Or.inr rfl) hu5,min_self]
  have hb : FirstStable n 2 := by
    apply first_of (v:=s)
    · refine ⟨by decide,fun k hk => ?_⟩
      simp only [S,if_neg (by omega : k+1 ≠ 0),if_neg (by omega : k≠0),Hs,Nat.add_mul,one_mul]
    · intro k hk; obtain rfl : k=0 := by omega
      simp [S,Hs]; omega
  have dig (k : ℕ) : phaseDigit n k = (10-(u%10)^(k+1)%10)%10 := by
    obtain ⟨w,hw,hm⟩ := H k
    unfold phaseDigit; change (10 - (delta n k / 10 ^ stableDigits n k)%10)%10=_
    rw [Hs,hw,Nat.mul_div_cancel_left _ (by positivity)]
    exact congrArg (fun v => (10-v)%10) (hm.trans ((Nat.mod_modEq u 10).pow (k+1)).symm)
  have hr : u%10=1 ∨ u%10=3 ∨ u%10=7 ∨ u%10=9 := by omega
  have ok : Checked (bf u) (pack (bf u)) ∧ pack (bf u) ∈ W21 ∧ lateBound (pack (bf u)) ≤ 1+100*(u%10) := by
    have e : bf u = bf (u%10) := by funext j; simp [bf]
    rw [e]
    rcases hr with hr|hr|hr|hr <;> rw [hr] <;> decide +kernel
  have le : 100*(u%10) ≤ 10^s*u := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<10) hs) (Nat.mod_le ..)
  refine ⟨certify hb ?_ ok.1,ok.2.1,ok.2.2.trans (by omega)⟩
  intro j
  have eq : (u%10)^4 ≡ 1 [MOD 10] := by
    rcases hr with hr|hr|hr|hr <;> rw [hr] <;> decide
  rw [dig,bf]
  have h : (u%10)^(2+j+1) ≡ (u%10)^(2+j%4+1) [MOD 10] := by
    conv_lhs => rw [show 2+j+1=2+j%4+1+4*(j/4) by omega,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using (eq.pow (j/4)).mul_left ((u%10)^(2+j%4+1))
  exact congrArg (fun t => (10-t)%10) h


set_option maxHeartbeats 5000000 in
lemma good2 {n b : ℕ} (hn : 2 ≤ n) (hb : FirstStable n b) (h : ∀ k, b ≤ k → val 2 n k < val 5 n k) : APS n [5] := by
  have H (k : ℕ) (hk : b ≤ k) : phaseDigit n k=5 := by
    obtain ⟨_,ht,h2,h5⟩ := tag_data hn k
    have hh := h k hk
    have he : stableDigits n k=val 2 n k := min_eq_left hh.le
    have hnot : ¬2∣tag n k := fun hd => ((dvd_iff_padicValNat_ne_zero ht).mp hd) (by omega)
    have hdiv : 5∣tag n k := dvd_of_one_le_padicValNat (by omega)
    change (10-tag n k%10)%10=5; omega
  exact certify (f:=fun _ => 5) hb (fun j => H _ (by omega)) (by decide)


set_option maxHeartbeats 5000000 in
lemma good5 {n b : ℕ} (hn : 2 ≤ n) (hp : ¬5∣n) (hb : FirstStable n b)
    (hlt : ∀ k, b ≤ k → val 5 n k < val 2 n k)
    (hfour : ∀ k, b ≤ k → 4∣delta n k)
    (hconst : ∀ k, b ≤ k → n^(tet n k) ≡ n^(tet n b) [MOD 5]) :
    APS n (cycle (z n b) ((tet n (b+1):F)*mu 4 (s5 n) (c5 n))) ∧
    cycle (z n b) ((tet n (b+1):F)*mu 4 (s5 n) (c5 n)) ∈ W21 ∧
    lateBound (cycle (z n b) ((tet n (b+1):F)*mu 4 (s5 n) (c5 n))) ≤ n := by
  obtain ⟨hs,hb',hc⟩ := data5 hn hp
  have hm : (tet n (b+1):F)*mu 4 (s5 n) (c5 n) ≠ 0 := by
    apply mul_ne_zero _ (mu_ne hc (by decide))
    apply (ZMod.natCast_eq_zero_iff _ _).not.mpr
    exact fun h => hp (Nat.prime_five.dvd_of_dvd_pow h)
  refine ⟨by_orbit hn hb hlt hm ?_,general _ _ (z_ne hn b) hm,?_⟩
  case refine_2 =>
    have h : ∀ x m : F, lateBound (cycle x m)=0 := by decide +kernel
    rw [h]; omega
  intro k hk
  have H := (flow hn hp hs hc (by decide : ¬5∣4) hb' k (hfour k hk)).2
  have e : (tet n (k+1):F)=tet n (b+1) := (ZMod.natCast_eq_natCast_iff ..).mpr (hconst k hk)
  rwa [e] at H


set_option maxHeartbeats 5000000 in
lemma lock {n s L : ℕ} (_hs : 0 < s) (V : ℕ → ℕ)
    (hl : ∀ k, L ≤ k → V (k+1)=V k+s) (hev : ∃ T, ∀ k, T ≤ k → stableDigits n k = V k) :
    ∃ b, FirstStable n b ∧ (b=1 → stableDigits n 1=s) ∧
      ∀ k, 1 ≤ k → L ≤ k → b ≤ k+1 → stableDigits n k=V k := by
  classical
  obtain ⟨T,hT⟩ := hev
  let t := max T L + 2
  have hst : Stable n t s := by
    refine ⟨by dsimp [t]; omega,fun k hk => ?_⟩
    dsimp [t] at hk
    simp only [S,if_neg (by omega : k+1≠0),if_neg (by omega : k≠0),hT k (by omega),hT (k+1) (by omega),hl k (by omega)]
  have ex : ∃ b, Stable n b s := ⟨t,hst⟩
  let b := Nat.find ex
  have hb : Stable n b s := Nat.find_spec ex
  have hf : FirstStable n b := by
    refine ⟨⟨_,hb⟩,fun i u hu => ?_⟩
    have e : u=s := by
      have := hu.2 (b+i) (by omega)
      have := hb.2 (b+i) (by omega)
      omega
    subst u; exact Nat.find_min' ex hu
  refine ⟨b,hf,fun e => ?_,?_⟩
  · simpa [S] using hb.2 0 (by omega)
  intro k hk hL hbk
  have H (j : ℕ) : stableDigits n (k+j)+V k=V (k+j)+stableDigits n k := by
    induction j with
    | zero => simp [Nat.add_comm]
    | succ j ih =>
      have hy := hb.2 (k+j) (by omega)
      simp only [S,if_neg (by omega : k+j+1≠0),if_neg (by omega : k+j≠0)] at hy
      have hstep := hl (k+j) (by omega)
      simp only [Nat.add_assoc] at hstep ih hy ⊢
      omega
  have hh := H T
  rw [hT (k+T) (by omega)] at hh; omega

set_option maxHeartbeats 5000000 in
lemma linear_eq (V : ℕ → ℕ) (L s : ℕ) (h : ∀ k, L ≤ k → V (k+1)=V k+s) (k : ℕ) :
    V (L+k)=V L+k*s := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.add_succ,h _ (by omega),ih,Nat.succ_mul]; omega

set_option maxHeartbeats 5000000 in
lemma win_linear {n s t : ℕ} (V F : ℕ → ℕ)
    (hS : ∀ k, stableDigits n k=min (V k) (F k)) (hV : ∀ k, 1 ≤ k → V (k+1)=V k+s)
    (hF : ∀ k, 1 ≤ k → F (k+1)=F k+t) (hs : 0 < s) (ht : s < t ∨ (s=t ∧ V 1 < F 1))
    (hinit : s < max (V 1) (F 1)) :
    ∃ b, FirstStable n b ∧ ∀ k, b ≤ k → V k < F k := by
  have general (k : ℕ) (hk : 1 ≤ k) (ha : V 1+(k-1)*s < F 1+(k-1)*t) : V k < F k := by
    have hv := linear_eq V 1 s hV (k-1); have hf := linear_eq F 1 t hF (k-1)
    rw [show 1+(k-1)=k by omega] at hv hf; omega
  have ev : ∃ T, ∀ k, T ≤ k → stableDigits n k=V k := by
    refine ⟨V 1+2,fun k hk => ?_⟩
    rw [hS,min_eq_left]; exact (general k (by omega) (by
      rcases ht with ht | ⟨rfl,hle⟩
      · have hh := Nat.mul_le_mul_left (k-1) (show s+1 ≤ t by omega); rw [Nat.mul_add,Nat.mul_one] at hh; omega
      · omega)).le
  obtain ⟨b,hb,hbs,hl⟩ := lock hs V hV ev
  refine ⟨b,hb,?_⟩; intro k hk
  have hbpos := hb.pos
  rcases ht with hlt | ⟨rfl,hlt⟩
  · by_cases he : k=1
    · have : b=1 := by omega
      subst k; subst b; specialize hbs rfl; rw [hS] at hbs
      have := hl 1 le_rfl le_rfl (by omega); rw [hS] at this
      omega
    · have hh : 1 ≤ k-1 := by omega
      have h := hl (k-1) hh hh (by omega); rw [hS] at h
      have h1 := hF (k-1) hh; have h2 := hV (k-1) hh
      rw [show k-1+1=k by omega] at h1 h2; omega
  · exact general k (by omega) (by omega)


set_option maxHeartbeats 5000000 in
lemma odd_good {n : ℕ} (hn : 2 ≤ n) (ho : n%2=1) (hp : ¬5∣n) : good n := by
  obtain ⟨h0,h2,hf2⟩ := odd2 hn ho
  have h5 := (data5 hn hp).1
  have h2' (k : ℕ) (_ : 1 ≤ k) : val 2 n (k+1)=val 2 n k+s2 n := by rw [hf2,hf2,Nat.add_mul,one_mul]; omega
  have hd4 (k : ℕ) (hk : 1 ≤ k) : 4∣delta n k := by obtain ⟨j,rfl⟩ : ∃ j,k=j+1 := ⟨k-1,by omega⟩; exact four_delta_odd hn ho j
  have h5' (k : ℕ) (hk : 1 ≤ k) := (next5 hn hp k (hd4 k hk)).1
  have hz : val 2 n 1 = start2 n + s2 n := by simpa using hf2 1
  by_cases hlt : s2 n < s5 n ∨ (s2 n=s5 n ∧ val 2 n 1 < val 5 n 1)
  · obtain ⟨b,hb,hmin⟩ := win_linear (val 2 n) (val 5 n) (st_eq n) h2' h5' (by omega) hlt (by omega)
    exact ⟨_,good2 hn hb hmin,by decide,Nat.zero_le _⟩
  by_cases hgt : s5 n < s2 n ∨ (s5 n=s2 n ∧ val 5 n 1 < val 2 n 1)
  · obtain ⟨b,hb,hmin⟩ := win_linear (val 5 n) (val 2 n) (fun k => (st_eq n k).trans (min_comm ..))
      h5' h2' h5 hgt (by omega)
    have hb1 := hb.pos
    refine ⟨_,good5 hn hp hb hmin (fun k hk => hd4 k (by omega)) ?_⟩
    intro k hk; apply pow4mod hn hp
    have H (j : ℕ) (hj : 1 ≤ j) : tet n j ≡ n [MOD 4] := by
      obtain ⟨i,rfl⟩ : ∃ i,j=i+1 := ⟨j-1,by omega⟩; exact tet_four_odd ho i
    exact (H k (by omega)).trans (H b hb1).symm
  have hs : s2 n=s5 n := by omega
  have ha : val 2 n 1=val 5 n 1 := by omega
  have hdiv : 5∣n-1 := by
    by_contra h
    have HH := init5_le hn hp
    rw [padicValNat.eq_zero_of_not_dvd h,add_zero] at HH; omega
  obtain ⟨hv,hw⟩ := init5_one hn hdiv
  have hss : start2 n=s5 n := by omega
  obtain ⟨u,hu,hv2,hv5⟩ := tag_data hn 0
  have h02 : val 2 n 0=s5 n := by simpa [hf2] using hss
  have h05 : val 5 n 0=s5 n := by simpa only [val,delta_zero] using hv.symm
  have hst : stableDigits n 0=s5 n := by rw [st_eq,h02,h05,min_self]
  rw [hst,delta_zero] at u
  refine ⟨_,balanced (u:=tag n 0) (s:=s5 n) (by omega) (by omega) ?_ ?_⟩
  · exact fun h => ((dvd_iff_padicValNat_ne_zero hu).mp h) (by omega)
  · exact fun h => ((dvd_iff_padicValNat_ne_zero hu).mp h) (by omega)

set_option maxHeartbeats 5000000 in
lemma five_good {n : ℕ} (hn : 2 ≤ n) (ho : n%2=1) (hp : 5∣n) : APS n [5] := by
  obtain ⟨ha,hs,hV⟩ := odd2 hn ho
  have hpos : 0 < val 5 n 1 := by
    rw [valstep_nonunit hn hp 0]; simp only [tet,one_mul]
    exact Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero (by omega)).mp hp)
  have hinc := nonunit_double hn hp
  have H (k : ℕ) (hk : 1 ≤ k) : k ≤ val 5 n k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h:k=0
      · subst k; exact hpos
      · have := hinc k (by omega); have := ih (by omega); omega
  let j := s2 n+2
  have H' (l : ℕ) : val 5 n j+l*(s2 n+1) ≤ val 5 n (j+l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      have hh : s2 n+1 ≤ val 5 n (j+l) := (show s2 n+1 ≤ j+l by dsimp [j]; omega).trans (H _ (by dsimp [j]; omega))
      have := hinc (j+l) (by dsimp [j]; omega)
      change val 5 n j+(l+1)*(s2 n+1) ≤ val 5 n (j+l+1)
      rw [Nat.succ_mul]; omega
  have step (k : ℕ) (_ : 1 ≤ k) : val 2 n (k+1)=val 2 n k+s2 n := by simp only [hV,Nat.add_mul,one_mul]; omega
  have ev : ∃ T, ∀ k, T ≤ k → stableDigits n k=val 2 n k := by
    refine ⟨j+val 2 n j,?_⟩; intro k hk
    obtain ⟨l,rfl⟩ : ∃ l,k=j+l := ⟨k-j,by omega⟩
    have hh := H' l; rw [Nat.mul_add,Nat.mul_one] at hh
    have hj := hV (j+l); rw [Nat.add_mul] at hj
    have hJ := hV j; rw [st_eq,min_eq_left]; omega
  obtain ⟨b,hb,hsp,hlock⟩ := lock (by omega : 0 < s2 n) _ step ev
  have hb1 := hb.pos
  have hb2 : 2 ≤ b := by
    by_contra! hh
    have heqb : b=1 := by omega
    subst b
    have h := hlock 1 le_rfl le_rfl (by decide); specialize hsp rfl; rw [h,hV] at hsp; omega
  apply good2 hn hb; intro k hk
  obtain ⟨l,rfl⟩ : ∃ l,k=l+1 := ⟨k-1,by omega⟩
  have h := hlock l (by omega) (by omega) hk
  rw [st_eq] at h
  have hf := hinc l (by omega)
  have hs' := step l (by omega)
  have hlt : s2 n < val 2 n l := by rw [hV]; have := Nat.mul_le_mul_right (s2 n) (by omega : 1 ≤ l); omega
  omega



set_option maxHeartbeats 5000000 in
theorem all_base {n} (hn : Dom n) : good n := by
  obtain ⟨ha,ht⟩ := hn
  by_cases he : Even n
  · obtain ⟨w,hw,h⟩ := even_all ⟨ha,ht⟩ he
    have hz : ∀ u ∈ E14, lateBound u=0 := by decide
    exact ⟨w,hw,List.mem_append_left _ h,by rw [hz w h]; omega⟩
  rw [Nat.even_iff] at he
  by_cases hp : 5∣n
  · exact ⟨_,five_good ha (by omega) hp,by decide,Nat.zero_le _⟩
  exact odd_good ha (by omega) hp

/-! ## 奇数底数的起点计算 -/

set_option maxHeartbeats 5000000 in
lemma oddTail {n s c t u : ℕ} (hn : 2 ≤ n) (ho : n%2=1) (hp : ¬5∣n)
    (hs : 0<s) (hc : ¬5∣c) (hb : n^4=1+5^s*c)
    (ht : start2 n=t) (hu : s2 n=u) (hle : s≤u) (hv : val 5 n 1<t+u) :
    let b := if val 5 n 1≠s then 2 else 1
    let m := (tet n 2:F)*mu 4 s c
    APS n (cycle (z n 1*m^(b-1)) m) := by
  obtain ⟨htp,_,h2⟩ := odd2 hn ho
  have H (k) (hk : 1≤k) :
      val 5 n (k+1)=val 5 n k+s ∧ z n (k+1)=z n k*((tet n 2:F)*mu 4 s c) := by
    obtain ⟨j,rfl⟩ : ∃ j,k=j+1 := ⟨k-1,by omega⟩
    have e : (tet n (j+1+1):F)=(tet n 2:F) := by
      apply (ZMod.natCast_eq_natCast_iff ..).mpr
      exact pow4mod hn hp ((tet_four_odd ho j).trans (show tet n 1 ≡ n [MOD 4] by simp [tet,Nat.ModEq]).symm)
    have h := flow hn hp hs hc (by decide : ¬5∣4) hb (j+1) (four_delta_odd hn ho j)
    rwa [e] at h
  have hl (k) (hk : 1≤k) : val 5 n k < val 2 n k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : k=0
      · subst k; rw [h2,zero_add,one_mul]; omega
      have := ih (by omega)
      have := (H k (by omega)).1
      rw [h2] at *
      rw [Nat.succ_mul]; omega
  have es (k) (hk : 1≤k) : S n k=val 5 n k := by
    rw [S,if_neg (by omega),st_eq,min_eq_right (hl k hk).le]
  have st (k) (hk : 1≤k) : S n (k+1)=S n k+s := by rw [es _ (by omega),es k hk,(H k hk).1]
  have hm : (tet n 2:F)*mu 4 s c ≠ 0 := by
    apply mul_ne_zero _ (mu_ne hc (by decide))
    apply (ZMod.natCast_eq_zero_iff _ _).not.mpr
    exact fun h => hp (Nat.prime_five.dvd_of_dvd_pow h)
  by_cases h : val 5 n 1≠s
  · have hf : FirstStable n 2 := by
      apply first_of (v:=s) ⟨by decide,fun k hk => st k (by omega)⟩
      intro k hk; obtain rfl : k=0 := by omega
      rw [show 0+1=1 by rfl,es _ le_rfl]; simpa [S] using h
    have A := by_orbit hn hf (fun k hk => hl k (by omega)) hm (fun k hk => (H k (by omega)).2)
    simp only [if_pos h,show 2-1=1 by rfl,pow_one]
    rw [← (H 1 le_rfl).2]; exact A
  · have hf : FirstStable n 1 := by
      apply first_of (v:=s) _ (by intros; omega)
      refine ⟨le_rfl,fun k hk => ?_⟩
      by_cases h0 : k=0
      · subst k; rw [show 0+1=1 by rfl,es _ le_rfl,not_not.mp h]; simp [S]
      exact st k (by omega)
    simp only [if_neg h,Nat.sub_self,pow_zero,mul_one]
    exact by_orbit hn hf hl hm (fun k hk => (H k hk).2)


/-! ## 通过赋值公式逐项验证小于 89 的底数 -/

def initial : List Word := [[],[],[8],[4,6],[6,2,4,8],[5],[4,2,6,8],[2,6,8,4],[6,8,4,2],[2],[],[4],[4,6],[6,2,4,8],[8],[5],[6,4],[4],[2,8],[4,8,6,2],[],[2,4,8,6],[6,2,4,8],[2,4,8,6],[8],[5],[4,6],[2,6,8,4],[4,8,6,2],[6,8,4,2],[],[8,4,2,6],[8,4,2,6],[2,8],[2,8],[5],[4],[2,6,8,4],[2,8],[8,2],[],[6,4],[4,2,6,8],[4,6],[4,2,6,8],[5],[4,8,6,2],[4],[2],[6,8,4,2],[],[5],[6],[8],[6,2,4,8],[5],[8,4,2,6],[2,6,8,4],[4,2,6,8],[2],[],[4],[2,8],[8,4,2,6],[8],[5],[4,6],[6,4],[6,8,4,2],[4,8,6,2],[],[2,4,8,6],[2,4,8,6],[4,2,6,8],[4,2,6,8],[5],[4,8,6,2],[8,6,2,4],[6,2,4,8],[6,8,4,2],[],[8,4,2,6],[6,2,4,8],[6],[2,8],[5],[4],[8,6,2,4],[8,2]]
def entry (a : ℕ) := initial[a]?.getD []
def firstBase : Word → ℕ
  | [8] => 2
  | [4,6] => 3
  | [6,2,4,8] => 4
  | [5] => 5
  | [4,2,6,8] => 6
  | [2,6,8,4] => 7
  | [6,8,4,2] => 8
  | [2] => 9
  | [4] => 11
  | [6,4] => 16
  | [2,8] => 18
  | [4,8,6,2] => 19
  | [2,4,8,6] => 21
  | [8,4,2,6] => 31
  | [8,2] => 39
  | [6] => 52
  | [8,6,2,4] => 77
  | [9] => 101
  | [3,9,7,1] => 301
  | [7,9,3,1] => 701
  | [1,9] => 901
  | _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma evenAt (n s c : ℕ) (h : 2≤n ∧ n%2=0 ∧ ¬5∣n ∧ 0<s ∧ ¬5∣c ∧
    n^ord n=1+5^s*c ∧ prediction n s c=entry n) : APS n (entry n) := by
  obtain ⟨hn,he,hp,hs,hc,hb,e⟩ := h
  rw [← e]; exact (even_formula hn he hp hs hc hb).1

/- 用整除性和商的非整除性验证三处赋值，避免直接归约大整数上的赋值函数。 -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma oddAt (n s c t u v : ℕ) (h : 2≤n ∧ n%2=1 ∧ ¬5∣n ∧ 0<s ∧ ¬5∣c ∧
    n^4=1+5^s*c ∧
    n-1=2^t*((n-1)/2^t) ∧ ¬2∣((n-1)/2^t) ∧
    n^2-1=2^(u+1)*((n^2-1)/2^(u+1)) ∧ ¬2∣((n^2-1)/2^(u+1)) ∧
    delta n 1=5^v*(delta n 1/5^v) ∧ ¬5∣(delta n 1/5^v) ∧ s≤u ∧ v<t+u ∧
    (let b := if v≠s then 2 else 1
     let m := ((tet n 2 % 5 : ℕ) : F)*mu 4 s c
     let z₁ := -((delta n 1/5^v % 5 : ℕ) : F) / 2^v
     cycle (z₁*m^(b-1)) m=entry n)) : APS n (entry n) := by
  obtain ⟨hn,ho,hp,hs,hc,hb,ht,ht',hu,hu',hv,hv',hl,hlt,e⟩ := h
  have et : start2 n = t := val_of_mul (by omega : n-1≠0) ht ht'
  have eu : s2 n = u := by
    have hsq : 1 < n^2 := one_lt_pow₀ (by omega) (by decide)
    rw [s2,val_of_mul (by omega : n^2-1≠0) hu hu',Nat.add_sub_cancel]
  have ev : val 5 n 1 = v := val_of_mul (dpos hn 1).ne' hv hv'
  have ans := oddTail hn ho hp hs hc hb et eu hl (by omega)
  unfold z unit at ans
  simp only [ev,cast5 (tet n 2),cast5 (delta n 1 / 5^v)] at ans
  rw [← e]
  exact ans

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma fiftyOne : APS 51 [5] := by
  have hn : 2≤51 := by decide
  have ho : 51%2=1 := by decide
  have hp : ¬5∣51 := by decide
  have h2 := (odd2 hn ho).2.2
  have h2s : s2 51=2 := by
    rw [s2, val_of_mul (p:=2) (k:=3) (u:=325) (by decide : 51^2-1≠0) (by decide) (by decide)]
  have h5s : s5 51=2 := val_of_mul (p:=5) (x:=51^4-1) (k:=2) (u:=270608) (by decide) (by decide) (by decide)
  have h2i : start2 51=1 := val_of_mul (p:=2) (x:=51-1) (k:=1) (u:=25) (by decide) (by decide) (by decide)
  have h5i := (init5_one hn (by decide)).2
  have step5 (k : ℕ) (hk : 1≤k) : val 5 51 (k+1)=val 5 51 k+2 := by
    obtain ⟨i,rfl⟩ : ∃ i,k=i+1 := ⟨k-1,by omega⟩
    rw [(next5 hn hp _ (four_delta_odd hn ho i)).1,h5s]
  obtain ⟨b,hb,h⟩ := win_linear (n:=51) (s:=2) (t:=2) (val 2 51) (val 5 51) (st_eq 51)
    (by intro k _; rw [h2,h2,h2s,Nat.succ_mul]; omega) step5 (by decide)
    (by rw [h2,h2s,h2i,h5i,h5s]; decide) (by rw [h2,h2s,h2i,h5i,h5s]; decide)
  exact good2 hn hb h


set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem initial_correct (n : ℕ) (hn : Dom n) (hlt : n<89) : APS n (entry n) := by
  have h := List.mem_range.mpr hlt
  rw [show List.range 89=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88] by decide] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exfalso; unfold Dom at hn; omega
  · exfalso; unfold Dom at hn; omega
  · exact evenAt 2 1 3 (by decide +kernel)
  · exact oddAt 3 1 16 1 2 0 (by decide +kernel)
  · exact evenAt 4 1 3 (by decide +kernel)
  · exact five_good (by decide) (by decide) (by decide)
  · exact evenAt 6 1 1 (by decide +kernel)
  · exact oddAt 7 2 96 1 3 0 (by decide +kernel)
  · exact evenAt 8 1 819 (by decide +kernel)
  · exact oddAt 9 1 1312 3 3 1 (by decide +kernel)
  · exfalso; unfold Dom at hn; omega
  · exact oddAt 11 1 2928 1 2 2 (by decide +kernel)
  · exact evenAt 12 1 4147 (by decide +kernel)
  · exact oddAt 13 1 5712 2 2 1 (by decide +kernel)
  · exact evenAt 14 1 39 (by decide +kernel)
  · exact five_good (by decide) (by decide) (by decide)
  · exact evenAt 16 1 3 (by decide +kernel)
  · exact oddAt 17 1 16704 4 4 1 (by decide +kernel)
  · exact evenAt 18 2 4199 (by decide +kernel)
  · exact oddAt 19 1 26064 1 2 1 (by decide +kernel)
  · exfalso; unfold Dom at hn; omega
  · exact oddAt 21 1 38896 2 2 2 (by decide +kernel)
  · exact evenAt 22 1 46851 (by decide +kernel)
  · exact oddAt 23 1 55968 1 3 0 (by decide +kernel)
  · exact evenAt 24 2 23 (by decide +kernel)
  · exact five_good (by decide) (by decide) (by decide)
  · exact evenAt 26 2 1 (by decide +kernel)
  · exact oddAt 27 1 106288 1 2 0 (by decide +kernel)
  · exact evenAt 28 1 122931 (by decide +kernel)
  · exact oddAt 29 1 141456 2 2 1 (by decide +kernel)
  · exfalso; unfold Dom at hn; omega
  · exact oddAt 31 1 184704 1 5 2 (by decide +kernel)
  · exact evenAt 32 2 41943 (by decide +kernel)
  · exact oddAt 33 1 237184 5 5 1 (by decide +kernel)
  · exact evenAt 34 1 231 (by decide +kernel)
  · exact five_good (by decide) (by decide) (by decide)
  · exact evenAt 36 1 7 (by decide +kernel)
  · exact oddAt 37 1 374832 2 2 1 (by decide +kernel)
  · exact evenAt 38 1 417027 (by decide +kernel)
  · exact oddAt 39 1 462688 1 3 1 (by decide +kernel)
  · exfalso; unfold Dom at hn; omega
  · exact oddAt 41 1 565152 3 3 2 (by decide +kernel)
  · exact evenAt 42 1 622339 (by decide +kernel)
  · exact oddAt 43 2 136752 1 2 0 (by decide +kernel)
  · exact evenAt 44 1 387 (by decide +kernel)
  · exact five_good (by decide) (by decide) (by decide)
  · exact evenAt 46 1 9 (by decide +kernel)
  · exact oddAt 47 1 975936 1 4 0 (by decide +kernel)
  · exact evenAt 48 1 1061683 (by decide +kernel)
  · exact oddAt 49 2 230592 4 4 2 (by decide +kernel)
  · exfalso; unfold Dom at hn; omega
  · exact fiftyOne
  · exact evenAt 52 1 1462323 (by decide +kernel)
  · exact oddAt 53 1 1578096 2 2 1 (by decide +kernel)
  · exact evenAt 54 1 583 (by decide +kernel)
  · exact five_good (by decide) (by decide) (by decide)
  · exact evenAt 56 1 11 (by decide +kernel)
  · exact oddAt 57 3 84448 3 3 3 (by decide +kernel)
  · exact evenAt 58 1 2263299 (by decide +kernel)
  · exact oddAt 59 1 2423472 1 2 1 (by decide +kernel)
  · exfalso; unfold Dom at hn; omega
  · exact oddAt 61 1 2769168 2 2 2 (by decide +kernel)
  · exact evenAt 62 1 2955267 (by decide +kernel)
  · exact oddAt 63 1 3150592 1 6 0 (by decide +kernel)
  · exact evenAt 64 1 819 (by decide +kernel)
  · exact five_good (by decide) (by decide) (by decide)
  · exact evenAt 66 1 13 (by decide +kernel)
  · exact oddAt 67 1 4030224 1 2 0 (by decide +kernel)
  · exact evenAt 68 3 171051 (by decide +kernel)
  · exact oddAt 69 1 4533424 2 2 1 (by decide +kernel)
  · exfalso; unfold Dom at hn; omega
  · exact oddAt 71 1 5082336 1 3 2 (by decide +kernel)
  · exact evenAt 72 1 5374771 (by decide +kernel)
  · exact oddAt 73 1 5679648 3 3 1 (by decide +kernel)
  · exact evenAt 74 2 219 (by decide +kernel)
  · exact five_good (by decide) (by decide) (by decide)
  · exact evenAt 76 2 3 (by decide +kernel)
  · exact oddAt 77 1 7030608 2 2 1 (by decide +kernel)
  · exact evenAt 78 1 7403011 (by decide +kernel)
  · exact oddAt 79 1 7790016 1 4 1 (by decide +kernel)
  · exfalso; unfold Dom at hn; omega
  · exact oddAt 81 1 8609344 4 4 2 (by decide +kernel)
  · exact evenAt 82 2 1808487 (by decide +kernel)
  · exact oddAt 83 1 9491664 1 2 0 (by decide +kernel)
  · exact evenAt 84 1 1411 (by decide +kernel)
  · exact five_good (by decide) (by decide) (by decide)
  · exact evenAt 86 1 17 (by decide +kernel)
  · exact oddAt 87 1 11457952 1 3 0 (by decide +kernel)
  · exact evenAt 88 1 11993907 (by decide +kernel)

/-! ## 结合小底数验证与全局下界确定首次出现位置 -/

def rows : List (ℕ × Word) := [(2,[8]),(3,[4,6]),(4,[6,2,4,8]),(5,[5]),(6,[4,2,6,8]),(7,[2,6,8,4]),(8,[6,8,4,2]),(9,[2]),(11,[4]),(16,[6,4]),(18,[2,8]),(19,[4,8,6,2]),(21,[2,4,8,6]),(31,[8,4,2,6]),(39,[8,2]),(52,[6]),(77,[8,6,2,4]),(101,[9]),(301,[3,9,7,1]),(701,[7,9,3,1]),(901,[1,9])]
def FirstAt (P : ℕ → Prop) (n : ℕ) (w : Word) :=
  Dom n ∧ P n ∧ APS n w ∧ ∀ a, Dom a → P a → APS a w → n ≤ a

def Ordered (P : ℕ → Prop) (ws : List Word) (xs : List (ℕ × Word)) :=
  (xs.map Prod.fst).Pairwise (· < ·) ∧ (xs.map Prod.snd).Nodup ∧
  (∀ w, w ∈ ws ↔ w ∈ xs.map Prod.snd) ∧
  ∀ r ∈ xs, FirstAt P r.1 r.2

def Early (n : ℕ) (w : Word) := 2≤n ∧ ¬10∣n ∧
  ((n<89 ∧ entry n=w) ∨ (n=101 ∧ w=[9]) ∨ (n=301 ∧ w=[3,9,7,1]) ∨
    (n=701 ∧ w=[7,9,3,1]) ∨ (n=901 ∧ w=[1,9]))
instance (n w) : Decidable (Early n w) := by unfold Early; infer_instance


set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma hit {n w} (h : Early n w) : Dom n ∧ APS n w := by
  obtain ⟨hl,ht,h⟩ := h
  refine ⟨⟨hl,ht⟩,?_⟩
  rcases h with ⟨h,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact initial_correct n ⟨hl,ht⟩ h
  · exact (balanced (s:=2) (u:=1) (by decide) (by decide) (by decide) (by decide)).1
  · exact (balanced (s:=2) (u:=3) (by decide) (by decide) (by decide) (by decide)).1
  · exact (balanced (s:=2) (u:=7) (by decide) (by decide) (by decide) (by decide)).1
  · exact (balanced (s:=2) (u:=9) (by decide) (by decide) (by decide) (by decide)).1


set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma ordered_by (P : ℕ → Prop) (ws : List Word) (xs : List (ℕ × Word)) (rank : Word → ℕ)
    (sorting : (xs.map Prod.fst).Pairwise (· < ·) ∧ (xs.map Prod.snd).Nodup)
    (sets : (∀ w ∈ ws, w ∈ xs.map Prod.snd) ∧ (∀ w ∈ xs.map Prod.snd, w ∈ ws))
    (ok : ∀ r ∈ xs, Early r.1 r.2 ∧ P r.1 ∧ rank r.2=r.1 ∧ (r.1<89 ∨ r.1≤lateBound r.2))
    (bound : ∀ a : Fin 89, P a → rank (entry a) ≤ a.val) : Ordered P ws xs := by
  refine ⟨sorting.1,sorting.2,fun w => ⟨sets.1 w,sets.2 w⟩,?_⟩
  intro r hr
  obtain ⟨h,hp,he,hb⟩ := ok r hr
  obtain ⟨hd,ha⟩ := hit h
  refine ⟨hd,hp,ha,?_⟩
  intro a d p hw
  by_cases hx : a<89
  · have e := (initial_correct a d hx).unique hw
    have H := bound ⟨a,hx⟩ p
    change rank (entry a) ≤ a at H
    rwa [e,he] at H
  obtain ⟨u,hu,_,g⟩ := all_base d
  rw [hu.unique hw] at g
  omega


set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem order_all : Ordered (fun _ => True) W21 rows := by
  apply ordered_by _ _ _ firstBase <;> decide +kernel

/-! ## 从周期词转为 A376842 中实际出现的正整数 -/

lemma occurs_of_word {n w} (hd : Dom n) (ha : APS n w) (hw : w ∈ W21) :
    Occurs n (code w) := by
  obtain ⟨b,hb,hs⟩ := ha
  exact ⟨hd,b,hb,(packed ⟨b,hb,hs⟩ hw hb).2⟩

lemma word_of_occurs {n x} (h : Occurs n x) :
    ∃ w ∈ W21, APS n w ∧ code w = x := by
  obtain ⟨hd,b,hb,hx⟩ := h
  obtain ⟨w,ha,hw,_⟩ := all_base hd
  exact ⟨w,hw,ha,(packed ha hw hb).2.symm.trans hx⟩

set_option maxHeartbeats 5000000 in
lemma code_injective : ∀ u ∈ W21, ∀ v ∈ W21, code u = code v → u = v := by
  decide +kernel

def toHit (r : ℕ × Word) : ℕ × ℕ := (r.1, code r.2)

lemma first_hit {r} (hr : r ∈ rows) : FirstOccurrence r.1 (code r.2) := by
  obtain ⟨hd,_,ha,hmin⟩ := order_all.2.2.2 r hr
  have hw : r.2 ∈ W21 := (order_all.2.2.1 _).mpr (List.mem_map_of_mem hr)
  refine ⟨occurs_of_word hd ha hw, ?_⟩
  intro m hm
  obtain ⟨v,hv,hav,eq⟩ := word_of_occurs hm
  rw [code_injective v hv r.2 hw eq] at hav
  exact hmin m hm.1 trivial hav

lemma hits_eq : (rows.map toHit).map Prod.snd = terms := by decide +kernel

lemma range_exact (x : ℕ) : x ∈ terms ↔ ∃ n, Occurs n x := by
  rw [← hits_eq, List.map_map]
  constructor
  · intro hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact ⟨r.1,(first_hit hr).1⟩
  · rintro ⟨n,hn⟩
    obtain ⟨w,hw,_,rfl⟩ := word_of_occurs hn
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ((order_all.2.2.1 w).mp hw)
    exact List.mem_map.mpr ⟨r,hr,rfl⟩

end OMA.S_oeis_a378419_c2

open OMA.S_oeis_a378419_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a378419_c2.main := by
  refine ⟨?_, range_exact, by decide, by decide, by decide, rows.map toHit, hits_eq, ?_, ?_⟩
  · intro n hd
    obtain ⟨w,ha,hw,_⟩ := all_base hd
    exact ⟨_,occurs_of_word hd ha hw⟩
  · rw [List.map_map]
    exact order_all.1
  · intro r hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact first_hit hp
