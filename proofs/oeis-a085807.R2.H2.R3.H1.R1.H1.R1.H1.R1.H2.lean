import OMAReductions.R_oeis_a085807_R2_H2_R3_H1_R1_H1_R1_H1_R1
/-!
For A085807, the finite comparisons in #426370, building on #425958.
By qtyan0721 with OpenAI Codex (GPT-6). Statement by @Dugongue.
The parent by @ckpxgfnksd-max supplies the precise subset test.
Use a first order product rule at each subset, then encode all distance
derivatives as digits of an integer. A bound on the signed coefficients
makes decoding unique even before using their nonnegativity.
-/
namespace PackedRyser85
open Finset


def B : Nat := 340282366920938463463374607431768211456
-- The first field of a row word is its distance sum (< 256).
-- The remaining field records the sum of the monomials B^d.
def part (d : Nat) := d+256*B^d
def col (i j : Nat) := part ((i-j)+(j-i))
-- Multiply the pair (value, first derivative) by a new row.
def pushR (u v : Nat) (h : Nat × Nat) : Nat × Nat :=
  (h.1*u,h.2*u+h.1*v)
def rows (s : Nat → Nat) : Nat → Nat × Nat
  | 0 => (1,0)
  | i+1 => pushR (s i%256) (s i/256) (rows s i)
def leaf (n : Nat) (s : Nat → Nat) : Nat := (rows s n).1+B*(rows s n).2
-- Each column contributes the difference "include minus omit".
def alt (n : Nat) : Nat → (Nat → Nat) → Int
  | 0,s => (leaf n s : Int)
  | j+1,s => alt n j (fun i => s i + col i j) - alt n j s
def out (n : Nat) := alt n n (fun _ => 0)

variable {n : ℕ}

def frontSet (n k : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < k

lemma alt_spec (n k : ℕ) (h : k ≤ n) (s : ℕ → ℕ) :
    alt n k s = ∑ t ∈ (frontSet n k).powerset, (-1 : ℤ)^(k-t.card) *
      (leaf n (fun i => s i + ∑ j ∈ t, col i j.val) : ℤ) := by
  induction k generalizing s with
  | zero => simp [frontSet,alt]
  | succ k ih =>
    let u : Fin n := ⟨k,h⟩
    have hu : u ∉ frontSet n k := by simp [frontSet,u]
    have E : frontSet n (k+1) = insert u (frontSet n k) := by
      ext j
      simp only [frontSet,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
      change j.val < k+1 ↔ j.val = k ∨ j.val < k
      omega
    have r : (frontSet n k).card = k := by
      have e : frontSet n k = Iio u := by ext j;simp [frontSet,u,Fin.lt_def]
      rw [e,Fin.card_Iio]
    rw [alt,E,sum_powerset_insert hu,ih (by omega),ih (by omega),sub_eq_neg_add,←sum_neg_distrib]
    congr 1
    · apply sum_congr rfl
      intro t ht
      have le : t.card ≤ k := r ▸ card_le_card (mem_powerset.mp ht)
      rw [show k+1-t.card = k-t.card+1 by omega,pow_succ]
      ring
    · apply sum_congr rfl
      intro t ht
      have ht' := notMem_mono (mem_powerset.mp ht) hu
      simp only [card_insert_of_notMem ht',sum_insert ht', Nat.succ_sub_succ_eq_sub,←add_assoc]
      rfl

theorem out_spec (n : ℕ) :
    out n = ∑ t ∈ (univ : Finset (Fin n)).powerset, (-1 : ℤ)^(n-t.card) *
      (leaf n (fun i => ∑ j ∈ t, col i j.val) : ℤ) := by
  have h : frontSet n n = univ := by ext i;simp [frontSet]
  simp only [out,alt_spec n n le_rfl,h,zero_add]

theorem rows_spec (s : ℕ → ℕ) (k : ℕ) :
    (rows s k).1 = (∏ j : Fin k, s j%256) ∧
    (rows s k).2 = ∑ i : Fin k, ∏ j : Fin k, if j = i then s j/256 else s j%256 := by
  induction k with
  | zero => simp [rows]
  | succ k ih =>
    rw [rows,pushR,Fin.prod_univ_castSucc,Fin.sum_univ_castSucc]
    simp only [ih.1,ih.2,Fin.val_castSucc,Fin.val_last,Fin.prod_univ_castSucc,
      Fin.castSucc_inj,Ne.symm (Fin.castSucc_ne_last _),Fin.castSucc_ne_last,if_false,if_true,sum_mul]
    simp


def D (i j : Fin n) := Int.natAbs ((i.val:ℤ) - j.val)
def plain (n : ℕ) (i j : Fin n) := (D i j:ℤ)
def flagged (d : ℕ) (i k j : Fin n) : ℤ :=
  if k=i then (if D i j=d then 1 else 0) else D k j
def term (t : Finset (Fin n)) (A : Fin n → Fin n → ℤ) := ∏ i, ∑ j ∈ t, A i j
def total (A : Fin n → Fin n → ℤ) :=
  ∑ t ∈ (univ : Finset (Fin n)).powerset, (-1:ℤ)^(n-t.card)*term t A
def deriv (n d : ℕ) := ∑ i : Fin n, total (flagged d i)
def pack (n : ℕ) (x : ℕ → ℤ) := ∑ d ∈ range n, x d * (B:ℤ)^d

lemma dist_lt (i j : Fin n) : D i j < n := by unfold D;omega

def word (t : Finset (Fin n)) (i : ℕ) := ∑ j ∈ t, col i j.val

lemma readWord (hn : n < 14) (t : Finset (Fin n)) (i : Fin n) :
    word t i % 256 = ∑ j ∈ t, D i j ∧
    word t i / 256 = ∑ j ∈ t, B^D i j := by
  have u : (∑ j ∈ t, D i j) ≤ ∑ _j ∈ t, 13 :=
    sum_le_sum fun j _ => by have := dist_lt i j; omega
  have size : t.card ≤ 13 := by simpa using (card_le_univ t).trans (by simp; omega : Fintype.card (Fin n) ≤ 13)
  have small : (∑ j ∈ t, D i j) < 256 := by
    simp only [sum_const,smul_eq_mul] at u
    omega
  have e : word t i = (∑ j ∈ t, D i j)+256*∑ j ∈ t,B^D i j := by
    rw [word,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    have h : (i.val-j.val)+(j.val-i.val) = D i j := by unfold D; omega
    rw [col,h,part]
  rw [e,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide),
    Nat.mod_eq_of_lt small,Nat.div_eq_of_lt small,zero_add]
  exact ⟨rfl,rfl⟩

-- In the differentiated row we can interchange the monomial sum
-- and the column sum. All other rows retain their original values.
lemma product_mark (t : Finset (Fin n)) (i : Fin n) :
    (∏ k : Fin n, if k=i then (∑ j ∈ t, (B:ℤ)^D k j) else ∑ j ∈ t, plain n k j) =
    ∑ d ∈ range n, term t (flagged d i)*(B:ℤ)^d := by
  let p := ∏ k ∈ univ.erase i, ∑ j ∈ t, plain n k j
  have e (a : Fin n → ℤ) (h : ∀ k, k ≠ i → a k = ∑ j ∈ t,plain n k j) :
      (∏ k, a k) = a i * p := by
    rw [←mul_prod_erase _ a (mem_univ i)]
    congr 1
    exact prod_congr rfl fun k hk => h k (mem_erase.mp hk).1
  have m (d : ℕ) : term t (flagged d i) =
      (∑ j ∈ t, if D i j=d then (1:ℤ) else 0)*p := by
    unfold term
    rw [e _ (fun k hk => by simp [flagged,hk,plain])]
    simp [flagged]
  rw [e _ (fun k hk => if_neg hk),if_pos rfl]
  simp_rw [m]
  simp only [sum_mul]
  rw [sum_comm (s:=range n)]
  refine sum_congr rfl fun j _ => ?_
  simp only [ite_mul,zero_mul,one_mul,sum_ite_eq,mem_range,if_pos (dist_lt i j)]
  ring

lemma leaf_spec (hn : n < 14) (t : Finset (Fin n)) :
    (leaf n (word t):ℤ) = term t (plain n) +
      (B:ℤ)*(∑ d ∈ range n, (∑ i : Fin n, term t (flagged d i))*(B:ℤ)^d) := by
  have p (k : Fin n) : ((word t k % 256 : ℕ):ℤ) = ∑ j ∈ t, plain n k j := by
    rw [(readWord hn t k).1]
    simp [plain]
  have q (k : Fin n) : ((word t k / 256 : ℕ):ℤ) = ∑ j ∈ t,(B:ℤ)^D k j := by
    rw [(readWord hn t k).2]
    simp
  rw [leaf,(rows_spec _ _).1,(rows_spec _ _).2]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_prod,Nat.cast_sum,apply_ite (Nat.cast : ℕ → ℤ),
    p,q,product_mark,sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin n))) (t := range n)]
  rfl

-- The low digit is the Ryser permanent. The successive digits
-- are the signed first derivatives in the distance directions.
theorem evaluation (hn : n < 14) : out n = total (plain n)+(B:ℤ)*pack n (deriv n) := by
  rw [out_spec]
  change (∑ t ∈ (univ : Finset (Fin n)).powerset, (-1:ℤ)^(n-t.card)*(leaf n (word t):ℤ)) = _
  simp_rw [leaf_spec hn]
  unfold pack deriv total
  simp only [mul_add,mul_sum,sum_mul,sum_add_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  refine sum_congr rfl fun t _ => ?_
  ring


-- Even the absolute sum of the signed subset terms fits well within a digit.
def cap : ℤ := 2^120

lemma sumBound {ι : Type} (s : Finset ι) (x : ι → ℤ) {m : ℤ}
    (h : ∀ i, |x i| ≤ m) : |∑ i ∈ s,x i| ≤ s.card*m := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (s:=s) (fun i _ => h i))

lemma totalBound (hn : n < 14) (A : Fin n → Fin n → ℤ)
    (h : ∀ i j, |A i j| ≤ 13) : |total A| ≤ (2:ℤ)^13 * 169^13 := by
  have y : n ≤ 13 := by omega
  have row (t : Finset (Fin n)) (i : Fin n) : |∑ j ∈ t, A i j| ≤ 169 := by
    have hw : (t.card:ℤ) ≤ 13 := by
      exact_mod_cast (show t.card ≤ 13 by simpa using (card_le_univ t).trans (by simpa using y : Fintype.card (Fin n) ≤ 13))
    exact (sumBound t _ (h i)).trans (by linarith only [hw])
  have one (t : Finset (Fin n)) : |(-1:ℤ)^(n-t.card)*term t A| ≤ (169:ℤ)^13 := by
    simp only [term,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_prod]
    refine (prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => row t i)).trans ?_
    rw [prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_right₀ (by norm_num) y
  unfold total
  refine (sumBound _ _ one).trans ?_
  rw [card_powerset,card_univ,Fintype.card_fin]
  push_cast
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) y) (by norm_num)

lemma plainBound (hn : n < 14) : |total (plain n)| ≤ cap := by
  refine (totalBound hn _ ?_).trans (by norm_num [cap])
  intro i j
  simp only [plain,Nat.abs_cast]
  exact_mod_cast (show D i j ≤ 13 by have := dist_lt i j;omega)

lemma derivBound (hn : n < 14) (d : ℕ) : |deriv n d| ≤ cap := by
  have each (i : Fin n) : |total (flagged d i)| ≤ (2:ℤ)^13 * 169^13 := by
    apply totalBound hn
    intro k j
    by_cases hk : k=i
    · by_cases hd : D i j = d <;> norm_num [flagged,hk,hd]
    simp only [flagged,if_neg hk,Nat.abs_cast]
    exact_mod_cast (show D k j ≤ 13 by have := dist_lt k j;omega)
  unfold deriv
  refine (sumBound univ _ each).trans ?_
  rw [card_univ,Fintype.card_fin]
  have y : (n:ℤ) ≤ 13 := by exact_mod_cast (show n≤13 by omega)
  norm_num [cap]
  linarith only [y]

-- Two candidate low digits differ by a multiple of B, but their
-- absolute difference is smaller than B. Remove them and cancel B.
lemma splitCode {a b x y : ℤ} (ha : |a| ≤ cap) (hb : |b| ≤ cap)
    (h : a + (B:ℤ)*x = b + (B:ℤ)*y) : a=b ∧ x=y := by
  have dv : (B:ℤ) ∣ a-b := ⟨y-x,by linarith only [h]⟩
  have w : |a-b| < (B:ℤ) := by
    have le := abs_sub_le a 0 b
    simp only [sub_zero,zero_sub,abs_neg] at le
    have m : cap+cap < (B:ℤ) := by norm_num [cap,B]
    linarith only [le,ha,hb,m]
  have u : (a-b).natAbs < B := by
    have q : ((a-b).natAbs:ℤ) < (B:ℤ) := by rw [Int.natCast_natAbs];exact w
    exact_mod_cast q
  have same := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (by simpa using u))
  rw [same] at h
  exact ⟨same,mul_left_cancel₀ (by norm_num [B] : (B:ℤ) ≠ 0) (add_left_cancel h)⟩

lemma unroll (k : ℕ) (g : ℕ → ℤ) :
    pack (k+1) g = g 0 + (B:ℤ)*pack k (fun i => g (i+1)) := by
  unfold pack
  rw [sum_range_succ',pow_zero,mul_one,add_comm,mul_sum]
  congr 1
  exact sum_congr rfl (fun i _ => by rw [pow_succ];ring)

theorem recover {k : ℕ} {g h : ℕ → ℤ}
    (bg : ∀ d, d<k → |g d| ≤ cap) (bh : ∀ d, d<k → |h d| ≤ cap)
    (e : pack k g = pack k h) : ∀ d, d < k → g d = h d := by
  induction k generalizing g h with
  | zero => intro d hd;omega
  | succ k ih =>
    rw [unroll,unroll] at e
    obtain ⟨l,u⟩ := splitCode (bg 0 (by omega)) (bh 0 (by omega)) e
    rintro (_|d) hd
    · exact l
    exact ih (g:=fun i => g (i+1)) (h:=fun i => h (i+1))
      (fun i hi => bg _ (by omega)) (fun i hi => bh _ (by omega)) u d (by omega)


-- The table is just a proposed witness. All its entries, the inequalities
-- and every packed evaluation are checked by kernel reduction.
def ps : ℕ → ℤ
  | 7 => 1335008
  | 8 => 69599744
  | 9 => 4577345152
  | 10 => 374491314176
  | 11 => 37154032517376
  | 12 => 4402467119882240
  | 13 => 613680867638476800
  | _ => 0

def digits : ℕ → List ℤ
  | 7 => [592144, 1153600, 1039352, 814784, 494576, 236480, 84616]
  | 8 => [26762752, 53022272, 49077760, 41273920, 29864192, 17462848, 8695296, 3265088]
  | 9 => [1609638624, 3166378368, 2964532864, 2588969472, 2043116320, 1390542592, 821217408, 423317632, 164755968]
  | 10 => [119485079040, 235724679936, 223149902592, 200215432832, 167009841664, 125831299840, 83828125184, 50349571712, 26687200512, 10681459456]
  | 11 => [10918170448768, 21521526077952, 20517953859200, 18749139123712, 16212792157184, 13021140929024, 9513226711040, 6336166956544, 3874300347904, 2100843278848, 859811199488]
  | 12 => [1195910235150336, 2359166772290048, 2262579643650048, 2096221524085248, 1859629112139776, 1560069647370240, 1218423177793536, 878346048436224, 589074195783680, 366151631829504, 202320906915840, 84329217602048]
  | 13 => [155159947507265792, 306145013906170880, 294938882527694848, 276105990441492480, 249567948978628608, 215914255355993088, 176777909998338048, 135586102770973696, 97489408811077632, 66000770347005952, 41626992557453312, 23367261310532608, 9888772777564160]
  | _ => []

def gs (n d : ℕ) := (digits n).getD d 0

def Check (n : ℕ) : Prop :=
  |ps n| ≤ cap ∧
  (∀ i : Fin n, |gs n i| ≤ cap) ∧
  ∀ i : Fin n, 1 ≤ i.val → i.val+1 < n →
    2*(n:ℤ)^2*gs n (i.val+1) + 3*ps n < 2*(n:ℤ)^2*gs n i.val

def Code (n : ℕ) : Prop :=
  out n = ps n + (B:ℤ)*pack n (gs n)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem computed7 : Code 7 := by
  unfold Code
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem computed8 : Code 8 := by
  unfold Code
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem computed9 : Code 9 := by
  unfold Code
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem computed10 : Code 10 := by
  unfold Code
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem computed11 : Code 11 := by
  unfold Code
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem computed12 : Code 12 := by
  unfold Code
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem computed13 : Code 13 := by
  unfold Code
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
theorem tests (n : ℕ) (lo : 6 < n) (hi : n < 14) :
    Code n ∧ Check n := by
  have cases : n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨computed7, by unfold Check; decide +kernel⟩
  · exact ⟨computed8, by unfold Check; decide +kernel⟩
  · exact ⟨computed9, by unfold Check; decide +kernel⟩
  · exact ⟨computed10, by unfold Check; decide +kernel⟩
  · exact ⟨computed11, by unfold Check; decide +kernel⟩
  · exact ⟨computed12, by unfold Check; decide +kernel⟩
  · exact ⟨computed13, by unfold Check; decide +kernel⟩

theorem decoded (hn : n < 14) (code : Code n) (ck : Check n) :
    total (plain n) = ps n ∧ ∀ d, d<n → deriv n d = gs n d := by
  have e := (evaluation hn).symm.trans code
  obtain ⟨h,l⟩ := splitCode (plainBound hn) ck.1 e
  exact ⟨h,recover (fun d _ => derivBound hn d) (fun d hd => ck.2.1 ⟨d,hd⟩) l⟩

theorem finalComparison (lo : 6<n) (hi : n<14) (d : ℕ) (hd : 1≤d) (u : d+1<n) :
    2*(n:ℤ)^2*deriv n (d+1) + 3*total (plain n) < 2*(n:ℤ)^2*deriv n d := by
  obtain ⟨code,ck⟩ := tests n lo hi
  obtain ⟨p,g⟩ := decoded hi code ck
  rw [p, g _ u, g d (by omega)]
  exact ck.2.2 ⟨d,by omega⟩ hd u

end PackedRyser85

theorem OMA.solution : OMA.R_oeis_a085807_R2_H2_R3_H1_R1_H1_R1_H1_R1.H2 := by
  intro n lo hi D R M G P d hd u
  exact PackedRyser85.finalComparison lo hi d hd u
