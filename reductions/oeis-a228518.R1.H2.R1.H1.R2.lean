import OMAReductions.R_oeis_a228518_R1_H2_R1
import Mathlib

-- Reduction oeis-a228518.R1.H2.R1.H1.R2 of step oeis-a228518.R1.H2.R1.H1
-- Credit: @kumagi

/-!
Prime-free intervals at scales r and t are incompatible if they have
a common dilation r*u^2 = t*v^2 ≤ 4n and all intervals are hit.
The dilation forces two squares into a window containing at most one.
Distinct prime bases would make a dilation too large. For a single
prime base the higher Fermi-Dirac term is at least the square of the lower.

The finite lemma covers s ≤ 200 without assuming any initial hits.
The theorem prescribed constructs unbounded examples with a gap at a
specified scale on each square family. The remaining general criterion
is H2. See OEIS A228518, A050376 and the parent reduction in #112260.
-/

namespace OMA.R_oeis_a228518_R1_H2_R1_H1_R2

/-- Two compatible scales cannot both rely on higher powers. -/
def H1 : Prop :=
  ∀ n r t u v : ℕ, 1 < r → r < t → 0 < v →
    r*u^2 = t*v^2 → t*v^2 ≤ 4*n →
    ∀ p q i j : ℕ, p.Prime → q.Prime →
      r*n < p^(2^(i+1)) → p^(2^(i+1)) < r*(n+1) →
      t*n < q^(2^(j+1)) → q^(2^(j+1)) < t*(n+1) → False

/-- Open gap criterion. After the small range this asks only about
ordinary primes and squares, with three ways to certify a gap. -/
def H2 : Prop := ∀ a ∈ ({2, 3, 4} : Finset ℕ), ∀ s n : ℕ, 200 < s →
    a*n+1 = s^2 → 0 < n → n ∉ ({1, 2, 3, 4, 5, 6, 9, 12, 14, 24, 56} : Finset ℕ) → n%3 ≠ 1 →
    (∃ p k : ℕ, p.Prime ∧ 2*n+1 = p ^ (2 ^ k)) →
    ((∃ p k : ℕ, p.Prime ∧ 3*n+1 = p ^ (2 ^ k)) ∨ (∃ p k : ℕ, p.Prime ∧ 3*n+2 = p ^ (2 ^ k))) →
    ((∃ p k : ℕ, p.Prime ∧ 4*n+1 = p ^ (2 ^ k)) ∨ (∃ p k : ℕ, p.Prime ∧ 4*n+3 = p ^ (2 ^ k))) →
    let free (r : ℕ) := ∀ q : ℕ, r*n < q → q < r*(n+1) → ¬ q.Prime
    ∃ r : ℕ, 1 < r ∧ free r ∧
      ((∀ x : ℕ, ¬ (r*n < x^2 ∧ x^2 < r*(n+1))) ∨
       (∃ u : ℕ, 0 < u ∧ r = a*u^2 ∧ r ≤ 4*n ∧ ¬ u ∣ s) ∨
       (∃ t u v : ℕ, r < t ∧ 0 < v ∧ r*u^2 = t*v^2 ∧ t*v^2 ≤ 4*n ∧ free t))

lemma square_space {n L x y : ℕ} (hb : L ≤ 4*n)
    (lo : L*n < x^2) (hi : y^2 < L*(n+1)) : y ≤ x := by
  by_contra! h
  have aux : L ≤ 2*x := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    nlinarith [Nat.mul_le_mul_left L hb]
  nlinarith [Nat.pow_le_pow_left (show x+1 ≤ y from h) 2]

lemma dilate {n r t u v x y : ℕ} (hu : 0 < u) (hv : 0 < v)
    (e : r*u^2 = t*v^2) (b : t*v^2 ≤ 4*n)
    (xl : r*n < x^2) (xh : x^2 < r*(n+1))
    (yl : t*n < y^2) (yh : y^2 < t*(n+1)) :
    x^2*u^2 = y^2*v^2 := by
  have hx : t*v^2*n < (x*u)^2 ∧ (x*u)^2 < t*v^2*(n+1) := by
    rw [← e, mul_pow, mul_right_comm r _ n, mul_right_comm r _ (n+1)]
    exact ⟨Nat.mul_lt_mul_of_pos_right xl (by positivity),
      Nat.mul_lt_mul_of_pos_right xh (by positivity)⟩
  have hy : t*v^2*n < (y*v)^2 ∧ (y*v)^2 < t*v^2*(n+1) := by
    rw [mul_pow, mul_right_comm t _ n, mul_right_comm t _ (n+1)]
    exact ⟨Nat.mul_lt_mul_of_pos_right yl (by positivity),
      Nat.mul_lt_mul_of_pos_right yh (by positivity)⟩
  rw [← mul_pow, ← mul_pow, le_antisymm (square_space b hy.1 hx.2) (square_space b hx.1 hy.2)]

theorem incompatible : H1 := by
  intro n r t u v hr ht hv e b p q i j hp hq xl xh yl yh
  have vp : 0 < v^2 := by positivity
  have tp : 0 < t := by omega
  have up : 0 < u := by
    by_contra! h
    have z := Nat.mul_pos tp vp
    simp [show u=0 by omega] at e
    omega
  have tv := Nat.le_mul_of_pos_right t vp
  have t4 : t ≤ 4*n := tv.trans b
  have two : 2*n < p^(2^(i+1)) := (Nat.mul_le_mul_right n (show 2 ≤ r from hr)).trans_lt xl
  by_cases eq : p = q
  · subst q
    have xy : p^(2^(i+1)) < p^(2^(j+1)) := by
      by_contra! h
      have z := Nat.mul_le_mul_left n (show r+1 ≤ t from ht)
      have rle : r ≤ n := by
        by_contra! g
        have large : 1 < u := by
          by_contra! l
          have w := Nat.mul_le_mul_left r (Nat.pow_le_pow_left l 2)
          norm_num at w
          omega
        have w := Nat.mul_le_mul_left r (Nat.pow_le_pow_left large 2)
        norm_num at w
        omega
      nlinarith
    have ij := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_lt_pow_iff_right hp.one_lt).mp xy)
    have sq : (p^(2^(i+1)))^2 ≤ p^(2^(j+1)) := by
      rw [← pow_mul, ← pow_succ]
      exact Nat.pow_le_pow_right hp.pos (Nat.pow_le_pow_right (by decide) ij)
    have z := Nat.pow_le_pow_left (show 2*n+1 ≤ p^(2^(i+1)) from two) 2
    nlinarith [Nat.mul_le_mul_right (n+1) t4]
  · have cop := ((Nat.coprime_primes hp hq).mpr eq).pow (2^(i+1)) (2^(j+1))
    have same : p^(2^(i+1))*u^2 = q^(2^(j+1))*v^2 := by
      rw [pow_succ 2 i, pow_mul] at xl xh ⊢
      rw [pow_succ 2 j, pow_mul] at yl yh ⊢
      exact dilate up hv e b xl xh yl yh
    have dv : p^(2^(i+1)) ∣ v^2 :=
      cop.dvd_of_dvd_mul_left ⟨u^2,same.symm⟩
    have z := Nat.le_of_dvd vp dv
    nlinarith [Nat.mul_le_mul_right (v^2) (show 2 ≤ t by omega)]

/- Exhaustive stronger test for the three square families through s=200. -/
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
lemma small (a s n : ℕ) (ha : a ∈ ({2,3,4} : Finset ℕ))
    (e : a*n+1=s^2) (hs : s ≤ 200) (hn : 0<n)
    (out : n ∉ ({1,2,3,4,5,6,9,12,14,24,56} : Finset ℕ)) (hm : n%3 ≠ 1) :
    ∃ r : ℕ, 1 < r ∧ ∀ y : ℕ, r*n < y → y < r*(n+1) →
      ¬ y.Prime ∧ ∀ x : ℕ, y ≠ x^2 := by
  -- Each list is indexed from s=0 to s=200. Rows that fail the
  -- hypotheses need no certificate. All decoded inequalities are
  -- checked by the kernel. The factors need not be prime.
  -- Low four bits store r-2. Each next 20 bits store a proper
  -- divisor and floor square root (ten bits each) for one offset.
  let table (b : ℕ) : List ℕ :=
    if b = 2 then [
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 321158120621126604570739, 0, 257731838129, 0, 0, 0, 491163476134175036571763, 0, 468427584515244146,
      0, 0, 0, 481070350545, 0, 736726767430800549462131, 0, 0, 0, 601329549521,
      0, 635689320625, 0, 0, 0, 721588748465, 0, 936802392438800498, 0, 0,
      0, 2179089327366501629361518020635562471134543287911105016, 0, 893387604721, 0, 0, 0, 1189004212089946226, 0, 1030826688721,
      0, 0, 0, 1099546230961, 0, 1151085887697, 0, 0, 0, 1236985315697,
      0, 1549292525877297266, 0, 0, 0, 1639364604324135026, 0, 1693407851392238322, 0, 0,
      0, 1801494345528443154, 0, 2172327547318765086359667, 0, 0, 0, 1945609671043384434, 0, 1649302569137,
      0, 0, 0, 2107739412247691634, 0, 3302344516382592026186775750983008341, 0, 0, 0, 2251854737762631794,
      0, 2701233097803804652586995, 0, 0, 0, 2833459485425064544141427, 0, 2027260051633, 0, 0,
      0, 2113159479473, 0, 2612143051549982834, 0, 0, 0, 2250598564049, 0, 2284958336113,
      0, 0, 0, 2370857764529, 0, 2405217535281, 0, 0, 0, 2491116961969,
      0, 3080517859473539186, 0, 0, 0, 2628556046705, 0, 2662915817681, 0, 0,
      0, 3332719679124684914, 0, 2783175016657, 0, 0, 0, 2869074445041, 0, 2920614102161,
      0, 0, 0, 3006513529425, 0, 3040873300145, 0, 0, 0, 3783080071358873714,
      0, 3161132499313, 0, 0, 0, 4627960460285020215263507, 0, 4684628912122703025930355, 0, 0,
      0, 3384471012273, 0, 3418830782641, 0, 0, 0, 3504730210481, 0, 5043529107094694160154803,
      0, 0, 0, 4395570204797370482, 0, 3676529067121, 0, 0, 0, 3762428494033,
      0, 3796788267473, 0, 0, 0, 3882687692977, 0, 4755858518584721522, 0, 0,
      0, 4863945012720926834, 0, 4054486549425, 0, 0, 0, 4140385976689, 0, 4174745750513,
      0]
    else if b = 3 then [
      0, 0, 0, 0, 0, 90160039410614322, 0, 0, 162182517795995730, 0,
      198211349174730866, 0, 0, 0, 340139838269797253283875, 0, 0, 342326674689671250, 0, 378355506068406482,
      0, 0, 278800, 468497953259421746, 0, 0, 344240, 0, 576514078651449426, 0,
      0, 851800273378614013842204311828, 891453078040941742561107329396, 0, 0, 459056, 0, 491696, 0, 0,
      524464, 540976, 0, 0, 900773561060065746, 0, 606480, 0, 0, 1536961900764634719551003644358983733,
      1026909655257727026, 0, 0, 1098932133643108434, 0, 1134960965021844050, 0, 0, 1189074580834123826, 786608,
      0, 0, 819376, 0, 1315105121915519666, 0, 0, 885392, 1405247569106534450, 0,
      0, 1459220447430459570, 0, 966832, 0, 0, 6008414452451891503971782989504657265404495295366641699182580077893655451147893537212202088202287, 1016752, 0, 0,
      1065232, 0, 1693407851392237650, 0, 0, 1765500698521796658, 1783550298583253042, 0, 0, 1837523176907178930,
      0, 1891566423975281618, 0, 0, 1245872, 1261744, 0, 0, 1311024, 0,
      1328048, 0, 0, 1376432, 2531393762969827437281315, 0, 0, 1425680, 0, 2251854737762631794,
      0, 0, 2324616087961878578, 3572344211910859341716843358266785845, 0, 0, 2395970063277572210, 0, 2450013310345674834, 0,
      0, 1606320, 2523583901102964786, 0, 0, 1671344, 0, 2630157467239350354, 0, 0,
      1737008, 1736976, 0, 0, 2774272792754292114, 0, 1818800, 0, 0, 1851568,
      1868944, 0, 0, 2972431365337333842, 0, 1935024, 0, 0, 1966352, 1982768,
      0, 0, 2032784, 0, 2049552, 0, 0, 3261013860088102962, 2113712, 0,
      0, 2146480, 0, 3386762926192787538, 0, 0, 3440876542005067826, 3459489092019945522, 0, 0,
      3530878251707728050, 0, 2293936, 0, 0, 2326800, 2344624, 0, 0, 2392720,
      0, 6424686087959547170342110043183689782381686, 0, 0, 3819179271481786418, 3837158502799065138, 0, 0, 3909180981184446546, 0,
      2540176, 0, 0, 2572592, 2588848, 0, 0, 4089325138078122066, 0, 2654480,
      0]
    else [
      0, 0, 0, 0, 0, 0, 0, 0, 0, 335490943600973040306081288890746881693025070483734584,
      0, 154652524657, 0, 147536, 0, 0, 0, 196688, 0, 396716056404703685460147,
      0, 229584, 0, 262224, 0, 360811151473, 0, 311376, 0, 693343797234213771500954632404,
      0, 344272, 0, 376912, 0, 832031899486791651683138699444, 0, 426064, 0, 566969778289,
      0, 601329549521, 0, 491600, 0, 652869206129, 0, 540752, 0, 1188520285185464528817359880404,
      0, 1228134404221564589402672300788, 0, 606288, 0, 622864, 0, 655440, 0, 876207718513,
      0, 1661577144211827690935741390337081621, 0, 720976, 0, 1981912733225633700863501583384831384273014, 0, 770128, 0, 1663889713618665255841108918868,
      0, 1048006574385, 0, 835664, 0, 868816, 0, 884816, 0, 1168265773553,
      0, 934160, 0, 950352, 0, 1794537868400879681913011, 0, 999504, 0, 1016080,
      0, 1049232, 0, 1065040, 0, 1408784171121, 0, 1114192, 0, 1147088,
      0, 1494683598961, 0, 1179728, 0, 1213008, 0, 1228880, 0, 1261776,
      0, 1278928, 0, 1294416, 0, 1327376, 0, 1343568, 0, 1377424,
      0, 1786741654769, 0, 1409104, 0, 1442000, 0, 1458256, 0, 1491792,
      0, 1941360624593, 0, 1540176, 0, 1556688, 0, 1572944, 0, 2061619823281,
      0, 2095979593937, 0, 1654864, 0, 2147519250641, 0, 1687632, 0, 1720592,
      0, 1736912, 0, 1769552, 0, 1786512, 0, 1818704, 0, 2353677878321,
      0, 1851600, 0, 1884240, 0, 2439577305201, 0, 1933392, 0, 2508296847857,
      0, 2542656618609, 0, 1998928, 0, 2594196276849, 0, 2048080, 0, 2064976,
      0, 3815712650611566595703283, 0, 2113616, 0, 2131664, 0, 2162768, 0, 2179920,
      0, 2212112, 0, 2228304, 0, 2886254330161, 0, 2277456, 0, 2954973872241,
      0]
  let ok (y z : ℕ) :=
    let d := z%1024
    let l := z/1024%1024
    decide (2 ≤ d ∧ d < y ∧ y%d = 0 ∧ l^2 < y ∧ y < (l+1)^2)
  let test (b u : ℕ) :=
    let x := (u^2 - 1)/b
    let z := (table b)[u]?.getD 0
    decide (b*x+1 ≠ u^2 ∨ x=0 ∨ x%3=1 ∨ x ∈ ({1,2,3,4,5,6,9,12,14,24,56} : Finset ℕ)) ||
      (List.range (z%16+1)).all (fun j => ok ((z%16+2)*x + (j+1)) (z >>> (4+20*j)))
  have check : [2,3,4].all (fun b => (List.range 201).all (test b)) = true := by
    unfold test ok table
    decide +kernel
  have h := List.all_eq_true.mp (List.all_eq_true.mp check a (by simpa using ha)) s
    (List.mem_range.mpr (by omega))
  have ap : 0 < a := by simp at ha; omega
  have nu : (s^2 - 1)/a = n := by rw [← e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ ap]
  unfold test at h
  dsimp only at h
  rw [nu,Bool.or_eq_true] at h
  rcases h with h | h
  · simp [e,hn.ne',hm,out] at h
  let i := ((table a)[s]?.getD 0)%16
  have hi := h
  refine ⟨i+2,by omega,fun y lo up => ?_⟩
  rw [Nat.mul_add, Nat.mul_one] at up
  let j := y - (i+2)*n - 1
  have hj : j < i+1 := by unfold j; omega
  have hy := List.all_eq_true.mp hi j (List.mem_range.mpr hj)
  rw [show (i+2)*n+(j+1) = y by unfold j; omega] at hy
  let z := ((table a)[s]?.getD 0) >>> (4+20*j)
  change ok y z = true at hy
  let l := z/1024%1024
  have hh : 2 ≤ z%1024 ∧ z%1024 < y ∧ y%(z%1024) = 0 ∧ l^2 < y ∧ y < (l+1)^2 :=
    of_decide_eq_true hy
  obtain ⟨a1,a2,a3,a4,a5⟩ := hh
  refine ⟨Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero a3) a1 a2,fun x hx => ?_⟩
  by_cases hxl : x ≤ l
  · exact (not_lt_of_ge (Nat.pow_le_pow_left hxl 2)) (by omega)
  · exact (not_lt_of_ge (Nat.pow_le_pow_left (show l+1 ≤ x by omega) 2)) (by omega)

lemma anchored {a s n u p k : ℕ} (ha : 2 ≤ a) (e : a*n+1=s^2)
    (hu : 0 < u) (hb : a*u^2 ≤ 4*n) (hp : p.Prime)
    (lo : a*u^2*n < p^(2^(k+1))) (hi : p^(2^(k+1)) < a*u^2*(n+1)) :
    u ∣ s := by
  have eq : s^2*u^2 = p^(2^(k+1)) := by
    rw [pow_succ 2 k,pow_mul] at lo hi ⊢
    simpa using dilate hu (by decide : 0 < 1) (t:=a*u^2) (by simp)
      (by simpa) (show a*n < s^2 by omega)
      (show s^2 < a*(n+1) by rw [Nat.mul_add]; omega) lo hi
  have h : s*u = p^(2^k) := by
    rw [← mul_pow,pow_succ 2 k,pow_mul] at eq
    exact (Nat.pow_left_injective (by decide : 2 ≠ 0)) eq
  have le : u ≤ s := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    nlinarith [Nat.mul_le_mul_right (u^2) ha, Nat.mul_le_mul_right n ha]
  obtain ⟨i,_,ei⟩ := (Nat.dvd_prime_pow hp).mp (show u ∣ p^(2^k) by rw [← h]; exact dvd_mul_left _ _)
  obtain ⟨j,_,ej⟩ := (Nat.dvd_prime_pow hp).mp (show s ∣ p^(2^k) by rw [← h]; exact dvd_mul_right _ _)
  rw [ei,ej] at le ⊢
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.one_lt).mp le)

lemma large_crt {D M : ℕ} (dp : 0 < D) (mp : 0 < M) (dv : D ∣ M+1) (x L : ℕ) :
    ∃ s : ℕ, L < s ∧ s ≡ 1 [MOD D] ∧ s ≡ x [MOD M] := by
  have co : D.Coprime M := Nat.coprime_of_dvd' fun p _ pd pm =>
    (Nat.dvd_add_iff_right pm).mpr (pd.trans dv)
  obtain ⟨y,h1,h2⟩ := Nat.chineseRemainder co 1 x
  let b := (L+1)*(D*M)
  have big : L+1 ≤ b := Nat.le_mul_of_pos_right _ (by positivity)
  have d1 : b ≡ 0 [MOD D] := Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_right (dvd_mul_right D M) _)
  have d2 : b ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_right (dvd_mul_left M D) _)
  exact ⟨y+b,by omega,by simpa using h1.add d1,by simpa using h2.add d2⟩

/-- For every a,u ≥ 2 the prescribed scale au² is empty for arbitrarily
large members of the family an+1=s². This does not impose the initial
three survivor conditions. -/
theorem prescribed (a u B : ℕ) (ha : 2 ≤ a) (hu : 2 ≤ u) :
    ∃ n s : ℕ, B < n ∧ a*n+1 = s^2 ∧
      ∀ q : ℕ, (∃ p k : ℕ, p.Prime ∧ q = p^(2^k)) →
        ¬ (a*u^2*n < q ∧ q < a*u^2*(n+1)) := by
  let r := a*u^2
  let D := r.factorial
  let z := u^2-1
  let M := u^2*z*D^2-1
  have ap : 0 < a := by omega
  have up : 0 < u := by omega
  have dp : 0 < D := Nat.factorial_pos _
  have rp : 0 < r := by unfold r; positivity
  have sq4 : 4 ≤ u^2 := Nat.pow_le_pow_left hu 2
  have zp : 0 < z := by unfold z; omega
  have ze : u^2 = z+1 := by unfold z; omega
  have prod : 4 ≤ u^2*z*D^2 :=
    (sq4.trans (Nat.le_mul_of_pos_right _ zp)).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have mp : 2 ≤ M := by unfold M; omega
  have me : M+1 = u^2*z*D^2 := by unfold M; omega
  have dv : D ∣ M+1 := by
    rw [me]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  let L := B+r+M
  obtain ⟨s,sl,sd,sm⟩ := large_crt dp (by omega : 0<M) dv (z*D) (a*L+1)
  have big : a*L + 1 < s^2 := sl.trans_le (Nat.le_self_pow (by decide) s)
  have ar : a ≤ r := Nat.le_mul_of_pos_right _ (by positivity)
  have ur : u ≤ r := (Nat.le_self_pow (by decide) u).trans (Nat.le_mul_of_pos_left _ ap)
  have ad : a ∣ D := Nat.dvd_factorial ap ar
  have ud : u ∣ D := Nat.dvd_factorial up ur
  have d2 : D ∣ s^2-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ s^2)).mp
    (by simpa using (sd.pow 2).symm)
  obtain ⟨n,h⟩ := ad.trans d2
  have e : a*n+1 = s^2 := by omega
  have ln : L < n := lt_of_mul_lt_mul_left (by omega : a*L < a*n) (Nat.zero_le _)
  unfold L at ln
  have rb : a*u^2 ≤ 4*n := by change r ≤ 4*n; omega
  have rn : r*n = u^2*(s^2-1) := by rw [h]; unfold r; ring
  have first : M ∣ r*n+1 := by
    have id : r*n+1+z = u^2*s^2 := by
      rw [rn, Nat.mul_sub, Nat.mul_one]
      have nn := Nat.mul_le_mul_left (u^2) (by omega : 1 ≤ s^2)
      rw [Nat.mul_one] at nn
      omega
    have mc : u^2*s^2 ≡ u^2*(z*D)^2 [MOD M] := (sm.pow 2).mul_left _
    have ex : u^2*(z*D)^2 = M*z+z := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one,me]
      ring
    rw [← id,ex] at mc
    have c : r*n+1 ≡ M*z [MOD M] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl z) mc
    exact Nat.modEq_zero_iff_dvd.mp (c.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  have blocked : ¬ u ∣ s := by
    intro us
    have one := (sd.of_dvd ud).symm.trans (Nat.modEq_zero_iff_dvd.mpr us)
    exact (by omega : u ≠ 1) (Nat.eq_one_of_dvd_one (Nat.modEq_zero_iff_dvd.mp one))
  refine ⟨n,s,by omega,e,?_⟩
  rintro q ⟨p,k,hp,rfl⟩ ⟨lo,hi⟩
  cases k with
  | succ k => exact blocked (anchored ha e up rb hp lo hi)
  | zero =>
    simp only [pow_zero,pow_one] at lo hi
    change r*n < p at lo
    change p < r*(n+1) at hi
    rw [Nat.mul_add,Nat.mul_one] at hi
    have hnp := Nat.le_mul_of_pos_left n rp
    by_cases eq : p = r*n+1
    · exact Nat.not_prime_of_dvd_of_lt (eq.symm ▸ first : M ∣ p) mp (by omega) hp
    let j := p-r*n
    have jd : j ∣ D := Nat.dvd_factorial (by unfold j; omega) (by unfold j; omega)
    have jp : j ∣ p := by
      have jr : j ∣ r*n := rn.symm ▸ dvd_mul_of_dvd_right (jd.trans d2) _
      exact (show r*n+j = p by unfold j; omega) ▸ dvd_add jr (dvd_refl j)
    exact Nat.not_prime_of_dvd_of_lt jp (by unfold j; omega) (by unfold j; omega) hp

theorem main : H1 → H2 → OMA.R_oeis_a228518_R1_H2_R1.H1 := by
  intro pair gap a ha s n e hn out hm h2 h3 h4
  have ap : 2 ≤ a := by simp at ha; omega
  by_contra fail
  push Not at fail
  have higher (r : ℕ) (hr : 1 < r)
      (free : ∀ y : ℕ, r*n < y → y < r*(n+1) → ¬ y.Prime) :
      ∃ p i : ℕ, p.Prime ∧ r*n < p^(2^(i+1)) ∧ p^(2^(i+1)) < r*(n+1) := by
    obtain ⟨y,⟨p,k,hp,rfl⟩,lo,hi⟩ := fail r hr
    cases k with
    | zero => exact False.elim (free _ lo hi (by simpa using hp))
    | succ i => exact ⟨p,i,hp,lo,hi⟩
  rcases le_or_gt s 200 with hs | hs
  · obtain ⟨r,hr,cert⟩ := small a s n ha e hs hn out hm
    obtain ⟨p,i,_,lo,hi⟩ := higher r hr (fun y l h => (cert y l h).1)
    exact (cert _ lo hi).2 (p^(2^i)) (by rw [pow_succ 2 i,pow_mul])
  obtain ⟨r,hr,free,hole⟩ := gap a ha s n hs e hn out hm h2 h3 h4
  obtain ⟨p,i,hp,lo,hi⟩ := higher r hr free
  rcases hole with nosq | ⟨u,hu,rfl,b,bad⟩ | ⟨t,u,v,lt,hv,eq,b,ft⟩
  · rw [pow_succ 2 i,pow_mul] at lo hi
    exact nosq _ ⟨lo,hi⟩
  · exact bad (anchored ap e hu b hp lo hi)
  · obtain ⟨q,j,hq,l,h⟩ := higher t (hr.trans lt) ft
    exact pair n r t u v hr lt hv eq b p q i j hp hq lo hi l h

end OMA.R_oeis_a228518_R1_H2_R1_H1_R2

