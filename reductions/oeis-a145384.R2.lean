import OMAStatements.S_oeis_a145384

/-!
Write (x-1)/(z-y) = r/s, with x-1 = kr and z-y = ks.
Put A = 4r³-s³, U = Ak+6r² and V = y+z. Then
    U² + C = 3sAV²,   C = 12r(r³-s³).
Within a fixed slope the determinant of two solutions yields
V ≤ C(V' - V) for V < V'. A dyadic interval therefore holds at
most 2C solutions. This gives an unconditional bound for all
small reduced numerators at once, including nonquartic families.

Only numerators above 2^(⌊log₂ n⌋/8 rounded down) remain.
-/
namespace OMA.R_oeis_a145384_R2
open OMA.S_oeis_a145384 Finset Filter
open scoped Classical Topology


private theorem bmono : StrictMono b := by
  intro i j lt
  have := Nat.pow_le_pow_left lt.le 4
  unfold b
  omega

private theorem normalize_slope (x y z R : ℕ) (hx : 1 < x) (hy : x < y) (hz : y < z)
    (cube : x^3+y^3=z^3+1) (small : x-1 ≤ R * Nat.gcd (x-1) (z-y)) :
    ∃ r s k y : ℕ, 0 < s ∧ s < r ∧ r ≤ R ∧ 0 < k ∧ z = y+k*s ∧
      (1+k*r)^3+y^3=z^3+1 := by
  let k := Nat.gcd (x-1) (z-y)
  have hk : 0 < k := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨r,hr⟩ : k ∣ x-1 := Nat.gcd_dvd_left _ _
  obtain ⟨s,hs⟩ : k ∣ z-y := Nat.gcd_dvd_right _ _
  have he : x = 1+k*r := by omega
  have hf : z = y+k*s := by omega
  have lt : z-y < x-1 := by
    let d := z-y
    have hd : 0 < d := by dsimp [d]; omega
    have ha : z = y+d := by dsimp [d]; omega
    by_contra! h
    have hl := Nat.pow_le_pow_left (show x ≤ d+1 by dsimp [d]; omega) 3
    rw [ha] at cube
    have h1 := Nat.mul_lt_mul_of_pos_left (show 1 < y by omega) (pow_pos hd 2)
    have h2 := Nat.mul_le_mul_left d (show 1 ≤ y^2 by have := Nat.pow_le_pow_left hy.le 2; nlinarith)
    nlinarith only [hl,h1,h2,cube]
  rw [hr,hs] at lt
  change x-1 ≤ R*k at small
  rw [hr,mul_comm R] at small
  refine ⟨r,s,k,y,?_,Nat.lt_of_mul_lt_mul_left lt,
    Nat.le_of_mul_le_mul_left small hk,hk,hf,by rwa [← he]⟩
  exact Nat.pos_of_mul_pos_left (by omega : 0 < k*s)


private theorem cost (n : ℕ) (hn : 0 < n) :
    let k := Nat.log 2 n / 8
    let R := 2^k
    (R * (R * ((Nat.log 2 (2*b n)+1)*(24*R^4)))) * R ≤ 1000 * n := by
  intro k R
  have low : R^8 ≤ n := by
    dsimp [R]
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show k*8 ≤ Nat.log 2 n by dsimp [k]; omega)).trans (Nat.pow_log_le_self 2 hn.ne')
  have hi : n < 2^(8*k+8) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
    (Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega))
  have h4 : n ≤ n^4 := Nat.le_self_pow (by decide) _
  have upper : 2*b n < 2^(5+(8*k+8)*4) := by
    rw [pow_add, pow_mul]
    have h5 := Nat.pow_lt_pow_left hi (by decide : 4 ≠ 0)
    unfold b
    norm_num
    omega
  have bn : 2*b n ≠ 0 := by unfold b; positivity
  have lg := Nat.log_lt_of_lt_pow bn upper
  have big : k < R := Nat.lt_two_pow_self
  have le : (Nat.log 2 (2*b n)+1)*24 ≤ 1000*R := by omega
  calc
    _ = ((Nat.log 2 (2*b n)+1)*24)*R^7 := by ring
    _ ≤ (1000*R)*R^7 := Nat.mul_le_mul_right _ le
    _ = 1000*R^8 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ low

def H1 : Prop :=
  ∀ R N : ℕ, ((Icc 1 N).filter (fun z =>
    ∃ r s k y : ℕ, 0 < s ∧ s < r ∧ r ≤ R ∧ 0 < k ∧ z = y+k*s ∧
      (1+k*r)^3+y^3=z^3+1)).card ≤ R * (R * ((Nat.log 2 (2*N)+1) * (24*R^4)))

def H2 : Prop :=
  Tendsto (fun n : ℕ =>
    ((((Icc 1 (b n)).filter fun z =>
        (∀ i : ℕ, z ≠ b i) ∧ ∃ x y : ℕ, 1 < x ∧ x < y ∧ y < z ∧ x^3+y^3=z^3+1 ∧
          2^(Nat.log 2 n / 8) * Nat.gcd (x-1) (z-y) < x-1).card : ℝ) / n))
    atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a145384.main := by
  intro estimate tailBound
  have count_le (n R : ℕ) :
      (∑ m ∈ Icc 1 n, a m) ≤
      R * (R * ((Nat.log 2 (2*b n)+1)*(24*R^4))) +
      ((Icc 1 (b n)).filter fun z =>
          (∀ i : ℕ, z ≠ b i) ∧ ∃ x y : ℕ, 1 < x ∧ x < y ∧ y < z ∧ x^3+y^3=z^3+1 ∧
            R * Nat.gcd (x-1) (z-y) < x-1).card := by
    let F := fun m => (Ioo (b (m-1)) (b m)).filter IsNearMiss
    let S := (Icc 1 (b n)).filter (fun z =>
      ∃ r s k y : ℕ, 0 < s ∧ s < r ∧ r ≤ R ∧ 0 < k ∧ z = y+k*s ∧
        (1+k*r)^3+y^3=z^3+1)
    let T := (Icc 1 (b n)).filter fun z =>
          (∀ i : ℕ, z ≠ b i) ∧ ∃ x y : ℕ, 1 < x ∧ x < y ∧ y < z ∧ x^3+y^3=z^3+1 ∧
            R * Nat.gcd (x-1) (z-y) < x-1
    have dis : Set.PairwiseDisjoint (↑(Icc 1 n) : Set ℕ) F := by
      intro i _ j _ ne
      apply Finset.disjoint_left.mpr
      intro z hz hv
      obtain ⟨li,ui⟩ := mem_Ioo.mp (mem_filter.mp hz).1
      obtain ⟨lj,uj⟩ := mem_Ioo.mp (mem_filter.mp hv).1
      rcases ne.lt_or_gt with l|l
      · exact (bmono.monotone (show i ≤ j-1 by omega)).not_gt (lj.trans ui)
      · exact (bmono.monotone (show j ≤ i-1 by omega)).not_gt (li.trans uj)
    have sub : (Icc 1 n).biUnion F ⊆ S ∪ T := by
      intro z hz
      obtain ⟨m,hm,he⟩ := mem_biUnion.mp hz
      obtain ⟨lo,up⟩ := mem_Ioo.mp (mem_filter.mp he).1
      obtain ⟨x,y,hx,hy,hz,cube⟩ := (mem_filter.mp he).2
      have hzn : z ∈ Icc 1 (b n) := mem_Icc.mpr
        ⟨by omega,up.le.trans (bmono.monotone (mem_Icc.mp hm).2)⟩
      by_cases small : x-1 ≤ R * Nat.gcd (x-1) (z-y)
      · exact mem_union_left _ (mem_filter.mpr ⟨hzn,normalize_slope x y z R hx hy hz cube small⟩)
      apply mem_union_right
      refine mem_filter.mpr ⟨hzn,?_,x,y,hx,hy,hz,cube,lt_of_not_ge small⟩
      intro i e
      rw [e] at lo up
      have := bmono.lt_iff_lt.mp lo
      have := bmono.lt_iff_lt.mp up
      omega
    change (∑ m ∈ Icc 1 n, (F m).card) ≤ _
    rw [← card_biUnion dis]
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (estimate R (b n)) _))
  let k := fun n => Nat.log 2 n / 8
  let T := fun n : ℕ => ((Icc 1 (b n)).filter fun z =>
        (∀ i : ℕ, z ≠ b i) ∧ ∃ x y : ℕ, 1 < x ∧ x < y ∧ y < z ∧ x^3+y^3=z^3+1 ∧
          2^(k n) * Nat.gcd (x-1) (z-y) < x-1).card
  have ht : Tendsto (fun n => (T n : ℝ)/n) atTop (𝓝 0) := tailBound
  have hk : Tendsto k atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (2^(8*m))] with n h
    have he := Nat.le_log_of_pow_le (by decide : 1 < 2) h
    dsimp [k]; omega
  have lim : Tendsto (fun n => 1000 / (2:ℝ)^(k n)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ) < 2)).comp hk)
  have zero : Tendsto (fun n => 1000 / (2:ℝ)^(k n) + (T n : ℝ) / n) atTop (𝓝 0) := by
    simpa only [add_zero] using lim.add ht
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ zero
  filter_upwards [eventually_gt_atTop 0] with n hn
  let R : ℕ := 2^(k n)
  let C := R * (R * ((Nat.log 2 (2*b n)+1)*(24*R^4)))
  have h : (∑ m ∈ Icc 1 n, a m) ≤ C + T n := count_le n R
  have he : (∑ m ∈ Icc 1 n, (a m : ℝ)) ≤ (C : ℝ) + T n := by exact_mod_cast h
  have c : (C:ℝ) * 2^(k n) ≤ 1000 * (n:ℝ) := by
    exact_mod_cast (show C * 2^(k n) ≤ 1000*n from cost n hn)
  apply (div_le_div_of_nonneg_right he (Nat.cast_nonneg n)).trans
  rw [add_div]
  exact add_le_add (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; exact c) le_rfl

end OMA.R_oeis_a145384_R2

