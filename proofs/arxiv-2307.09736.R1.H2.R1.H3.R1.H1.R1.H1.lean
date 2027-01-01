import OMAReductions.R_arxiv_2307_09736_R1_H2_R1_H3_R1_H1_R1

/-!
# The remaining even orders through 150

Each bit of a row mask represents one sign, starting at the least significant bit.
We check all columns at once by adding rows or their complements in base 256.
The diagonal of the resulting agreement counts forces symmetry. Off the diagonal,
exactly half the signs agree, giving orthogonality. Doubling and principal
submatrices then give the remaining orders.
-/

-- Credit: @Qwert-ly

namespace SmallSymmetricOrders

open Finset
open OMA.R_arxiv_2307_09736_R1_H2_R1

private def Had (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = n ∧ ∃ H : Matrix ι ι ℤ,
    H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧ ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0

private def hit (a b : ℕ) : ℕ := if a = b then 1 else 0

private def entry (a : ℕ) : ℤ := if a = 1 then 1 else -1

private theorem entry_mul {a b : ℕ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    entry a * entry b = 2 * (hit a b : ℤ) - 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private theorem of_counts {n t : ℕ} (ht : t + t = n) (f : Fin n → Fin n → ℕ)
    (hf : ∀ i j, f i j = 0 ∨ f i j = 1)
    (hc : ∀ i j, ∑ k, hit (f i k) (f k j) = t * (1 + if j = i then 1 else 0)) :
    Had n := by
  have hs (i j : Fin n) : f i j = f j i := by
    have hd : ∑ k, hit (f i k) (f k i) = ∑ _k : Fin n, (1 : ℕ) := by
      rw [hc i i, if_pos rfl, mul_add, mul_one, ht]
      simp
    have hle (k : Fin n) (_ : k ∈ univ) : hit (f i k) (f k i) ≤ 1 := by
      unfold hit
      split <;> decide
    have hj : hit (f i j) (f j i) = 1 :=
      (sum_eq_sum_iff_of_le hle).mp hd j (mem_univ j)
    by_contra h
    simp [hit, h] at hj
  refine ⟨Fin n, inferInstance, Fintype.card_fin _, Matrix.of fun i j => entry (f i j),
    Matrix.IsSymm.ext ?_, ?_, ?_⟩
  · intro i j
    exact congrArg entry (hs j i)
  · intro i j
    change entry (f i j) = 1 ∨ entry (f i j) = -1
    unfold entry
    split <;> simp
  · intro i j hij
    have hsum : ∑ k, hit (f i k) (f k j) = t := by
      simpa only [if_neg (Ne.symm hij), add_zero, mul_one] using hc i j
    have hm (k : Fin n) :
        entry (f i k) * entry (f j k) = 2 * (hit (f i k) (f k j) : ℤ) - 1 := by
      rw [hs j k]
      exact entry_mul (hf i k) (hf k j)
    simp only [Matrix.of_apply, hm, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, hsum,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    omega

private def pack {n : ℕ} (f : Fin n → ℕ) : ℕ := ∑ j, f j * 256 ^ j.val

private theorem unpack {n : ℕ} {f g : Fin n → ℕ} (hf : ∀ j, f j < 256)
    (hg : ∀ j, g j < 256) (h : pack f = pack g) (j : Fin n) : f j = g j := by
  let a : Fin n → Fin 256 := fun k => ⟨f k, hf k⟩
  let b : Fin n → Fin 256 := fun k => ⟨g k, hg k⟩
  have hab : finFunctionFinEquiv a = finFunctionFinEquiv b := by
    apply Fin.ext
    rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
    exact h
  exact congrArg Fin.val (congrFun (finFunctionFinEquiv.injective hab) j)

private theorem pack_add {n : ℕ} (f g : Fin n → ℕ) :
    pack (fun j => f j + g j) = pack f + pack g := by
  simp only [pack, add_mul, sum_add_distrib]

private theorem pack_succ {n : ℕ} (f : Fin (n + 1) → ℕ) :
    pack f = f 0 + 256 * pack (fun j : Fin n => f j.succ) := by
  unfold pack
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, mul_sum]
  refine congrArg (f 0 + ·) (sum_congr rfl fun j _ => ?_)
  rw [Fin.val_succ, pow_succ', mul_left_comm]

private def digit (x k : ℕ) : ℕ := x / 2 ^ k % 2

private theorem digit_zero (x : ℕ) : digit x 0 = x % 2 := by
  simp [digit]

private theorem digit_succ (x k : ℕ) : digit x (k + 1) = digit (x / 2) k := by
  rw [digit, digit, pow_succ', Nat.div_div_eq_div_mul]

private noncomputable def ones : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun _ r => 1 + 256 * r)

private noncomputable def spread : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ recFn x => x % 2 + 256 * recFn (x / 2))

private theorem ones_eq (n : ℕ) : ones n = pack (fun _ : Fin n => 1) := by
  induction n with
  | zero => simp [ones, pack]
  | succ n ih =>
    change 1 + 256 * ones n = _
    rw [pack_succ, ih]

private theorem spread_eq (n x : ℕ) :
    spread n x = pack (fun j : Fin n => digit x j.val) := by
  induction n generalizing x with
  | zero => simp [spread, pack]
  | succ n ih =>
    change x % 2 + 256 * spread n (x / 2) = _
    rw [pack_succ, ih]
    simp only [Fin.val_zero, digit_zero, Fin.val_succ, digit_succ]

private noncomputable def pick (n x y : ℕ) : ℕ :=
  bif x % 2 == 1 then spread n y else ones n - spread n y

private theorem pick_eq (n x y : ℕ) :
    pick n x y = pack (fun j : Fin n => hit (x % 2) (digit y j.val)) := by
  unfold pick
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · rw [hx]
    change ones n - spread n y = _
    apply Nat.sub_eq_of_eq_add
    rw [ones_eq, spread_eq, ← pack_add]
    apply congrArg (pack (n := n))
    funext j
    unfold digit
    rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ j.val) with h | h <;> rw [h] <;> decide
  · rw [hx]
    change spread n y = _
    rw [spread_eq]
    apply congrArg (pack (n := n))
    funext j
    unfold digit
    rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ j.val) with h | h <;> rw [h] <;> decide

private noncomputable def tally (n : ℕ) : List ℕ → ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun y _ recFn x => pick n x y + recFn (x / 2))

private theorem tally_eq (n : ℕ) (rows : List ℕ) (x : ℕ) :
    tally n rows x = pack (fun j : Fin n =>
      ∑ k : Fin rows.length, hit (digit x k.val) (digit (rows.get k) j.val)) := by
  induction rows generalizing x with
  | nil => simp [tally, pack]
  | cons y ys ih =>
    change pick n x y + tally n ys (x / 2) = _
    rw [pick_eq, ih, ← pack_add]
    apply congrArg (pack (n := n))
    funext j
    change _ = ∑ k : Fin (ys.length + 1),
      hit (digit x k.val) (digit ((y :: ys).get k) j.val)
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, digit_zero, Fin.val_succ, digit_succ, List.get_eq_getElem,
      List.getElem_cons_zero, List.getElem_cons_succ]

private noncomputable def scan (n : ℕ) (rows : List ℕ) : List ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun x _ recFn s =>
      (tally n rows x == n / 2 * (ones n + 256 ^ s)) && recFn (s + 1))

private theorem scan_eq (n : ℕ) (rows rest : List ℕ) (s : ℕ)
    (h : scan n rows rest s = true) (i : Fin rest.length) :
    tally n rows (rest.get i) = n / 2 * (ones n + 256 ^ (s + i.val)) := by
  induction rest generalizing s with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    change ((tally n rows x == n / 2 * (ones n + 256 ^ s)) &&
      scan n rows xs (s + 1)) = true at h
    rw [Bool.and_eq_true_iff, beq_iff_eq] at h
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h.1
    · have he : s + j.succ.val = s + 1 + j.val := by
        rw [Fin.val_succ]
        omega
      rw [he]
      simpa only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ] using
        ih (s + 1) h.2 j

private theorem target_eq {n : ℕ} (i : Fin n) (t : ℕ) :
    t * (ones n + 256 ^ i.val) =
      pack (fun j : Fin n => t * (1 + if j = i then 1 else 0)) := by
  have scale (f : Fin n → ℕ) : pack (fun j => t * f j) = t * pack f := by
    simp only [pack, mul_assoc, mul_sum]
  rw [scale, pack_add, ← ones_eq]
  simp [pack]

private theorem cert (rows : List ℕ)
    (h : rows.length < 256 ∧ rows.length / 2 + rows.length / 2 = rows.length ∧
      scan rows.length rows rows 0 = true) : Had rows.length := by
  let f := fun i j : Fin rows.length => digit (rows.get i) j.val
  refine of_counts h.2.1 f (fun i j => Nat.mod_two_eq_zero_or_one (rows.get i / 2 ^ j.val)) ?_
  intro i j
  have he := scan_eq rows.length rows rows 0 h.2.2 i
  rw [zero_add, tally_eq, target_eq] at he
  refine unpack (f := fun l => ∑ k, hit (f i k) (f k l))
    (g := fun l => rows.length / 2 * (1 + if l = i then 1 else 0)) ?_ ?_ he j
  · intro l
    calc
      _ ≤ ∑ _k : Fin rows.length, (1 : ℕ) := by
        refine sum_le_sum fun k _ => ?_
        unfold hit
        split <;> decide
      _ < 256 := by simpa using h.1
  · intro l
    have hlt := h.1
    rw [mul_add, mul_one]
    split <;> simp only [mul_one, mul_zero] <;> omega

-- Conference construction over the field of order 13.
private def rows28 : List ℕ :=
  [0xd86b61b, 0xb0d6c37, 0xe1ab86e, 0xc3570dd, 0x86ae1bb, 0x8d5a376, 0x9ab26ec, 0xb562dd8,
   0xeac3bb0, 0xd587761, 0xab0eec3, 0xd61bd86, 0xac37b0d, 0x7ffffff, 0x279361a, 0x4f22c35,
   0x1e4786a, 0x3c8b0d5, 0x79121ab, 0x7226356, 0x644e6ac, 0x489ed58, 0x113fab0, 0x227b561,
   0x44f2ac3, 0x9e7586, 0x13cab0d, 0x1fff]

private theorem had28 : Had 28 := cert rows28 (by decide +kernel)

-- Conference construction over the field of order 17.
private def rows36 : List ℕ :=
  [0xe8c5ba317, 0xd18b7462f, 0xa316e8c5f, 0xc62db18be, 0x8c5b6317d, 0x98b6a62fa, 0xb16d2c5f4,
   0xe2da38be8, 0xc5b4717d1, 0x8b68e2fa3, 0x96d1a5f46, 0xada32be8c, 0xdb4637d18, 0xb68c6fa31,
   0xed18bf462, 0xda317e8c5, 0xb462fd18b, 0x7ffffffff, 0x173a3a316, 0x2e743462d, 0x5ce828c5b,
   0x39d0718b6, 0x73a0a316d, 0x6741662da, 0x4e82ec5b4, 0x1d05f8b68, 0x3a0bb16d1, 0x741722da3,
   0x682e65b46, 0x505ceb68c, 0x20b9f6d18, 0x4173ada31, 0x2e77b462, 0x5ceb68c5, 0xb9d2d18b,
   0x1ffff]

private theorem had36 : Had 36 := cert rows36 (by decide +kernel)

-- Conference construction over the field of order 25.
private def rows52 : List ℕ :=
  [0xc98c97b26325f, 0x97182f65c60bf, 0xaa3156ea8c55f, 0xd063a5f418e9f, 0xa4c64be93193f,
   0xb192f4ac64bf2, 0xe305e978c17e5, 0xc62adab18abea, 0x8c74bd231d3f4, 0x98c97a66327e9,
   0xb25e932c97e4c, 0xe0bd2e382fcb8, 0xc55b547157d51, 0x8e97a0e3a7e83, 0x992f49a64fd26,
   0xcbd26332fc98c, 0x97a5c625f9718, 0xab6a8c6afaa31, 0xd2f418f4fd063, 0xa5e931a9fa4c6,
   0xfa4c64bf93192, 0xf4b8c17f2e305, 0xed518abf5462a, 0xde831d3fa0c74, 0xbd26327f498c9,
   0x7ffffffffffff, 0x367368326325e, 0x68e7d025c60bd, 0x55cea82a8c55b, 0x2f9c583418e97,
   0x5b39b0293192f, 0x4e6d036c64bd2, 0x1cfa06b8c17a5, 0x39d505718ab6a, 0x738b02e31d2f4,
   0x673605a6325e9, 0x4da06cec97a4c, 0x1f40d1f82f4b8, 0x3aa0abb156d51, 0x71605f23a5e83,
   0x66c0b6664bd26, 0x340d9cf2f498c, 0x681a39e5e9718, 0x541573aadaa31, 0x2c0be734bd063,
   0x5816ce697a4c6, 0x1b39b7e93192, 0x3473ebd2e305, 0x2ae757b5462a, 0x17ce2f7a0c74,
   0x2d9cdaf498c9, 0x1ffffff]

private theorem had52 : Had 52 := cert rows52 (by decide +kernel)

-- Conference construction over the field of order 37.
private def rows76 : List ℕ :=
  [0xd978847a6b65e211e9b, 0xb2f108f4d6cbc423d37, 0xe5e211e9ab978847a6e, 0xcbc423d3572f108f4dd,
   0x978847a6ae5e211e9bb, 0xaf108f4d5abc423d376, 0xde211e9ab378847a6ec, 0xbc423d3566f108f4dd9,
   0xf8847a6acbe211e9bb2, 0xf108f4d597c423d3765, 0xe211e9ab2f8847a6ecb, 0xc423d3565f108f4dd97,
   0x8847a6acbe211e9bb2f, 0x908f4d597a423d3765e, 0xa11e9ab2f2847a6ecbc, 0xc23d3565e308f4dd978,
   0x847a6acbc611e9bb2f1, 0x88f4d5978a23d3765e2, 0x91e9ab2f1247a6ecbc4, 0xa3d3565e228f4dd9788,
   0xc7a6acbc431e9bb2f10, 0x8f4d5978863d3765e21, 0x9e9ab2f10a7a6ecbc42, 0xbd3565e212f4dd97884,
   0xfa6acbc423e9bb2f108, 0xf4d5978847d3765e211, 0xe9ab2f108fa6ecbc423, 0xd3565e211f4dd978847,
   0xa6acbc423e9bb2f108f, 0xcd5978847b3765e211e, 0x9ab2f108f66ecbc423d, 0xb565e211eadd978847a,
   0xeacbc423d3bb2f108f4, 0xd5978847a7765e211e9, 0xab2f108f4eecbc423d3, 0xd65e211e9bd978847a6,
   0xacbc423d37b2f108f4d, 0x7ffffffffffffffffff, 0x26877b859365e211e9a, 0x4d0ef70b22cbc423d35,
   0x1a1dee1647978847a6a, 0x343bdc2c8b2f108f4d5, 0x6877b859125e211e9ab, 0x50ef70b226bc423d356,
   0x21dee1644f78847a6ac, 0x43bdc2c89af108f4d59, 0x77b859137e211e9ab2, 0xef70b226bc423d3565,
   0x1dee1644d38847a6acb, 0x3bdc2c89a3108f4d597, 0x77b8591342211e9ab2f, 0x6f70b22686423d3565e,
   0x5ee1644d0e847a6acbc, 0x3dc2c89a1f08f4d5978, 0x7b8591343a11e9ab2f1, 0x770b22687623d3565e2,
   0x6e1644d0ee47a6acbc4, 0x5c2c89a1de8f4d59788, 0x38591343bf1e9ab2f10, 0x70b226877a3d3565e21,
   0x61644d0ef67a6acbc42, 0x42c89a1deef4d597884, 0x591343bdfe9ab2f108, 0xb226877bbd3565e211,
   0x1644d0ef73a6acbc423, 0x2c89a1dee34d5978847, 0x591343bdc29ab2f108f, 0x3226877b873565e211e,
   0x644d0ef70a6acbc423d, 0x489a1dee16d5978847a, 0x11343bdc2fab2f108f4, 0x226877b85b565e211e9,
   0x44d0ef70b2acbc423d3, 0x9a1dee1675978847a6, 0x1343bdc2cab2f108f4d, 0x1fffffffff]

private theorem had76 : Had 76 := cert rows76 (by decide +kernel)

-- Four blocks of size 23, using seeds 4777746, 56215 and 665641.
private def rows92 : List ℕ :=
  [0x145052036e5c06dcbc8e712, 0x8a282901b72e036e591ce25, 0x45141580db9701b72a39c4a,
   0x228a0bc06dcb80db9473894, 0x914504e036e5c06dc8e7129, 0x48a283701b72e036e1ce252,
   0xa45140b80db9701b739c4a4, 0x5228a05c06dcb80dbf38948, 0x2914512e036e5c06de71291,
   0x148a299701b72e036ce2523, 0xa4515cb80db9701b1c4a47, 0x5228ae5c06dcb80db8948e,
   0x82914572e036e5c06f1291c, 0x4148a3b9701b72e03625239, 0xa0a450dcb80db9701c4a473,
   0x5052296e5c06dcb808948e7, 0x282915b72e036e5c01291ce, 0x14148adb9701b72e025239c,
   0x8a0a446dcb80db9704a4738, 0x45052236e5c06dcb8148e71, 0xa282901b72e036e5c291ce2,
   0x5141480db9701b72e5239c4, 0x28a0a406dcb80db97247389, 0xd3b602dc63b75f5d700db97,
   0xe9db01b8c769afaebc06dcb, 0x74ed81718ed6d7d75e036e5, 0x3a76c0e31daf6bebaf01b72,
   0x1d3b61c63b5bb5f5d380db9, 0xe9db18c76b5dafaedc06dc, 0x74ed918ed6eed7d72e036e,
   0x3a76c31dadd76beb9701b7, 0x1d3b663b5babb5f5cb80db, 0x80e9dac76b735dafae5c06d,
   0xc074ed8ed6e3aed7d72e036, 0x603a771dadc5d76beb9701b, 0xb01d3a3b5b8eebb5f5cb80d,
   0xd80e9c76b71975dafee5c06, 0x6c074eed6e32baed7b72e03, 0xb603a7dadc635d76bdb9701,
   0xdb01d3b5b8c7aebb5edcb80, 0xed80e96b718fd75dab6e5c0, 0x76c074d6e31febaed1b72e0,
   0x3b603badc639f5d768db970, 0x9db01d5b8c76faebb06dcb8, 0x4ed80eb718ed7d75d836e5c,
   0xa76c076e31dabebae81b72e, 0x2c49fc505145b8c7680db97, 0x1624ff2828a3718ed406dcb,
   0x8b127e941452e31dae036e5, 0xc5893e4a0a29c63b5f01b72, 0xe2c49e2505178c76b380db9,
   0xf1624f12828b18ed6dc06dc, 0xf8b12689414631dadae036e, 0xfc589344a0a063b5b9701b7,
   0xfe2c48a25050c76b74b80db, 0x7f16245128298ed6e65c06d, 0x3f8b122894171dadc72e036,
   0x9fc589144a0a3b5b8b9701b, 0x4fe2c48a250476b71dcb80d, 0x27f163451280ed6e36e5c06,
   0x93f8b0a28941dadc6372e03, 0x49fc585144a3b5b8c5b9701, 0x24fe2c28a2536b718edcb80,
   0x127f1614512ad6e31b6e5c0, 0x893f8a0a2895adc639b72e0, 0xc49fc505144b5b8c70db970,
   0x624fe2828a26b718e86dcb8, 0xb127f14145116e31d836e5c, 0x5893f8a0a28adc63b01b72e,
   0x6e31da5893fb4ed808a2829, 0xdc63b42c49ffa76c0451414, 0xb8c76b1624fdd3b60228a0a,
   0x718ed78b127ce9db0114505, 0xe31dadc5893c74ed848a282, 0xc63b5be2c49c3a76c245141,
   0x8c76b7f1624c1d3b65228a0, 0x18ed6ff8b1240e9db291450, 0x31daddfc5890074ed948a28,
   0x63b5b8fe2c4a03a768a4514, 0xc76b707f162701d3b05228a, 0x8ed6e33f8b1180e9d829145,
   0x1dadc69fc58ac074ec148a2, 0x3b5b8c4fe2c7603a720a451, 0x76b71927f161b01d3d05228,
   0xed6e3093f8b2d80e9a82914, 0xdadc6249fc5b6c07494148a, 0xb5b8c624fe2fb603a0a0a45,
   0x6b718f127f15db01d450522, 0xd6e31d893f88ed80ea28291, 0xadc63ac49fc676c07514148,
   0x5b8c77624fe13b603a8a0a4, 0xb718ecb127f29db01945052]

private theorem had92 : Had 92 := cert rows92 (by decide +kernel)

-- Conference construction over the field of order 49.
private def rows100 : List ℕ :=
  [0xa5330e1994bfa94cc386652ff, 0xca641c3b295f7299070eca57f, 0x95c8387642bee5720e1d90aff,
   0xaa9270e4955deaa49c392557f, 0xd426e1c13a9bf509b8704ea7f, 0xa94dc3826537ea5370e0994ff,
   0xd299870cca4ff4a661c33297f, 0x99870cca5fc96661c33297fa5, 0xb20e1d94afb2ac8387652bfca,
   0xe41c3b215f6579070ec857f95, 0xc938724aaeeab24e1c92abfaa, 0x9370e09d4df524dc382753fd4,
   0xa6e1c1329bea69b8704ca7fa9, 0xccc3866527f4b330e1994bfd2, 0xc386652fe4a670e1994bfd299,
   0x870eca57d94ca1c3b295fe532, 0x8e1d90afb2b92387642bfcae4, 0x9c3925577552670e4955fd549,
   0xb8704ea6fa84ee1c13a9fea13, 0xf0e0994df529bc382653fd4a6, 0xe1c33293fa533870cca5fe94c,
   0xc33297f25330f0cca5fe94cc3, 0x87652beca641e1d94aff29907, 0x8ec857d95c83a3b215fe5720e,
   0x9c92abbaa9272724aafeaa49c, 0xb827537d426e2e09d4ff509b8, 0xf04ca6fa94dc3c1329fea5370,
   0xe19949fd2998786652ff4a661, 0x994bf9299870e652ff4a661c3, 0xb295f65320e1eca57f94c8387,
   0xe42becae41c3b90aff2b9070e, 0xc955dd54938732557f5524e1c, 0x93a9bea1370e24ea7fa84dc38,
   0xa6537d4a6e1c2994ff529b870, 0xcca4fe94cc3873297fa5330e1, 0xa5fc94cc3866697fa5330e199,
   0xcafb299070ecb2bfca641c3b2, 0x95f65720e1d9257f95c838764, 0xaaeeaa49c3926abfaa9270e49,
   0xd4df509b8704f53fd426e1c13, 0xa9bea5370e09aa7fa94dc3826, 0xd27f4a661c3334bfd299870cc,
   0xfe4a661c33297fd299870cca5, 0xfd94c8387652bfe5320e1d94a, 0xfb2b9070ec857fcae41c3b215,
   0xf75524e1c92abfd54938724aa, 0xefa84dc382753fea1370e09d4, 0xdf529b8704ca7fd4a6e1c1329,
   0xbfa5330e1994bfe94cc386652, 0x7ffffffffffffffffffffffff, 0x5accf1e66b40294cc386652fe,
   0x359be3c4d6a03299070eca57d, 0x6a37c789bd4025720e1d90afb, 0x556d8f1b6aa02aa49c3925577,
   0x2bd91e3ec5603509b8704ea6f, 0x56b23c7d9ac02a5370e0994df, 0x2d6678f335a034a661c33293f,
   0x6678f335a016a661c33297f25, 0x4df1e26b500d6c8387652beca, 0x1be3c4dea01ab9070ec857d95,
   0x36c78db55015724e1c92abbaa, 0x6c8f1f62b00ae4dc3827537d4, 0x591e3ecd6015a9b8704ca6fa9,
   0x333c799ad00b7330e19949fd2, 0x3c799ad00b59b0e1994bf9299, 0x78f135a806b361c3b295f6532,
   0x71e26f500d46e387642becae4, 0x63c6daa80aada70e4955dd549, 0x478fb158057b2e1c13a9bea13,
   0xf1f66b00ad67c3826537d4a6, 0x1e3ccd6805acf870cca4fe94c, 0x3ccd6805accf30cca5fc94cc3,
   0x789ad40359be21d94afb29907, 0x7137a806a37c63b215f65720e, 0x636d540556d8e724aaeeaa49c,
   0x47d8ac02bd91ee09d4df509b8, 0xfb358056b23fc1329bea5370, 0x1e66b402d667b866527f4a661,
   0x66b402d6678f2652fe4a661c3, 0x4d6a01acdf1e2ca57d94c8387, 0x1bd40351be3c790afb2b9070e,
   0x36aa02ab6c78f255775524e1c, 0x6c56015ec8f1e4ea6fa84dc38, 0x59ac02b591e3e994df529b870,
   0x335a016b33c7b3293fa5330e1, 0x5a016b33c799a97f25330e199, 0x3500d66f8f1372beca641c3b2,
   0x6a01a8df1e26e57d95c838764, 0x550155b63c6daabbaa9270e49, 0x2b00af6478fb3537d426e1c13,
   0x56015ac8f1f66a6fa94dc3826, 0x2d00b599e3ccf49fd299870cc, 0xb599e3ccd6bf9299870cca5,
   0x6b37c789ad7f65320e1d94a, 0xd46f8f137abecae41c3b215, 0xaadb1e36d57dd54938724aa,
   0x57b23c7d8afbea1370e09d4, 0xad6478fb35b7d4a6e1c1329, 0x5accf1e66b6fe94cc386652,
   0x1ffffffffffff]

private theorem had100 : Had 100 := cert rows100 (by decide +kernel)

-- Four blocks of size 29, using seeds 56672689, 1369775 and 59413065.
private def rows116 : List ℕ :=
  [0x1c5492480539abc029cd5e360c1b1, 0x8e2a4924029cd5e014e6ae6c18362,
   0x47152496014e6af00a7356d8306c4, 0x238a924f00a735780539abb060d88,
   0x91c5492780539abc029cd560c1b11, 0x48e2a493c029cd5e014e6ac183623,
   0x2471524de014e6af00a7358306c46, 0x9238a922f00a735780539b060d88d,
   0x491c5495780539abc029cc0c1b11b, 0x248e2a4abc029cd5e014e61836236,
   0x924715255e014e6af00a72306c46c, 0x49238a96af00a73578053860d88d8,
   0x2491c54b5780539abc029cc1b11b0, 0x9248e2a1abc029cd5e014f8362360,
   0x49247154d5e014e6af00a706c46c1, 0x249238ae6af00a735780520d88d83,
   0x92491c5735780539abc0281b11b06, 0x49248e2b9abc029cd5e014362360c,
   0xa4924711cd5e014e6af00a6c46c18, 0x5249238ce6af00a7357804d88d830,
   0xa92491c2735780539abc03b11b060, 0x549248e539abc029cd5e0162360c1,
   0x2a4924729cd5e014e6af00c46c183, 0x152492394e6af00a73578188d8306,
   0x8a924918a735780539abc111b060d, 0xc5492488539abc029cd5e02360c1b,
   0xe2a4924029cd5e014e6af046c1836, 0x7152492014e6af00a735788d8306c,
   0x38a924900a735780539abd1b060d8, 0xeace500f27cf93b6db571c014e6af,
   0xf56728064f9f275b6dab8f00a7357, 0x7ab394049f3e4eedb6d5c780539ab,
   0x3d59ca013e7c9df6db6ae3c029cd5, 0x1eace5027cf93bbb6db571e014e6a,
   0xf567284f9f2771db6dab8f00a735, 0x7ab3941f3e4ee4edb6d5d780539a, 0x3d59ca3e7c9dc876db6aebc029cd,
   0x1eace57cf93b923b6db575e014e6, 0xf5672f9f277271db6daaaf00a73, 0x807ab3973e4ee4f8edb6d55780539,
   0x403d59ce7c9dc9dc76db6babc029c, 0xa01eace4f93b93ee3b6db4d5e014e,
   0x500f5671f27727d71db6da6af00a7, 0x2807ab3be4ee4fab8edb6d3578053,
   0x9403d59fc9dc9f15c76db79abc029, 0xca01eacf93b93e6ae3b6dbcd5e014,
   0xe500f56727727cf571db6ce6af00a, 0x72807ab64ee4f9dab8edb67357805,
   0x39403d5c9dc9f3ed5c76db39abc02, 0x9ca01ea93b93e7f6ae3b6c9cd5e01,
   0xce500f527727cf9b571db74e6af00, 0x672807acee4f9f2dab8edaa735780,
   0xb39403d1dc9f3e76d5c76c539abc0, 0x59ca01ebb93e7c9b6ae3b629cd5e0,
   0xace500f7727cf92db571da14e6af0, 0x5672807ee4f9f276dab8ec0a73578,
   0xab39403dc9f3e4db6d5c760539abc, 0xd59ca01b93e7c9edb6ae3a029cd5e,
   0x1531aff124951c793e7c9c014e6af, 0xa98d7fc924a8e327cf93b00a7357,
   0x854c6bfa49254724f9f27780539ab, 0xc2a635f92492a389f3e4efc029cd5,
   0xe1531af8924951d3e7c9dde014e6a, 0xf0a98d7c4924a8e7cf93b8f00a735,
   0xf854c6be2492544f9f2773780539a, 0xfc2a635f12492a1f3e4ee4bc029cd,
   0xfe1531ab8924953e7c9dc95e014e6, 0xff0a98d1c4924abcf93b92af00a73,
   0x7f854c68e2492579f277275780539, 0xbfc2a634712492b3e4ee4fabc029c,
   0x5fe1531a38924967c9dc9ed5e014e, 0xaff0a98d1c49248f93b93e6af00a7,
   0xd7f854c28e24925f27727d3578053, 0x6bfc2a654712493e4ee4f99abc029,
   0x35fe1532a38924bc9dc9f3cd5e014, 0x1aff0a9951c492793b93e6e6af00a,
   0x8d7f854ca8e249327727ce7357805, 0xc6bfc2a2547124a4ee4f9f39abc02,
   0x635fe1512a389249dc9f3e9cd5e01, 0x31aff0ac951c4913b93e7d4e6af00,
   0x98d7f8524a8e24a7727cf8a735780, 0x4c6bfc292547124ee4f9f2539abc0,
   0xa635fe1492a3891dc9f3e429cd5e0, 0x531aff0a4951c4bb93e7c814e6af0,
   0xa98d7f8124a8e27727cf920a73578, 0x54c6bfc49254712e4f9f260539abc,
   0x2a635fe2492a389c9f3e4e029cd5e, 0xe4f9f270a98d7fbab3940238a9249,
   0xc9f3e4e854c6bffd59ca011c54924, 0x93e7c9dc2a635fdeace5008e2a492,
   0x27cf93be1531afcf5672804715249, 0x4f9f27770a98d7c7ab3941238a924,
   0x9f3e4ee7854c6bc3d59ca091c5492, 0x3e7c9dcfc2a635c1eace5048e2a49,
   0x7cf93b97e1531ac0f567292471524, 0xf9f27727f0a98d407ab3949238a92,
   0xf3e4ee4ff854c6803d59ca491c549, 0xe7c9dc9bfc2a63601eace5248e2a4,
   0xcf93b93dfe1531900f56729247152, 0x9f27727aff0a98e807ab3849238a9,
   0x3e4ee4fd7f854c5403d59d2491c54, 0x7c9dc9f6bfc2a60a01eace9248e2a,
   0xf93b93e35fe1532500f5664924715, 0xf27727c9aff0a9b2807ab3249238a,
   0xe4ee4f98d7f854f9403d5892491c5, 0xc9dc9f3c6bfc2a5ca01ead49248e2,
   0x93b93e7e35fe150e500f56a492471, 0x27727cfb1aff0aa72807ab5249238,
   0x4ee4f9f18d7f85739403d4a92491c, 0x9dc9f3e4c6bfc299ca01ea549248e,
   0x3b93e7ca635fe16ce500f42a49247, 0x7727cf9531aff09672807b1524923,
   0xee4f9f2298d7f86b39403d8a92491, 0xdc9f3e4d4c6bfc159ca01fc549248,
   0xb93e7c9aa635fe2ace500ee2a4924, 0x727cf939531aff356728067152492]

private theorem had116 : Had 116 := cert rows116 (by decide +kernel)

-- Conference construction over the field of order 61.
private def rows124 : List ℕ :=
  [0xdc4f9a502967c8eb713e6940a59f23b, 0xb89f34a052cf91d6e27cd2814b3e477,
   0xf13e6940a59f23abc4f9a502967c8ee, 0xe27cd2814b3e475789f34a052cf91dd,
   0xc4f9a502967c8eaf13e6940a59f23bb, 0x89f34a052cf91d5e27cd2814b3e4777,
   0x93e6940a59f23aba4f9a502967c8eee, 0xa7cd2814b3e475729f34a052cf91ddc,
   0xcf9a502967c8eae33e6940a59f23bb8, 0x9f34a052cf91d5c67cd2814b3e47771,
   0xbe6940a59f23ab8af9a502967c8eee2, 0xfcd2814b3e475713f34a052cf91ddc4,
   0xf9a502967c8eae27e6940a59f23bb89, 0xf34a052cf91d5c4fcd2814b3e477713,
   0xe6940a59f23ab89f9a502967c8eee27, 0xcd2814b3e475713f34a052cf91ddc4f,
   0x9a502967c8eae27e6940a59f23bb89f, 0xb4a052cf91d5c4fad2814b3e477713e,
   0xe940a59f23ab89f3a502967c8eee27c, 0xd2814b3e475713e74a052cf91ddc4f9,
   0xa502967c8eae27ce940a59f23bb89f3, 0xca052cf91d5c4f9b2814b3e477713e6,
   0x940a59f23ab89f36502967c8eee27cd, 0xa814b3e475713e6aa052cf91ddc4f9a,
   0xd02967c8eae27cd340a59f23bb89f34, 0xa052cf91d5c4f9a6814b3e477713e69,
   0xc0a59f23ab89f34b02967c8eee27cd2, 0x814b3e475713e696052cf91ddc4f9a5,
   0x82967c8eae27cd2a0a59f23bb89f34a, 0x852cf91d5c4f9a5214b3e477713e694,
   0x8a59f23ab89f34a22967c8eee27cd28, 0x94b3e475713e694252cf91ddc4f9a50,
   0xa967c8eae27cd282a59f23bb89f34a0, 0xd2cf91d5c4f9a5034b3e477713e6940,
   0xa59f23ab89f34a06967c8eee27cd281, 0xcb3e475713e6940b2cf91ddc4f9a502,
   0x967c8eae27cd281659f23bb89f34a05, 0xacf91d5c4f9a502ab3e477713e6940a,
   0xd9f23ab89f34a05367c8eee27cd2814, 0xb3e475713e6940a6cf91ddc4f9a5029,
   0xe7c8eae27cd2814b9f23bb89f34a052, 0xcf91d5c4f9a502973e477713e6940a5,
   0x9f23ab89f34a052e7c8eee27cd2814b, 0xbe475713e6940a5af91ddc4f9a50296,
   0xfc8eae27cd2814b3f23bb89f34a052c, 0xf91d5c4f9a502967e477713e6940a59,
   0xf23ab89f34a052cfc8eee27cd2814b3, 0xe475713e6940a59f91ddc4f9a502967,
   0xc8eae27cd2814b3f23bb89f34a052cf, 0x91d5c4f9a502967e477713e6940a59f,
   0xa3ab89f34a052cfa8eee27cd2814b3e, 0xc75713e6940a59f31ddc4f9a502967c,
   0x8eae27cd2814b3e63bb89f34a052cf9, 0x9d5c4f9a502967ca77713e6940a59f2,
   0xbab89f34a052cf92eee27cd2814b3e4, 0xf5713e6940a59f23ddc4f9a502967c8,
   0xeae27cd2814b3e47bb89f34a052cf91, 0xd5c4f9a502967c8f7713e6940a59f23,
   0xab89f34a052cf91eee27cd2814b3e47, 0xd713e6940a59f23bdc4f9a502967c8e,
   0xae27cd2814b3e477b89f34a052cf91d, 0x7ffffffffffffffffffffffffffffff,
   0x23b065afd6983713713e6940a59f23a, 0x4760cb5fad306e22e27cd2814b3e475,
   0xec196bf5a60dc47c4f9a502967c8ea, 0x1d832d7eb4c1b88b89f34a052cf91d5,
   0x3b065afd6983711313e6940a59f23ab, 0x760cb5fad306e22227cd2814b3e4757,
   0x6c196bf5a60dc4464f9a502967c8eae, 0x5832d7eb4c1b888e9f34a052cf91d5c,
   0x3065afd69837111f3e6940a59f23ab8, 0x60cb5fad306e223a7cd2814b3e47571,
   0x4196bf5a60dc4476f9a502967c8eae2, 0x32d7eb4c1b888eff34a052cf91d5c4,
   0x65afd69837111dbe6940a59f23ab89, 0xcb5fad306e223b3cd2814b3e475713,
   0x196bf5a60dc447639a502967c8eae27, 0x32d7eb4c1b888ec334a052cf91d5c4f,
   0x65afd69837111d826940a59f23ab89f, 0x4b5fad306e223b06d2814b3e475713e,
   0x16bf5a60dc44760fa502967c8eae27c, 0x2d7eb4c1b888ec1b4a052cf91d5c4f9,
   0x5afd69837111d832940a59f23ab89f3, 0x35fad306e223b0672814b3e475713e6,
   0x6bf5a60dc44760ca502967c8eae27cd, 0x57eb4c1b888ec196a052cf91d5c4f9a,
   0x2fd69837111d832f40a59f23ab89f34, 0x5fad306e223b065a814b3e475713e69,
   0x3f5a60dc44760cb702967c8eae27cd2, 0x7eb4c1b888ec196a052cf91d5c4f9a5,
   0x7d69837111d832d60a59f23ab89f34a, 0x7ad306e223b065ae14b3e475713e694,
   0x75a60dc44760cb5e2967c8eae27cd28, 0x6b4c1b888ec196be52cf91d5c4f9a50,
   0x569837111d832d7ea59f23ab89f34a0, 0x2d306e223b065aff4b3e475713e6940,
   0x5a60dc44760cb5fa967c8eae27cd281, 0x34c1b888ec196bf72cf91d5c4f9a502,
   0x69837111d832d7ea59f23ab89f34a05, 0x5306e223b065afd6b3e475713e6940a,
   0x260dc44760cb5faf67c8eae27cd2814, 0x4c1b888ec196bf5acf91d5c4f9a5029,
   0x1837111d832d7eb79f23ab89f34a052, 0x306e223b065afd6b3e475713e6940a5,
   0x60dc44760cb5fad27c8eae27cd2814b, 0x41b888ec196bf5a6f91d5c4f9a50296,
   0x37111d832d7eb4ff23ab89f34a052c, 0x6e223b065afd69be475713e6940a59,
   0xdc44760cb5fad33c8eae27cd2814b3, 0x1b888ec196bf5a6391d5c4f9a502967,
   0x37111d832d7eb4c323ab89f34a052cf, 0x6e223b065afd6982475713e6940a59f,
   0x5c44760cb5fad3068eae27cd2814b3e, 0x3888ec196bf5a60f1d5c4f9a502967c,
   0x7111d832d7eb4c1a3ab89f34a052cf9, 0x6223b065afd6983675713e6940a59f2,
   0x444760cb5fad306eeae27cd2814b3e4, 0x88ec196bf5a60dfd5c4f9a502967c8,
   0x111d832d7eb4c1bbab89f34a052cf91, 0x223b065afd6983735713e6940a59f23,
   0x44760cb5fad306e2ae27cd2814b3e47, 0x8ec196bf5a60dc75c4f9a502967c8e,
   0x11d832d7eb4c1b8ab89f34a052cf91d, 0x1fffffffffffffff]

private theorem had124 : Had 124 := cert rows124 (by decide +kernel)

-- Conference construction over the field of order 73.
private def rows148 : List ℕ :=
  [0xfac8b1d09e42e344d7beb22c742790b8d135f, 0xf59163a13c85c689af7d6458e84f2171a26bf,
   0xeb22c742790b8d135efac8b1d09e42e344d7f, 0xd6458e84f2171a26bdf59163a13c85c689aff,
   0xac8b1d09e42e344d7beb22c742790b8d135ff, 0xd9163a13c85c689af7b6458e84f2171a26bfe,
   0xb22c742790b8d135ef6c8b1d09e42e344d7fd, 0xe458e84f2171a26bdeb9163a13c85c689affa,
   0xc8b1d09e42e344d7bd722c742790b8d135ff5, 0x9163a13c85c689af7ae458e84f2171a26bfeb,
   0xa2c742790b8d135ef5a8b1d09e42e344d7fd6, 0xc58e84f2171a26bdeb3163a13c85c689affac,
   0x8b1d09e42e344d7bd662c742790b8d135ff59, 0x963a13c85c689af7aca58e84f2171a26bfeb2,
   0xac742790b8d135ef592b1d09e42e344d7fd64, 0xd8e84f2171a26bdeb2363a13c85c689affac8,
   0xb1d09e42e344d7bd646c742790b8d135ff591, 0xe3a13c85c689af7ac8b8e84f2171a26bfeb22,
   0xc742790b8d135ef59171d09e42e344d7fd645, 0x8e84f2171a26bdeb22e3a13c85c689affac8b,
   0x9d09e42e344d7bd645a742790b8d135ff5916, 0xba13c85c689af7ac8b2e84f2171a26bfeb22c,
   0xf42790b8d135ef59163d09e42e344d7fd6458, 0xe84f2171a26bdeb22c7a13c85c689affac8b1,
   0xd09e42e344d7bd6458f42790b8d135ff59163, 0xa13c85c689af7ac8b1e84f2171a26bfeb22c7,
   0xc2790b8d135ef59163b09e42e344d7fd6458e, 0x84f2171a26bdeb22c7613c85c689affac8b1d,
   0x89e42e344d7bd6458ea2790b8d135ff59163a, 0x93c85c689af7ac8b1d24f2171a26bfeb22c74,
   0xa790b8d135ef59163a29e42e344d7fd6458e8, 0xcf2171a26bdeb22c7433c85c689affac8b1d0,
   0x9e42e344d7bd6458e86790b8d135ff59163a1, 0xbc85c689af7ac8b1d0af2171a26bfeb22c742,
   0xf90b8d135ef59163a13e42e344d7fd6458e84, 0xf2171a26bdeb22c7427c85c689affac8b1d09,
   0xe42e344d7bd6458e84f90b8d135ff59163a13, 0xc85c689af7ac8b1d09f2171a26bfeb22c7427,
   0x90b8d135ef59163a13e42e344d7fd6458e84f, 0xa171a26bdeb22c7427a85c689affac8b1d09e,
   0xc2e344d7bd6458e84f30b8d135ff59163a13c, 0x85c689af7ac8b1d09e6171a26bfeb22c74279,
   0x8b8d135ef59163a13ca2e344d7fd6458e84f2, 0x971a26bdeb22c7427925c689affac8b1d09e4,
   0xae344d7bd6458e84f22b8d135ff59163a13c8, 0xdc689af7ac8b1d09e4371a26bfeb22c742790,
   0xb8d135ef59163a13c86e344d7fd6458e84f21, 0xf1a26bdeb22c742790bc689affac8b1d09e42,
   0xe344d7bd6458e84f2178d135ff59163a13c85, 0xc689af7ac8b1d09e42f1a26bfeb22c742790b,
   0x8d135ef59163a13c85e344d7fd6458e84f217, 0x9a26bdeb22c742790ba689affac8b1d09e42e,
   0xb44d7bd6458e84f2172d135ff59163a13c85c, 0xe89af7ac8b1d09e42e3a26bfeb22c742790b8,
   0xd135ef59163a13c85c744d7fd6458e84f2171, 0xa26bdeb22c742790b8e89affac8b1d09e42e3,
   0xc4d7bd6458e84f2171b135ff59163a13c85c6, 0x89af7ac8b1d09e42e3626bfeb22c742790b8d,
   0x935ef59163a13c85c6a4d7fd6458e84f2171a, 0xa6bdeb22c742790b8d29affac8b1d09e42e34,
   0xcd7bd6458e84f2171a335ff59163a13c85c68, 0x9af7ac8b1d09e42e3466bfeb22c742790b8d1,
   0xb5ef59163a13c85c68ad7fd6458e84f2171a2, 0xebdeb22c742790b8d13affac8b1d09e42e344,
   0xd7bd6458e84f2171a275ff59163a13c85c689, 0xaf7ac8b1d09e42e344ebfeb22c742790b8d13,
   0xdef59163a13c85c689b7fd6458e84f2171a26, 0xbdeb22c742790b8d136ffac8b1d09e42e344d,
   0xfbd6458e84f2171a26bff59163a13c85c689a, 0xf7ac8b1d09e42e344d7feb22c742790b8d135,
   0xef59163a13c85c689affd6458e84f2171a26b, 0xdeb22c742790b8d135ffac8b1d09e42e344d7,
   0xbd6458e84f2171a26bff59163a13c85c689af, 0x7ffffffffffffffffffffffffffffffffffff,
   0x5374e2f61bd1cbb283eb22c742790b8d135e, 0xa6e9c5ec37a3976503d6458e84f2171a26bd,
   0x14dd38bd86f472eca03ac8b1d09e42e344d7b, 0x29ba717b0de8e5d940359163a13c85c689af7,
   0x5374e2f61bd1cbb2802b22c742790b8d135ef, 0x26e9c5ec37a397650076458e84f2171a26bde,
   0x4dd38bd86f472eca00ac8b1d09e42e344d7bd, 0x1ba717b0de8e5d940179163a13c85c689af7a,
   0x374e2f61bd1cbb2802b22c742790b8d135ef5, 0x6e9c5ec37a397650052458e84f2171a26bdeb,
   0x5d38bd86f472eca00a68b1d09e42e344d7bd6, 0x3a717b0de8e5d94014f163a13c85c689af7ac,
   0x74e2f61bd1cbb28029a2c742790b8d135ef59, 0x69c5ec37a397650053658e84f2171a26bdeb2,
   0x538bd86f472eca00a6eb1d09e42e344d7bd64, 0x2717b0de8e5d94014df63a13c85c689af7ac8,
   0x4e2f61bd1cbb28029bac742790b8d135ef591, 0x1c5ec37a397650053778e84f2171a26bdeb22,
   0x38bd86f472eca00a6eb1d09e42e344d7bd645, 0x717b0de8e5d94014dd23a13c85c689af7ac8b,
   0x62f61bd1cbb28029ba6742790b8d135ef5916, 0x45ec37a39765005374ee84f2171a26bdeb22c,
   0xbd86f472eca00a6e9fd09e42e344d7bd6458, 0x17b0de8e5d94014dd3ba13c85c689af7ac8b1,
   0x2f61bd1cbb28029ba7342790b8d135ef59163, 0x5ec37a39765005374e284f2171a26bdeb22c7,
   0x3d86f472eca00a6e9c709e42e344d7bd6458e, 0x7b0de8e5d94014dd38a13c85c689af7ac8b1d,
   0x761bd1cbb28029ba7162790b8d135ef59163a, 0x6c37a39765005374e2e4f2171a26bdeb22c74,
   0x586f472eca00a6e9c5e9e42e344d7bd6458e8, 0x30de8e5d94014dd38bf3c85c689af7ac8b1d0,
   0x61bd1cbb28029ba717a790b8d135ef59163a1, 0x437a39765005374e2f6f2171a26bdeb22c742,
   0x6f472eca00a6e9c5efe42e344d7bd6458e84, 0xde8e5d94014dd38bdbc85c689af7ac8b1d09,
   0x1bd1cbb28029ba717b390b8d135ef59163a13, 0x37a39765005374e2f632171a26bdeb22c7427,
   0x6f472eca00a6e9c5ec242e344d7bd6458e84f, 0x5e8e5d94014dd38bd8685c689af7ac8b1d09e,
   0x3d1cbb28029ba717b0f0b8d135ef59163a13c, 0x7a39765005374e2f61a171a26bdeb22c74279,
   0x7472eca00a6e9c5ec362e344d7bd6458e84f2, 0x68e5d94014dd38bd86e5c689af7ac8b1d09e4,
   0x51cbb28029ba717b0deb8d135ef59163a13c8, 0x239765005374e2f61bf71a26bdeb22c742790,
   0x472eca00a6e9c5ec37ae344d7bd6458e84f21, 0xe5d94014dd38bd86f7c689af7ac8b1d09e42,
   0x1cbb28029ba717b0deb8d135ef59163a13c85, 0x39765005374e2f61bd31a26bdeb22c742790b,
   0x72eca00a6e9c5ec37a2344d7bd6458e84f217, 0x65d94014dd38bd86f46689af7ac8b1d09e42e,
   0x4bb28029ba717b0de8ed135ef59163a13c85c, 0x1765005374e2f61bd1fa26bdeb22c742790b8,
   0x2eca00a6e9c5ec37a3b44d7bd6458e84f2171, 0x5d94014dd38bd86f47289af7ac8b1d09e42e3,
   0x3b28029ba717b0de8e7135ef59163a13c85c6, 0x765005374e2f61bd1ca26bdeb22c742790b8d,
   0x6ca00a6e9c5ec37a3964d7bd6458e84f2171a, 0x594014dd38bd86f472e9af7ac8b1d09e42e34,
   0x328029ba717b0de8e5f35ef59163a13c85c68, 0x65005374e2f61bd1cba6bdeb22c742790b8d1,
   0x4a00a6e9c5ec37a3976d7bd6458e84f2171a2, 0x14014dd38bd86f472efaf7ac8b1d09e42e344,
   0x28029ba717b0de8e5db5ef59163a13c85c689, 0x5005374e2f61bd1cbb2bdeb22c742790b8d13,
   0x200a6e9c5ec37a397677bd6458e84f2171a26, 0x4014dd38bd86f472ecaf7ac8b1d09e42e344d,
   0x29ba717b0de8e5d97ef59163a13c85c689a, 0x5374e2f61bd1cbb2bdeb22c742790b8d135,
   0xa6e9c5ec37a397653bd6458e84f2171a26b, 0x14dd38bd86f472eca37ac8b1d09e42e344d7,
   0x29ba717b0de8e5d942f59163a13c85c689af, 0x1ffffffffffffffffff]

private theorem had148 : Had 148 := cert rows148 (by decide +kernel)

private theorem had56 : Had 56 := hasSymHad_double (N := 28) had28

private theorem had112 : Had 112 := hasSymHad_double (N := 56) had56

end SmallSymmetricOrders

open SmallSymmetricOrders OMA.R_arxiv_2307_09736_R1_H2_R1

theorem OMA.solution : OMA.R_arxiv_2307_09736_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro n hn he hp hs hc
  obtain ⟨m, rfl⟩ := he
  have hm : m ≤ 75 := by omega
  interval_cases m
  · exact False.elim (Nat.not_lt_of_ge (by decide) (hp 0 (by decide)))
  · exact False.elim (Nat.not_lt_of_ge (by decide) (hp 1 (by decide)))
  · exact False.elim (Nat.not_lt_of_ge (by decide) (hp 2 (by decide)))
  · exact False.elim (Nat.not_lt_of_ge (by decide) (hp 3 (by decide)))
  · exact False.elim (Nat.not_lt_of_ge (by decide) (hp 3 (by decide)))
  · exact False.elim ((hs 0 11 (by decide +kernel) (by decide)).2 rfl)
  · exact False.elim ((hs 0 11 (by decide +kernel) (by decide)).1 rfl)
  · exact False.elim (Nat.not_lt_of_ge (by decide) (hp 4 (by decide)))
  · exact False.elim (Nat.not_lt_of_ge (by decide) (hp 4 (by decide)))
  · exact False.elim ((hs 0 19 (by decide +kernel) (by decide)).2 rfl)
  · exact False.elim ((hs 0 19 (by decide +kernel) (by decide)).1 rfl)
  · exact False.elim ((hs 0 23 (by decide +kernel) (by decide)).2 rfl)
  · exact False.elim ((hs 0 23 (by decide +kernel) (by decide)).1 rfl)
  · exact trunc (N := 28) had28 26 (by decide) (by decide)
  · exact trunc (N := 28) had28 28 (by decide) (by decide)
  · exact False.elim (Nat.not_lt_of_ge (by decide) (hp 5 (by decide)))
  · exact False.elim (Nat.not_lt_of_ge (by decide) (hp 5 (by decide)))
  · exact trunc (N := 36) had36 34 (by decide) (by decide)
  · exact trunc (N := 36) had36 36 (by decide) (by decide)
  · exact False.elim ((hs 1 19 (by decide +kernel) (by decide)).2 rfl)
  · exact False.elim ((hs 1 19 (by decide +kernel) (by decide)).1 rfl)
  · exact False.elim ((hs 0 43 (by decide +kernel) (by decide)).2 rfl)
  · exact False.elim ((hs 0 43 (by decide +kernel) (by decide)).1 rfl)
  · exact False.elim ((hs 0 47 (by decide +kernel) (by decide)).2 rfl)
  · exact False.elim ((hs 0 47 (by decide +kernel) (by decide)).1 rfl)
  · exact trunc (N := 52) had52 50 (by decide) (by decide)
  · exact trunc (N := 52) had52 52 (by decide) (by decide)
  · exact False.elim (hc 53 (by decide +kernel) (by decide) rfl)
  · exact trunc (N := 56) had56 56 (by decide) (by decide)
  · exact False.elim ((hs 0 59 (by decide +kernel) (by decide)).2 rfl)
  · exact False.elim ((hs 0 59 (by decide +kernel) (by decide)).1 rfl)
  · exact False.elim (Nat.not_lt_of_ge (by decide) (hp 6 (by decide)))
  · exact False.elim (Nat.not_lt_of_ge (by decide) (hp 6 (by decide)))
  · exact False.elim ((hs 0 67 (by decide +kernel) (by decide)).2 rfl)
  · exact False.elim ((hs 0 67 (by decide +kernel) (by decide)).1 rfl)
  · exact False.elim ((hs 0 71 (by decide +kernel) (by decide)).2 rfl)
  · exact False.elim ((hs 0 71 (by decide +kernel) (by decide)).1 rfl)
  · exact False.elim (hc 73 (by decide +kernel) (by decide) rfl)
  · exact trunc (N := 76) had76 76 (by decide) (by decide)
  · exact False.elim ((hs 0 79 (by decide +kernel) (by decide)).2 rfl)
  · exact False.elim ((hs 0 79 (by decide +kernel) (by decide)).1 rfl)
  · exact False.elim ((hs 0 83 (by decide +kernel) (by decide)).2 rfl)
  · exact False.elim ((hs 0 83 (by decide +kernel) (by decide)).1 rfl)
  · exact False.elim ((hs 1 43 (by decide +kernel) (by decide)).2 rfl)
  · exact False.elim ((hs 1 43 (by decide +kernel) (by decide)).1 rfl)
  · exact False.elim (hc 89 (by decide +kernel) (by decide) rfl)
  · exact trunc (N := 92) had92 92 (by decide) (by decide)
  · exact False.elim ((hs 1 47 (by decide +kernel) (by decide)).2 rfl)
  · exact False.elim ((hs 1 47 (by decide +kernel) (by decide)).1 rfl)
  · exact False.elim (hc 97 (by decide +kernel) (by decide) rfl)
  · exact trunc (N := 100) had100 100 (by decide) (by decide)
  · exact False.elim ((hs 0 103 (by decide +kernel) (by decide)).2 rfl)
  · exact False.elim ((hs 0 103 (by decide +kernel) (by decide)).1 rfl)
  · exact False.elim ((hs 0 107 (by decide +kernel) (by decide)).2 rfl)
  · exact False.elim ((hs 0 107 (by decide +kernel) (by decide)).1 rfl)
  · exact False.elim (hc 109 (by decide +kernel) (by decide) rfl)
  · exact trunc (N := 112) had112 112 (by decide) (by decide)
  · exact False.elim (hc 113 (by decide +kernel) (by decide) rfl)
  · exact trunc (N := 116) had116 116 (by decide) (by decide)
  · exact False.elim ((hs 1 59 (by decide +kernel) (by decide)).2 rfl)
  · exact False.elim ((hs 1 59 (by decide +kernel) (by decide)).1 rfl)
  · exact trunc (N := 124) had124 122 (by decide) (by decide)
  · exact trunc (N := 124) had124 124 (by decide) (by decide)
  · exact False.elim (Nat.not_lt_of_ge (by decide) (hp 7 (by decide)))
  · exact False.elim (Nat.not_lt_of_ge (by decide) (hp 7 (by decide)))
  · exact False.elim ((hs 0 131 (by decide +kernel) (by decide)).2 rfl)
  · exact False.elim ((hs 0 131 (by decide +kernel) (by decide)).1 rfl)
  · exact False.elim ((hs 1 67 (by decide +kernel) (by decide)).2 rfl)
  · exact False.elim ((hs 1 67 (by decide +kernel) (by decide)).1 rfl)
  · exact False.elim ((hs 0 139 (by decide +kernel) (by decide)).2 rfl)
  · exact False.elim ((hs 0 139 (by decide +kernel) (by decide)).1 rfl)
  · exact False.elim ((hs 1 71 (by decide +kernel) (by decide)).2 rfl)
  · exact False.elim ((hs 1 71 (by decide +kernel) (by decide)).1 rfl)
  · exact trunc (N := 148) had148 146 (by decide) (by decide)
  · exact trunc (N := 148) had148 148 (by decide) (by decide)
  · exact False.elim ((hs 0 151 (by decide +kernel) (by decide)).2 rfl)
