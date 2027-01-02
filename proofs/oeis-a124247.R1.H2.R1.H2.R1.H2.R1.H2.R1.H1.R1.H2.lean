import OMAReductions.R_oeis_a124247_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Kernel Fermat test adapted from the preceding interval proof
`oeis-a124247.R1.H2.R1.H2.R1.H2.R1.H1`. -/

namespace OMA.FermatA124247_3

def go (m e : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i+1, acc =>
    match acc ^ 2 * (1 + (e >>> i) % 2) % m with
    | 0 => go m e i 0
    | t+1 => go m e i (t+1)

lemma go_succ (m e i acc : ℕ) :
    go m e (i+1) acc = go m e i (acc ^ 2 * (1 + (e >>> i) % 2) % m) := by
  rw [go]
  split <;> rename_i h <;> rw [h]

lemma go_cast (m e i acc : ℕ) :
    (go m e i acc : ZMod m) = (acc : ZMod m) ^ (2 ^ i) * 2 ^ (e % 2 ^ i) := by
  induction i generalizing acc with
  | zero => simp [go, Nat.mod_one]
  | succ i ih =>
    have hb : ((1 + (e >>> i) % 2 : ℕ) : ZMod m) = 2 ^ ((e >>> i) % 2) := by
      rcases Nat.mod_two_eq_zero_or_one (e >>> i) with h | h <;> rw [h] <;> norm_num
    rw [go_succ, ih, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, hb, Nat.mod_pow_succ,
      Nat.shiftRight_eq_div_pow]
    rw [pow_succ' 2 i, pow_add, pow_mul (acc : ZMod m), mul_pow,
      ← pow_mul (2 : ZMod m) (e / 2 ^ i % 2)]
    ring

def ferm (N : ℕ) : Bool :=
  decide (N < 2 ^ 14500) && (go N N 14500 1 % N != 2 % N)

def test (f : ℕ → Bool) (N : ℕ) : Bool :=
  match N with
  | 0 => false
  | k+1 => f (k+1)

lemma ferm_sound (N : ℕ) (h : ferm N = true) : ¬ N.Prime := by
  intro hp
  unfold ferm at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨h1, h2⟩ := h
  apply h2
  have : Fact N.Prime := ⟨hp⟩
  have key : ((go N N 14500 1 : ℕ) : ZMod N) = ((2 : ℕ) : ZMod N) := by
    rw [go_cast, Nat.mod_eq_of_lt h1, Nat.cast_one, one_pow, one_mul]
    exact (ZMod.pow_card (2 : ZMod N)).trans (by norm_num)
  have := congrArg ZMod.val key
  rwa [ZMod.val_natCast, ZMod.val_natCast] at this

lemma test_sound (f : ℕ → Bool) (hf : ∀ M, f M = true → ¬ M.Prime) (N : ℕ)
    (h : test f N = true) : ¬ N.Prime := by
  cases N with
  | zero => exact Nat.not_prime_zero
  | succ k => exact hf (k+1) h

def entry (i : ℕ) : ℕ := ((0x133f40125060000b1002b07802789c00016000cfcd00290d80195f400015e31f091002051800bdbc002a6e0000ae0011b196123b400430a0000ad002d4280203d40042be002ccf0025b68016d2c00c7de75bfdd00233c8028f540001580000ab0050db80002a8006796009cd90011a2800beac000152002fe7028e1880002a000014e0000a60000529721e1c7f209a00371b000052000028c00537e18ea0100b4e980816f400607601241b0059e2804822c186eda13ccf1000051000028401ce5e0000a05ef515805b81400013e00009e00190e80086d400796a381c4900004e80056d400eb220af6f300c76a80260bc00013800009b2850d78008a8c005e0a015f670009d7800026800456e000099000ff98006e440ef94e000098012e48800025c02b7f6000096023d78800025404eeb600009401631a801319d30230e2ea8f903b055818ab9418d1fe003457004980800024ca55a0e0034af00004900514ac832c764785d900173781160cc05217e3efd3104e60f800bc9c003262458af5001d9680002440001200014b10013e0800023c026cb6001c550013e0800023800011a006a87003c69800023000480a01c8df0016a4805dcec0c8f62020e85001b71801204c00bec602e93f0045ab800769c01d3ae00134500004580394dc00422601ef1f138bf380fc8fc00011406196700004481d2a9c0001100016db0036bd80f70cc004996009e53000a19800673c00010e0000860000428011d3403636a0024190071888016e8c00798e02090f07209580002100001060046a900004100002041628f2025a45078d3280386b411a24e00008000003f80049cc0074c604b97d0e70ae80052dc06813a00d34300003f0007eec00b47600007d00003e00001ec0000f4000079096c299f8a5d40000f002510500092f801510401d31e002263000a3780001dc01c802001afb04f11586af5340000ec009f7d0203df80001d4004fa200c0f100003a00aaaac009d220000731d669680001c800d10e5a2e910021fc801fd6c00975a00857b00a9a4804f2ec0000e20f8f990074b1800c2e4028cf604d8df00271e805e804004a9e02349b0211b580ec05c0000e000006f00003700001b40b23b200e12900003600632e4020e160016bd000bc680001ac02fdb263ac5d00003500001a40750be00006800003380041cc5373da0000660716018d79d5c0000ca076cd900469480cc17c007a0600137b000032000018c1e3a5e013c0d00003100001840000c000b263001a0c82ddccc00e18600005f0013478033d3432a2fe00d51300676483f25e400411200154100e1ef801e1dc00378a00005e053088800a40c0000ba012f35046b03800017003ae1600c4611e0c26800865c02daf600005b00002d00001640000b000183b01829d8067f540000ae0960250049558e8cf3c005426004dcf0008eb800b83400693a01972715e1e0800015801359e0024cb00002a800aa0c0000a800f0a305042a8004604001da20180a300330e83e470405a242001a03001976800014c02ea4e0864e50007a98be511c01127201fa871ba9a780578d40698e60000520000288000140003dba00153d2d8d058008e3c00296e0231b50129fb80048ad12e09200a0b504ddc8800013c76d5060017cb007b06800013800cea2003d1f0435fe8003e9c016e1a330a510000268000130004ed60046e50498cc800012c0000940000490009f68005bde1f093200004806ec108159455d777f20000477addd980001180028b20b95070000228008524000088000043000021001a6d400008200ece9001193800010000007e00003e00126b80051c4004cb2003feb00001e8004b44016f8200ea7d006ff9825186400245200003c0087628005f2c00007600875900e7a580000e8006592000039005f728006cec14bb9a000038444c06800c2a40ba0921428fd007fc7800eedc00006e0052eb00001b00000d4009bc2000034000a8b800b87c00e7e6000dab009e3c80b9494002462002267009fe68085c3400006600003200084980000c4001fb2954f7d013e2a80266bc00222a006b230069bd800385c2fcc960029ab753b0381baad4006c7601839700001800000bc00005c00002d000e7c8004f7c014ce600002c00567680063440124d600143321df8c80000ac0039f201672f0006368015d34002216022df5021dfa8df3f6c005c3e00002a00067581acb1c0049f6001c8d02cd8f800c584f5c64a00107900a04180000a4004ed612f59532d7408006b24003e1e001fe7000014000b2b400711e016b3b00001380561c400268a000026001a52800009404dace0022f700001201a9c140038960000230000110006154000042004645588f039d178f412290200b2bd0006c38010d3c1628a2006ee3005768800722c00004000001f000675802c8b400003c14032300000e80000700050920119ed00000d8035a1c00207a00001a035bd1820a0ac003b8a00001900000c000005c08a2ba02715b00000b0000054000028000b9900000980000487292da000b15000008800302c12da3e0000100007d0804d23400001e124b37000007000003400001800000b0000050002d74000012002267000004002183c00b3da0020890018b691f7b840132820016970000038d465f40042e600463d000f278005c8c001b0a0016f70000030003dac10d0a200172300072e861a14c004bee01ca530000028000010001d2a0018770018ea800000c0028760095ad00186581ec11c0015b2000002002ebc846db3c0080c2000001009eab9e23954005246000000 : ℕ) >>> (25*i)) % 33554432

def proper (d x : ℕ) : Bool := decide (1 < d) && decide (d < x) && decide (x % d = 0)

lemma reject {d x : ℕ} (hp : x.Prime) (hx : proper d x = true) : False := by
  simp only [proper, Bool.and_eq_true, decide_eq_true_eq] at hx
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hx.2) with h|h <;> omega

def check (i : ℕ) : Bool :=
  let n := 2575+4*i
  let d := entry i
  decide (((0x6c588b68250204b009540822ae6b520989b1240d4d83283408204d84b20546d8352244b30a4ca5b800f694911e21fe91f1802b00884a800a121d435730e78ee57ba54160bac124021197e017162730eea : ℕ) >>> i) % 2 ≠ 1) ||
    proper d (n.doubleFactorial + 8) || test ferm (n.doubleFactorial + 8)

def block (j : ℕ) : Bool :=
  (List.range 23).all fun k => decide (643 ≤ 23*j+k) || check (23*j+k)

lemma b0 : block 0 = true := by decide +kernel
lemma b1 : block 1 = true := by decide +kernel
lemma b2 : block 2 = true := by decide +kernel
lemma b3 : block 3 = true := by decide +kernel
lemma b4 : block 4 = true := by decide +kernel
lemma b5 : block 5 = true := by decide +kernel
lemma b6 : block 6 = true := by decide +kernel
lemma b7 : block 7 = true := by decide +kernel
lemma b8 : block 8 = true := by decide +kernel
lemma b9 : block 9 = true := by decide +kernel
lemma b10 : block 10 = true := by decide +kernel
lemma b11 : block 11 = true := by decide +kernel
lemma b12 : block 12 = true := by decide +kernel
lemma b13 : block 13 = true := by decide +kernel
lemma b14 : block 14 = true := by decide +kernel
lemma b15 : block 15 = true := by decide +kernel
lemma b16 : block 16 = true := by decide +kernel
lemma b17 : block 17 = true := by decide +kernel
lemma b18 : block 18 = true := by decide +kernel
lemma b19 : block 19 = true := by decide +kernel
lemma b20 : block 20 = true := by decide +kernel
lemma b21 : block 21 = true := by decide +kernel
lemma b22 : block 22 = true := by decide +kernel
lemma b23 : block 23 = true := by decide +kernel
lemma b24 : block 24 = true := by decide +kernel
lemma b25 : block 25 = true := by decide +kernel
lemma b26 : block 26 = true := by decide +kernel
lemma b27 : block 27 = true := by decide +kernel

end OMA.FermatA124247_3

open OMA.FermatA124247_3 in
theorem OMA.solution : OMA.R_oeis_a124247_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro i hi hm hp
  have all : ∀ j < 28, block j = true := by
    intro j hj
    interval_cases j
    exacts [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27]
  have h := all (i/23) (by omega)
  rw [block, List.all_eq_true] at h
  have hc := h (i%23) (List.mem_range.mpr (by omega))
  rw [Nat.div_add_mod, decide_eq_false (by omega : ¬ 643 ≤ i), Bool.false_or] at hc
  simp only [check,Bool.or_eq_true,decide_eq_true_eq] at hc
  rcases hc with (h|h)|h
  · exact h hm
  · exact reject hp h
  · exact test_sound _ ferm_sound _ h hp
