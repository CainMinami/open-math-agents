import OMAReductions.R_oeis_a238570_R1_H2_R1_H2_R1
import Mathlib

/-!
Step oeis-a238570.R1.H2.R1.H2.R1.H1
Credit: @Nocitule

The kernel counts the primes up to `721^2` square by square (one gcd with `721!` per number) and checks a table of witnesses `k ≤ 119`. The method is that of the proof of the previous window.
-/

namespace P_oeis_a238570_R1_H2_R1_H2_R1_H1

/-- `f` holds on `lo, ..., lo + c - 1`; recursion on `c` keeps the arguments small for the kernel. -/
def up (f : ℕ → Bool) (lo c : ℕ) : Bool := Nat.rec true (fun i r => f (lo + i) && r) c

lemma up_sound {f : ℕ → Bool} {lo c : ℕ} (h : up f lo c = true) :
    ∀ n ∈ List.range' lo c, f n = true := by
  induction c with
  | zero => intro n hn; simp at hn
  | succ c ih =>
    intro n hn
    have h' : (f (lo + c) && up f lo c) = true := h
    rw [Bool.and_eq_true] at h'
    have hn' := List.mem_range'_1.1 hn
    rcases Nat.lt_or_ge n (lo + c) with h1 | h1
    · exact ih h'.2 n (List.mem_range'_1.2 ⟨hn'.1, h1⟩)
    · have : n = lo + c := by omega
      rw [this]; exact h'.1

/-- Evaluates `n` to a literal before continuing. -/
def force {β : Type} (n : ℕ) (g : ℕ → β) : β := Nat.rec (g 0) (fun k _ => g (k + 1)) n

lemma force_eq {β : Type} (n : ℕ) (g : ℕ → β) : force n g = g n := by cases n <;> rfl

/-- `721!` -/
def W0 : ℕ := 0x7c74d89834326e9206b06348ea33efd221219c83d6cc47987ebc00753121169d2bb7dff4409f8de3b6ee4450ccc15d650610fe37c38b6b1030c563931d2e9e7a0b190f0132aa78204a7165d0dad0835bd72adc8810d5d531a4f188ffbebc2a717e2c8c336adf75b01070428fc1b8d288c4d9e2632f5fda124f65cc80e9556898a280ac12858f503aa8c243699b3d48e3b8b6b21d48b59664ef4af356fd66a822ad029d6de4960c5f651949ac2f680f15d8576a571ec14db143948ab327302a7806e7fa69e77005f94615bd34eb0b814c01c087c773d937fe48a958986d0aa1502e267314d10b545e10c771b3055d395edfe90f98427ad34271d34e88b72f1e687a7349403f9307e3960380a820e9cf1d60c612d18b19d15085992b44c0f63fd7d87cf3d6eb32e0f5f97beb98f17a6b57a618df00ddb46c81704eadae10c2434065a1146c235eb45e417799e284da93a134c4d4fef304f2f5f4d9d04ee4232dc8aba72e4995fbf158fe1eb76ec46d2dc102059f6a31250f480fd2617ddd5e0b587fa0492aeca1d35cc573a603d02f2e43a94dbbb79085e2d58cf3310fceca671502abc03a53fbe30380a4ea3bd1a9eb536d974f6805e8a801882134d2c9f0c2d335c0a2de32574b280424e6b3b0d19c4a82d8b4accd17648359ea171329203fae77df0e9577a58f6cb73f02addefa2a57ae9129794eca9900b5233ade7a7798cb5147c84cd7e44fbab6f0c59161b45583bf785115e837128f6ddefe935fc7e5d82973d41d5ed2bf0c5ea19595cde71add8335b8428399bbddaf4ee3ca9ca386ceae8d8e7c0fd86feaae206f804ec550f5c2ace3971ab14f1a47c323e953f097b667c1952c4a7f55c305c16df654127e4ac023800b179895905b597963a700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 50000 in
lemma W0_eq : W0 = Nat.factorial 721 := by decide +kernel

def fl (n : ℕ) : ℕ := cond (Nat.ble n 721) (cond (Nat.ble 2 n && Nat.beq n.minFac n) 1 0) (cond (Nat.beq (Nat.gcd n W0) 1) 1 0)

lemma fl_eq {n : ℕ} (hn : n < 722 * 722) : fl n = if n.Prime then 1 else 0 := by
  rw [fl]
  rcases hb : Nat.ble n 721 with _ | _
  · rw [Bool.eq_false_iff, Ne, Nat.ble_eq] at hb
    rw [cond_false]
    have e : n.Coprime W0 ↔ n.Prime := by
      rw [W0_eq, Nat.coprime_factorial_iff (by omega : n ≠ 1)]
      constructor
      · intro hmin
        by_contra hnp
        have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
        have hle : 722 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      · intro hp
        rw [hp.minFac_eq]; omega
    by_cases hp : n.Prime
    · rw [if_pos hp, show Nat.beq (Nat.gcd n W0) 1 = true by rw [Nat.beq_eq]; exact e.2 hp]; rfl
    · rw [if_neg hp]
      have : Nat.beq (Nat.gcd n W0) 1 = false := by
        rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; exact fun h => hp (e.1 h)
      rw [this]; rfl
  · rw [cond_true]
    by_cases hp : n.Prime
    · rw [if_pos hp]
      have : (Nat.ble 2 n && Nat.beq n.minFac n) = true := by
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]; exact ⟨hp.two_le, hp.minFac_eq⟩
      rw [this]; rfl
    · rw [if_neg hp]
      have : (Nat.ble 2 n && Nat.beq n.minFac n) = false := by
        rw [Bool.eq_false_iff, Ne, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
        exact fun h => hp (Nat.prime_def_minFac.2 h)
      rw [this]; rfl

/-- Number of primes in `[b, b + c)`. -/
def ci (b c : ℕ) : ℕ := Nat.rec 0 (fun k r => r + fl (b + k)) c

lemma ci_eq (b c : ℕ) (h : b + c ≤ 722 * 722) : Nat.count Nat.Prime (b + c) = Nat.count Nat.Prime b + ci b c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [← Nat.add_assoc, Nat.count_succ, ih (by omega), Nat.add_assoc]
    show _ = Nat.count Nat.Prime b + (ci b c + fl (b + c))
    rw [fl_eq (by omega)]

/-- `π(i^2)` for `i ≤ 721`, 16 bits each. -/
def T : ℕ := 0xa828a7baa744a6cda66aa5f6a591a523a4b9a451a3e5a370a309a2aba237a1c4a15aa0f2a07ca0129faa9f3e9ece9e5e9df19d9c9d339cc49c5a9bf19b819b239aac9a3d99db996b98fc988d982697c5974e96e5968a962a95c1955c94f8948e942d93cd936092f39295923691db916b90fb909390278fc68f6a8f078e978e2e8dbf8d578ceb8c898c288bcb8b648afa8a9b8a3789ce8966890b88a2883b87e28779871386ae864585ee8591852e84cc8476841583b1834d82f58293822e81c0815e80f58095803e7fe07f7d7f1a7eba7e5d7dff7d9d7d457ce57c787c1e7bbb7b637b097ab97a5c79f57996793978dc7873782577cb7768771276bd765675f97597753a74da7483742373c47368730e72b1725571fa71a8714970e8709270356fd86f826f256ec96e726e106dbc6d5c6cff6cac6c516bf96b976b356adc6a7d6a2969ca6970691a68c4686e681667c5676c670c66b26651660065a4655064ff64af6454640263ac635e630c62b3625e620161ba6165611860b8606c60195fbb5f655f155ec25e735e1b5dc05d755d295cd05c7c5c2a5bd75b775b245acf5a805a2759d8598d593d58ed58975847580157a9575b570a56bc5663561c55cc5574552754d25482542d53de5393533e52ef529e524c520551b75173512050d6508d50444ffc4fa14f4d4f004eb44e6a4e194dce4d7c4d354ce84c9e4c4a4bfb4bad4b684b1f4ad54a8c4a4449fe49b24960491348c34875482b47df47944753470946bc4676463145e9459f4552450e44c7447b443743ec43a5435b431742c94283424441f641ad415f411b40d2408a404140093fbe3f723f253ee83e9e3e513e163dcf3d8e3d473cfd3cbc3c713c2e3bf23bb33b693b2a3aec3aaa3a673a1d39e239a0395b391738d8389a3854381837d537943754371436d236883647360535bc357c353f34fe34bb347b343c340233c7338c3349330632c532863249320d31cf31853145310930ca3091304e30132fd82f9b2f632f202ede2ea02e6a2e2f2df22db52d792d3a2d022cc42c872c472c0a2bce2b972b5a2b212aeb2aa92a732a3b2a0429c2298f2954291b28e228af2871283a27fe27cf278f275d272626ec26b3267f264d261125d5259f256c253524fa24c82491245d242c23f523bb23812351231922e022a622752241220921d12198216b213a210420d520a2206f203b20061fd81fa71f751f3f1f0e1ed31ea21e6d1e3f1e0e1de21daa1d781d4b1d1a1ce71cb71c841c541c261bf91bc41b911b5f1b301afe1ad51aa71a7f1a4f1a1c19ec19c3198e195f1936190e18dd18b018831858182a180317d517ab17821750172616fa16cb16a0166f1642161415eb15c21592156b1542151514ec14c6149a146d1447142013f213c9139e1372134e132312f912d512ad12871263123d121311ed11c711a311801154112c110010d910af108c106b1044101f0ff90fd40fb20f920f690f440f1c0efa0ed30eb50e930e6f0e480e290e010ddf0db80d940d6c0d4f0d310d0a0ce60cca0ca90c8b0c6a0c490c230c040be30bc20ba40b870b630b430b230b020ae40ac50aa90a8e0a700a4d0a2f0a1409f309d309b90998097a0958093e091e090608e908c808af088e0873085d08460828080907f007d407b8079c0784076c07550738071d070406e606cf06b306960683066e0651063a0624060b05f305da05bf05a7058f05780565054d05380523050e04fa04e404cd04b804a1048b04760461044c04350422040e03fa03e803d603c003ab039b038a03760363034f0342032b0319030b02f502e302d202c102b202a3028e02810270026102520242023402250214020701f701e701da01c901bd01b201a501990189017a016f016501560149013f01320127011b0112010700fb00f000e400db00d200c800bf00b500ac00a2009a009200890081007a007200690063005c0055004e00480042003d00360030002c00270022001e001900160012000f000b000900060004000200000000

def piSq (i : ℕ) : ℕ := Nat.land (Nat.shiftRight T (16 * i)) 65535

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma st0 : up (fun i => force (i * i + 1) fun b => force (2 * i + 1) fun c => Nat.beq (piSq (i + 1)) (piSq i + ci b c)) 0 40 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma st1 : up (fun i => force (i * i + 1) fun b => force (2 * i + 1) fun c => Nat.beq (piSq (i + 1)) (piSq i + ci b c)) 40 40 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma st2 : up (fun i => force (i * i + 1) fun b => force (2 * i + 1) fun c => Nat.beq (piSq (i + 1)) (piSq i + ci b c)) 80 40 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma st3 : up (fun i => force (i * i + 1) fun b => force (2 * i + 1) fun c => Nat.beq (piSq (i + 1)) (piSq i + ci b c)) 120 40 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma st4 : up (fun i => force (i * i + 1) fun b => force (2 * i + 1) fun c => Nat.beq (piSq (i + 1)) (piSq i + ci b c)) 160 40 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma st5 : up (fun i => force (i * i + 1) fun b => force (2 * i + 1) fun c => Nat.beq (piSq (i + 1)) (piSq i + ci b c)) 200 40 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma st6 : up (fun i => force (i * i + 1) fun b => force (2 * i + 1) fun c => Nat.beq (piSq (i + 1)) (piSq i + ci b c)) 240 40 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma st7 : up (fun i => force (i * i + 1) fun b => force (2 * i + 1) fun c => Nat.beq (piSq (i + 1)) (piSq i + ci b c)) 280 40 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma st8 : up (fun i => force (i * i + 1) fun b => force (2 * i + 1) fun c => Nat.beq (piSq (i + 1)) (piSq i + ci b c)) 320 40 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma st9 : up (fun i => force (i * i + 1) fun b => force (2 * i + 1) fun c => Nat.beq (piSq (i + 1)) (piSq i + ci b c)) 360 40 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma st10 : up (fun i => force (i * i + 1) fun b => force (2 * i + 1) fun c => Nat.beq (piSq (i + 1)) (piSq i + ci b c)) 400 40 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma st11 : up (fun i => force (i * i + 1) fun b => force (2 * i + 1) fun c => Nat.beq (piSq (i + 1)) (piSq i + ci b c)) 440 40 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma st12 : up (fun i => force (i * i + 1) fun b => force (2 * i + 1) fun c => Nat.beq (piSq (i + 1)) (piSq i + ci b c)) 480 40 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma st13 : up (fun i => force (i * i + 1) fun b => force (2 * i + 1) fun c => Nat.beq (piSq (i + 1)) (piSq i + ci b c)) 520 40 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma st14 : up (fun i => force (i * i + 1) fun b => force (2 * i + 1) fun c => Nat.beq (piSq (i + 1)) (piSq i + ci b c)) 560 40 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma st15 : up (fun i => force (i * i + 1) fun b => force (2 * i + 1) fun c => Nat.beq (piSq (i + 1)) (piSq i + ci b c)) 600 40 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma st16 : up (fun i => force (i * i + 1) fun b => force (2 * i + 1) fun c => Nat.beq (piSq (i + 1)) (piSq i + ci b c)) 640 40 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma st17 : up (fun i => force (i * i + 1) fun b => force (2 * i + 1) fun c => Nat.beq (piSq (i + 1)) (piSq i + ci b c)) 680 40 = true := by
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma st18 : up (fun i => force (i * i + 1) fun b => force (2 * i + 1) fun c => Nat.beq (piSq (i + 1)) (piSq i + ci b c)) 720 1 = true := by
  decide +kernel

lemma st (i : ℕ) (hi : i < 721) : (force (i * i + 1) fun b => force (2 * i + 1) fun c => Nat.beq (piSq (i + 1)) (piSq i + ci b c)) = true := by
  by_cases h0 : i < 40
  · exact up_sound st0 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h1 : i < 80
  · exact up_sound st1 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h2 : i < 120
  · exact up_sound st2 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h3 : i < 160
  · exact up_sound st3 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h4 : i < 200
  · exact up_sound st4 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h5 : i < 240
  · exact up_sound st5 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h6 : i < 280
  · exact up_sound st6 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h7 : i < 320
  · exact up_sound st7 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h8 : i < 360
  · exact up_sound st8 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h9 : i < 400
  · exact up_sound st9 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h10 : i < 440
  · exact up_sound st10 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h11 : i < 480
  · exact up_sound st11 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h12 : i < 520
  · exact up_sound st12 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h13 : i < 560
  · exact up_sound st13 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h14 : i < 600
  · exact up_sound st14 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h15 : i < 640
  · exact up_sound st15 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h16 : i < 680
  · exact up_sound st16 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  by_cases h17 : i < 720
  · exact up_sound st17 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  exact up_sound st18 i (List.mem_range'_1.2 ⟨by omega, by omega⟩)

lemma counted (n : ℕ) (hn : n ≤ 721) : Nat.primeCounting (n ^ 2) = piSq n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have h := st n (by omega)
    rw [force_eq, force_eq, Nat.beq_eq] at h
    have e : (n + 1) ^ 2 + 1 = (n * n + 1) + (2 * n + 1) := by ring
    rw [Nat.primeCounting, Nat.primeCounting', e, ci_eq _ _ (by nlinarith), h, ← ih (by omega)]
    rw [Nat.primeCounting, Nat.primeCounting', sq]

/-- Primality of `m < 44521`. -/
def isq (m : ℕ) : Bool := Nat.ble 2 m && Nat.blt m 44521 && Nat.beq (fl m) 1

lemma isq_sound {m : ℕ} (h : isq m = true) : m.Prime := by
  simp only [isq, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
  rw [fl_eq (by omega)] at h
  by_contra hp
  rw [if_neg hp] at h
  exact absurd h.2 (by decide)

/-- Witnesses `k` for `n = 361 + i`, 16 bits each. -/
def K : ℕ := 0x500290001000a000a00040010000100030001000d000100020004000a000a000a0011000d000a00070007002f0001003d000200050032000c002700040007000c0003000c000a0004003d0002005d00010015002f0003000d0077000d001000040015000100140011000100030010001600020007001100160004000500140009000200010029000c0032000500090002002f0007000100070003000d0002001400050003000a000900110015000d000200010001000300010005000a002f000100010045002c0003003600110009000300370001000100070029001600030037002700620002005200010005000400010004000500070004000a00030001005d004900270037000a0011000a00090001000a00320009000a000a0002000a0005000400100039000a0011002900020045003e003e0002001400150002000c0005000d00070011004900150003000d0005000d00030029000d0029000400030049000a002900070032000400110002000d001600050052000a0010000c00010003001100010001002f001600090029006400150002001a000d005c00050009000d0003000c001a0001003e003e0001001600050007000300390029000a0001002c0049003e00390003002f000300110005000c000900020005002900090007002f003e00030029000a00450001004900150002001500110011000300010007000100010007000d000a005d00290004000c0016001400020029000200030011000a00140004000c00050005000c0009001a001100010003001a00030001001100070002000400040049002f000200100052000a0010002c000d000c001500010005000300040039000100070007000400090005002900110001000c000d000700010009000500390005000d0001001500070036000a000d000900010052002c000300390001001000290015000400050002000a00140007001600030010000400010001000d00010015000400050014

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma wit : up (fun i => force (Nat.land (Nat.shiftRight K (16 * i)) 65535) fun k =>
    Nat.blt 0 k && Nat.blt k (361 + i) && isq (piSq (k + 1) - piSq k) && isq (piSq (361 + i) - piSq k)) 0 360 = true := by
  decide +kernel

end P_oeis_a238570_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a238570_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 _
  have h := P_oeis_a238570_R1_H2_R1_H2_R1_H1.up_sound P_oeis_a238570_R1_H2_R1_H2_R1_H1.wit (n - 361) (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  rw [P_oeis_a238570_R1_H2_R1_H2_R1_H1.force_eq, show 361 + (n - 361) = n by omega] at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := h
  refine ⟨_, h3, h4, ?_⟩
  rw [P_oeis_a238570_R1_H2_R1_H2_R1_H1.counted _ (by omega), P_oeis_a238570_R1_H2_R1_H2_R1_H1.counted _ (by omega), P_oeis_a238570_R1_H2_R1_H2_R1_H1.counted _ (by omega)]
  exact ⟨P_oeis_a238570_R1_H2_R1_H2_R1_H1.isq_sound h5, P_oeis_a238570_R1_H2_R1_H2_R1_H1.isq_sound h6⟩
