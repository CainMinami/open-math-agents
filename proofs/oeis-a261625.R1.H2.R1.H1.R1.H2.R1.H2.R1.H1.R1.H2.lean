import OMAReductions.R_oeis_a261625_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Step oeis-a261625.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2
Credit: @Nocitule

For every `n` in the window a small prime `6 * k + 1` with `6 * k * n + 1` prime is found by search.
-/

namespace P_oeis_a261625_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2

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

-- Trial division and its soundness proof, from oeis-a007917.R1.H1.R1.H2.R1.H2.R1 on main
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a007917.R1.H1.R1.H2.R1.H2.R1.lean
def noOddDivUp (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
      if n < d * d then true
      else (n % d != 0) && noOddDivUp n (d + 2) fuel

def isPrimeFast (n : ℕ) : Bool :=
  (n == 2) || (decide (3 ≤ n) && (n % 2 != 0) && noOddDivUp n 3 (Nat.sqrt n))

lemma noOddDivUp_sound (n : ℕ) :
    ∀ (fuel d : ℕ), Odd d → Nat.sqrt n + 1 ≤ d + 2 * fuel →
      noOddDivUp n d fuel = true →
      ∀ m : ℕ, Odd m → d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hcov _ m _ hm hmsq _
    have h1 : Nat.sqrt n + 1 ≤ m := by omega
    have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have h3 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ m * m := Nat.mul_le_mul h1 h1
    omega
  | succ k ih =>
    intro d hd hcov hres m hm hdm hmsq hdvd
    dsimp only [noOddDivUp] at hres
    split_ifs at hres with hlt
    · have h3 : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hres
      rcases eq_or_lt_of_le hdm with rfl | hlt_m
      · exact hres.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · have hd2 : Odd (d + 2) := by
          obtain ⟨j, rfl⟩ := hd
          exact ⟨j + 1, by ring⟩
        have hdm2 : d + 2 ≤ m := by
          obtain ⟨j, rfl⟩ := hd
          obtain ⟨l, rfl⟩ := hm
          omega
        exact ih (d + 2) hd2 (by omega) hres.2 m hm hdm2 hmsq hdvd

lemma isPrimeFast_sound {n : ℕ} (h : isPrimeFast n = true) : n.Prime := by
  unfold isPrimeFast at h
  rw [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · exact Nat.prime_two
  · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    rcases h with ⟨⟨hn3, hn2⟩, hno⟩
    by_contra hnp
    have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_sq : n.minFac * n.minFac ≤ n := by
      simpa [Nat.pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hm_ne2 : n.minFac ≠ 2 := by
      rintro heq
      rw [heq] at hm_dvd
      exact hn2 (Nat.mod_eq_zero_of_dvd hm_dvd)
    have hm_odd : Odd n.minFac := Nat.odd_iff.mpr (hm_prime.eq_two_or_odd.resolve_left hm_ne2)
    have hm3 : 3 ≤ n.minFac := by
      have := hm_prime.two_le
      omega
    exact noOddDivUp_sound n (Nat.sqrt n) 3 ⟨1, by ring⟩ (by omega) hno n.minFac hm_odd hm3 hm_sq hm_dvd

/-- `2400!`, written out so that the kernel does not recompute it. -/
def F0 : ℕ := 0x31c304db7e8b5ea84525cec7878cd06228925c3496e161fb80ef90f7369641710a6e7e7f51320e80c9f3e3d880ae1e32acab31bfe1b1c4a783c9841ceacac5a44882355190b902a9aa619ce28371f4ea7790c201014495a7681b3e49085e2ce9e9c347d0c75084be9d5ed9f317a05c23db9d8b637d2f7fe7baae93106795372f3002fd62e7584e47fde9210cddc6141222abbf2f3d084ac904bf3a412c72b3079a4313a1776e208e89132f21032f3cf5e08e3bd847a4eace4a9537f79dcaa2fe1ff9ea1e676abd3854057cca3f71cc00ba8b2af6596f32ae6c8a90d3ecb3b543a103cdec9c4032c33c7873a14e917039cfcf8a21d746598a0f85a3aa1b00e586b7e0234424e9e08bd23f879a1e8c293e18e06634148c3342a70fdfb6665c1fff0de868b6b1716d05febe15758ad470f14d1fe9838dfcd079b0303930dc039710012544bf79d35ebb6c7658b68e11b7af42a7cdae1196076e78726554f795ac527a036cafec93632a7b3541c35c3ed42ebdb651a0c31a1d8b7e1995853179897f1ce90b51630e5545b8bce886b9f3ef13ced3a26ad08fa304d4743d6b3001add2a599376a814a17675caad21232f599df4d026b485e16689a3d4b35efa5058bf8b25e69ac84cad0958f76e76b1e5ffda31fc1ab7ea4ce17a7a29064811b4c1ea32e3806478ff6bd30a33bb1289def33eb343b2d84ab96ab6195890927f913d7748dfa29fba2f5dee4423c4a180e279f816ac14bbb2c77fded66b7f6bc35e6dfbf77ef074b5aa2d4526cb843bde656deecdbf5c78b42339cad65b4a16f7c1f87b23f38743f6fb32e9251a8b63be2d1735e6db02b8c71fa8afc77486861b0959df2b358e1a545837a3e3ea55aa0b6fcbe3903f1d10448e739a944a6363ac15af4caf1639f36f9d4ed8d38ee52009cd7f52c757ab4ef77ed173c2d664d9a25d296279ed7442914aae80b85c57cb81e952be7205a01e8db3b949914e31574f2e5163ea6248b41c38132e289011f0f5ecc5697e25659ccf5e1ed22779d0b26035939d87ed477244fa26f25db60711e082d837e6f24fff4beadafee8179d788d0ed4801b480d9e92854c879193eff696ca275e0fc3971157d25b30df048cfc23fdd91df4d8a616230bc684a110a248e44a3ee038d76f3f8ed1520adb56634bb5f17f2ace47a6db1c2849f619589149ac85adee1da94dc7fa7c4f0f96dd9b56a326bb4820562393fb8b1a88f9bbc47a7ad0d446239cdeb27b10635447358a518672c92fcf9f4bab7fece8adf574988a3bc50c818eb2a6be4c983bf9b2305ee8b08ff00bf83693414c975ff23f87c752da0022b0d5c963fe92e41102b64fdcbe85fcd1abf876709eb3c846463673fc180de0bb1c6de7e00915af5294ea1dd9163515d13c762f76a8eeac1280220e944b1d46ca09178f4658294c6b69d49cce1a08c7a66ee46541c5b8b2307b33a4e99aa3ac99e7b09f0c218eea3558f8f3d3c7d0ff355fca0b87919cf8ddb93622c7e7059358d5b1961b0774daedcdbed45309cded3533a09222d8d838425d55aa6ed657788c233fc5d645341fb349be67eaf666f3dcfe58f22dd3d464c534ae684e11556b232fc1af23abd081acdd71f5582aadec8a205e0a30cd11c08e0f2c715bc7778878b378ef58df3bf80bb2aead232c3a15c5c27ff98292c64374adb15952c33785a7ddbef7fffaaefec4ee564db43d9670893e22da3bdefea285fe1e1b782b49b11a71e8ffa64f4b9a8785c02d2051cf7417c5e85d2a45467a505063285a3f8d28fc6963530047b59dbb0e1f0a1ef61ce3afd71dd9211208e626a18264c43004e061b747961fa673011938c9d9be979a7899125f2d8439833943e9a5586634b13180018549f57fe6b56d7dd3269c13d3493865305b050fa8de0ee1b1c490f93fbbfebf0f1e868f47c58ec2719bb48b731bf57144f4a10d02dcdd6f94d37e9188022875c50a8d8ae3868c3d431eb83ae5a06174c4e31953ec568841013facaaa9863033775040f31b06617dd332da0d47d9d1c81255f02da9f555dadf361a70a466dcaf1fbeb8733c57167a64e3fba74270ef37c375267874067e684f412e50ac1923eaca0d21173f1f15933d1e7acf521736940d2da3fdfa40f051173f4f2d6a8a60a17ae3a1bac716291d61d48e6793d804254dbd713b4e6f97ece86296a76c4031e0c1e651756b1be695216aa03ff1601dadb14ed6f6ba75310be69ab0a54d9311e9cf6dc7a6f14bfc745d647e8917cd38ff3f1f394e2ef803572607de3f9d81607e62c413166990060891304a246887b00390933962950b443bfbe7eb96d8b1a60128c7aaacf27788522c657aae9d9577dd9600b63aeed8a53943f3c50a8382926076fec8b1c9aba06524ad8d769d7b4847bf8a9c3af949bade1cd78994e1c63bc4063d46b8519fbc2b16447babb163ff57b0c8de84ac9f32b328b5201e39791652316fe141385088c6cc6234deed8ad1d999ff107b1bea0f3dceb505f16828d5653e4159208da699b17dc429e1d99d1dce41ce9228a58b80ab55d4a8f676589f765e9e509f9dc2f0b5b9be7093868731c5c8c58a65e2ddc7258090a0cd3121c1465c12ac443d6606f7da45b1ee62f1c56b2a9eb78d7b15ff7d1391251ec6929e0a9fdf949fa02c4a84a00ae1427fe8cacfeb2f1865ee14ca9c4fcaa9faa8d8025f0d3682b1145c03dda34bd9c2bb85c8da319f8e4bee2e84f42200391da3815a8ad1dc8ba698b07f360e10007f37e930a191867dc2fba5aff3b53342798f24b1d808f876dadc474bed0dfbdd02cbfd69ca929c3c1c7d0505313df8434bd12a9c6a78f3758dc48ece7888f9cf17569075b808ad18bbb64473e0677db3106b6bccdae470423f7a6bb2c2978fbe2eb0ced6c9b1394bf0fca7e7a055517d2b9730cf675651c29b7c2459e45a742578be1b99e3868fdceeec462660e30aebbb328042c7159b56fa8565745130b9f893726bf2f90eb98c4c636feb831ddff81f597a74836157a1bad80478ddcc7401c12430c7892f4694d6ee1e7e4904a7448ca6319ecdb4c6a8c0aa609cc4dd4f384438a3f4be0b1f490b95fce0e22efe0a305ab2bdb5a38890299783456b10bbcca6a9c1bb8ff0b0dc99fe031330aed1b6766ba82db53de8f21cbcec0d32160c81c102a3a3b4618c3759c386e8de99f715d5cba0c05b9e7e5a448625a1f54e649fa0fcd9afbe3c5843c030db9cb1064ee5f62281978849157332a7da3afdd7512268185e00ab215dda0c78d266cd914f31eb768fe5ccfbd3ea37be9050a25eb2870f267e9f270fefecbac80513a9c2ea10a9af63e3a85c2bd75f689b76541073777145c2a03f1b174020d7086363a42c261f2ad1d8f617046d92625514c30769de54f6810c2075f05faedcc9afa7b053752490aa2b9a17ac78f9f9e9c895165c1eafe0f7c6235a2f934ca4441fb91c9134e7d13cd50c703b05291c5d221b6b9226f84577aa62fe4876ac248755e95f5992e08554ac3b287c2dca23c3ab6142b5313367122539beecd8d4ae28fff0d094d8bbaedb58013382546f47084e1210ad1473ce268df47fbbc6a492015420dbb1bf3694fa415860bbd4daa148668e07584297d5f99ae979bcad5ea797678a818daa3740413ed60fbd35343db4cf5a4acee6ae4d8883fe59d0038901fe85af312425d4442e99f71be8c6fc2820da2856157d1648b9eb2f515532cd576a45081fa66285037300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 50000 in
lemma F0_eq : F0 = (2400).factorial := by decide +kernel

/-- Primality by a single gcd with `2400!`, for `2400 < n < 2401 ^ 2`. -/
def pg (n : ℕ) : Bool := Nat.blt 2400 n && Nat.blt n 5764801 && Nat.beq (Nat.gcd F0 n) 1

lemma pg_sound {n : ℕ} (h : pg n = true) : n.Prime := by
  simp only [pg, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  by_contra hn
  have h4 : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hn
  have h5 : n.minFac ≤ 2400 := by
    by_contra h6
    have : 2401 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
    norm_num at this; omega
  have h7 : n.minFac ∣ F0 := F0_eq ▸ Nat.dvd_factorial (Nat.minFac_pos n) h5
  have h8 : n.minFac ∣ 1 := h3 ▸ Nat.dvd_gcd h7 (Nat.minFac_dvd n)
  have h9 := Nat.minFac_eq_one_iff.1 (Nat.dvd_one.1 h8)
  omega

lemma coprime_sqrt_factorial (N : ℕ) (h : N.Prime) : N.Coprime N.sqrt.factorial := by
  rw [h.coprime_iff_not_dvd, h.dvd_factorial]
  have := Nat.sqrt_lt_self h.one_lt
  omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma all : ∀ n ∈ List.range' 6004 2001, (!(Nat.beq (n % 3) 2) || isPrimeFast (n + 1) || isPrimeFast (2 * n + 1) ||
    [1, 2, 3, 5, 6, 7, 10, 11, 12, 13, 16, 17, 18, 21, 23, 25, 26, 27, 30, 32, 33, 35, 37, 38, 40, 45, 46, 47, 51, 52, 55].any
      (fun k => isPrimeFast (6 * k + 1) && pg (6 * k * n + 1))) = true :=
  up_sound (f := fun n => (!(Nat.beq (n % 3) 2) || isPrimeFast (n + 1) || isPrimeFast (2 * n + 1) ||
    [1, 2, 3, 5, 6, 7, 10, 11, 12, 13, 16, 17, 18, 21, 23, 25, 26, 27, 30, 32, 33, 35, 37, 38, 40, 45, 46, 47, 51, 52, 55].any
      (fun k => isPrimeFast (6 * k + 1) && pg (6 * k * n + 1)))) (by decide +kernel)

end P_oeis_a261625_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a261625_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n h1 h2 h3 h4 h5
  have h := P_oeis_a261625_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2.all n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq] at h
    exact absurd h3 h
  · exact absurd (P_oeis_a261625_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2.isPrimeFast_sound h) h4
  · exact absurd (P_oeis_a261625_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2.isPrimeFast_sound h) h5
  · obtain ⟨k, hk, hg⟩ := List.any_eq_true.1 h
    have hk2 : 0 < k ∧ k ≤ 55 := (by decide : ∀ k ∈ [1, 2, 3, 5, 6, 7, 10, 11, 12, 13, 16, 17, 18, 21, 23, 25, 26, 27, 30, 32, 33, 35, 37, 38, 40, 45, 46, 47, 51, 52, 55], 0 < k ∧ k ≤ 55) k hk
    rw [Bool.and_eq_true] at hg
    exact ⟨k, hk2.1, by omega, P_oeis_a261625_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2.isPrimeFast_sound hg.1,
      P_oeis_a261625_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2.coprime_sqrt_factorial _ (P_oeis_a261625_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2.pg_sound hg.2)⟩
