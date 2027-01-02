import OMAReductions.R_OeisA218656_conjecture_3_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Parts of this file are adapted from the merged proof of OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1
-- by @PythonProgrammer77: https://github.com/lefttosolve2/open-math-agents/commit/2b39e7811dc3d5d42b9c7c62fbbae1808064efec

-- Adapted from the proof of OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H2.R1.H1
-- Credit: @oneski
/-!
# OEIS A218656, conjecture 3, for 729 ≤ n ≤ 1456

Thomas Ordowski proposed the eighth-power variant. Mauro Fiorentini
reported a numerical check through 2n+1 = 10^6 at https://oeis.org/A218656.

We reuse the Lucas certificate checker from the preceding intervals 65–728,
with the primality bound raised from 2^80 to 2^86 and a gcd-based test for the small primes.
Each new row gives x and a certificate for the primality of x^8+(2*n+1-x)^8.
The kernel checks the bounds, coprimality and primality in blocks of seven.
Splitting the interval at block boundaries selects the proof for each n.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1.lean#L9-L11 (via LTS Wiki)
private def mpow (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, e => ((mpow p a n (e/2))^2 * a^(e%2)) % p

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1.lean#L13-L23 (via LTS Wiki)
private lemma mpow_eq (p a n e : ℕ) (h : e < 2^n) :
    (a : ZMod p)^e = ↑(mpow p a n e) := by
  induction n generalizing e with
  | zero =>
    simp only [pow_zero] at h
    simp [mpow, show e = 0 by omega]
  | succ n ih =>
    rw [pow_succ] at h
    rw [mpow, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ← ih (e/2) (by omega), ← pow_mul, ← pow_add,
      show e / 2 * 2 + e % 2 = e by omega]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1.lean#L26-L28 (via LTS Wiki)
private inductive Cert where
  | small (p : ℕ)
  | node (p a : ℕ) (factors : List (Cert × ℕ))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1.lean#L30-L32 (via LTS Wiki)
private def value : Cert → ℕ
  | .small p => p
  | .node p _ _ => p

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1.lean#L34-L36 (via LTS Wiki)
private def product : List (Cert × ℕ) → ℕ
  | [] => 1
  | (c,e) :: cs => value c ^ e * product cs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1.lean#L38-L48 (via LTS Wiki)
private lemma factor_hit {q : ℕ} (hq : q.Prime) (cs : List (Cert × ℕ))
    (hd : q ∣ product cs) : ∃ ce ∈ cs, q ∣ value ce.1 := by
  induction cs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons ce cs ih =>
    obtain ⟨c,e⟩ := ce
    rw [product] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · exact ⟨(c,e), List.mem_cons_self, hq.dvd_of_dvd_pow h⟩
    · obtain ⟨x,hx,hq⟩ := ih h
      exact ⟨x,List.mem_cons_of_mem _ hx,hq⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1.lean#L50-L56 (via LTS Wiki)
-- The gcd-based leaf tests below (shortMultiple, commonMultiple, leafOK, short_checked,
-- common_checked, leafOK_prime) are adapted from the ECPP verifier in the proof of
-- oeis-a113890.R1.H1.R1.H4 (its shortTest/midTest pattern).

private def shortMultiple : ℕ := 13353756090997411579403749204440236542538872688049072000

private def commonMultiple : ℕ := 0x165d0f09d97c66797b2ee65ba85697c957c147bb1ffb2587188c75fb2507c9d96b7212faec6f3b5816b681cea14faaac4250d4ba94fdca3ab18c11a087913d45b1793a881d539a45bad82c879279a62988fdf0be27104ce652a41fd626386decabdddee3e2a7ef2379b125b5d64ef16a3d05eb199440e45c6a12301b8e56dfb43d874c5099a53d9075e0cfb98b448755fdd3427b0d90d90a8037cb4d926f6b9b90d065524519fd92e2183a6c705d9df2e36ba01891d8fe44f5708dc2cd6a3980df0e94c66d8322083966910eb1e60209b392c15f7ba03bc0598ad68ffb87407e932c73a8229c0e1523b129751f354eaadf780d5623c3ca69e356a0925b946a536a64cffb9ce71fb785af3334a844aee3f7c1306e21316fe962b354fafe86e39a5c9b27a4c811fd3fddfd6f703e16c73223c6b5e3f43aa3fd26cdc0534bf46aca1b6f8e659e457e66c37c5245034c69e509507d7168063fbf2cb3091ac90a7c74661ea8d9f49fd228d8dc88445f8aa6d4b505af713ace13c4cfdd0533fb005f13148b59700f13f570bdfe78e496e8caa03b53292ff8589c6d8670e28c420798854213615df32aba31783d10cd4e2054bd17f9a95c2ac4bbf65692abd5eb562a5a81694674e54f7b3dcd01bd3df1e1c54aa808a49ea0ee522cfb78f6b262f5c1b94302b6caf1f2b911be89b7d00da43a762844663b6547d9c9586e8ae79974eb4f79194c0c37dc94a4d6533fa27aaf0ae98b3e8bb5191845f9ea69f83c6216da552a78db869361b9fbb53ec11b7fe877f429d40a2c62f38f54464813fb861b5aa09e21103246eb505234329913dda252359d9f860fd58f58ea01e70acd5a6d173a763ca5a16c81d2c6e2e47f87a65b80c2729789dd259232b7d8bc971225092299d3b44ab98c69bae3e935c2492e1de0ddcf3f08d1dd14245f4db2d9e27e2184fa4df678cbcf56645d26a1a53d6760ce15d7b02a6c43b1019d2b2baff58d63b4d80716ae9224f2b209aace10f67b1d050c42cbbb3444934238e2d8abcdcaa20bf37598cb77b87f4b000064c8798d18e4b6d5c631ca8e6577723e89092d195c446efbf6399aee2a24cfc836fde8422c45549eb9edb8eeec75fabbf5321c69aec8cf157a8a7609665d82dc7b9c862ff27550e8108385eeb31d4028a3cf05f78d451b4f4b84039fba30b15604bf47191e31bd9263ad1de73f8317c8d6e4ccf3708ad11038b2000018bdc00bd2743113a3f4477e80024b3c3042b564d72fc229ae5ff9afb0abc21e14584e625002bad5a4d2240fe3393fd23556a0eb55a87763ac93217c0c54bac7f9830fc35551eebf5aa2dbbe59fa1b8b56bda24a5af2f833baa0a7aff6fe1e93a2e267e1d290bf13301e71987c5a058cdc1dacb090b37f11220904a0203d872850c2864bc76404367a0134c65cd4ee53d090bda07df56e53e928fb852610bdde1059001453030939011a0cc990bacf7d24a71b331add2dbeec79fe9e39860692f406911a603295ee5699ace033eb4112adf0f7ec0e12ac87b17650a2f1b2384e2b292d58b5fb62951120de94174246c12d034c463a5a2da21a7f41043147d8361586c5b08b33087be85f7085c68ee17b3728c2946948508a9055d566bcfab9acec606891e28d68e6e3f6269e1347d1e5fa660d21c20cd1c8e96c65cffc63d78b1a67ccb9e2f63690f88b1ac48965d1d7ef9c96db7d829b43b8e04095e28e7c107006fa8a2fb2c7b84ae4a864f03a279318dafc58806867f50bd3ae7537c089fbc3cc0534514c4e9be348d52f2e7bc9bf67e5dc0d0ecdd3c614bae0888b8217293b72aade393f5e137c657c2fb4976ee91b1bf4d3827ea3d7562bd0a85ed82e88278124685f305f0aed9f90f999acd9cffefc6da7cc643aea515116de8de467545b5116fe01e44a0aecdb582e5dda023f33a3835b2231d020b3c21a1122cf89b359eac400e895783b0fe5c33f6667b9131dfb85ca6d0dc4540d546c76e7e37bf51f2c85fcb5f93c8af2e9322604c17a39136e614bc77464c711fe8e2a2f6fa88403205db2f155a486a3367f122ea4df43acd655a21fc0e4de5b29d1017dfee50f60407836c7c4f4c5f14bfc995fedee2d9ba4381345ebce2ae48a12f3fc97fc15eb3ccafb783e6a3214b991d5ae424c153c1d3acd332e076662f674fba972bade5ebea38ffc891d071d71aa0b9859fc4041c7573f2322c5f01ffd7b6e455934a496a4ed2af7dd1c7d12598d611ecbf547bb3ccbbff855ab96c2ae1689ef2eadd67873df9d954732c2fee2110688f7360093c3c5696b78add14f5c53f7fdbb120648fc171df693ce99b3c73f19e9933849b44a087f6129db3d543aff1af9a0c98d2c6b709e8d6acfa969faed44c6da4c131c2315c5e22af10b981e33aa96f5c2dc68bf039fffa6eb1041bb11776d1a03a61d998cd09c206859a0b445c2147a26f0358e152b2e9bb1ea3abb23a8480fbb6b1d1fc61dd1c2f52f4d2cecfc77d6c223ff6fec633cca06ed7b9fb9e3d15c4a6e50de710bb8a0319a57d98cb50c39684dad86ecbcefd71272473d806c9a400606822bd0167e455d29261275e8d9b576c1ad42c794d5b37b43b97b32bd3a5324cf5652f3f63fa8edaa7e182a8e0079621ffaffadfadfcf08b76476e4e1586f1993e56c7ac0e6203b1a496f0443726b73552ba0a6992bb05935b709cf493d824d5b23f3e90958000b5cfbe8c2b0ed99141134c53ac39783ed4d2139d0c293660102cf12858df3048f68a195cfa4768037d35fce14a2276036affd696da4d0c363cdb1d3aa8bbecc8d90fb51211f5af8667781a1d4ed0c828e3a44220a15ff16dd9703fb3ad6323f3258caafc9796914d80d8d020c535a1fb43fe847a070c6dd88bc25948221236950bb6770704c9e59121c33e6ce41c5da2a2a8eff3e5ffbc3048cae5eff1f11ab45313cf5d804030facb57624059df36c304b06fd72681ec0f1d7415ee84d78787184262cdc237ca8f49534c0bf036f29e6a3881a121dd0c140b16468e51f50fa1b8fce7812f22f94805b040f25c8482dc95fb92a43e01cfba80ac49668f9aee2414d27c1676a05a7067f1dd4d114e1b25b1dcd1e05cd968d3147731ab48dd351c9008897cd72ba506cc2789c259109ed951202f1dd490982099b954079c1f35332d8af003a941dd01c1d8afb1adf49f5e78f9c74e38c52bf247cd9c825877bcb7031c97c73a2e7c31b681dc381ebaf022d7bffe9d466366199318e40f22105afdfc031d99f45e58193ee3f9885a7a54319fdb1c39cd2c386a78790066923c704cb6596afac5b8ecacdb9dccff5e8e37d97836a536ae04c6824ac30cde8a32aa589e913ef87a3f052bc9d7a11aca8e7a8e9b6a440044f6a4c2e43fbe2b552af8a16cc0a392b24207269f49a9e602ac4693cf8b869abeaccc1577e85fc6a034710ed55de172f2fffe87042e92aebd720145bcc1f09b2145e043e6e3d1430e31020c40bb8bab7fc4e3d39ffb630d6acb110fc74a2343f00912e2c2d182e4f4f091ab26375971a7548966df7bca1da318ed9b22e1e5b52e7db7d9dd7efa53b90485df1a22e7323f612260b79069d007fa01a65fcd3e12b236812a2060bd328f2e131971212f181143a86e8cfbba000cf17ca3c39572629aaf4a87a0964703bb6827ba146220d28cf45e7f7dc2d77ad4ad6a9ba86be1d9b5feabcabf385f19a6f429c4e508134adbb4c895ddd65186bf368cf5932665dcf638c63e7d4cdfa1439d63f208c8a00c38b30c3ebcc9a2bf6eb9ab4e227e4931d652e215731f5f2400e615de0124d9915b9bd92f3eebfba3353130d5750c6797781efd5a870b051f89d3b62ad7b4c9623c7d54921f6d0ca74845816831353359f88a7b091a33a4ea6460cd369df986c40d37bc2a59ac2b045a349e4a6c664bdb5a55e90378ab20afbc97a54ef8c9555a3ee90b1e4ec8d18b5d535d773a80fa677760c7b1d38c01513de9b36339156a751a6bc12115f7f13fa4580d4cb5907fac59dea7cab27158409622d55e788c6bd0a1f1c1cbb69282f87d01959724f3b3ca524471f738aae755dc708abd8df14611377435839c1b4a0bdea93ef69d142563258e070c545f23ee04f3c854c1372a320de091c75acc3d5e5e233ce946b5765ac80fc1b741292ac0cde7a8052b8945bf8b1ebb26b21a92e27acbdce1f8c84000

private def leafOK (p : ℕ) : Bool :=
  if p ≤ 128 then decide p.Prime
  else if p ≤ 16384 then Nat.gcd p shortMultiple == 1
  else decide (p < 268435456) && (Nat.gcd p commonMultiple == 1)

set_option maxRecDepth 70000 in
set_option maxHeartbeats 10000000 in
private theorem short_checked :
    ((List.range 128).all fun i => shortMultiple % (i+1) == 0) = true := by decide +kernel

set_option maxRecDepth 70000 in
set_option maxHeartbeats 10000000 in
private theorem common_checked :
    ((List.range 16384).all fun i => commonMultiple % (i+1) == 0) = true := by decide +kernel

private theorem leafOK_small {p : ℕ} (hp : p ≤ 128) (h : decide p.Prime = true) : p.Prime :=
  of_decide_eq_true h

private theorem leafOK_short {p : ℕ} (hgt : ¬ p ≤ 128) (hle : p ≤ 16384)
    (h : (Nat.gcd p shortMultiple == 1) = true) :
    p.Prime := by
  simp only [beq_iff_eq] at h
  by_contra hc
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : p ≠ 1)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hc
  change q^2 ≤ p at hs
  have bound : q ≤ 128 := by nlinarith [hle]
  have hq0 := hq.pos
  have hmem : q-1 ∈ List.range 128 := List.mem_range.mpr (by omega)
  have div := List.all_eq_true.mp short_checked (q-1) hmem
  have dq : q ∣ shortMultiple := Nat.dvd_of_mod_eq_zero (by simpa [Nat.sub_add_cancel hq0] using div)
  have bad := Nat.dvd_gcd (Nat.minFac_dvd p) dq
  exact hq.not_dvd_one (h ▸ bad)

private theorem leafOK_mid {p : ℕ} (hp : ¬ p ≤ 16384) (h : (decide (p < 268435456) && (Nat.gcd p commonMultiple == 1)) = true) :
    p.Prime := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hlt, hg⟩ := h
  by_contra hc
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : p ≠ 1)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hc
  change q^2 ≤ p at hs
  have bound : q ≤ 16384 := by nlinarith [hlt]
  have hq0 := hq.pos
  have hmem : q-1 ∈ List.range 16384 := List.mem_range.mpr (by omega)
  have div := List.all_eq_true.mp common_checked (q-1) hmem
  have dq : q ∣ commonMultiple := Nat.dvd_of_mod_eq_zero (by simpa [Nat.sub_add_cancel hq0] using div)
  have bad := Nat.dvd_gcd (Nat.minFac_dvd p) dq
  exact hq.not_dvd_one (hg ▸ bad)

private theorem leafOK_prime {p : ℕ} (h : leafOK p = true) : p.Prime := by
  unfold leafOK at h
  split at h
  · rename_i hp
    exact leafOK_small hp h
  · rename_i h1
    split at h
    · rename_i h2
      exact leafOK_short h1 h2 h
    · rename_i h2
      exact leafOK_mid h2 h

private def ok : ℕ → Cert → Bool
  | 0, _ => false
  | _+1, .small p => leafOK p
  | d+1, .node p a cs =>
    decide (1 < p ∧ p < 2^86 ∧ product cs = p-1 ∧ mpow p a 86 (p-1) = 1) &&
    cs.all (fun ce => ok d ce.1 &&
      decide (mpow p a 86 ((p-1)/value ce.1) % p ≠ 1))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1.lean#L58-L78 (via LTS Wiki)
private theorem ok_prime (d : ℕ) (c : Cert) (hc : ok d c = true) :
    (value c).Prime := by
  induction d generalizing c with
  | zero => simp [ok] at hc
  | succ d ih =>
    cases c with
    | small p => exact leafOK_prime hc
    | node p a cs =>
      simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      obtain ⟨⟨hp,hu,he,hpow⟩,hcs⟩ := hc
      refine lucas_primality p a ?_ ?_
      · rw [mpow_eq p a 86 _ (by omega), hpow, Nat.cast_one]
      intro q hq hd heq
      obtain ⟨ce,hce,hdv⟩ := factor_hit hq cs (he.symm ▸ hd)
      have hw := hcs ce hce
      have eq : q = value ce.1 := (Nat.prime_dvd_prime_iff_eq hq (ih ce.1 hw.1)).mp hdv
      subst q
      rw [mpow_eq p a 86 _ ((Nat.div_le_self _ _).trans_lt (by omega))] at heq
      apply hw.2
      exact (ZMod.val_natCast _ _).symm.trans
        ((congrArg ZMod.val heq).trans (by simpa using ZMod.val_natCast_of_lt hp))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1.lean#L80-L81 (via LTS Wiki)
private def good (n : ℕ) : Prop :=
  ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ x.Coprime (2*n+1) ∧ (x^8+(2*n+1-x)^8).Prime

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1.lean#L83-L87 (via LTS Wiki)
private def checkRows (n : ℕ) : List (ℕ × Cert) → Bool
  | [] => true
  | (x,c) :: xs =>
    decide (1 ≤ x ∧ x ≤ n ∧ Nat.gcd x (2*n+1) = 1 ∧ value c = x^8+(2*n+1-x)^8) &&
      ok 8 c && checkRows (n+1) xs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eb02bf2e660f701a3551a1a2b4cc844888c67a6/proofs/OeisA218656.conjecture_3.R1.H2.R1.H1.R1.H1.lean#L89-L101 (via LTS Wiki)
private lemma rows_sound {n : ℕ} {xs : List (ℕ × Cert)}
    (h : checkRows n xs = true) (m : ℕ) (lo : n ≤ m) (hi : m < n+xs.length) : good m := by
  induction xs generalizing n with
  | nil => simp at hi; omega
  | cons row xs ih =>
    obtain ⟨x,c⟩ := row
    simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases lo.eq_or_lt with he | hlt
    · subst m
      obtain ⟨⟨⟨hx,hy,hg,eq⟩,hc⟩,_⟩ := h
      exact ⟨x,hx,hy,hg,eq ▸ ok_prime 8 c hc⟩
    · simp only [List.length_cons] at hi
      exact ih h.2 (by omega) (by omega)

private def rows729 : List (ℕ × Cert) :=
  [(1,(.node 20420209427679362525020417 5 [((.small 2),8),((.small 3),48)])),
   (214,(.node 5846984661396285054102017 3 [((.small 2),9),((.small 43),1),((.small 4933),1),((.small 16603),1),((.small 162457),1),((.small 19959857),1)])),
   (2,(.node 20758775276070200872112737 11 [((.small 2),5),((.small 3),1),((.small 7),1),((.small 19891),1),((.small 64661),1),((.small 165559),1),((.small 145071007),1)])),
   (14,(.node 19648947827677965195170657 3 [((.small 2),5),((.small 9283),1),((.small 251098579),1),((.node 263424834419 2 [((.small 2),1),((.small 59),1),((.small 8707),1),((.small 256393),1)]),1)])),
   (62,(.node 15184853067649398480975521 3 [((.small 2),5),((.small 5),1),((.small 2777),1),((.small 82781),1),((.small 2774207),1),((.small 148814483),1)])),
   (374,(.node 2067251809735128814872001 13 [((.small 2),6),((.small 3),1),((.small 5),3),((.small 6337),1),((.small 103704427),1),((.small 131069347),1)])),
   (663,(.node 219007526896808398019137 5 [((.small 2),6),((.small 3),1),((.small 17),1),((.small 15923),1),((.small 38859001),1),((.small 108440713),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked729 : checkRows 729 rows729 = true := by decide +kernel

private def rows736 : List (ℕ × Cert) :=
  [(172,(.node 8207642148374023472189537 3 [((.small 2),5),((.small 12101),1),((.small 213391),1),((.small 812191),1),((.small 122296183),1)])),
   (537,(.node 606185267988826458906817 10 [((.small 2),6),((.small 3),1),((.small 67),1),((.small 521869),1),((.small 607151),1),((.small 148720601),1)])),
   (122,(.node 11363558801039646877694561 3 [((.small 2),5),((.small 5),1),((.small 97),1),((.small 2502371),1),((.small 10367023),1),((.small 28223891),1)])),
   (77,(.node 14927397889426769053301537 3 [((.small 2),5),((.small 23279),1),((.small 311957),1),((.small 594793),1),((.small 107996387),1)])),
   (168,(.node 8833195446779066615306497 5 [((.small 2),8),((.small 3),2),((.small 13),2),((.small 1031),1),((.small 104664409),1),((.small 210228199),1)])),
   (586,(.node 433026436516489395830017 29 [((.small 2),8),((.small 3),2),((.small 13),1),((.small 26633),1),((.small 15433967),1),((.small 35171503),1)])),
   (376,(.node 2288380252944332901491297 3 [((.small 2),5),((.small 83),1),((.small 367),1),((.small 991),1),((.small 44834057),1),((.small 52838729),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked736 : checkRows 736 rows736 = true := by decide +kernel

private def rows743 : List (ℕ × Cert) :=
  [(604,(.node 387273708403197104620577 3 [((.small 2),5),((.small 131),1),((.small 281),1),((.small 107941),1),((.small 636613),1),((.small 4784411),1)])),
   (274,(.node 4749119839014184539052801 14 [((.small 2),8),((.small 3),1),((.small 5),2),((.small 59),1),((.small 359),1),((.small 419),1),((.small 384299),1),((.small 72524069),1)])),
   (199,(.node 7764263160055093837594817 3 [((.small 2),6),((.small 37),1),((.small 101),1),((.small 189353),1),((.small 824843),1),((.small 207851753),1)])),
   (745,(.node 192893497654060945122881 3 [((.small 2),6),((.small 5),1),((.small 80369),1),((.small 33552403),1),((.small 223540087),1)])),
   (329,(.node 3416692164733517060117057 3 [((.small 2),6),((.small 11),1),((.small 23),1),((.small 9473),1),((.small 59743),1),((.small 87743),1),((.small 4249309),1)])),
   (590,(.node 472675470303882282594401 6 [((.small 2),5),((.small 5),2),((.small 12893),1),((.small 35747),1),((.small 80747),1),((.small 15876439),1)])),
   (289,(.node 4595021647549091766868481 3 [((.small 2),9),((.small 5),1),((.small 3322073),1),((.small 19454467),1),((.small 27772763),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked743 : checkRows 743 rows743 = true := by decide +kernel

private def rows750 : List (ℕ × Cert) :=
  [(214,(.node 7527116347402739826749377 7 [((.small 2),6),((.small 3),1),((.small 3239141),1),((.small 106648163),1),((.small 113486491),1)])),
   (32,(.node 21923070568615684465332737 3 [((.small 2),9),((.small 67),1),((.small 3760759),1),((.small 4108891),1),((.small 41357711),1)])),
   (703,(.node 230811526824195209833217 3 [((.small 2),8),((.small 848119),1),((.small 7149691),1),((.small 148687159),1)])),
   (680,(.node 264514691015994956915681 3 [((.small 2),5),((.small 5),1),((.small 691001),1),((.small 18916181),1),((.small 126478783),1)])),
   (194,(.node 8941412276125584035892641 3 [((.small 2),5),((.small 5),1),((.small 83071),1),((.small 316717),1),((.small 1282739),1),((.small 1655873),1)])),
   (437,(.node 1771578564137428538995297 5 [((.small 2),5),((.small 3),1),((.small 71),1),((.small 239857),1),((.small 18114077),1),((.small 59822179),1)])),
   (3,(.node 27028103812713120100006561 7 [((.small 2),5),((.small 3),1),((.small 5),1),((.small 23946553),1),((.small 26413351),1),((.small 89024149),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked750 : checkRows 750 rows750 = true := by decide +kernel

private def rows757 : List (ℕ × Cert) :=
  [(301,(.node 4717975663653117683469857 3 [((.small 2),5),((.small 1597),1),((.small 1018207),1),((.small 3540829),1),((.small 25607063),1)])),
   (70,(.node 19219772776403155239367361 3 [((.small 2),6),((.small 5),1),((.small 9433),1),((.small 56081),1),((.small 817933),1),((.small 138808147),1)])),
   (470,(.node 1468617220365179241361601 3 [((.small 2),6),((.small 5),2),((.small 53),1),((.small 337),1),((.small 14449),1),((.small 16699),1),((.small 212987741),1)])),
   (16,(.node 26320370565825989607857921 3 [((.small 2),8),((.small 5),1),((.small 157889),1),((.small 32483987),1),((.node 4009228673 3 [((.small 2),7),((.small 53),1),((.small 590983),1)]),1)])),
   (673,(.node 314574864377897404679681 3 [((.small 2),9),((.small 5),1),((.small 7043),1),((.small 8117),1),((.small 332617),1),((.small 6462289),1)])),
   (573,(.node 686297331277121725535137 5 [((.small 2),5),((.small 3),1),((.small 7),1),((.small 31),1),((.small 37),1),((.small 197),1),((.small 27010541),1),((.small 167332427),1)])),
   (661,(.node 352774801353759832526177 3 [((.small 2),5),((.small 281),1),((.small 20693),1),((.small 10548647),1),((.small 179730193),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked757 : checkRows 757 rows757 = true := by decide +kernel

private def rows764 : List (ℕ × Cert) :=
  [(317,(.node 4656187598503435512671137 5 [((.small 2),5),((.small 3),1),((.small 18918071),1),((.small 32237437),1),((.small 79528333),1)])),
   (587,(.node 644728217054193012855137 3 [((.small 2),5),((.small 11),1),((.small 458599),1),((.small 19187717),1),((.small 208150571),1)])),
   (4,(.node 29871696166742903985186497 3 [((.small 2),6),((.small 1039),1),((.small 2554481),1),((.small 3330739),1),((.small 52798439),1)])),
   (61,(.node 22283318520847164305949857 3 [((.small 2),5),((.small 1517261),1),((.small 20263379),1),((.node 22649453507 2 [((.small 2),1),((.small 83),1),((.small 136442491),1)]),1)])),
   (405,(.node 2697043722440844008776801 7 [((.small 2),5),((.small 3),1),((.small 5),2),((.small 163),1),((.small 92671),1),((.small 650479),1),((.small 114369971),1)])),
   (743,(.node 254055045558618766284737 3 [((.small 2),6),((.small 2092693),1),((.small 41782331),1),((.small 45399353),1)])),
   (544,(.node 983920420075336848791777 3 [((.small 2),5),((.small 14923),1),((.small 77081),1),((.small 396547),1),((.small 67408063),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked764 : checkRows 764 rows764 = true := by decide +kernel

private def rows771 : List (ℕ × Cert) :=
  [(721,(.node 281463643060129456845697 10 [((.small 2),7),((.small 3),2),((.small 67),1),((.small 1103),1),((.small 1579),1),((.small 188369),1),((.small 11115473),1)])),
   (148,(.node 14506787713511545123198817 3 [((.small 2),5),((.small 11783),1),((.small 32999),1),((.small 32349797),1),((.small 36040687),1)])),
   (139,(.node 15446185364876171131283297 3 [((.small 2),5),((.small 2531),1),((.small 953171),1),((.small 2999827),1),((.small 66697889),1)])),
   (491,(.node 1573326206459068652304737 3 [((.small 2),5),((.small 11),1),((.small 103),1),((.small 346111),1),((.small 767153),1),((.small 163433657),1)])),
   (449,(.node 2176619272040417161613057 3 [((.small 2),8),((.small 467),1),((.small 6661),1),((.small 21690703),1),((.small 126012191),1)])),
   (769,(.node 265029917933327599015937 3 [((.small 2),11),((.small 7),1),((.small 11483),1),((.small 12438473),1),((.small 129432839),1)])),
   (277,(.node 7116213116906763941310817 5 [((.small 2),5),((.small 3),1),((.small 13538353),1),((.node 5475349916476457 3 [((.small 2),3),((.small 7187),1),((.small 23687),1),((.small 4020353),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked771 : checkRows 771 rows771 = true := by decide +kernel

private def rows778 : List (ℕ × Cert) :=
  [(239,(.node 9105919146832706508240257 3 [((.small 2),7),((.small 31),1),((.small 941489),1),((.small 31671317),1),((.small 76961009),1)])),
   (313,(.node 5809666797590798523077057 3 [((.small 2),6),((.small 397),1),((.small 9391),2),((.small 623633),1),((.small 4157459),1)])),
   (619,(.node 641576041805148525692257 5 [((.small 2),5),((.small 3),1),((.small 1907),1),((.small 25793),1),((.small 719413),1),((.small 188862647),1)])),
   (95,(.node 21567928979201073876102401 3 [((.small 2),8),((.small 5),2),((.small 7681),1),((.small 32441),1),((.small 241793),1),((.small 55933597),1)])),
   (193,(.node 12555469504879753453159937 3 [((.small 2),9),((.small 59),1),((.small 757),1),((.small 4201),1),((.small 3529817),1),((.small 37026293),1)])),
   (288,(.node 7160893690964929245075457 5 [((.small 2),11),((.small 3),2),((.small 131),1),((.small 37997),1),((.small 1150073),1),((.small 67865453),1)])),
   (607,(.node 751930102978273216093697 3 [((.small 2),9),((.small 383),1),((.small 207241),1),((.small 1224809),1),((.small 15106529),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked778 : checkRows 778 rows778 = true := by decide +kernel

private def rows785 : List (ℕ × Cert) :=
  [(167,(.node 15098606954506325869181377 7 [((.small 2),6),((.small 3),1),((.small 11),1),((.small 3413),1),((.small 28429),1),((.small 375209),1),((.small 196368511),1)])),
   (477,(.node 2084697851743329996563617 5 [((.small 2),5),((.small 3),1),((.small 613),1),((.small 582013),1),((.small 2554261),1),((.small 23829419),1)])),
   (349,(.node 5104374000265738601001377 3 [((.small 2),5),((.small 397),1),((.small 9323),1),((.small 184075327),1),((.small 234126589),1)])),
   (224,(.node 11230073996711497259708737 5 [((.small 2),6),((.small 3),2),((.small 7300577),1),((.small 47316847),1),((.small 56440019),1)])),
   (353,(.node 5104395008932291948174337 3 [((.small 2),10),((.small 43),1),((.small 199),1),((.small 4493),1),((.small 3413507),1),((.small 37982677),1)])),
   (1,(.node 38837985533607961600000001 3 [((.small 2),16),((.small 5),8),((.small 79),8)])),
   (653,(.node 592642007660108769948961 7 [((.small 2),5),((.small 3),1),((.small 5),1),((.small 264443),1),((.small 42644411),1),((.small 109485599),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked785 : checkRows 785 rows785 = true := by decide +kernel

private def rows792 : List (ℕ × Cert) :=
  [(466,(.node 2460556650517034872475137 5 [((.small 2),9),((.small 3),1),((.small 4721107),1),((.small 6301187),1),((.small 53848789),1)])),
   (671,(.node 536731244677236824333057 3 [((.small 2),8),((.small 61),1),((.small 2099),1),((.small 9209),1),((.small 100799),1),((.small 17640299),1)])),
   (507,(.node 1882895586664360027735777 10 [((.small 2),5),((.small 3),1),((.small 1373),1),((.small 178601),1),((.small 368129),1),((.small 217270393),1)])),
   (415,(.node 3659005075091204022854401 11 [((.small 2),8),((.small 3),2),((.small 5),2),((.small 3323),1),((.small 5261),1),((.small 1641797),1),((.small 2213209),1)])),
   (607,(.node 911766324444280508448257 3 [((.small 2),9),((.small 11),1),((.small 137),2),((.small 173),1),((.small 193),1),((.small 242261),1),((.small 1066333),1)])),
   (353,(.node 5662278930456739232357377 5 [((.small 2),10),((.small 3),1),((.small 383),1),((.small 607),1),((.small 4441),1),((.small 305749),1),((.small 5838977),1)])),
   (100,(.node 25221702744408493900762561 11 [((.small 2),6),((.small 3),2),((.small 5),1),((.small 1916269),1),((.small 21766007),1),((.small 209964889),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked792 : checkRows 792 rows792 = true := by decide +kernel

private def rows799 : List (ℕ × Cert) :=
  [(742,(.node 382851071862912821492417 3 [((.small 2),6),((.small 349),1),((.small 1056541),1),((.small 2932577),1),((.small 5532083),1)])),
   (214,(.node 13696570209290398127975777 3 [((.small 2),5),((.small 23),1),((.small 229),1),((.small 1361),1),((.small 5801),1),((.small 1005751),1),((.small 10234039),1)])),
   (1,(.node 43381053442759856621158657 11 [((.small 2),8),((.small 3),16),((.small 89),8)])),
   (151,(.node 19976309499419514300771137 3 [((.small 2),6),((.small 2009543),1),((.small 13638307),1),((.node 11388788249 3 [((.small 2),3),((.small 2447),1),((.small 581773),1)]),1)])),
   (459,(.node 3018690868066121977447777 5 [((.small 2),5),((.small 3),1),((.small 17),1),((.small 75109),1),((.small 138459001),1),((.small 177862877),1)])),
   (485,(.node 2550657095903337815116001 6 [((.small 2),5),((.small 5),3),((.small 251),1),((.small 25939),1),((.small 9209203),1),((.small 10635137),1)])),
   (344,(.node 6640881692418282890676257 3 [((.small 2),5),((.small 7),3),((.small 225079),1),((.small 27128083),1),((.small 99089483),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked799 : checkRows 799 rows799 = true := by decide +kernel

private def rows806 : List (ℕ × Cert) :=
  [(543,(.node 1725744036243900087705601 14 [((.small 2),13),((.small 3),2),((.small 5),2),((.small 388541),1),((.small 982841),1),((.small 2451793),1)])),
   (1,(.node 46049852459754457733120257 5 [((.small 2),8),((.small 3),8),((.small 269),8)])),
   (1,(.node 46508341369269031687684097 3 [((.small 2),32),((.small 101),8)])),
   (11,(.node 44698027183765922324601697 5 [((.small 2),5),((.small 3),1),((.small 15559),1),((.small 23581),1),((.small 13265123),1),((.small 95666953),1)])),
   (487,(.node 2737830880393461637914817 10 [((.small 2),6),((.small 3),5),((.small 29),1),((.small 1997),1),((.small 26661611),1),((.small 114013931),1)])),
   (362,(.node 6393530252515142758482977 3 [((.small 2),5),((.small 151),1),((.small 389),1),((.small 4457),1),((.small 3334943),1),((.small 228840637),1)])),
   (731,(.node 489571618024334161599457 5 [((.small 2),5),((.small 3),1),((.small 31),1),((.small 53),1),((.small 319351),1),((.small 430723),1),((.small 22565299),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked806 : checkRows 806 rows806 = true := by decide +kernel

private def rows813 : List (ℕ × Cert) :=
  [(347,(.node 7205969605286740588852961 3 [((.small 2),5),((.small 5),1),((.small 83),1),((.small 203531),1),((.small 13496843),1),((.small 197529329),1)])),
   (1,(.node 49344096847658786645671937 3 [((.small 2),16),((.small 11),8),((.small 37),8)])),
   (382,(.node 5922877572183728573618177 3 [((.small 2),11),((.small 389),1),((.small 51383),1),((.small 3569939),1),((.small 40529659),1)])),
   (587,(.node 1447120330119823687529057 3 [((.small 2),5),((.small 773),1),((.small 174149),1),((.small 18081233),1),((.small 18579163),1)])),
   (307,(.node 9673600383522538861551137 3 [((.small 2),5),((.small 1381),1),((.small 1709),1),((.small 2311),1),((.small 1550693),1),((.small 35741819),1)])),
   (352,(.node 7434277877426356552269281 3 [((.small 2),5),((.small 5),1),((.small 37),1),((.small 4331963),1),((.small 10982843),1),((.small 26394751),1)])),
   (483,(.node 3192021816146408496836257 10 [((.small 2),5),((.small 3),1),((.small 7),1),((.small 337),1),((.small 26113),1),((.small 8547233),1),((.small 63151601),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked813 : checkRows 813 rows813 = true := by decide +kernel

private def rows820 : List (ℕ × Cert) :=
  [(1,(.node 52330005981567385600000001 3 [((.small 2),24),((.small 5),8),((.small 41),8)])),
   (576,(.node 1692140069993398358699617 5 [((.small 2),5),((.small 3),1),((.small 79),1),((.small 14951),1),((.small 116323723),1),((.small 128291963),1)])),
   (193,(.node 19757544702603559324141057 10 [((.small 2),9),((.small 3),1),((.small 419),1),((.small 883),1),((.small 13399),1),((.small 195697),1),((.small 13258991),1)])),
   (452,(.node 4160304826964492409731681 3 [((.small 2),5),((.small 5),1),((.small 43),1),((.small 383),1),((.small 45377),1),((.small 509221),1),((.small 68327551),1)])),
   (243,(.node 15271542714051905939171617 5 [((.small 2),5),((.small 3),1),((.small 72467),1),((.small 159979),1),((.small 588389),1),((.small 23320823),1)])),
   (665,(.node 931581862868997363647681 3 [((.small 2),6),((.small 5),1),((.small 7),1),((.small 17),1),((.small 65423),1),((.small 5851711),1),((.small 63901457),1)])),
   (614,(.node 1378276752385685658180737 3 [((.small 2),7),((.small 5759003),1),((.small 9931913),1),((.small 188254883),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked820 : checkRows 820 rows820 = true := by decide +kernel

private def rows827 : List (ℕ × Cert) :=
  [(504,(.node 3084531263169964881140737 5 [((.small 2),10),((.small 3),2),((.small 11),1),((.small 10781),1),((.small 28439839),1),((.small 99235679),1)])),
   (269,(.node 13775792524203044048943137 3 [((.small 2),5),((.small 37),1),((.small 1093),1),((.small 3719),1),((.small 14899597),1),((.small 192107371),1)])),
   (653,(.node 1082080385151833279116577 3 [((.small 2),5),((.small 7),1),((.small 366127),1),((.small 57617873),1),((.small 228993169),1)])),
   (16,(.node 53620050452736908420357921 6 [((.small 2),5),((.small 5),1),((.small 191),1),((.small 1663),1),((.small 16547),1),((.small 2003381),1),((.small 31827227),1)])),
   (296,(.node 12194113003415978028659777 3 [((.small 2),6),((.small 7),1),((.small 4423),1),((.small 148531),1),((.small 1042759),1),((.small 39733261),1)])),
   (163,(.node 25903560905987466351657377 3 [((.small 2),5),((.small 139),1),((.small 313),1),((.small 491),1),((.small 62071),1),((.small 233941),1),((.small 2609599),1)])),
   (482,(.node 3891097186293104020723201 14 [((.small 2),9),((.small 3),1),((.small 5),2),((.small 59),1),((.small 32299),1),((.small 246643),1),((.small 215591171),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked827 : checkRows 827 rows827 = true := by decide +kernel

private def rows834 : List (ℕ × Cert) :=
  [(289,(.node 13153287046565085266868481 14 [((.small 2),8),((.small 3),2),((.small 5),1),((.small 202099),1),((.small 64015597),1),((.small 88253483),1)])),
   (272,(.node 14673800243545392314518337 3 [((.small 2),6),((.small 547),1),((.small 82349),1),((.small 63593119),1),((.small 80039957),1)])),
   (697,(.node 879077541310227077561537 3 [((.small 2),6),((.small 13331),1),((.small 22193),1),((.small 623341),1),((.small 74480533),1)])),
   (524,(.node 3086051850657312936549377 3 [((.small 2),10),((.small 4482287),1),((.small 19528027),1),((.small 34430651),1)])),
   (524,(.node 3129133232707450812507137 3 [((.small 2),10),((.small 11),1),((.small 107),1),((.small 10867),1),((.small 934429),1),((.small 255676999),1)])),
   (242,(.node 18182534740889620351736737 10 [((.small 2),5),((.small 3),5),((.small 71),1),((.small 4261),1),((.small 85941901),1),((.small 89933881),1)])),
   (207,(.node 22283321891686591619266177 5 [((.small 2),7),((.small 3),1),((.small 31),1),((.small 5779),1),((.small 26701),1),((.small 275161),1),((.small 44087951),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked834 : checkRows 834 rows834 = true := by decide +kernel

private def rows841 : List (ℕ × Cert) :=
  [(1,(.node 64063097262168921289605377 3 [((.small 2),8),((.small 29),16)])),
   (838,(.node 508084652807727075312257 3 [((.small 2),7),((.small 29),1),((.small 4729),1),((.small 115026851),1),((.small 251628347),1)])),
   (365,(.node 9329670497397333604579361 6 [((.small 2),5),((.small 5),1),((.small 57329),1),((.small 107243),1),((.small 123209),1),((.small 76976927),1)])),
   (416,(.node 6897372906108546871811777 3 [((.small 2),6),((.small 13),1),((.small 5050993),1),((.small 12865199),1),((.small 127575449),1)])),
   (515,(.node 3663073594068445085354401 19 [((.small 2),5),((.small 3),1),((.small 5),2),((.small 131),1),((.small 293893),1),((.small 5524087),1),((.small 7176511),1)])),
   (291,(.node 14927449309592845468994977 7 [((.small 2),5),((.small 3),1),((.small 22816933),1),((.small 28894423),1),((.small 235853909),1)])),
   (211,(.node 23521839381990362067647777 3 [((.small 2),5),((.small 7),1),((.small 53),1),((.small 101113),1),((.small 85947487),1),((.small 227985493),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked841 : checkRows 841 rows841 = true := by decide +kernel

private def rows848 : List (ℕ × Cert) :=
  [(283,(.node 15980721896397734231536097 3 [((.small 2),5),((.small 89),1),((.small 197),1),((.small 283),1),((.small 4583),1),((.small 333197),1),((.small 65910227),1)])),
   (1,(.node 69103729589314193081139457 5 [((.small 2),8),((.small 3),8),((.small 283),8)])),
   (193,(.node 26743039360852645173577217 3 [((.small 2),9),((.small 32779),1),((.small 201611),1),((.small 228757),1),((.small 34550671),1)])),
   (373,(.node 9791060808982706502006881 3 [((.small 2),5),((.small 5),1),((.small 181),1),((.small 2909),1),((.small 18701),1),((.small 41609),1),((.small 149360363),1)])),
   (119,(.node 40033675471188496971052097 3 [((.small 2),6),((.small 34231),1),((.small 7592873),1),((.node 2406687863903 5 [((.small 2),1),((.small 7),1),((.small 1093),1),((.small 3917),1),((.small 40153),1)]),1)])),
   (602,(.node 2240038242611849780625281 3 [((.small 2),7),((.small 5),1),((.small 7),1),((.small 12739),1),((.small 14621),1),((.small 16657),1),((.small 161164067),1)])),
   (451,(.node 6274276039521535334470817 3 [((.small 2),5),((.small 17),1),((.small 8681),1),((.small 61223),1),((.small 84313),1),((.small 257386531),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked848 : checkRows 848 rows848 = true := by decide +kernel

private def rows855 : List (ℕ × Cert) :=
  [(419,(.node 7765210675697076020484257 3 [((.small 2),5),((.small 19),1),((.small 191),1),((.small 1162481),1),((.small 3367681),1),((.small 17080457),1)])),
   (482,(.node 5275994007808390080255617 3 [((.small 2),7),((.small 3706369),1),((.small 58098797),1),((.small 191416129),1)])),
   (226,(.node 24163381143444244551773057 3 [((.small 2),7),((.small 7),1),((.small 19),1),((.small 1412171),1),((.small 20763679),1),((.small 48406591),1)])),
   (302,(.node 16071388095091394233478081 3 [((.small 2),6),((.small 5),1),((.small 45827),1),((.small 319441),1),((.small 1018019),1),((.small 3370043),1)])),
   (719,(.node 1071421854567728744621441 3 [((.small 2),7),((.small 5),1),((.small 139),1),((.small 435107),1),((.small 1201691),1),((.small 23034397),1)])),
   (422,(.node 8108249111482191894344737 7 [((.small 2),5),((.small 3),2),((.small 2521),1),((.small 18481),1),((.small 14221693),1),((.small 42489829),1)])),
   (801,(.node 691669866600555933313537 5 [((.small 2),9),((.small 3),1),((.small 5314103),1),((.small 9123137),1),((.small 9288241),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked855 : checkRows 855 rows855 = true := by decide +kernel

private def rows862 : List (ℕ × Cert) :=
  [(116,(.node 44920890095992839299742017 3 [((.small 2),6),((.small 6221),1),((.small 132761),1),((.small 10047031),1),((.small 84586279),1)])),
   (807,(.node 693101109308477450520001 7 [((.small 2),6),((.small 3),1),((.small 5),4),((.small 55609),1),((.small 7751039),1),((.small 13400171),1)])),
   (72,(.node 56830315535759758446611137 15 [((.small 2),6),((.small 3),2),((.small 7),1),((.small 31),1),((.small 421),1),((.small 19013),1),((.small 3676273),1),((.small 15451027),1)])),
   (290,(.node 18591439389159792102776321 3 [((.small 2),9),((.small 5),1),((.small 73),1),((.small 3929671),1),((.small 5022233),1),((.small 5040773),1)])),
   (736,(.node 1062354332555467081275617 3 [((.small 2),5),((.small 3259),1),((.small 280997),1),((.small 1008223),1),((.small 35956447),1)])),
   (164,(.node 37103039307456856270611617 3 [((.small 2),5),((.small 43),1),((.small 89),1),((.small 505777),1),((.small 4955831),1),((.small 120871937),1)])),
   (716,(.node 1249952802288164664228257 3 [((.small 2),5),((.small 19),1),((.small 252431),1),((.small 38176133),1),((.small 213331709),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked862 : checkRows 862 rows862 = true := by decide +kernel

private def rows869 : List (ℕ × Cert) :=
  [(657,(.node 1913245250864908051157377 5 [((.small 2),7),((.small 3),1),((.small 3889),1),((.small 8783),1),((.small 552481),1),((.small 264022687),1)])),
   (287,(.node 19976355260643421935609857 3 [((.small 2),11),((.small 23),1),((.small 120833),1),((.small 20976407),1),((.small 167317669),1)])),
   (454,(.node 7623004523467951437668417 3 [((.small 2),6),((.small 619),1),((.small 531457),1),((.small 14366791),1),((.small 25201573),1)])),
   (559,(.node 3924045373844819429550977 3 [((.small 2),7),((.small 137),1),((.small 2081),1),((.small 174413),1),((.small 688957),1),((.small 894871),1)])),
   (686,(.node 1654961705400413111251937 3 [((.small 2),5),((.small 2810299),1),((.small 76738631),1),((.small 239812267),1)])),
   (292,(.node 20308485835922967324486017 3 [((.small 2),7),((.small 59),1),((.small 1361),1),((.small 46747),1),((.small 2115469),1),((.small 19980071),1)])),
   (784,(.node 907294736656228943571137 3 [((.small 2),6),((.small 7),1),((.small 809),1),((.small 13007),1),((.small 1007179),1),((.small 191090041),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked869 : checkRows 869 rows869 = true := by decide +kernel

private def rows876 : List (ℕ × Cert) :=
  [(141,(.node 45595323484733587030058017 5 [((.small 2),5),((.small 3),2),((.small 2887),1),((.small 4129),1),((.small 62269033),1),((.small 213286823),1)])),
   (347,(.node 15446395427016450908452577 3 [((.small 2),5),((.small 401),1),((.small 1305593),1),((.small 3523963),1),((.small 261633677),1)])),
   (97,(.node 57658681150596883194376961 6 [((.small 2),8),((.small 5),1),((.small 19),1),((.small 2270897),1),((.small 19591513),1),((.small 53288773),1)])),
   (717,(.node 1459614103590370724986657 5 [((.small 2),5),((.small 3),1),((.small 743),1),((.small 35999),1),((.small 2280079),1),((.small 249308837),1)])),
   (619,(.node 2914423290818300175689057 3 [((.small 2),5),((.small 143797),1),((.small 213989),1),((.small 942979),1),((.small 3138769),1)])),
   (722,(.node 1452973003659504883203457 5 [((.small 2),7),((.small 3),1),((.small 349),1),((.small 373),1),((.small 2243),1),((.small 640259),1),((.small 20239841),1)])),
   (659,(.node 2274502533502976476411937 3 [((.small 2),5),((.small 7),1),((.small 478589),1),((.small 81802271),1),((.small 259364381),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked876 : checkRows 876 rows876 = true := by decide +kernel

private def rows883 : List (ℕ × Cert) :=
  [(872,(.node 745999776178823392322561 3 [((.small 2),10),((.small 5),1),((.small 99431),1),((.small 8394679),1),((.small 174559237),1)])),
   (461,(.node 8569694533674507366782497 10 [((.small 2),5),((.small 3),1),((.small 2191069),1),((.small 162247219),1),((.small 251108141),1)])),
   (74,(.node 68778822842138964597147137 3 [((.small 2),9),((.small 167),1),((.small 387707),1),((.small 11224651),1),((.small 184838237),1)])),
   (851,(.node 797278353405597592123937 5 [((.small 2),5),((.small 11),1),((.small 3119),1),((.small 9311),1),((.small 4850191),1),((.small 16080397),1)])),
   (439,(.node 10151043476547850683939137 3 [((.small 2),6),((.small 38449),1),((.small 498643),1),((.small 1107619),1),((.small 7469053),1)])),
   (824,(.node 892895696916239685305537 3 [((.small 2),6),((.small 1237),1),((.small 9833),1),((.small 15875021),1),((.small 72252139),1)])),
   (886,(.node 784125999005497786615457 3 [((.small 2),5),((.small 787),1),((.small 2053),1),((.small 2207),1),((.small 251897),1),((.small 27280157),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked883 : checkRows 883 rows883 = true := by decide +kernel

private def rows890 : List (ℕ × Cert) :=
  [(166,(.node 46278600677347880990485121 3 [((.small 2),7),((.small 5),1),((.small 7),1),((.small 17),1),((.small 757),1),((.small 4349),1),((.small 11822627),1),((.small 15611837),1)])),
   (243,(.node 31634861221286092656928801 26 [((.small 2),5),((.small 3),4),((.small 5),2),((.small 11),2),((.small 1741),2),((.small 32063),1),((.small 41514887),1)])),
   (314,(.node 21923165069784395740623617 3 [((.small 2),8),((.small 233),1),((.small 659),1),((.small 147689),1),((.small 440497),1),((.small 8572961),1)])),
   (685,(.node 2223443175476284446837281 3 [((.small 2),5),((.small 5),1),((.small 19),1),((.small 389),1),((.small 167177),1),((.small 2279743),1),((.small 4933333),1)])),
   (76,(.node 74141079265932781871296897 5 [((.small 2),7),((.small 3),1),((.small 6317),1),((.small 18583),1),((.small 17134693),1),((.small 95989703),1)])),
   (533,(.node 6279077948698834251823457 3 [((.small 2),5),((.small 97),1),((.small 769),1),((.small 67429),1),((.small 186451),1),((.small 209235989),1)])),
   (725,(.node 1768992676076836909500001 31 [((.small 2),5),((.small 3),1),((.small 5),6),((.small 131),1),((.small 48696229),1),((.small 184870727),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked890 : checkRows 890 rows890 = true := by decide +kernel

private def rows897 : List (ℕ × Cert) :=
  [(479,(.node 8998722987373512632525057 3 [((.small 2),8),((.small 1291),1),((.small 343933),1),((.small 6080017),1),((.small 13020751),1)])),
   (314,(.node 23395426266336962545600097 3 [((.small 2),5),((.small 21309839),1),((.small 29040863),1),((.node 1181384579 2 [((.small 2),1),((.small 11),1),((.small 41),1),((.small 1309739),1)]),1)])),
   (895,(.node 857716162330522604200961 3 [((.small 2),10),((.small 5),1),((.small 11),1),((.small 1283),1),((.small 60381389),1),((.small 196585369),1)])),
   (440,(.node 11773804594303060802135681 3 [((.small 2),7),((.small 5),1),((.small 61),1),((.small 27271),1),((.small 103041331),1),((.small 107323417),1)])),
   (587,(.node 4794544300915698722034017 3 [((.small 2),5),((.small 281),1),((.small 1669),1),((.small 28723),1),((.small 2960791),1),((.small 3756619),1)])),
   (222,(.node 39431870955181018831637377 10 [((.small 2),7),((.small 3),2),((.small 227),1),((.small 3102637),1),((.small 6075301),1),((.small 7999637),1)])),
   (863,(.node 938302787746831635502337 3 [((.small 2),8),((.small 1997),1),((.small 393551),1),((.small 501229),1),((.small 9304387),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked897 : checkRows 897 rows897 = true := by decide +kernel

private def rows904 : List (ℕ × Cert) :=
  [(415,(.node 14260310606867757396567041 6 [((.small 2),10),((.small 5),1),((.small 10002331),1),((.node 278456783264207 5 [((.small 2),1),((.small 2239),1),((.small 18131),1),((.small 3429667),1)]),1)])),
   (482,(.node 9734862759820900985579137 5 [((.small 2),7),((.small 3),1),((.small 49139),1),((.small 112241),1),((.small 152899),1),((.small 30061879),1)])),
   (797,(.node 1298206585063487580305057 3 [((.small 2),5),((.small 271),1),((.small 593),1),((.small 30763),1),((.small 2845043),1),((.small 2884379),1)])),
   (479,(.node 10152435297763090503721217 3 [((.small 2),8),((.small 53),1),((.small 14717),1),((.small 292703),1),((.small 357431),1),((.small 485977),1)])),
   (760,(.node 1669419877621821674656001 3 [((.small 2),8),((.small 5),3),((.small 71837),1),((.small 4813189),1),((.small 150880981),1)])),
   (540,(.node 7168076556728565715752961 7 [((.small 2),11),((.small 3),2),((.small 5),1),((.small 35507),1),((.small 12524641),1),((.small 174896413),1)])),
   (820,(.node 1212442141935553628008001 6 [((.small 2),6),((.small 5),3),((.small 7),1),((.small 13),1),((.small 193),1),((.small 239),1),((.small 379),1),((.small 2203),1),((.small 43243489),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked904 : checkRows 904 rows904 = true := by decide +kernel

private def rows911 : List (ℕ × Cert) :=
  [(115,(.node 72427405976588016159915041 3 [((.small 2),5),((.small 5),1),((.small 353),1),((.small 1419247),1),((.small 15330079),1),((.small 58939421),1)])),
   (777,(.node 1587943373717523073609537 5 [((.small 2),6),((.small 3),1),((.small 331),1),((.small 336649),1),((.small 506423),1),((.small 146559859),1)])),
   (901,(.node 974923252081141330698977 5 [((.small 2),5),((.small 7),1),((.small 17),1),((.small 257),1),((.small 433),1),((.small 503),1),((.small 4951),1),((.small 22511),1),((.small 41039),1)])),
   (323,(.node 26460723787958864637249697 5 [((.small 2),5),((.small 3),4),((.small 7411),1),((.small 469037),1),((.small 702323),1),((.small 4181633),1)])),
   (642,(.node 4023289133615817012144097 7 [((.small 2),5),((.small 3),3),((.small 41),1),((.small 2969),1),((.small 15307),1),((.small 40009),1),((.small 62463407),1)])),
   (866,(.node 1080892393243298448550337 3 [((.small 2),6),((.small 593),1),((.small 1559),1),((.small 37087),1),((.small 86477),1),((.small 5696123),1)])),
   (266,(.node 36726863855550115302375937 5 [((.small 2),9),((.small 3),1),((.small 7),2),((.small 11),1),((.small 79),1),((.small 17891),1),((.small 2887711),1),((.small 10868971),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked911 : checkRows 911 rows911 = true := by decide +kernel

private def rows918 : List (ℕ × Cert) :=
  [(648,(.node 4025518723590299437491937 5 [((.small 2),5),((.small 3),3),((.small 97),1),((.small 338207),1),((.small 1241203),1),((.small 114422377),1)])),
   (223,(.node 46508347484866671579064577 3 [((.small 2),8),((.small 47),1),((.small 8951),1),((.small 33179),1),((.small 52529),1),((.small 247775923),1)])),
   (132,(.node 72767340448842144774187297 10 [((.small 2),5),((.small 3),2),((.small 701),1),((.small 2016841),1),((.small 4217971),1),((.small 42369247),1)])),
   (424,(.node 16439430146419019564670817 5 [((.small 2),5),((.small 3),2),((.small 701),1),((.small 765577),1),((.small 5658893),1),((.small 18795587),1)])),
   (694,(.node 3134179482493197289897217 3 [((.small 2),8),((.small 1061),1),((.small 777373),1),((.node 14843593810637 2 [((.small 2),2),((.small 102497),1),((.small 36204947),1)]),1)])),
   (490,(.node 11501759531091730832999201 3 [((.small 2),5),((.small 5),2),((.small 7),1),((.small 29),1),((.small 197),1),((.small 23719),1),((.small 331843),1),((.small 45675467),1)])),
   (625,(.node 5061203942142030388195201 21 [((.small 2),7),((.small 3),1),((.small 5),2),((.small 17),1),((.small 383),1),((.small 7159),1),((.small 1111921),1),((.small 10172053),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked918 : checkRows 918 rows918 = true := by decide +kernel

private def rows925 : List (ℕ × Cert) :=
  [(758,(.node 2145842261025807022395617 3 [((.small 2),5),((.small 1223),1),((.small 210403),1),((.small 1685779),1),((.small 154585513),1)])),
   (322,(.node 30185834620652692440254177 3 [((.small 2),5),((.small 29),2),((.small 71),1),((.small 9787),1),((.small 16492913),1),((.small 97870523),1)])),
   (488,(.node 12197270388788419024745537 3 [((.small 2),6),((.small 7),1),((.small 11257),1),((.small 28109),1),((.small 424471),1),((.small 202706909),1)])),
   (809,(.node 1638571121343386015373377 3 [((.small 2),6),((.small 809),1),((.small 746033),1),((.small 1606259),1),((.small 26409683),1)])),
   (173,(.node 65292089556807266909346337 10 [((.small 2),5),((.small 3),1),((.small 10181),1),((.small 84407),1),((.small 17394191),1),((.small 45500503),1)])),
   (187,(.node 61665696310870335854774497 10 [((.small 2),5),((.small 3),1),((.small 17),1),((.small 31),1),((.small 296579),1),((.small 19149149),1),((.small 214620853),1)])),
   (545,(.node 9113691948731581036864001 3 [((.small 2),9),((.small 5),3),((.small 23),1),((.small 157),1),((.small 383),1),((.small 531143),1),((.small 193854839),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked925 : checkRows 925 rows925 = true := by decide +kernel

private def rows932 : List (ℕ × Cert) :=
  [(637,(.node 5198256727538653161405857 3 [((.small 2),5),((.small 15511),1),((.small 187531),1),((.small 3403661),1),((.small 16407733),1)])),
   (392,(.node 22405104309643498974401441 3 [((.small 2),5),((.small 5),1),((.small 283),1),((.small 17551),1),((.small 37223),1),((.small 78569),1),((.small 9639979),1)])),
   (656,(.node 4721202757005093166200737 6 [((.small 2),5),((.small 7),2),((.small 181),1),((.small 19753),1),((.small 16694701),1),((.small 50444789),1)])),
   (618,(.node 6097148200316145400160737 5 [((.small 2),5),((.small 3),1),((.small 12656291),1),((.small 36636679),1),((.small 136972369),1)])),
   (847,(.node 1492835967058411693777537 5 [((.small 2),7),((.small 3),2),((.small 91583),1),((.small 79437769),1),((.small 178122059),1)])),
   (379,(.node 25087657834357922429065697 3 [((.small 2),5),((.small 109567),1),((.node 7155341547397346609 3 [((.small 2),4),((.small 2917),1),((.small 1597469),1),((.small 95971331),1)]),1)])),
   (558,(.node 9170725392206447066494657 10 [((.small 2),6),((.small 3),1),((.small 29),1),((.small 149183),1),((.small 70428217),1),((.small 156761147),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked932 : checkRows 932 rows932 = true := by decide +kernel

private def rows939 : List (ℕ × Cert) :=
  [(853,(.node 1508225009077490749520737 5 [((.small 2),5),((.small 3),1),((.small 1779961),1),((.small 43568533),1),((.small 202586957),1)])),
   (728,(.node 3202344564396359736042497 3 [((.small 2),10),((.small 2371),1),((.small 155269),1),((.small 1537301),1),((.small 5525771),1)])),
   (508,(.node 12781220120606450126275841 3 [((.small 2),8),((.small 5),1),((.small 257),1),((.small 199877),1),((.small 894211),1),((.small 217383407),1)])),
   (316,(.node 36726938216636613544878337 5 [((.small 2),8),((.small 3),2),((.small 59),1),((.small 1547881),1),((.small 9323183),1),((.small 18721837),1)])),
   (589,(.node 8071933653911741117967137 3 [((.small 2),5),((.small 59),1),((.small 12269),1),((.small 25717),1),((.small 101009),1),((.small 134148571),1)])),
   (511,(.node 13006157471959262641090817 3 [((.small 2),8),((.small 7),1),((.small 462097),1),((.small 114492419),1),((.small 137183261),1)])),
   (878,(.node 1462004544965932409666657 3 [((.small 2),5),((.small 67),1),((.node 681905104928140116449 3 [((.small 2),5),((.small 210709),1),((.small 449563),1),((.small 224957417),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked939 : checkRows 939 rows939 = true := by decide +kernel

private def rows946 : List (ℕ × Cert) :=
  [(665,(.node 5209392472781325784884161 3 [((.small 2),6),((.small 5),1),((.small 61),1),((.small 641),1),((.small 1129),1),((.small 4173493),1),((.small 88359979),1)])),
   (606,(.node 7639387484226730316152897 7 [((.small 2),6),((.small 3),1),((.small 14437),1),((.small 234979),1),((.small 584791),1),((.small 20056291),1)])),
   (209,(.node 65914287555784489308390017 3 [((.small 2),7),((.small 13239901),1),((.small 171959297),1),((.small 226182601),1)])),
   (652,(.node 5879637599688417070172417 3 [((.small 2),8),((.small 79),1),((.small 197),1),((.small 1117),1),((.small 15240899),1),((.small 86686909),1)])),
   (708,(.node 4166342557071276051940417 10 [((.small 2),6),((.small 3),1),((.small 751),1),((.small 11087),1),((.small 19403599),1),((.small 134312821),1)])),
   (244,(.node 57381405716160404843975137 10 [((.small 2),5),((.small 3),5),((.small 7),2),((.small 3557),1),((.small 6829),1),((.small 112139),1),((.small 55286767),1)])),
   (359,(.node 32634697264073113811313857 3 [((.small 2),6),((.small 19),1),((.small 3221),1),((.small 746033),1),((.small 1099589),1),((.small 10157033),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked946 : checkRows 946 rows946 = true := by decide +kernel

private def rows953 : List (ℕ × Cert) :=
  [(223,(.node 64675044822884460054866177 3 [((.small 2),8),((.small 1451),1),((.small 77291),1),((.small 20156683),1),((.small 111758707),1)])),
   (383,(.node 29406484409817323150300417 3 [((.small 2),8),((.small 2617319),1),((.node 43888070092277219 2 [((.small 2),1),((.small 293),1),((.small 1974331),1),((.small 37934023),1)]),1)])),
   (272,(.node 52075311736451677430881217 3 [((.small 2),6),((.small 19),1),((.small 43),1),((.small 659),1),((.small 51407),1),((.small 186253),1),((.small 157840663),1)])),
   (768,(.node 3075256294476994056043201 13 [((.small 2),6),((.small 3),1),((.small 5),2),((.small 132371),1),((.small 32542339),1),((.small 148729961),1)])),
   (244,(.node 60787136969635994581738177 5 [((.small 2),6),((.small 3),5),((.small 71),1),((.small 307091),1),((.small 13188193),1),((.small 13592981),1)])),
   (700,(.node 4869637009447047185098241 3 [((.small 2),9),((.small 5),1),((.small 7),1),((.small 53),1),((.small 26647),1),((.small 11877997),1),((.small 16199111),1)])),
   (367,(.node 33661850072899484371079297 3 [((.small 2),7),((.small 73),1),((.small 2117099),1),((.small 6577817),1),((.small 258691523),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked953 : checkRows 953 rows953 = true := by decide +kernel

private def rows960 : List (ℕ × Cert) :=
  [(575,(.node 10785540178798528810888961 3 [((.small 2),8),((.small 5),1),((.small 103),1),((.small 840083),1),((.small 1100353),1),((.small 88499431),1)])),
   (940,(.node 1481391578171665798373441 6 [((.small 2),6),((.small 5),1),((.small 23),1),((.small 769),1),((.small 87641),1),((.small 545521),1),((.small 5474531),1)])),
   (208,(.node 75537460721755032398690657 3 [((.small 2),5),((.small 7),1),((.small 13),1),((.small 17),1),((.small 2027),1),((.small 448139),1),((.small 1213643),1),((.small 1384091),1)])),
   (801,(.node 2753544197775849473419777 7 [((.small 2),9),((.small 3),2),((.small 11),2),((.small 383),1),((.small 42821),1),((.small 210247),1),((.small 1432217),1)])),
   (475,(.node 19978900715198199074030561 6 [((.small 2),5),((.small 5),1),((.small 21247),1),((.small 428297),1),((.small 583417),1),((.small 23519597),1)])),
   (682,(.node 5969227286389201763301377 3 [((.small 2),11),((.small 601),1),((.small 4457),1),((.small 57649),1),((.small 79087),1),((.small 238657),1)])),
   (228,(.node 71415932459176655929988161 29 [((.small 2),6),((.small 3),1),((.small 5),1),((.small 127),1),((.small 17891),1),((.small 139529227),1),((.small 234649889),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked960 : checkRows 960 rows960 = true := by decide +kernel

private def rows967 : List (ℕ × Cert) :=
  [(547,(.node 13783780016584096539165857 3 [((.small 2),5),((.small 155723),1),((.small 644717),1),((.small 1106909),1),((.small 3876007),1)])),
   (866,(.node 2047406537262065038121857 5 [((.small 2),7),((.small 3),1),((.small 17),2),((.small 5233),1),((.small 24995923),1),((.small 141044159),1)])),
   (692,(.node 5899563673960273828792577 3 [((.small 2),8),((.small 929),1),((.small 154459),1),((.small 3074507),1),((.small 52236673),1)])),
   (554,(.node 13705438966751327631535457 3 [((.small 2),5),((.small 26171),1),((.small 520151),1),((.small 1243997),1),((.small 25291459),1)])),
   (459,(.node 23523805613133549194200417 5 [((.small 2),5),((.small 3),3),((.small 141709),1),((.small 124998829),1),((.node 1537058729 3 [((.small 2),3),((.small 1433),1),((.small 134077),1)]),1)])),
   (933,(.node 1674316961757570203418337 5 [((.small 2),5),((.small 3),1),((.small 726779),1),((.node 23997393547384679 7 [((.small 2),1),((.small 83),1),((.small 10488721),1),((.small 13782673),1)]),1)])),
   (647,(.node 8188013987728209453204161 3 [((.small 2),6),((.small 5),1),((.small 103),1),((.small 25409),1),((.small 42582521),1),((.small 229600289),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked967 : checkRows 967 rows967 = true := by decide +kernel

private def rows974 : List (ℕ × Cert) :=
  [(266,(.node 64368456747144816551163937 10 [((.small 2),5),((.small 3),1),((.small 307),1),((.small 1499),1),((.small 100699),1),((.small 332951),1),((.small 43456663),1)])),
   (683,(.node 6730086723971605790149217 3 [((.small 2),5),((.small 521),1),((.small 619),1),((.small 25097),1),((.small 2384897),1),((.small 10895593),1)])),
   (632,(.node 9298501568791408535119937 3 [((.small 2),6),((.small 7),1),((.small 5206841),1),((.small 41538821),1),((.small 95963587),1)])),
   (887,(.node 2075828889849117881637697 5 [((.small 2),6),((.small 3),1),((.small 439),1),((.small 126023),1),((.small 2014213),1),((.small 97022083),1)])),
   (804,(.node 3298050950779491652740097 5 [((.small 2),10),((.small 3),2),((.small 301601),1),((.small 10770833),1),((.small 110162257),1)])),
   (268,(.node 66857330760187509280412897 3 [((.small 2),5),((.small 89),1),((.small 547),1),((.small 991547),1),((.small 2736523),1),((.small 15816461),1)])),
   (565,(.node 14434305920028725419435361 3 [((.small 2),5),((.small 5),1),((.small 2357),1),((.small 7043),1),((.small 29547083),1),((.small 183926387),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked974 : checkRows 974 rows974 = true := by decide +kernel

private def rows981 : List (ℕ × Cert) :=
  [(320,(.node 53100841896863940942767201 6 [((.small 2),5),((.small 5),2),((.small 7),1),((.small 257947),1),((.small 157476919),1),((.small 233435009),1)])),
   (721,(.node 5808417937338260009128577 3 [((.small 2),7),((.small 37),1),((.small 223),1),((.small 95813),1),((.small 7212893),1),((.small 7958063),1)])),
   (246,(.node 76956806668947767701634497 5 [((.small 2),6),((.small 3),1),((.small 41),1),((.small 7573),1),((.small 80317),1),((.small 149543),1),((.small 107478211),1)])),
   (623,(.node 10796284521825435760249217 3 [((.small 2),7),((.small 42299),1),((.small 238627),1),((.small 2653319),1),((.small 3149381),1)])),
   (443,(.node 29717242742777880023482337 3 [((.small 2),5),((.small 7),1),((.small 359),1),((.small 607),1),((.small 5197),1),((.small 1002361),1),((.small 116869309),1)])),
   (890,(.node 2286122994987370581155041 7 [((.small 2),5),((.small 3),4),((.small 5),1),((.small 1021),1),((.small 6691),1),((.small 1922983),1),((.small 13427723),1)])),
   (781,(.node 4269227246479322380167457 5 [((.small 2),5),((.small 3),1),((.small 29101),1),((.small 150589),1),((.small 1497061),1),((.small 6778559),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked981 : checkRows 981 rows981 = true := by decide +kernel

private def rows988 : List (ℕ × Cert) :=
  [(863,(.node 2679489767039415810520577 3 [((.small 2),9),((.small 4777099),1),((.small 17376637),1),((.small 63045221),1)])),
   (473,(.node 26463110784275017128636097 10 [((.small 2),6),((.small 3),1),((.small 11),1),((.small 43),1),((.small 94379),1),((.small 36741413),1),((.small 84032503),1)])),
   (893,(.node 2367901651352000683566497 3 [((.small 2),5),((.small 17),1),((.small 307),1),((.small 487),1),((.small 110774467),1),((.small 262819603),1)])),
   (436,(.node 32804981532457410543512417 3 [((.small 2),5),((.small 16033),1),((.small 236381),1),((.small 1692137),1),((.small 159855263),1)])),
   (302,(.node 64368500874934109302872097 5 [((.small 2),5),((.small 3),1),((.small 17),1),((.small 9463427),1),((.small 31377389),1),((.small 132827501),1)])),
   (656,(.node 9884027668527691096538657 3 [((.small 2),5),((.small 953),1),((.small 580163),1),((.small 8833061),1),((.small 63245527),1)])),
   (400,(.node 40644162628174174095050081 3 [((.small 2),5),((.small 5),1),((.small 7),1),((.small 173),1),((.small 16091),1),((.small 55191931),1),((.small 236197573),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked988 : checkRows 988 rows988 = true := by decide +kernel

private def rows995 : List (ℕ × Cert) :=
  [(874,(.node 2763881456238474915277217 3 [((.small 2),5),((.small 107),1),((.small 15959),1),((.small 200035657),1),((.small 252855593),1)])),
   (626,(.node 12217636835660072667985217 3 [((.small 2),6),((.small 22301177),1),((.node 8560112121310397 2 [((.small 2),2),((.small 71),1),((.small 602279),1),((.small 50045311),1)]),1)])),
   (971,(.node 1999156413177839398647137 3 [((.small 2),5),((.small 7),1),((.small 23),1),((.small 603349),1),((.small 18910819),1),((.small 34008853),1)])),
   (765,(.node 5424745194742611495031201 13 [((.small 2),5),((.small 3),2),((.small 5),2),((.small 17),1),((.small 571),1),((.small 1879),1),((.small 501451),1),((.small 82377107),1)])),
   (515,(.node 23526783773823304052885921 3 [((.small 2),5),((.small 5),1),((.small 24097),1),((.small 392053),1),((.small 466121),1),((.small 33391517),1)])),
   (352,(.node 54672271404400638006595457 3 [((.small 2),7),((.small 11),1),((.small 23),1),((.small 911),1),((.small 1747),1),((.small 4694749),1),((.small 225950323),1)])),
   (491,(.node 27319203417582528401848417 10 [((.small 2),5),((.small 3),1),((.small 7),2),((.small 1395613),1),((.small 53671537),1),((.small 77533909),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked995 : checkRows 995 rows995 = true := by decide +kernel

private def rows1002 : List (ℕ × Cert) :=
  [(287,(.node 75890172394583528844445697 3 [((.small 2),11),((.small 73597),1),((.small 86645057),1),((.node 5811010813 2 [((.small 2),2),((.small 3),2),((.small 23),1),((.small 7018129),1)]),1)])),
   (997,(.node 2059107199284492494510561 6 [((.small 2),5),((.small 5),1),((.small 11),1),((.small 31),1),((.small 2887),1),((.small 23039),1),((.small 36251),1),((.small 15652157),1)])),
   (473,(.node 30985951963640152686783937 10 [((.small 2),6),((.small 3),1),((.small 2927),1),((.small 108637),1),((.small 1933049),1),((.small 262554983),1)])),
   (332,(.node 63154831992255010066212737 3 [((.small 2),7),((.small 11),1),((.small 257),1),((.small 1543),1),((.small 23173),1),((.small 296797),1),((.small 16446107),1)])),
   (535,(.node 22778412650311576971108161 6 [((.small 2),6),((.small 5),1),((.small 3719321),1),((.small 132239287),1),((.small 144726919),1)])),
   (422,(.node 41470258206045239991769537 5 [((.small 2),6),((.small 3),2),((.small 11),1),((.small 285613),1),((.small 105611651),1),((.small 216986027),1)])),
   (648,(.node 12368600434177894490728897 5 [((.small 2),6),((.small 3),2),((.small 97),1),((.small 453931),1),((.small 4601119),1),((.small 105991987),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1002 : checkRows 1002 rows1002 = true := by decide +kernel

private def rows1009 : List (ℕ × Cert) :=
  [(703,(.node 9055606100000532874963457 3 [((.small 2),9),((.small 31),1),((.small 211),1),((.small 324217),1),((.small 1039837),1),((.small 8020517),1)])),
   (607,(.node 15999110083053781511405057 3 [((.small 2),9),((.small 71),1),((.small 89),1),((.small 101),1),((.small 109),1),((.small 4217987),1),((.small 106493819),1)])),
   (872,(.node 3414664438374437722971137 3 [((.small 2),10),((.small 127),1),((.small 12433),1),((.small 40111399),1),((.small 52650271),1)])),
   (767,(.node 6392338498616270570342657 3 [((.small 2),8),((.small 17),1),((.small 47),1),((.small 461),1),((.small 6397),1),((.small 222011),1),((.small 47733277),1)])),
   (575,(.node 19769492085537399618055681 7 [((.small 2),9),((.small 3),2),((.small 5),1),((.small 1469147),1),((.small 13990919),1),((.small 41744719),1)])),
   (348,(.node 63759246011454117233594497 5 [((.small 2),7),((.small 3),1),((.small 11),1),((.small 29),2),((.small 795793),1),((.small 1016051),1),((.small 22197683),1)])),
   (748,(.node 7439977911262442301870497 3 [((.small 2),5),((.small 17),1),((.small 23),1),((.small 29),1),((.small 211711),1),((.small 848201),1),((.small 114183857),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1009 : checkRows 1009 rows1009 = true := by decide +kernel

private def rows1016 : List (ℕ × Cert) :=
  [(333,(.node 69757725610723071169643041 7 [((.small 2),5),((.small 3),5),((.small 5),1),((.small 643),1),((.small 370679),1),((.small 1777169),1),((.small 4235731),1)])),
   (752,(.node 7444249608263954303406497 3 [((.small 2),5),((.small 8807),1),((.small 17183),1),((.node 1537248089554613 2 [((.small 2),2),((.small 29),1),((.small 67),1),((.small 319439),1),((.small 619189),1)]),1)])),
   (946,(.node 2648634200018726479466657 3 [((.small 2),5),((.small 1571),1),((.small 69821),1),((.small 12900071),1),((.small 58494853),1)])),
   (458,(.node 39037005808533615478388257 7 [((.small 2),5),((.small 3),3),((.small 17),1),((.small 1348051),1),((.small 15957223),1),((.small 123552119),1)])),
   (444,(.node 42311150208538867964162977 7 [((.small 2),5),((.small 3),1),((.small 11),1),((.small 37),1),((.small 1695751),1),((.small 3771881),1),((.small 169304743),1)])),
   (380,(.node 58498027404487075070725121 3 [((.small 2),10),((.small 5),1),((.small 281),1),((.small 626621),1),((.small 639853),1),((.small 101409767),1)])),
   (396,(.node 54672640444281401736433537 10 [((.small 2),7),((.small 3),1),((.small 11),1),((.small 4211),1),((.small 48193),1),((.small 3683107),1),((.small 17316599),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1016 : checkRows 1016 rows1016 = true := by decide +kernel

private def rows1023 : List (ℕ × Cert) :=
  [(488,(.node 34898675820130088629182017 3 [((.small 2),6),((.small 7),1),((.small 523),1),((.small 80809),1),((.small 31320643),1),((.small 58848967),1)])),
   (613,(.node 18101482380753043582794977 3 [((.small 2),5),((.small 47527489),1),((.small 56347661),1),((.small 211224067),1)])),
   (997,(.node 2499338109858976323721697 3 [((.small 2),5),((.small 11),1),((.small 70354129),1),((.node 100923605458237 2 [((.small 2),2),((.small 3),5),((.small 11),1),((.small 43),1),((.small 219515581),1)]),1)])),
   (752,(.node 8309910079864074588098657 3 [((.small 2),5),((.small 37897),1),((.small 712357),1),((.small 1651801),1),((.small 5823527),1)])),
   (1013,(.node 2498623273173939605847137 3 [((.small 2),5),((.small 179),1),((.node 436212163612768785937 5 [((.small 2),4),((.small 3),1),((.small 59771),1),((.small 4818269),1),((.small 31555493),1)]),1)])),
   (928,(.node 3189708288453456351416897 3 [((.small 2),6),((.small 2861),1),((.small 538931),1),((.small 761977),1),((.small 42420727),1)])),
   (735,(.node 9528039540360736483334401 41 [((.small 2),8),((.small 3),3),((.small 5),2),((.small 7),2),((.small 11),2),((.small 16943),1),((.small 187127),1),((.small 2933267),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1023 : checkRows 1023 rows1023 = true := by decide +kernel

private def rows1030 : List (ℕ × Cert) :=
  [(463,(.node 42524162364684762387803777 3 [((.small 2),7),((.small 17),1),((.small 19),1),((.small 107),1),((.small 946859),1),((.small 2291573),1),((.small 4430171),1)])),
   (818,(.node 5972838048007025853636001 19 [((.small 2),5),((.small 3),2),((.small 5),3),((.small 11),1),((.small 42649),1),((.small 5551709),1),((.small 63701551),1)])),
   (1028,(.node 2584529030436756690612257 3 [((.small 2),5),((.small 17),1),((.small 397),1),((.small 1523),1),((.small 1801),1),((.small 6173),1),((.small 7741),1),((.small 91303),1)])),
   (818,(.node 6122883547176155584485377 3 [((.small 2),11),((.small 229),2),((.small 97658699),1),((.node 583773193 5 [((.small 2),3),((.small 3),2),((.small 8107961),1)]),1)])),
   (625,(.node 18926579543933007808032641 11 [((.small 2),7),((.small 5),1),((.small 7),1),((.small 31),1),((.small 278479),1),((.small 13868951),1),((.small 35285507),1)])),
   (747,(.node 9539820969489986701578337 5 [((.small 2),5),((.small 3),3),((.small 4087873),1),((.small 15039949),1),((.small 179590237),1)])),
   (487,(.node 40036839396113504984080577 3 [((.small 2),6),((.small 43),1),((.small 61),1),((.small 123923),1),((.small 9342371),1),((.small 206002501),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1030 : checkRows 1030 rows1030 = true := by decide +kernel

private def rows1037 : List (ℕ × Cert) :=
  [(391,(.node 64675584985725106140711617 3 [((.small 2),6),((.small 17),1),((.small 643),1),((.small 247339),1),((.small 18585977),1),((.small 20110483),1)])),
   (673,(.node 15140690688878043812726017 5 [((.small 2),8),((.small 3),1),((.small 11),1),((.small 673),1),((.small 7603),1),((.small 12858757),1),((.small 27239099),1)])),
   (901,(.node 4142501446241085240115937 3 [((.small 2),5),((.small 7),1),((.small 18593),1),((.small 140057),1),((.small 217081),1),((.small 32714369),1)])),
   (960,(.node 3215093572374436317500161 11 [((.small 2),8),((.small 3),1),((.small 5),1),((.small 7531813),1),((.small 8467189),1),((.small 13128757),1)])),
   (692,(.node 14068355923985887564279937 3 [((.small 2),7),((.small 571),1),((.small 536243),1),((.small 3655021),1),((.small 98207749),1)])),
   (413,(.node 61079602685801434097220257 3 [((.small 2),5),((.small 7),1),((.node 272676797704470687934019 2 [((.small 2),1),((.small 1439),1),((.small 34061),1),((.small 18590119),1),((.small 149629709),1)]),1)])),
   (468,(.node 47205865235266652842058017 5 [((.small 2),5),((.small 3),4),((.small 1051),1),((.small 5147),1),((.small 24335141),1),((.small 138347149),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1037 : checkRows 1037 rows1037 = true := by decide +kernel

private def rows1044 : List (ℕ × Cert) :=
  [(801,(.node 7743485203101438607984897 10 [((.small 2),8),((.small 3),2),((.small 3246559),1),((.small 27257807),1),((.small 37978673),1)])),
   (434,(.node 56831574222296570224348097 3 [((.small 2),6),((.small 2999),1),((.small 24509),1),((.small 26113),1),((.small 29669),1),((.small 15593657),1)])),
   (617,(.node 22547354673196289475134017 10 [((.small 2),6),((.small 3),1),((.small 173),1),((.small 346433),1),((.small 25809967),1),((.small 75917441),1)])),
   (812,(.node 7530975005253091485471137 3 [((.small 2),5),((.small 11),1),((.small 293),1),((.small 786551),1),((.small 1736177),1),((.small 53471213),1)])),
   (674,(.node 16855354453549901625110657 3 [((.small 2),7),((.small 7),1),((.small 103),1),((.small 1085179),1),((.small 8425667),1),((.small 19975009),1)])),
   (416,(.node 64369328588401222357391137 15 [((.small 2),5),((.small 3),1),((.small 17),1),((.small 47),1),((.small 229),1),((.small 23669),1),((.small 1535719),1),((.small 100817011),1)])),
   (920,(.node 4297637582779251304788641 3 [((.small 2),5),((.small 5),1),((.small 4987),1),((.small 6857),1),((.small 9457489),1),((.small 83053979),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1044 : checkRows 1044 rows1044 = true := by decide +kernel

private def rows1051 : List (ℕ × Cert) :=
  [(905,(.node 4692794641922282941142081 3 [((.small 2),6),((.small 5),1),((.small 3889),1),((.small 242369497),1),((.node 15558426293 2 [((.small 2),2),((.small 41),1),((.small 4409),1),((.small 21517),1)]),1)])),
   (411,(.node 67812922665334686220656097 10 [((.small 2),5),((.small 3),1),((.small 61967),1),((.small 308509),1),((.small 1966967),1),((.small 18785201),1)])),
   (722,(.node 13613202600917917456816961 3 [((.small 2),6),((.small 5),1),((.small 12821),1),((.small 68531),1),((.small 316453),1),((.small 153000251),1)])),
   (397,(.node 73796151563426120410778657 3 [((.small 2),5),((.small 1801),1),((.small 500791),1),((.small 9156787),1),((.node 279235349 2 [((.small 2),2),((.small 7),1),((.small 9972691),1)]),1)])),
   (635,(.node 22552787312544021906616801 7 [((.small 2),5),((.small 3),1),((.small 5),2),((.small 16943),1),((.small 30391),1),((.small 87587),1),((.small 208359847),1)])),
   (395,(.node 75890718983707452832866401 3 [((.small 2),5),((.small 5),2),((.small 5590861),1),((.small 72087971),1),((.small 235373293),1)])),
   (706,(.node 15595887772650911728020737 3 [((.small 2),8),((.small 3481169),1),((.node 17500281259518749 2 [((.small 2),2),((.small 293),1),((.small 2292959),1),((.small 6512101),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1051 : checkRows 1051 rows1051 = true := by decide +kernel

private def rows1058 : List (ℕ × Cert) :=
  [(575,(.node 31976969986554795735863041 7 [((.small 2),8),((.small 3),2),((.small 5),1),((.small 23),1),((.small 282439),1),((.small 4991303),1),((.small 85608797),1)])),
   (782,(.node 10350447163726392469352897 3 [((.small 2),6),((.small 139),1),((.small 227),1),((.small 71209),1),((.small 481847),1),((.small 149380681),1)])),
   (829,(.node 7987328172120651779586977 3 [((.small 2),5),((.small 17),2),((.small 613),1),((.small 727),1),((.small 6043),1),((.small 17509),1),((.small 18316601),1)])),
   (641,(.node 23297925059439097976714497 7 [((.small 2),8),((.small 3),1),((.small 239),1),((.small 10139),1),((.small 49193),1),((.small 269987),1),((.small 942577),1)])),
   (563,(.node 35446383205746574972016417 3 [((.small 2),5),((.small 1979),1),((.small 1987),1),((.small 8069),1),((.small 873343),1),((.small 39973643),1)])),
   (889,(.node 5907924127231201298109377 3 [((.small 2),6),((.small 7),1),((.small 2435099),1),((.small 49676881),1),((.small 109014923),1)])),
   (538,(.node 41061582053041981898430017 3 [((.small 2),6),((.small 19),1),((.small 1597),1),((.small 182711),1),((.small 1608671),1),((.small 71939143),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1058 : checkRows 1058 rows1058 = true := by decide +kernel

private def rows1065 : List (ℕ × Cert) :=
  [(512,(.node 47208286335730693161115937 3 [((.small 2),5),((.small 199),1),((.small 3271),1),((.small 12739),1),((.small 9785129),1),((.small 18181627),1)])),
   (526,(.node 44481992212391576559203777 3 [((.small 2),6),((.small 131),1),((.small 7433),1),((.small 18133),1),((.small 4516069),1),((.small 8716429),1)])),
   (468,(.node 59635045920041654657766817 11 [((.small 2),5),((.small 3),1),((.small 103),1),((.small 163),1),((.small 10831),1),((.small 91841),1),((.small 126691),1),((.small 293599),1)])),
   (875,(.node 6777516808191874698452321 6 [((.small 2),5),((.small 5),1),((.small 61),1),((.small 1499),1),((.small 52567),1),((.small 313037),1),((.small 28152067),1)])),
   (677,(.node 20916844317571435334596577 3 [((.small 2),5),((.small 73),1),((.small 173),1),((.small 811),1),((.small 1471),1),((.small 740671),1),((.small 58575817),1)])),
   (583,(.node 34730141055218641137989057 3 [((.small 2),6),((.small 41),1),((.small 18131),1),((.small 323077),1),((.small 361213),1),((.small 6255349),1)])),
   (721,(.node 16791506048992114570548097 5 [((.small 2),7),((.small 3),2),((.small 7),2),((.small 1949527),1),((.small 5857531),1),((.small 26049371),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1065 : checkRows 1065 rows1065 = true := by decide +kernel

private def rows1072 : List (ℕ × Cert) :=
  [(503,(.node 52846824803253165871245377 3 [((.small 2),6),((.small 2423),1),((.small 2429239),1),((.small 4828433),1),((.small 29054209),1)])),
   (481,(.node 59350030090422863966273537 3 [((.small 2),15),((.small 37),1),((.small 215279),1),((.small 1686029),1),((.small 134866031),1)])),
   (622,(.node 29582939320861637373028417 10 [((.small 2),6),((.small 3),3),((.small 641),1),((.small 170707),1),((.small 3024157),1),((.small 51734933),1)])),
   (541,(.node 45152062632874921807753121 3 [((.small 2),5),((.small 5),1),((.small 11),1),((.small 37),1),((.small 48383),1),((.small 100197299),1),((.small 143025803),1)])),
   (859,(.node 8157380904527395735431137 3 [((.small 2),5),((.small 83),1),((.small 3627257),1),((.small 22710733),1),((.small 37283201),1)])),
   (616,(.node 31491617408293301450844577 5 [((.small 2),5),((.small 3),1),((.small 7),1),((.small 11),1),((.small 25423),1),((.small 195743),1),((.small 394211),1),((.small 2171657),1)])),
   (1006,(.node 4129388087199532752706817 3 [((.small 2),8),((.small 1409),1),((.small 44389),1),((.small 6490909),1),((.small 39733229),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1072 : checkRows 1072 rows1072 = true := by decide +kernel

private def rows1079 : List (ℕ × Cert) :=
  [(803,(.node 11603695310742160810351777 5 [((.small 2),5),((.small 3),1),((.small 7),1),((.small 3372013),1),((.small 36969689),1),((.small 138513469),1)])),
   (677,(.node 23565962955820718019057377 3 [((.small 2),5),((.small 19),1),((.small 635149),1),((.node 61024747725535553 3 [((.small 2),6),((.small 7),2),((.small 204007),1),((.small 95386051),1)]),1)])),
   (835,(.node 9909836758134964595193761 3 [((.small 2),5),((.small 5),1),((.small 7),1),((.small 1855039),1),((.small 44461429),1),((.small 107278333),1)])),
   (946,(.node 5517017899700780675644577 3 [((.small 2),5),((.small 4201),1),((.small 10627),1),((.small 27431179),1),((.small 140781821),1)])),
   (662,(.node 26357256765725058086993921 3 [((.small 2),18),((.small 5),1),((.small 325021),1),((.small 774313),1),((.small 79902857),1)])),
   (751,(.node 16447123762730712467694977 3 [((.small 2),7),((.small 5479),1),((.small 1005293),1),((.small 3574313),1),((.small 6526697),1)])),
   (688,(.node 23445532203108546175018337 3 [((.small 2),5),((.small 587),1),((.small 542497),1),((.small 23726099),1),((.small 96972443),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1079 : checkRows 1079 rows1079 = true := by decide +kernel

private def rows1086 : List (ℕ × Cert) :=
  [(683,(.node 24340858251851630369868641 3 [((.small 2),5),((.small 5),1),((.small 239),1),((.small 198529),1),((.small 53230291),1),((.small 60233099),1)])),
   (997,(.node 4684443441236089787939297 3 [((.small 2),5),((.small 61),1),((.small 9676937),1),((.small 9804973),1),((.small 25292623),1)])),
   (664,(.node 27498475846807313597824577 3 [((.small 2),6),((.small 17),1),((.small 107),1),((.small 18913),1),((.small 57593),1),((.small 109159),1),((.small 1986581),1)])),
   (818,(.node 11972859173438093180381057 3 [((.small 2),7),((.small 137),1),((.small 17749),1),((.small 118801),1),((.small 188483),1),((.small 1717913),1)])),
   (769,(.node 15923040911626997648398337 3 [((.small 2),11),((.small 2617),1),((.small 2837),1),((.small 9327127),1),((.small 112275529),1)])),
   (675,(.node 26786132762951524529991841 11 [((.small 2),5),((.small 3),1),((.small 5),1),((.small 13),2),((.small 367),1),((.small 65543),1),((.small 1886887),1),((.small 7275181),1)])),
   (1066,(.node 4125801389945862229863937 7 [((.small 2),9),((.small 3),1),((.small 13),1),((.small 151),1),((.small 269),1),((.small 593),1),((.small 389563),1),((.small 22019737),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1086 : checkRows 1086 rows1086 = true := by decide +kernel

private def rows1093 : List (ℕ × Cert) :=
  [(536,(.node 55211580306407205691034657 3 [((.small 2),5),((.small 37),1),((.small 853),1),((.small 4159),1),((.small 101117),1),((.small 203323),1),((.small 639337),1)])),
   (735,(.node 20061481595336582486530561 11 [((.small 2),9),((.small 3),1),((.small 5),1),((.small 2282057),1),((.small 26538713),1),((.small 43131587),1)])),
   (991,(.node 5230044591978098127294721 11 [((.small 2),8),((.small 3),2),((.small 5),1),((.small 4723),1),((.small 7297),1),((.small 116461),1),((.small 113112371),1)])),
   (547,(.node 53889387061597005177390497 3 [((.small 2),5),((.small 5953),1),((.small 31485277),1),((.node 8984830005713 3 [((.small 2),4),((.small 11),1),((.small 22963),1),((.small 2223149),1)]),1)])),
   (1089,(.node 4216917779883845984330497 5 [((.small 2),8),((.small 3),3),((.small 2469989),1),((.small 2601757),1),((.small 94935721),1)])),
   (946,(.node 6640118633085267925727137 5 [((.small 2),5),((.small 3),3),((.small 39541),1),((.small 189697),1),((.small 860641),1),((.small 1190507),1)])),
   (820,(.node 13281594923259743887680161 3 [((.small 2),5),((.small 5),1),((.small 7),1),((.small 23081),1),((.small 37061),1),((.small 93089),1),((.small 148923107),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1093 : checkRows 1093 rows1093 = true := by decide +kernel

private def rows1100 : List (ℕ × Cert) :=
  [(872,(.node 10066246057873898857178497 7 [((.small 2),7),((.small 3),2),((.small 587),1),((.small 26573171),1),((.node 560187713699 2 [((.small 2),1),((.small 164831),1),((.small 1699279),1)]),1)])),
   (961,(.node 6389460951963695609085697 7 [((.small 2),8),((.small 3),1),((.small 127),1),((.small 163),1),((.small 22699),1),((.small 73849),1),((.small 239750947),1)])),
   (601,(.node 43833241730139170941145537 3 [((.small 2),6),((.small 11),1),((.small 23),1),((.small 319699),1),((.small 34911031),1),((.small 242548807),1)])),
   (914,(.node 8299512591273696073095457 5 [((.small 2),5),((.small 3),1),((.small 31),1),((.small 5479),1),((.small 24179),1),((.small 137239),1),((.small 153391919),1)])),
   (586,(.node 48158569150050622678076737 5 [((.small 2),6),((.small 3),2),((.small 1619),1),((.small 161783),1),((.small 11133281),1),((.small 28671353),1)])),
   (850,(.node 12044890296979601702135681 3 [((.small 2),7),((.small 5),1),((.small 17),1),((.small 45233),1),((.small 99971),1),((.small 367219),1),((.small 666683),1)])),
   (833,(.node 13385063248080340144151041 41 [((.small 2),9),((.small 3),1),((.small 5),1),((.small 7),1),((.small 832927),1),((.small 3946853),1),((.small 75736159),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1100 : checkRows 1100 rows1100 = true := by decide +kernel

private def rows1107 : List (ℕ × Cert) :=
  [(918,(.node 8512282472092436974052737 5 [((.small 2),7),((.small 3),4),((.small 19),1),((.small 71),1),((.small 13229),1),((.small 435277),1),((.small 105693031),1)])),
   (826,(.node 14232463265769426209984897 3 [((.small 2),7),((.small 3362537),1),((.small 135992771),1),((.small 243157241),1)])),
   (876,(.node 10929746147581280211211777 5 [((.small 2),9),((.small 3),1),((.small 17),1),((.small 250007),1),((.small 7832843),1),((.small 213746173),1)])),
   (808,(.node 16072163407764985584071137 5 [((.small 2),5),((.small 3),1),((.small 59),1),((.small 101),1),((.small 62731),1),((.small 2471309),1),((.small 181225981),1)])),
   (578,(.node 53632507717857074843721761 3 [((.small 2),5),((.small 5),1),((.small 17),1),((.node 19717833719800395163133 2 [((.small 2),2),((.small 653881),1),((.small 39132829),1),((.small 192645667),1)]),1)])),
   (849,(.node 13121248556705229148968577 5 [((.small 2),7),((.small 3),4),((.small 61),1),((.small 521),1),((.small 1873),1),((.small 214507),1),((.small 99113627),1)])),
   (1049,(.node 5174429039278680534790337 3 [((.small 2),6),((.small 271),1),((.small 56701),1),((.small 34328477),1),((.small 153273797),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1107 : checkRows 1107 rows1107 = true := by decide +kernel

private def rows1114 : List (ℕ × Cert) :=
  [(556,(.node 61380744256985354401573697 3 [((.small 2),6),((.small 5011),1),((.small 1080413),1),((.small 3251389),1),((.small 54484007),1)])),
   (980,(.node 6849481455369980956260001 11 [((.small 2),5),((.small 3),2),((.small 5),4),((.small 9479),1),((.small 31721047),1),((.small 126553789),1)])),
   (699,(.node 30719161735696748009347297 5 [((.small 2),5),((.small 3),1),((.small 233),1),((.small 2069),1),((.small 3947),1),((.small 9483491),1),((.small 17733169),1)])),
   (1012,(.node 6105217525869569740202177 3 [((.small 2),6),((.small 277),1),((.small 80050343),1),((.node 4302077225969 3 [((.small 2),4),((.small 59),1),((.small 173),1),((.small 26342689),1)]),1)])),
   (801,(.node 18251001519557995901389057 7 [((.small 2),8),((.small 3),1),((.small 89),1),((.small 1239943),1),((.small 8576731),1),((.small 25107991),1)])),
   (1067,(.node 5239784927570097373703777 3 [((.small 2),5),((.small 359),1),((.small 1297),1),((.small 2711),1),((.small 4015051),1),((.small 32307881),1)])),
   (613,(.node 49364034948864615017004257 3 [((.small 2),5),((.small 19),1),((.small 26729),1),((.small 365179),1),((.small 567751),1),((.small 14650777),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1114 : checkRows 1114 rows1114 = true := by decide +kernel

private def rows1121 : List (ℕ × Cert) :=
  [(657,(.node 40068390893548042365776257 5 [((.small 2),7),((.small 3),1),((.small 281),1),((.small 1669),1),((.small 71947),1),((.small 89261),1),((.small 34644443),1)])),
   (623,(.node 47930556656461639969810817 3 [((.small 2),7),((.small 107),1),((.small 389),1),((.small 75013),1),((.small 1518281),1),((.small 78991513),1)])),
   (562,(.node 64992874424024729868807521 3 [((.small 2),5),((.small 5),1),((.small 7),1),((.small 281),1),((.small 491),1),((.small 6703),1),((.small 1183031),1),((.small 53038907),1)])),
   (872,(.node 13260515909038124681730817 5 [((.small 2),8),((.small 3),2),((.small 233),1),((.small 3889),1),((.small 14251),1),((.small 80489),1),((.small 5537353),1)])),
   (544,(.node 72096531784390539113310817 5 [((.small 2),5),((.small 3),1),((.small 89),1),((.small 1170461),1),((.small 33482257),1),((.small 215318557),1)])),
   (808,(.node 19189951284906077655420641 3 [((.small 2),5),((.small 5),1),((.small 17),1),((.small 41047),1),((.small 54499),1),((.small 1479197),1),((.small 2132107),1)])),
   (969,(.node 8257753190166151497016897 5 [((.small 2),6),((.small 3),2),((.small 4133),1),((.small 27283),1),((.small 29231),1),((.small 39671),1),((.small 109639),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1121 : checkRows 1121 rows1121 = true := by decide +kernel

private def rows1128 : List (ℕ × Cert) :=
  [(618,(.node 52096558648771802929265857 5 [((.small 2),6),((.small 3),2),((.small 23),1),((.small 27529),1),((.small 62533),1),((.small 516847),1),((.small 4419743),1)])),
   (781,(.node 22910123989906248397170977 3 [((.small 2),5),((.small 7993),1),((.small 34687),1),((.small 16948147),1),((.small 152362709),1)])),
   (755,(.node 26566183845261017314302241 11 [((.small 2),5),((.small 3),3),((.small 5),1),((.small 2562667),1),((.small 11782349),1),((.small 203667329),1)])),
   (1112,(.node 5418334475245302983351297 3 [((.small 2),10),((.small 4716739),1),((.small 26014327),1),((.small 43123243),1)])),
   (793,(.node 22198964302810244513023937 3 [((.small 2),6),((.small 7),1),((.small 53),1),((.small 151),1),((.small 821),1),((.small 3389),1),((.small 51511),1),((.small 43200341),1)])),
   (810,(.node 20493735002639569053993601 19 [((.small 2),7),((.small 3),6),((.small 5),2),((.small 1693),1),((.small 66476507),1),((.small 78058187),1)])),
   (986,(.node 8235317905987850970395297 5 [((.small 2),5),((.small 17),1),((.small 257),1),((.small 223481),1),((.small 12066289),1),((.small 21844093),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1128 : checkRows 1128 rows1128 = true := by decide +kernel

private def rows1135 : List (ℕ × Cert) :=
  [(664,(.node 44513919563030916892325057 3 [((.small 2),6),((.small 31),1),((.small 263),1),((.small 1811),1),((.small 6007),1),((.small 738211),1),((.small 10622869),1)])),
   (974,(.node 8917218414876264088966177 5 [((.small 2),5),((.small 3),1),((.small 317),1),((.small 89611),1),((.small 14432003),1),((.small 226574471),1)])),
   (989,(.node 8395764898198344475858337 5 [((.small 2),5),((.small 7),1),((.small 3126191),1),((.small 85871099),1),((.small 139620671),1)])),
   (679,(.node 42567231833326514453031617 3 [((.small 2),6),((.small 17),1),((.small 1979),1),((.small 545791),1),((.small 1671133),1),((.small 21675211),1)])),
   (958,(.node 9982502430461368039418177 3 [((.small 2),6),((.small 107),1),((.small 2055337),1),((.small 23663909),1),((.small 29971339),1)])),
   (1072,(.node 6308728125633925575281857 5 [((.small 2),6),((.small 3),2),((.small 2189399),1),((.small 28667911),1),((.small 174501179),1)])),
   (817,(.node 21532481333719518083921537 3 [((.small 2),7),((.small 37),1),((.small 6769649),1),((.small 20631097),1),((.small 32553217),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1135 : checkRows 1135 rows1135 = true := by decide +kernel

private def rows1142 : List (ℕ × Cert) :=
  [(1013,(.node 7962112034729118210620257 5 [((.small 2),5),((.small 3),1),((.small 7),2),((.small 238471),1),((.small 53319821),1),((.small 133117979),1)])),
   (783,(.node 26322070919452652385403777 5 [((.small 2),7),((.small 3),2),((.small 73),1),((.small 211),1),((.small 359),1),((.small 59217251),1),((.small 69778169),1)])),
   (661,(.node 49380539642478802026450017 3 [((.small 2),5),((.small 11),1),((.small 937),1),((.small 5407),1),((.small 10559),1),((.small 1311797),1),((.small 1999069),1)])),
   (799,(.node 24721703727453901268866817 3 [((.small 2),8),((.small 17),1),((.small 23),1),((.small 199),1),((.small 1237),1),((.small 4327),1),((.small 71059),1),((.small 3263119),1)])),
   (1081,(.node 6520770947400183562758337 5 [((.small 2),6),((.small 3),3),((.small 251),1),((.small 942763),1),((.small 1599883),1),((.small 9967603),1)])),
   (998,(.node 8992033080400274488518017 3 [((.small 2),7),((.small 2056741),1),((.small 148144723),1),((.small 230559029),1)])),
   (593,(.node 71096813890536251225886337 7 [((.small 2),7),((.small 3),3),((.small 47),1),((.small 11443),1),((.small 17747),1),((.small 79229),1),((.small 27203797),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1142 : checkRows 1142 rows1142 = true := by decide +kernel

private def rows1149 : List (ℕ × Cert) :=
  [(609,(.node 66560581668041252730577921 22 [((.small 2),10),((.small 3),1),((.small 5),1),((.small 43),1),((.small 4006349),1),((.small 4814209),1),((.small 5224969),1)])),
   (964,(.node 10956389394865139504656577 3 [((.small 2),6),((.small 43),1),((.small 619),1),((.small 280537),1),((.small 4224889),1),((.small 5426539),1)])),
   (786,(.node 28192559245812744273316897 5 [((.small 2),5),((.small 3),1),((.small 7),1),((.small 4673),1),((.small 328333),1),((.small 2211259),1),((.small 12365603),1)])),
   (782,(.node 29086558378941609393185057 3 [((.small 2),5),((.small 3631),1),((.small 17549911),1),((.node 14263995444113 3 [((.small 2),4),((.small 17),1),((.small 23663),1),((.small 2216167),1)]),1)])),
   (668,(.node 52114928900778768453278657 3 [((.small 2),6),((.small 12479),1),((.small 641959),1),((.small 2500441),1),((.small 40651679),1)])),
   (598,(.node 73467753178235792056510337 3 [((.small 2),7),((.small 13),1),((.small 433),1),((.small 152197),1),((.small 9959581),1),((.small 67267979),1)])),
   (994,(.node 10003779978856165817228257 5 [((.small 2),5),((.small 3),1),((.small 7),1),((.small 127),1),((.small 469801),1),((.small 954263),1),((.small 261462323),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1149 : checkRows 1149 rows1149 = true := by decide +kernel

private def rows1156 : List (ℕ × Cert) :=
  [(1072,(.node 7369717381968125602219457 3 [((.small 2),6),((.small 17),1),((.small 61),1),((.small 283),1),((.small 27539),1),((.small 2559131),1),((.small 5567561),1)])),
   (767,(.node 33093471702201868901738497 15 [((.small 2),11),((.small 3),1),((.small 13),1),((.small 1213),1),((.small 26693),1),((.small 105929),1),((.small 120802163),1)])),
   (668,(.node 54711682839295626400763777 3 [((.small 2),7),((.small 12700997),1),((.node 33653659014485011 2 [((.small 2),1),((.small 3),2),((.small 5),1),((.small 2847413),1),((.small 131322553),1)]),1)])),
   (622,(.node 68801226712970311754999297 3 [((.small 2),9),((.small 19),1),((.small 173),1),((.small 3313),1),((.small 87385513),1),((.small 141210061),1)])),
   (1006,(.node 9990430456899348484558241 6 [((.small 2),5),((.small 5),1),((.small 139),1),((.small 199),1),((.small 449),1),((.small 661),1),((.small 131303),1),((.small 57926047),1)])),
   (835,(.node 24270170999541382815676321 7 [((.small 2),5),((.small 3),1),((.small 5),1),((.small 23),1),((.small 179),1),((.small 14347),1),((.small 14537),1),((.small 49031),1),((.small 1201003),1)])),
   (661,(.node 58816035932904271960099937 3 [((.small 2),5),((.small 907),1),((.small 15733),1),((.small 18371),1),((.node 7011228891223 6 [((.small 2),1),((.small 3),2),((.small 424139),1),((.small 918361),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1156 : checkRows 1156 rows1156 = true := by decide +kernel

private def rows1163 : List (ℕ × Cert) :=
  [(1054,(.node 8419563616898237200916417 3 [((.small 2),6),((.small 17),1),((.small 79),1),((.small 137),1),((.small 983),1),((.small 1879),1),((.small 4603),1),((.small 6691),1),((.small 12569),1)])),
   (965,(.node 12733605175397615208102881 3 [((.small 2),5),((.small 5),1),((.small 2281),1),((.small 505049),1),((.small 8285201),1),((.small 8338147),1)])),
   (967,(.node 12746164408623194204514497 3 [((.small 2),6),((.small 11),2),((.small 24404441),1),((.node 67444308678899 2 [((.small 2),1),((.small 561313),1),((.small 60077273),1)]),1)])),
   (1132,(.node 7024886039872742566715777 3 [((.small 2),7),((.small 83),1),((.small 1231),1),((.small 125933),1),((.small 1768787),1),((.small 2411449),1)])),
   (1156,(.node 6922510741767247696356577 7 [((.small 2),5),((.small 3),1),((.small 11832889),1),((.small 73100333),1),((.small 83364713),1)])),
   (905,(.node 18132494679070655668360001 7 [((.small 2),6),((.small 5),4),((.small 103),1),((.small 88591),1),((.small 270593),1),((.small 183592181),1)])),
   (1124,(.node 7296683668349647127616001 13 [((.small 2),9),((.small 3),2),((.small 5),3),((.small 1627),1),((.small 1999),1),((.small 170393),1),((.small 22858669),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1163 : checkRows 1163 rows1163 = true := by decide +kernel

private def rows1170 : List (ℕ × Cert) :=
  [(1121,(.node 7401411206120996317500161 3 [((.small 2),8),((.small 5),1),((.small 478001),1),((.small 48840427),1),((.small 247683061),1)])),
   (742,(.node 43256773844248576149558017 3 [((.small 2),8),((.small 68449),1),((.small 6552011),1),((.node 376766633849 3 [((.small 2),3),((.small 11),1),((.small 197),1),((.small 21733193),1)]),1)])),
   (788,(.node 34687597041580644598118497 5 [((.small 2),5),((.small 3),1),((.small 653),1),((.small 1163),1),((.small 352853),1),((.small 565463),1),((.small 2384581),1)])),
   (703,(.node 53419492813828294167538177 10 [((.small 2),9),((.small 3),3),((.small 4139),1),((.small 14683607),1),((.node 63582537563 2 [((.small 2),1),((.small 12979),1),((.small 2449439),1)]),1)])),
   (1022,(.node 10805565583114019717305217 3 [((.small 2),7),((.small 307),1),((.small 3709),1),((.small 6883),1),((.small 933551),1),((.small 11537893),1)])),
   (880,(.node 22282705093420114553704961 3 [((.small 2),9),((.small 5),1),((.small 1489),1),((.small 11027),1),((.small 21745531),1),((.small 24378437),1)])),
   (1096,(.node 8314803857336527711811137 5 [((.small 2),6),((.small 3),1),((.small 46997),1),((.node 921468819079822439 17 [((.small 2),1),((.small 13799),1),((.small 271169),1),((.small 123129749),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1170 : checkRows 1170 rows1170 = true := by decide +kernel

private def rows1177 : List (ℕ × Cert) :=
  [(677,(.node 62898522714307674885838817 3 [((.small 2),5),((.small 7),1),((.small 59053),1),((.small 12848909),1),((.node 370070279617 7 [((.small 2),6),((.small 3),1),((.small 541),1),((.small 3562753),1)]),1)])),
   (651,(.node 71783961993459794868664417 5 [((.small 2),5),((.small 3),1),((.small 31),1),((.small 139),1),((.small 1979),1),((.small 25633),1),((.small 26297),1),((.small 130085311),1)])),
   (890,(.node 22079404862748477524705441 3 [((.small 2),5),((.small 5),1),((.small 43),1),((.small 641051),1),((.small 28207099),1),((.small 177479387),1)])),
   (683,(.node 62901750188618590814145377 3 [((.small 2),5),((.small 1117),1),((.small 6959),1),((.small 96787),1),((.small 347933),1),((.small 7509311),1)])),
   (1172,(.node 7608260949953564317227457 5 [((.small 2),6),((.small 3),1),((.small 353),1),((.small 336571),1),((.small 1932641),1),((.small 172576471),1)])),
   (1153,(.node 7779534910202252285715457 7 [((.small 2),10),((.small 3),2),((.small 29),1),((.small 61),1),((.small 40289),1),((.small 1873979),1),((.small 6320219),1)])),
   (1022,(.node 11899888877163855863868161 3 [((.small 2),8),((.small 5),1),((.small 7),1),((.small 47),1),((.small 239),1),((.small 25171),1),((.small 190529),1),((.small 24653443),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1177 : checkRows 1177 rows1177 = true := by decide +kernel

private def rows1184 : List (ℕ × Cert) :=
  [(1116,(.node 8481970683051177319186657 15 [((.small 2),5),((.small 3),1),((.small 14097533),1),((.small 37201313),1),((.small 168470609),1)])),
   (1184,(.node 7803005801963200640557217 3 [((.small 2),5),((.small 103),1),((.small 1207721),1),((.small 8871409),1),((.small 220960939),1)])),
   (673,(.node 69799658749338834904679681 3 [((.small 2),8),((.small 5),1),((.small 219577),1),((.node 248345607226262153 3 [((.small 2),3),((.small 2053),1),((.small 2421467),1),((.small 6244519),1)]),1)])),
   (918,(.node 20812793928564757230504577 10 [((.small 2),7),((.small 3),6),((.small 573277),1),((.small 10733179),1),((.small 36249331),1)])),
   (980,(.node 15357550505899477231032161 3 [((.small 2),5),((.small 5),1),((.small 11),1),((.small 43),1),((.small 17401),1),((.small 95500529),1),((.small 122112703),1)])),
   (1094,(.node 9485858961548358307913441 6 [((.small 2),5),((.small 5),1),((.small 2687),1),((.small 3527),1),((.small 52305181),1),((.small 119602111),1)])),
   (961,(.node 17258713521638666863828481 3 [((.small 2),9),((.small 5),1),((.small 53),1),((.small 641),1),((.small 5573),1),((.small 1136327),1),((.small 31335901),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1184 : checkRows 1184 rows1184 = true := by decide +kernel

private def rows1191 : List (ℕ × Cert) :=
  [(764,(.node 47319641154560327164715297 3 [((.small 2),5),((.small 499),1),((.small 2341),1),((.small 10193),1),((.small 1072849),1),((.small 115757431),1)])),
   (674,(.node 73493986933393303412803457 3 [((.small 2),7),((.small 47),1),((.small 379),1),((.small 126641),1),((.small 7878989),1),((.small 32304271),1)])),
   (1081,(.node 10328096006028416803473857 3 [((.small 2),6),((.small 72883),1),((.small 20067169),1),((.node 110338720477 5 [((.small 2),2),((.small 3),1),((.small 191),1),((.small 48140803),1)]),1)])),
   (726,(.node 58574770526747759089495297 5 [((.small 2),8),((.small 3),1),((.small 43),1),((.small 1053953),1),((.small 16619573),1),((.small 101260441),1)])),
   (1114,(.node 9443573449552332876120737 3 [((.small 2),5),((.small 4583),1),((.small 16953493),1),((.node 3798195681367 5 [((.small 2),1),((.small 3),2),((.small 8513),1),((.small 24786899),1)]),1)])),
   (871,(.node 29126250937067443403797697 3 [((.small 2),6),((.small 11),1),((.small 13),2),((.small 877),1),((.small 136691),1),((.small 228751),1),((.small 8927353),1)])),
   (692,(.node 70801074819369771268835777 3 [((.small 2),6),((.small 7019),1),((.small 1276031),1),((.small 1624811),1),((.small 76018721),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1191 : checkRows 1191 rows1191 = true := by decide +kernel

private def rows1198 : List (ℕ × Cert) :=
  [(718,(.node 63225315418373265911441537 3 [((.small 2),7),((.small 701),1),((.small 55109),1),((.small 69253417),1),((.small 184628729),1)])),
   (681,(.node 75936383302595921279620417 5 [((.small 2),6),((.small 3),2),((.small 29),1),((.small 173),1),((.small 13757),1),((.small 29444291),1),((.small 64872179),1)])),
   (937,(.node 21696420926230438827686977 5 [((.small 2),6),((.small 3),2),((.small 103),1),((.small 1970291),1),((.small 11581447),1),((.small 16026371),1)])),
   (1190,(.node 8708293111448437264373921 3 [((.small 2),5),((.small 5),1),((.small 7098893),1),((.small 66156577),1),((.small 115890917),1)])),
   (1048,(.node 12953527595358237743604257 3 [((.small 2),5),((.small 103),1),((.small 139),1),((.small 46649),1),((.small 7850191),1),((.small 77208211),1)])),
   (765,(.node 52960025304212085134881441 7 [((.small 2),5),((.small 3),1),((.small 5),1),((.small 18912731),1),((.small 39411847),1),((.small 148021879),1)])),
   (922,(.node 24427157591273110043913857 3 [((.small 2),7),((.small 127),1),((.small 1104661),1),((.small 18584347),1),((.small 73195253),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1198 : checkRows 1198 rows1198 = true := by decide +kernel

private def rows1205 : List (ℕ × Cert) :=
  [(1084,(.node 11521889402499646071362177 3 [((.small 2),7),((.node 90014760957028484932517 3 [((.small 2),2),((.small 7),1),((.small 9221),1),((.small 19531),1),((.small 112207),1),((.small 159086471),1)]),1)])),
   (712,(.node 70152566996733288053520097 5 [((.small 2),5),((.small 3),2),((.small 47),1),((.small 71),1),((.small 349),1),((.small 1103),1),((.small 2084767),1),((.small 90957059),1)])),
   (886,(.node 30251421677641061384161217 3 [((.small 2),6),((.small 16445587),1),((.small 31725209),1),((.node 905966093 2 [((.small 2),2),((.small 226491523),1)]),1)])),
   (813,(.node 44007084461574890554580257 10 [((.small 2),5),((.small 3),1),((.small 137),1),((.small 163),1),((.small 6997),1),((.small 20239781),1),((.small 144952433),1)])),
   (1195,(.node 9196483466754872675695201 14 [((.small 2),5),((.small 3),1),((.small 5),2),((.small 107),1),((.small 3361),1),((.small 33721),1),((.small 39089),1),((.small 8083571),1)])),
   (848,(.node 37750009605542830809907937 3 [((.small 2),5),((.small 11),2),((.small 103),1),((.small 499),1),((.small 6163),1),((.small 305021),1),((.small 100907173),1)])),
   (1101,(.node 11488583714723059049077537 5 [((.small 2),5),((.small 3),3),((.small 389),1),((.small 257503),1),((.small 7176773),1),((.small 18496589),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1205 : checkRows 1205 rows1205 = true := by decide +kernel

private def rows1212 : List (ℕ × Cert) :=
  [(1178,(.node 9555173210419342077815297 3 [((.small 2),9),((.small 83),1),((.small 3001291),1),((.small 4525523),1),((.small 16554407),1)])),
   (712,(.node 74902463508730201469977121 3 [((.small 2),5),((.small 5),1),((.small 27793),1),((.small 40193),1),((.small 1783553),1),((.small 234965581),1)])),
   (849,(.node 39107921977316220166723201 13 [((.small 2),7),((.small 3),1),((.small 5),2),((.small 7),1),((.small 11),1),((.small 146291),1),((.small 2333399),1),((.small 154987319),1)])),
   (842,(.node 40896144138124513236313697 3 [((.small 2),5),((.small 79),1),((.small 2810153),1),((.small 63722779),1),((.small 90340111),1)])),
   (1180,(.node 9834730530016563578126561 3 [((.small 2),5),((.small 5),1),((.small 50839),1),((.small 118861),1),((.small 2755541),1),((.small 3691469),1)])),
   (1064,(.node 14125048902035457225774817 5 [((.small 2),5),((.small 3),1),((.small 7),3),((.small 52121),1),((.small 42166951),1),((.small 195181957),1)])),
   (1173,(.node 10100065556616456890096737 10 [((.small 2),5),((.small 3),1),((.small 23),1),((.small 212897),1),((.small 124768793),1),((.small 172206527),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1212 : checkRows 1212 rows1212 = true := by decide +kernel

private def rows1219 : List (ℕ × Cert) :=
  [(980,(.node 21383286833991672421657121 3 [((.small 2),5),((.small 5),1),((.small 619),1),((.small 1306891),1),((.small 7027063),1),((.small 23509891),1)])),
   (819,(.node 48110291298935882285772577 5 [((.small 2),5),((.small 3),1),((.small 19),1),((.small 3630793),1),((.small 49061693),1),((.small 148070701),1)])),
   (964,(.node 23641039611280933588506817 10 [((.small 2),6),((.small 3),2),((.small 7),1),((.small 361967),1),((.small 76630139),1),((.small 211386601),1)])),
   (868,(.node 38574171049596083096481857 3 [((.small 2),6),((.small 1846331),1),((.node 326442779030379059 2 [((.small 2),1),((.small 379),1),((.small 9743),1),((.small 22369),1),((.small 1976053),1)]),1)])),
   (878,(.node 37079986284161518462296577 5 [((.small 2),9),((.small 3),1),((.small 11),1),((.small 71),1),((.small 77899),1),((.small 4151011),1),((.small 95589799),1)])),
   (849,(.node 43219609403708258566723201 19 [((.small 2),7),((.small 3),1),((.small 5),2),((.small 1455023),1),((.small 21251533),1),((.small 145596013),1)])),
   (818,(.node 50770054682038117242889217 3 [((.small 2),10),((.small 197),1),((.small 17029),1),((.small 313711),1),((.node 47111025263 5 [((.small 2),1),((.small 7),1),((.small 83),1),((.small 40543051),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1219 : checkRows 1219 rows1219 = true := by decide +kernel

private def rows1226 : List (ℕ × Cert) :=
  [(809,(.node 53543318161612328614172737 5 [((.small 2),6),((.small 3),4),((.small 58907),1),((.node 175336923901012547 2 [((.small 2),1),((.small 2003),1),((.small 187349),1),((.small 233620559),1)]),1)])),
   (892,(.node 36018979993735486128474337 5 [((.small 2),5),((.small 3),4),((.small 13259),1),((.small 325883),1),((.small 387227),1),((.small 8305357),1)])),
   (779,(.node 62990007692686288416793697 3 [((.small 2),5),((.small 7),1),((.small 41),1),((.small 251),1),((.small 2713),1),((.small 8429),1),((.small 220529),1),((.small 5418443),1)])),
   (886,(.node 37862331782265107927098337 3 [((.small 2),5),((.small 3372167),1),((.small 103295719),1),((.node 3396768751 3 [((.small 2),1),((.small 3),3),((.small 5),5),((.small 20129),1)]),1)])),
   (876,(.node 40178948269180828363632001 11 [((.small 2),7),((.small 3),2),((.small 5),3),((.small 3380249),1),((.small 3755809),1),((.small 21977783),1)])),
   (785,(.node 62998592553310069607167361 3 [((.small 2),7),((.small 5),1),((.small 359),1),((.small 668719),1),((.small 16242817),1),((.small 25243607),1)])),
   (1059,(.node 16853389232528175146399137 5 [((.small 2),5),((.small 3),1),((.small 431),1),((.small 781243),1),((.small 5405459),1),((.small 96453953),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1226 : checkRows 1226 rows1226 = true := by decide +kernel

private def rows1233 : List (ℕ × Cert) :=
  [(932,(.node 31391723407456765977088001 3 [((.small 2),12),((.small 5),3),((.small 243910567),1),((.node 251370658247 5 [((.small 2),1),((.small 151),1),((.small 353),1),((.small 2357941),1)]),1)])),
   (806,(.node 58675699357025208811515137 5 [((.small 2),8),((.small 13),1),((.small 409),1),((.small 2269),1),((.small 90246943),1),((.small 210515779),1)])),
   (1224,(.node 10884901140616308109691137 5 [((.small 2),8),((.small 3),1),((.small 811259),1),((.node 17470435902932953 5 [((.small 2),3),((.small 3),2),((.small 1271197),1),((.small 190879103),1)]),1)])),
   (825,(.node 54621961635524909576921281 14 [((.small 2),6),((.small 3),3),((.small 5),1),((.small 103),1),((.small 1373),1),((.small 119771),1),((.small 135089),1),((.small 2762957),1)])),
   (1054,(.node 18147741925827426728209697 3 [((.small 2),5),((.small 7331),1),((.small 134947),1),((.small 2730811),1),((.small 209920339),1)])),
   (1177,(.node 11840391878584351607174081 6 [((.small 2),6),((.small 5),1),((.small 1019443),1),((.small 22714849),1),((.node 1597876817 3 [((.small 2),4),((.small 99867301),1)]),1)])),
   (899,(.node 39264641215734407798672801 7 [((.small 2),5),((.small 5),2),((.small 31),1),((.small 151),1),((.small 1613867),1),((.small 2137507),1),((.small 3039469),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1233 : checkRows 1233 rows1233 = true := by decide +kernel

private def rows1240 : List (ℕ × Cert) :=
  [(1174,(.node 12124043195689568314986977 5 [((.small 2),5),((.small 7),2),((.small 7751363),1),((.small 12094813),1),((.small 82475353),1)])),
   (1063,(.node 18161585098025952345603521 6 [((.small 2),6),((.small 5),1),((.small 691),1),((.small 231809),1),((.small 11836423),1),((.small 29934703),1)])),
   (911,(.node 38148063433948287653961857 3 [((.small 2),7),((.small 2243),1),((.small 26787599),1),((.node 4960203149861 2 [((.small 2),2),((.small 5),1),((.small 7),1),((.small 11057),1),((.small 3204307),1)]),1)])),
   (1030,(.node 21575203065142001053993601 3 [((.small 2),7),((.small 5),2),((.small 29),2),((.small 17471),1),((.small 31721),1),((.small 114157),1),((.small 126719),1)])),
   (1147,(.node 13515868509410040113111777 3 [((.small 2),5),((.small 641),1),((.small 124793),1),((.small 40429979),1),((.small 130599709),1)])),
   (948,(.node 32783563282069650320869057 10 [((.small 2),6),((.small 3),1),((.small 19697),1),((.small 317003),1),((.small 967999),1),((.small 28249877),1)])),
   (1216,(.node 11852202554121254410281377 3 [((.small 2),5),((.small 1483),1),((.small 28151),1),((.small 61350061),1),((.small 144610261),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1240 : checkRows 1240 rows1240 = true := by decide +kernel

private def rows1247 : List (ℕ × Cert) :=
  [(1044,(.node 21060197939451566388318817 5 [((.small 2),5),((.small 3),1),((.small 29),1),((.small 3501283),1),((.small 31140779),1),((.small 69380357),1)])),
   (1217,(.node 12017748403239840785098241 11 [((.small 2),9),((.small 5),1),((.small 179),1),((.small 257),1),((.small 42853),1),((.small 49211),1),((.small 48389771),1)])),
   (1042,(.node 21698199204730263103974017 3 [((.small 2),7),((.small 97),1),((.small 210437),1),((.small 35752531),1),((.small 232280683),1)])),
   (1180,(.node 13031907909262720821405761 3 [((.small 2),6),((.small 5),1),((.small 3853),1),((.small 276247),1),((.small 998219),1),((.small 38329717),1)])),
   (929,(.node 38228447162364461156609537 3 [((.small 2),9),((.small 257),1),((.small 2789329),1),((.small 8748143),1),((.small 11906057),1)])),
   (904,(.node 43610904598992910239003137 3 [((.small 2),9),((.small 97),1),((.small 6054733),1),((.small 6686681),1),((.small 21689413),1)])),
   (1057,(.node 21098991905165386574656001 3 [((.small 2),9),((.small 5),3),((.small 7),1),((.small 116791),1),((.small 5452571),1),((.small 73955927),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1247 : checkRows 1247 rows1247 = true := by decide +kernel

private def rows1254 : List (ℕ × Cert) :=
  [(889,(.node 47827451092634989486207681 13 [((.small 2),6),((.small 3),1),((.small 5),1),((.small 19471),1),((.small 76597),1),((.small 533909),1),((.small 62566051),1)])),
   (884,(.node 49475062468498623828618977 3 [((.small 2),5),((.small 29),1),((.small 71),1),((.small 1909373),1),((.small 3115727),1),((.small 126220487),1)])),
   (983,(.node 30900171072270680298373441 19 [((.small 2),6),((.small 3),1),((.small 5),1),((.small 1857091),1),((.small 101216527),1),((.small 171239927),1)])),
   (919,(.node 42606931271219330384794177 5 [((.small 2),6),((.small 3),3),((.small 7388351),1),((.small 41731099),1),((.small 79970383),1)])),
   (1072,(.node 20752325471500816783003361 3 [((.small 2),5),((.small 5),1),((.small 17),1),((.small 12022691),1),((.small 20172953),1),((.small 31457681),1)])),
   (816,(.node 70945063233384175189035457 5 [((.small 2),6),((.small 3),1),((.small 269),1),((.small 2947583),1),((.small 3646931),1),((.small 127783589),1)])),
   (1182,(.node 14143562880550189972575457 7 [((.small 2),5),((.small 3),1),((.small 13),2),((.small 424037),1),((.small 43378879),1),((.small 47393503),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1254 : checkRows 1254 rows1254 = true := by decide +kernel

private def rows1261 : List (ℕ × Cert) :=
  [(1105,(.node 18568726904446057952329601 3 [((.small 2),7),((.small 5),2),((.small 13),1),((.small 103),1),((.small 15031),1),((.small 10998199),1),((.small 26214533),1)])),
   (829,(.node 68678321020465101648673697 3 [((.small 2),5),((.small 11),1),((.small 809),1),((.small 19001),1),((.small 103069),1),((.small 242069),1),((.small 508727),1)])),
   (1003,(.node 30123365513834199649904737 10 [((.small 2),5),((.small 3),1),((.small 7),2),((.small 9068539),1),((.small 18570401),1),((.small 38025731),1)])),
   (836,(.node 67731112150411241159901857 3 [((.small 2),5),((.small 11),2),((.small 617),1),((.small 12959),1),((.small 20941511),1),((.small 104469181),1)])),
   (1186,(.node 14624234849250996378561281 3 [((.small 2),8),((.small 5),1),((.small 43801),1),((.small 57269),1),((.small 462337),1),((.small 9851467),1)])),
   (836,(.node 69017411732792691350185217 3 [((.small 2),8),((.small 102071),1),((.small 158803),1),((.node 16632503786897 3 [((.small 2),4),((.small 87613),1),((.small 11865037),1)]),1)])),
   (1103,(.node 19873326319291054696241537 3 [((.small 2),7),((.small 50167427),1),((.node 3094844028366481 21 [((.small 2),4),((.small 3),1),((.small 5),1),((.small 13),1),((.small 17),2),((.small 181),1),((.small 18963031),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1261 : checkRows 1261 rows1261 = true := by decide +kernel

private def rows1268 : List (ℕ × Cert) :=
  [(818,(.node 76444694792925812979978817 5 [((.small 2),6),((.small 3),2),((.small 1237),1),((.small 119237),1),((.small 13155767),1),((.small 68395567),1)])),
   (1077,(.node 22682912921176957911406177 5 [((.small 2),5),((.small 3),1),((.small 433),1),((.small 829),1),((.small 6203),1),((.small 1048717),1),((.small 101187083),1)])),
   (830,(.node 73676628948269410584004481 3 [((.small 2),7),((.small 5),1),((.small 47),1),((.small 1637),1),((.small 12049),1),((.small 862319),1),((.small 144007223),1)])),
   (960,(.node 40153254634548161954663041 11 [((.small 2),7),((.small 3),2),((.small 5),1),((.small 1123),1),((.small 332263),1),((.small 3176519),1),((.small 5881459),1)])),
   (1079,(.node 23171238013894527087355457 3 [((.small 2),6),((.small 67),1),((.small 433),1),((.small 2309),1),((.small 6869),1),((.small 198463),1),((.small 3964693),1)])),
   (1153,(.node 17382880087307484103173377 3 [((.small 2),8),((.small 68240297),1),((.node 995040735843293 2 [((.small 2),2),((.small 1951),1),((.small 6173),1),((.small 20655101),1)]),1)])),
   (929,(.node 47992103114126215652117761 7 [((.small 2),8),((.small 3),1),((.small 5),1),((.small 1979),1),((.small 36341),1),((.small 3373627),1),((.small 51510863),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1268 : checkRows 1268 rows1268 = true := by decide +kernel

private def rows1275 : List (ℕ × Cert) :=
  [(1029,(.node 30051973516767265367414497 5 [((.small 2),5),((.small 3),2),((.small 701),1),((.small 649991),1),((.small 3947623),1),((.small 58012219),1)])),
   (890,(.node 58891251505843433570725121 3 [((.small 2),8),((.small 5),1),((.small 23),1),((.small 13109),1),((.small 22567),1),((.small 85303),1),((.small 79269347),1)])),
   (1259,(.node 14271225787497519613378657 5 [((.small 2),5),((.small 3),2),((.small 624977),1),((.small 5717599),1),((.node 13867272869 2 [((.small 2),2),((.small 809),1),((.small 4285313),1)]),1)])),
   (1214,(.node 15300891353016816579417857 3 [((.small 2),8),((.small 3019),1),((.small 7289047),1),((.node 2716082156707 2 [((.small 2),1),((.small 3),1),((.small 154501),1),((.small 2929951),1)]),1)])),
   (977,(.node 40063178339333289851280257 3 [((.small 2),7),((.small 23),1),((.small 4440193),1),((.small 46542031),1),((.small 65850703),1)])),
   (927,(.node 51363168262766792669746177 5 [((.small 2),10),((.small 3),1),((.small 5171),1),((.small 157999),1),((.small 218579),1),((.small 93625313),1)])),
   (1118,(.node 21449090630580175653752801 3 [((.small 2),5),((.small 5),2),((.small 17),2),((.small 199),1),((.small 14149),1),((.small 295727),1),((.small 111416947),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1275 : checkRows 1275 rows1275 = true := by decide +kernel

private def rows1282 : List (ℕ × Cert) :=
  [(1246,(.node 14970901244025465042794177 3 [((.small 2),6),((.small 163),1),((.node 998815271 11 [((.small 2),1),((.small 5),1),((.small 99881527),1)]),1),((.node 1436796275183 5 [((.small 2),1),((.small 53161),1),((.small 13513631),1)]),1)])),
   (1106,(.node 22997707854491487978508897 5 [((.small 2),5),((.small 3),3),((.small 10093),1),((.small 199697),1),((.small 1368071),1),((.small 9653179),1)])),
   (1187,(.node 17247509303693966201569697 3 [((.small 2),5),((.small 797),1),((.small 171079),1),((.small 27934771),1),((.small 141506461),1)])),
   (908,(.node 58959640299135178844916737 3 [((.small 2),10),((.small 43),1),((.small 1709),1),((.small 8423),1),((.small 1898383),1),((.small 48999733),1)])),
   (1160,(.node 19168905091272488029041121 14 [((.small 2),5),((.small 3),3),((.small 5),1),((.small 2387951),1),((.small 17987447),1),((.small 103304353),1)])),
   (1127,(.node 21928793663303478987238337 3 [((.small 2),6),((.small 7),1),((.small 23),1),((.small 7743487),1),((.small 13393657),1),((.small 20519801),1)])),
   (1046,(.node 31618743090791208121329377 3 [((.small 2),5),((.small 15286561),1),((.small 67315123),1),((.node 960223181 2 [((.small 2),2),((.small 5),1),((.small 7),1),((.small 6858737),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1282 : checkRows 1282 rows1282 = true := by decide +kernel

private def rows1289 : List (ℕ × Cert) :=
  [(867,(.node 74114800588068966387954337 5 [((.small 2),5),((.small 3),1),((.small 11),1),((.small 19),1),((.small 6287),1),((.small 366461),1),((.small 1192099),1),((.small 1344943),1)])),
   (1072,(.node 28629287426066620504287457 7 [((.small 2),5),((.small 3),2),((.small 499),1),((.small 547),1),((.small 55663),1),((.small 187711),1),((.small 34855703),1)])),
   (890,(.node 67886182139428527766660001 3 [((.small 2),5),((.small 5),4),((.node 3394309106971426388333 3 [((.small 2),2),((.small 7),1),((.small 31),1),((.small 619),1),((.small 75311809),1),((.small 83883769),1)]),1)])),
   (868,(.node 75859681156526337356888417 3 [((.small 2),5),((.small 17),2),((.small 10067),1),((.small 54835199),1),((.node 14859482999 7 [((.small 2),1),((.small 39703),1),((.small 187133),1)]),1)])),
   (1128,(.node 23153558671638027142081057 5 [((.small 2),5),((.small 3),6),((.small 26785399),1),((.node 37054599555023 5 [((.small 2),1),((.small 7),1),((.small 17),1),((.small 859),1),((.small 181247491),1)]),1)])),
   (923,(.node 59873925846656819951390177 3 [((.small 2),5),((.small 7),1),((.small 668527),1),((.small 1112569),1),((.node 359371647023 5 [((.small 2),1),((.small 253951),1),((.small 707561),1)]),1)])),
   (932,(.node 57950674951432898418364897 10 [((.small 2),5),((.small 3),1),((.small 7),2),((.small 1297),1),((.small 6793),1),((.small 13881487),1),((.small 100728787),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1289 : checkRows 1289 rows1289 = true := by decide +kernel

private def rows1296 : List (ℕ × Cert) :=
  [(1026,(.node 37581925570803442624905217 5 [((.small 2),14),((.small 3),3),((.small 162053),1),((.small 3591481),1),((.small 145970359),1)])),
   (1286,(.node 16100647049175233592911777 3 [((.small 2),5),((.small 11),1),((.small 557),1),((.small 2089),1),((.small 19531),1),((.small 23981),1),((.small 83929621),1)])),
   (1137,(.node 23438460554995463287144321 23 [((.small 2),7),((.small 3),1),((.small 5),1),((.small 59),1),((.small 523),1),((.small 69379),1),((.small 1555699),1),((.small 3665393),1)])),
   (950,(.node 55335456145607523954716801 3 [((.small 2),7),((.small 5),2),((.small 17),1),((.small 23),1),((.small 93257),1),((.small 7871191),1),((.small 60249697),1)])),
   (1250,(.node 17058415201649328269540801 6 [((.small 2),6),((.small 5),2),((.small 11),2),((.small 13297),1),((.small 24968579),1),((.small 265390781),1)])),
   (1093,(.node 29064964356951579254706401 3 [((.small 2),5),((.small 5),2),((.small 9237187),1),((.small 56334101),1),((.small 69818209),1)])),
   (1147,(.node 23415971673124241370276577 10 [((.small 2),5),((.small 3),1),((.small 31),1),((.small 10691),1),((.small 81223),1),((.small 701681),1),((.small 12913447),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1296 : checkRows 1296 rows1296 = true := by decide +kernel

private def rows1303 : List (ℕ × Cert) :=
  [(1295,(.node 16689184178701119030555521 6 [((.small 2),7),((.small 5),1),((.small 73),1),((.small 227),1),((.small 1429),1),((.small 20047),1),((.small 52901),1),((.small 1038391),1)])),
   (904,(.node 71861938081038784229200961 3 [((.small 2),6),((.small 5),1),((.small 67),1),((.small 89),1),((.small 139),1),((.small 1031),1),((.small 3761),1),((.small 169241),1),((.small 412859),1)])),
   (904,(.node 72534874782454983450339937 10 [((.small 2),5),((.small 3),1),((.small 47),1),((.small 89),1),((.small 179),1),((.small 523),1),((.small 761),1),((.small 23873),1),((.small 106204127),1)])),
   (1262,(.node 17531858616496323817602497 3 [((.small 2),6),((.small 23),1),((.small 89),1),((.small 57713),1),((.small 17577787),1),((.small 131914427),1)])),
   (1003,(.node 46619576846191363671746657 3 [((.small 2),5),((.small 7),2),((.small 103),1),((.small 401),1),((.small 92507),1),((.small 256639),1),((.small 30320993),1)])),
   (1149,(.node 24605736329249962368732577 5 [((.small 2),5),((.small 3),2),((.small 8591927),1),((.small 42628259),1),((.small 233268289),1)])),
   (1259,(.node 18015943612677544328986721 3 [((.small 2),5),((.small 5),1),((.small 17),1),((.small 23),1),((.small 1431113),1),((.node 201227043783449 3 [((.small 2),3),((.small 37),1),((.small 4813),1),((.small 141246851),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1303 : checkRows 1303 rows1303 = true := by decide +kernel

private def rows1310 : List (ℕ × Cert) :=
  [(922,(.node 69952191155586227196293537 5 [((.small 2),5),((.small 7),1),((.small 9539),1),((.small 26189),1),((.small 26381659),1),((.small 47383751),1)])),
   (1309,(.node 17507355049667590929794977 5 [((.small 2),5),((.small 3),1),((.small 37),1),((.small 97),1),((.small 230479),1),((.small 3145091),1),((.small 70098911),1)])),
   (1121,(.node 28674490550304396962173697 3 [((.small 2),8),((.small 821143),1),((.small 77915521),1),((.node 1750704997 2 [((.small 2),2),((.small 3),1),((.small 145892083),1)]),1)])),
   (1026,(.node 44392836592900702484165377 5 [((.small 2),8),((.small 3),2),((.small 617),1),((.small 98407),1),((.small 17716213),1),((.small 17912177),1)])),
   (1033,(.node 43394747944365549452064577 5 [((.small 2),6),((.small 3),1),((.small 3701),1),((.small 376931),1),((.small 6564323),1),((.small 24681131),1)])),
   (1142,(.node 27056243761968835334605697 5 [((.small 2),7),((.small 11),1),((.small 19),1),((.small 101),1),((.small 593),1),((.small 5003),1),((.small 145687),1),((.small 23167751),1)])),
   (1237,(.node 19906155729632394955855457 3 [((.small 2),5),((.small 67),1),((.small 1789),1),((.small 148783),1),((.small 1839647),1),((.small 18961141),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1310 : checkRows 1310 rows1310 = true := by decide +kernel

private def rows1317 : List (ℕ × Cert) :=
  [(1213,(.node 21405387038957593628113057 5 [((.small 2),5),((.small 3),1),((.small 311),1),((.small 1966667),1),((.small 12998593),1),((.small 28045571),1)])),
   (1034,(.node 44904826960096062893777057 3 [((.small 2),5),((.small 4759),1),((.small 1514603),1),((.small 9746533),1),((.small 19974613),1)])),
   (1296,(.node 18541644179458748294862337 10 [((.small 2),9),((.small 3),1),((.small 17),1),((.small 127),1),((.small 131),1),((.small 15991),1),((.small 81677),1),((.small 32678167),1)])),
   (1124,(.node 30594481406788480201558817 3 [((.small 2),5),((.small 4072667),1),((.node 234754656828594139 3 [((.small 2),1),((.small 3),2),((.small 1009),1),((.small 2101501),1),((.small 6150649),1)]),1)])),
   (1238,(.node 20702642936634399787292321 3 [((.small 2),5),((.small 5),1),((.small 10313),1),((.small 650011),1),((.small 4087253),1),((.small 4722463),1)])),
   (1096,(.node 35226507870320085232123937 3 [((.small 2),5),((.small 11),1),((.small 20847977),1),((.node 4800240639644459 2 [((.small 2),1),((.small 17),2),((.small 149),1),((.small 16879),1),((.small 3302191),1)]),1)])),
   (1279,(.node 19426445838065027010779137 5 [((.small 2),11),((.small 3),2),((.small 701),1),((.small 319313),1),((.small 536069),1),((.small 8783459),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1317 : checkRows 1317 rows1317 = true := by decide +kernel

private def rows1324 : List (ℕ × Cert) :=
  [(1016,(.node 51704997303252733091259137 3 [((.small 2),8),((.small 47),1),((.small 413443),1),((.node 10393912424153711 13 [((.small 2),1),((.small 5),1),((.small 23),1),((.small 43),1),((.small 40879),1),((.small 25708841),1)]),1)])),
   (1269,(.node 20031526158538576913925217 7 [((.small 2),5),((.small 3),1),((.small 1553),1),((.small 235051),1),((.small 5127779),1),((.small 111475633),1)])),
   (1121,(.node 32837514834357402001543937 3 [((.small 2),8),((.small 31),1),((.small 79),1),((.small 809),1),((.small 30011),1),((.small 35839),1),((.small 60194479),1)])),
   (1072,(.node 41175912450632774637275777 3 [((.small 2),7),((.small 53),1),((.small 331),1),((.small 3140321),1),((.node 5839226954339 2 [((.small 2),1),((.small 41),1),((.small 1531),1),((.small 46512139),1)]),1)])),
   (1134,(.node 31681378013994999376601377 10 [((.small 2),5),((.small 3),1),((.small 29),1),((.small 2039),1),((.small 75269),1),((.small 313909),1),((.small 236209681),1)])),
   (1037,(.node 49245166720512838756077857 3 [((.small 2),5),((.small 31),1),((.small 6629033),1),((.small 31481383),1),((.small 237874537),1)])),
   (1288,(.node 20202892298335647580041377 3 [((.small 2),5),((.small 7),3),((.small 14891),1),((.small 265261),1),((.small 453643),1),((.small 1027207),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1324 : checkRows 1324 rows1324 = true := by decide +kernel

private def rows1331 : List (ℕ × Cert) :=
  [(1012,(.node 56304897854808706209188897 3 [((.small 2),5),((.small 11),1),((.small 223),1),((.small 228707),1),((.small 13027723),1),((.small 240741341),1)])),
   (956,(.node 73465031384719819283458337 3 [((.small 2),5),((.small 971),1),((.small 3074243),1),((.small 4174997),1),((.small 184211653),1)])),
   (1256,(.node 21904672962370146103393697 3 [((.small 2),5),((.small 17),1),((.small 1303),1),((.small 2003),1),((.small 9929),1),((.small 15053),1),((.small 103224773),1)])),
   (1316,(.node 20226019342010414261825857 5 [((.small 2),6),((.small 3),1),((.small 409),1),((.small 2610221),1),((.small 7902757),1),((.small 12486191),1)])),
   (1324,(.node 20280658027511819502200737 10 [((.small 2),5),((.small 3),3),((.small 6197689),1),((.small 30783457),1),((.small 123032863),1)])),
   (1258,(.node 22343883303030185976187841 3 [((.small 2),6),((.small 5),1),((.small 17),1),((.small 163),1),((.small 607),1),((.small 26879),1),((.small 71879),1),((.small 21486631),1)])),
   (1139,(.node 33816076117373069401775137 10 [((.small 2),5),((.small 3),1),((.small 23),1),((.small 47),1),((.small 1259),1),((.small 7297),1),((.small 2573057),1),((.small 13785001),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1331 : checkRows 1331 rows1331 = true := by decide +kernel

private def rows1338 : List (ℕ × Cert) :=
  [(1263,(.node 22455487409072026185864577 5 [((.small 2),7),((.small 3),2),((.small 3709),1),((.small 8893),1),((.small 13589189),1),((.small 43488191),1)])),
   (1039,(.node 53688082938620554970692481 3 [((.small 2),7),((.small 5),1),((.small 41),1),((.small 71),1),((.small 53381),1),((.small 16240229),1),((.small 33241213),1)])),
   (1334,(.node 20866536960808240500279457 5 [((.small 2),5),((.small 3),1),((.small 61),1),((.small 677),1),((.small 51869),1),((.small 4940503),1),((.small 20539109),1)])),
   (1089,(.node 43655953163399903822512897 5 [((.small 2),8),((.small 3),3),((.small 11),1),((.small 1579),1),((.small 33967),1),((.small 141221),1),((.small 75806851),1)])),
   (1259,(.node 23410993472261895280902497 3 [((.small 2),5),((.small 5483),1),((.small 95761753),1),((.node 1393347786697 5 [((.small 2),3),((.small 3),2),((.small 23),1),((.small 1277),1),((.small 658883),1)]),1)])),
   (1270,(.node 23021469027537938703615041 3 [((.small 2),6),((.small 5),1),((.small 11717),1),((.small 50383),1),((.small 7882601),1),((.small 15460127),1)])),
   (1055,(.node 52352551795116545951518721 3 [((.small 2),12),((.small 5),1),((.small 587),1),((.small 1319),1),((.small 2309),1),((.small 689459),1),((.small 2073923),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1338 : checkRows 1338 rows1338 = true := by decide +kernel

private def rows1345 : List (ℕ × Cert) :=
  [(1076,(.node 48075393612374717052553601 6 [((.small 2),7),((.small 5),2),((.small 7),1),((.small 269),1),((.small 389),1),((.small 26501),1),((.small 110821),1),((.small 6983749),1)])),
   (1267,(.node 23739114391668350870653217 3 [((.small 2),5),((.small 11),1),((.small 13850633),1),((.small 47376037),1),((.small 102776423),1)])),
   (1318,(.node 22032127871618933826272257 5 [((.small 2),10),((.small 3),1),((.small 7),1),((.small 17),1),((.small 738349),1),((.small 1845559),1),((.small 44228137),1)])),
   (1034,(.node 59804257780853465713782017 3 [((.small 2),8),((.small 3259),1),((.node 71681614592346993079 3 [((.small 2),1),((.small 3),6),((.small 13),1),((.small 877),1),((.small 491873),1),((.small 8767067),1)]),1)])),
   (1237,(.node 26354951172175811279845217 3 [((.small 2),5),((.small 17),1),((.small 4162667),1),((.small 90478543),1),((.small 128631119),1)])),
   (1134,(.node 39088647567666881741684737 10 [((.small 2),15),((.small 3),3),((.small 7),2),((.small 1489),1),((.small 3361),1),((.small 19427),1),((.small 9274103),1)])),
   (1186,(.node 31961396758188125452504097 3 [((.small 2),5),((.small 41),1),((.small 433),1),((.small 1543),1),((.small 79903),1),((.small 348563),1),((.small 1309163),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1345 : checkRows 1345 rows1345 = true := by decide +kernel

private def rows1352 : List (ℕ × Cert) :=
  [(1034,(.node 62093789561485770234987457 5 [((.small 2),6),((.small 3),2),((.small 7),1),((.small 11),1),((.small 71),1),((.small 1109),1),((.small 82497713),1),((.small 215527729),1)])),
   (1081,(.node 50725907966935949493537217 5 [((.small 2),6),((.small 3),3),((.small 5407),1),((.small 93257),1),((.small 7083151),1),((.small 8219053),1)])),
   (1007,(.node 71474217441865014042729857 3 [((.small 2),7),((.small 152843),1),((.small 547139),1),((.small 2249089),1),((.small 2968859),1)])),
   (1343,(.node 22848582546982722305496577 5 [((.small 2),9),((.small 3),1),((.small 17),1),((.small 73),1),((.small 179),1),((.small 397),1),((.small 4790743),1),((.small 35208689),1)])),
   (1089,(.node 50360473387595471731155457 5 [((.small 2),9),((.small 3),1),((.small 151),2),((.small 1229),1),((.small 21002203),1),((.small 55709333),1)])),
   (1147,(.node 39535755831793665218093537 3 [((.small 2),5),((.small 7),1),((.small 631),1),((.small 491611),1),((.small 5681449),1),((.small 100145621),1)])),
   (1203,(.node 31992793143083059244118817 5 [((.small 2),5),((.small 3),1),((.small 8933),1),((.small 1777031),1),((.small 1781531),1),((.small 11784067),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1352 : checkRows 1352 rows1352 = true := by decide +kernel

private def rows1359 : List (ℕ × Cert) :=
  [(1298,(.node 24682102834835120802147617 3 [((.small 2),5),((.small 16691),1),((.small 155454947),1),((.node 297266024369 3 [((.small 2),4),((.small 151),1),((.small 2689),1),((.small 45757),1)]),1)])),
   (1201,(.node 32822256712290554408329601 3 [((.small 2),7),((.small 5),2),((.small 370801),1),((.small 123917861),1),((.small 223225423),1)])),
   (1023,(.node 70957087715477529806561281 23 [((.small 2),13),((.small 3),5),((.small 5),1),((.small 929),1),((.small 34310041),1),((.small 223662209),1)])),
   (1123,(.node 45910573049750702163397537 7 [((.small 2),5),((.small 3),1),((.small 89),1),((.small 137),1),((.small 5879),1),((.small 55417577),1),((.small 120387089),1)])),
   (1222,(.node 31292811663179197129768961 6 [((.small 2),14),((.small 5),1),((.small 47),1),((.small 59),1),((.small 1087),1),((.small 3094877),1),((.small 40947919),1)])),
   (1117,(.node 48018724898583602388043937 3 [((.small 2),5),((.small 13),1),((.small 31),1),((.small 173),1),((.small 330683),1),((.small 347771),1),((.small 187156219),1)])),
   (1127,(.node 46418723847288045692103617 3 [((.small 2),6),((.small 7),1),((.small 60566267),1),((.node 1710741440832251 2 [((.small 2),1),((.small 5),3),((.small 227),1),((.small 41227),1),((.small 731201),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1359 : checkRows 1359 rows1359 = true := by decide +kernel

private def rows1366 : List (ℕ × Cert) :=
  [(1292,(.node 26355650065199398287252737 3 [((.small 2),8),((.small 17),1),((.small 349),1),((.small 3533),1),((.node 4911518469459829 7 [((.small 2),2),((.small 3),1),((.small 15792593),1),((.small 25916783),1)]),1)])),
   (1172,(.node 39177949619175208738834657 5 [((.small 2),5),((.small 3),1),((.small 19),1),((.small 7109),1),((.small 1073393),1),((.small 1171073),1),((.small 2403619),1)])),
   (1271,(.node 28144245210022872114696257 3 [((.small 2),6),((.small 13841),1),((.small 429973),1),((.node 73892605150253 2 [((.small 2),2),((.small 7),1),((.small 54559),1),((.small 48370051),1)]),1)])),
   (1153,(.node 43157124713067549518914817 3 [((.small 2),8),((.small 2857),1),((.node 59006831785236302173 2 [((.small 2),2),((.small 3),1),((.small 3049),1),((.small 9161),1),((.small 123377),1),((.small 1426877),1)]),1)])),
   (1311,(.node 26212039537560466879457281 41 [((.small 2),11),((.small 3),3),((.small 5),1),((.small 7),1),((.small 167),1),((.small 40559),1),((.small 151357),1),((.small 13210913),1)])),
   (1279,(.node 28263089068607126424508417 10 [((.small 2),11),((.small 3),2),((.small 29),1),((.small 541),1),((.small 251003),1),((.small 582721),1),((.small 668209),1)])),
   (1051,(.node 69300858300221336065448417 3 [((.small 2),5),((.small 7),1),((.small 131),1),((.small 1493),1),((.small 8221),1),((.node 192413191656563 2 [((.small 2),1),((.small 7144211),1),((.small 13466371),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1366 : checkRows 1366 rows1366 = true := by decide +kernel

private def rows1373 : List (ℕ × Cert) :=
  [(1217,(.node 34840337432087143285098241 7 [((.small 2),8),((.small 3),1),((.small 5),1),((.small 9337),1),((.small 375359),1),((.small 453977),1),((.small 5702471),1)])),
   (1169,(.node 42325500574432629845491841 3 [((.small 2),7),((.small 5),1),((.small 117053),1),((.small 151553),1),((.small 201757),1),((.small 18477637),1)])),
   (1231,(.node 33766771326377103972423041 3 [((.small 2),7),((.small 5),1),((.small 37),1),((.small 92454079),1),((.node 15423458244157 5 [((.small 2),2),((.small 3),3),((.small 203209),1),((.small 702773),1)]),1)])),
   (1368,(.node 25804961076514981332916801 7 [((.small 2),6),((.small 3),2),((.small 5),2),((.small 23),1),((.small 73),1),((.small 3637),1),((.small 4211279),1),((.small 69683941),1)])),
   (1338,(.node 26525801248959851521590337 5 [((.small 2),6),((.small 3),1),((.small 11),1),((.small 13),1),((.small 233),1),((.small 1051),1),((.small 2887),1),((.small 236329),1),((.small 5782409),1)])),
   (1160,(.node 45588054798647315458732961 6 [((.small 2),5),((.small 5),1),((.small 2115059),1),((.small 7222031),1),((.node 18653023789 14 [((.small 2),2),((.small 3),1),((.small 7),1),((.small 222059807),1)]),1)])),
   (1211,(.node 37599138597908302418413537 5 [((.small 2),5),((.small 3),1),((.small 7),1),((.small 83),1),((.small 103),1),((.small 491),1),((.small 1481),1),((.small 181693),1),((.small 49535729),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1373 : checkRows 1373 rows1373 = true := by decide +kernel

private def rows1380 : List (ℕ × Cert) :=
  [(1138,(.node 50957458929599200225094977 5 [((.small 2),6),((.small 3),1),((.small 59),1),((.small 499),1),((.small 83023),1),((.small 720887),1),((.small 150621983),1)])),
   (1067,(.node 70135277044227805405703777 3 [((.small 2),5),((.small 97),1),((.node 22595127913733184731219 2 [((.small 2),1),((.small 11),1),((.small 223),1),((.small 613),1),((.small 75962611),1),((.small 98906971),1)]),1)])),
   (1116,(.node 57078135070023692795776897 5 [((.small 2),7),((.small 3),1),((.small 241),1),((.small 207199),1),((.small 40194971),1),((.small 74056321),1)])),
   (1094,(.node 63423428349255147807378497 3 [((.small 2),6),((.small 1804433),1),((.small 72743179),1),((.node 7549821827 2 [((.small 2),1),((.small 8663),1),((.small 435751),1)]),1)])),
   (1120,(.node 57147998890613271054716801 6 [((.small 2),7),((.small 5),2),((.small 17),1),((.small 23),1),((.small 239),1),((.small 631),1),((.small 967),1),((.small 75941),1),((.small 4124243),1)])),
   (1119,(.node 57931165636951513835556097 11 [((.small 2),8),((.small 3),1),((.small 7),1),((.small 47),1),((.small 151),1),((.small 28477),1),((.small 573379),1),((.small 92991271),1)])),
   (1345,(.node 28000944817874595649743361 11 [((.small 2),9),((.small 3),1),((.small 5),1),((.small 7),1),((.small 17),1),((.small 2207),1),((.small 64661),1),((.small 316919),1),((.small 677441),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1380 : checkRows 1380 rows1380 = true := by decide +kernel

private def rows1387 : List (ℕ × Cert) :=
  [(1232,(.node 37438681221647096740202177 3 [((.small 2),6),((.small 2040319),1),((.small 78799313),1),((.node 3638480597 2 [((.small 2),2),((.small 11777),1),((.small 77237),1)]),1)])),
   (1193,(.node 43734791007740050519442497 5 [((.small 2),6),((.small 3),1),((.small 163),1),((.small 4700821),1),((.small 5122697),1),((.small 58031773),1)])),
   (1280,(.node 32698296666396979662988001 12 [((.small 2),5),((.small 5),3),((.small 19),1),((.small 277),1),((.small 304363),1),((.small 1759987),1),((.small 2899549),1)])),
   (1165,(.node 49901525309935696313074721 3 [((.small 2),5),((.small 5),1),((.small 43),1),((.small 71),1),((.small 139),1),((.small 601),1),((.small 4129),1),((.small 30637),1),((.small 9666887),1)])),
   (1355,(.node 28654779670391353587243361 19 [((.small 2),5),((.small 3),1),((.small 5),1),((.small 43),1),((.small 487261),1),((.small 33979511),1),((.small 83851069),1)])),
   (1333,(.node 29726304038061907489824097 5 [((.small 2),5),((.small 3),2),((.small 97),1),((.small 1033),1),((.small 4127),1),((.small 7049773),1),((.small 35405177),1)])),
   (1082,(.node 73294454944846924622689601 3 [((.small 2),6),((.small 5),2),((.small 89),1),((.small 227),1),((.small 1801),1),((.small 22268959),1),((.small 56535553),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1387 : checkRows 1387 rows1387 = true := by decide +kernel

private def rows1394 : List (ℕ × Cert) :=
  [(1121,(.node 62413230164889942889403137 7 [((.small 2),8),((.small 3),1),((.small 467),1),((.small 601),1),((.small 1699),1),((.small 7759379),1),((.small 21963611),1)])),
   (1241,(.node 38941726136938741819606721 3 [((.small 2),6),((.small 5),1),((.small 31),1),((.small 212227),1),((.small 75819941),1),((.small 243960463),1)])),
   (1336,(.node 30458096977908611142019457 3 [((.small 2),7),((.small 5419),1),((.small 7561),1),((.node 5807569374791153 3 [((.small 2),4),((.small 67),1),((.small 34883),1),((.small 155305127),1)]),1)])),
   (1122,(.node 63883167513298952624663617 10 [((.small 2),6),((.small 3),3),((.small 11),1),((.small 223),1),((.small 10234421),1),((.node 1472590102619 2 [((.small 2),1),((.small 51329),1),((.small 14344621),1)]),1)])),
   (1332,(.node 31126922153333088414225601 19 [((.small 2),6),((.small 3),1),((.small 5),2),((.small 7),1),((.small 283),1),((.small 977),1),((.small 18691),1),((.small 276359),1),((.small 648649),1)])),
   (1379,(.node 29608471237285727887680161 3 [((.small 2),5),((.small 5),1),((.small 7),2),((.small 11743),1),((.small 82903787),1),((.node 3879238589 2 [((.small 2),2),((.small 19),1),((.small 51042613),1)]),1)])),
   (1217,(.node 44443571850701349773108737 47 [((.small 2),9),((.small 3),1),((.small 43),1),((.small 97),1),((.small 179),1),((.small 163586077),1),((.small 236907157),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1394 : checkRows 1394 rows1394 = true := by decide +kernel

private def rows1401 : List (ℕ × Cert) :=
  [(1087,(.node 77135332949069169933590017 7 [((.small 2),9),((.small 3),1),((.small 13),1),((.node 3862947363234633910937 5 [((.small 2),3),((.small 7),2),((.small 139187),1),((.small 3151637),1),((.small 22464557),1)]),1)])),
   (1339,(.node 31667406765784535417418977 3 [((.small 2),5),((.small 155181097),1),((.node 6377107009565519 13 [((.small 2),1),((.small 929),1),((.small 258143),1),((.small 13295897),1)]),1)])),
   (1178,(.node 53295288866580376729876897 11 [((.small 2),5),((.small 3),2),((.small 7),1),((.small 599),1),((.node 44133815011279030469 2 [((.small 2),2),((.small 47741),1),((.small 5138687),1),((.small 44974651),1)]),1)])),
   (1235,(.node 43085385150260954229882401 6 [((.small 2),5),((.small 5),2),((.small 13),1),((.small 1297),1),((.small 14197),1),((.small 942163),1),((.small 238799843),1)])),
   (1150,(.node 60996163750989242486546081 3 [((.small 2),5),((.small 5),1),((.small 7),2),((.small 22349),1),((.small 66067),1),((.small 143981),1),((.small 36596419),1)])),
   (1323,(.node 33679464451590545839114081 29 [((.small 2),5),((.small 3),1),((.small 5),1),((.small 7),1),((.small 23),1),((.small 457),1),((.small 41039),1),((.small 4291621),1),((.small 5414567),1)])),
   (1192,(.node 52220437350354644274424897 7 [((.small 2),6),((.small 3),1),((.small 21283),1),((.small 740141),1),((.small 838919),1),((.small 20581259),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1401 : checkRows 1401 rows1401 = true := by decide +kernel

private def rows1408 : List (ℕ × Cert) :=
  [(1163,(.node 59359243288454219664271457 3 [((.small 2),5),((.small 27253),1),((.small 383909),1),((.small 7296979),1),((.small 24297001),1)])),
   (1393,(.node 31276231593550385063118977 3 [((.small 2),7),((.small 4075391),1),((.small 35891987),1),((.node 1670466101 2 [((.small 2),2),((.small 5),2),((.small 97),1),((.small 172213),1)]),1)])),
   (1207,(.node 50554472460394101028577857 5 [((.small 2),6),((.small 3),2),((.small 17),1),((.small 1409),1),((.small 15131),1),((.small 967507),1),((.small 250296881),1)])),
   (1168,(.node 59747594077930257528865601 3 [((.small 2),6),((.small 5),2),((.small 53),1),((.small 271),1),((.small 1061),1),((.small 1721),1),((.small 2557),1),((.small 13841),1),((.small 40231),1)])),
   (1309,(.node 36519516128438535270483617 3 [((.small 2),5),((.small 22279),1),((.small 442517),1),((.small 975967),1),((.small 118608073),1)])),
   (1271,(.node 41172137268183049548525377 3 [((.small 2),6),((.small 11779),1),((.small 644629),1),((.small 4155659),1),((.small 20387561),1)])),
   (1216,(.node 50602542771894117826333217 3 [((.small 2),5),((.small 26347),1),((.node 60019336608406694579 2 [((.small 2),1),((.small 37),1),((.small 8389),1),((.small 3446917),1),((.small 28049069),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1408 : checkRows 1408 rows1408 = true := by decide +kernel

private def rows1415 : List (ℕ × Cert) :=
  [(1287,(.node 39825315556525610324627137 5 [((.small 2),6),((.small 3),1),((.small 14707607),1),((.small 22966357),1),((.node 614078467 2 [((.small 2),1),((.small 3),1),((.small 102346411),1)]),1)])),
   (1403,(.node 32498701021478452484020961 3 [((.small 2),5),((.small 5),1),((.small 13),1),((.small 307),1),((.small 835633),1),((.small 2374153),1),((.small 25653109),1)])),
   (1258,(.node 44524511511172561389080897 3 [((.small 2),6),((.small 7),1),((.small 17),1),((.small 79),1),((.small 97),1),((.small 497551),1),((.small 520361),1),((.small 2946667),1)])),
   (1314,(.node 37833869517530509011099937 5 [((.small 2),5),((.small 3),1),((.small 73),1),((.small 19483),1),((.small 32507),1),((.small 122741),1),((.small 69448727),1)])),
   (1301,(.node 39515306786959209054572897 3 [((.small 2),5),((.small 79),1),((.small 18688823),1),((.small 20931419),1),((.small 39958361),1)])),
   (1279,(.node 42597135476662457287833857 3 [((.small 2),8),((.small 71),1),((.small 467),1),((.small 593),1),((.small 44939),1),((.small 49043),1),((.small 3839813),1)])),
   (1217,(.node 53673211647092159382095617 10 [((.small 2),8),((.small 3),1),((.small 11),1),((.small 1237),1),((.small 829319),1),((.small 1786937),1),((.small 3465797),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1415 : checkRows 1415 rows1415 = true := by decide +kernel

private def rows1422 : List (ℕ × Cert) :=
  [(1193,(.node 59576040899947582199841857 3 [((.small 2),6),((.small 31),1),((.small 61),1),((.small 109),1),((.small 19940411),1),((.node 226485046181 3 [((.small 2),2),((.small 5),1),((.small 36493),1),((.small 310313),1)]),1)])),
   (1228,(.node 52374711574371993112895777 3 [((.small 2),5),((.small 11),1),((.small 20479),1),((.small 1564543),1),((.small 1805473),1),((.small 2572123),1)])),
   (1174,(.node 65569660477844530920085601 12 [((.small 2),5),((.small 5),2),((.small 7),1),((.small 29),1),((.small 27143),1),((.small 33797),1),((.small 230017),1),((.small 1913467),1)])),
   (1156,(.node 71322076861619567205661441 22 [((.small 2),8),((.small 3),1),((.small 5),1),((.small 293),1),((.small 5387),1),((.small 51131081),1),((.small 230140571),1)])),
   (1306,(.node 41267086373342131966151777 3 [((.small 2),5),((.small 59),1),((.small 28627),1),((.small 33794753),1),((.node 22593145667 2 [((.small 2),1),((.small 7),1),((.small 13),1),((.small 124138163),1)]),1)])),
   (1224,(.node 55114158124084813407042817 5 [((.small 2),8),((.small 3),1),((.small 7),2),((.small 17),1),((.small 29),1),((.small 487),1),((.small 48951403),1),((.small 124613431),1)])),
   (1333,(.node 39067873256731872305061217 11 [((.small 2),5),((.small 3),2),((.small 2369363),1),((.node 57252661452460289 3 [((.small 2),8),((.small 149),1),((.small 136753),1),((.small 10975709),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1422 : checkRows 1422 rows1422 = true := by decide +kernel

private def rows1429 : List (ℕ × Cert) :=
  [(1225,(.node 55888808055022888976518721 3 [((.small 2),6),((.small 5),1),((.small 31),1),((.small 1327),1),((.small 6563),1),((.small 10448597),1),((.small 61913003),1)])),
   (1310,(.node 42161419119408265641782401 19 [((.small 2),7),((.small 3),1),((.small 5),2),((.small 11),1),((.node 399255862873184333729 3 [((.small 2),5),((.small 3527),1),((.small 33291611),1),((.small 106257857),1)]),1)])),
   (1231,(.node 55595468002093062911481217 5 [((.small 2),7),((.small 3),1),((.small 5261),1),((.small 48043741),1),((.node 572800050049 11 [((.small 2),7),((.small 3),1),((.small 41),1),((.small 36382117),1)]),1)])),
   (1237,(.node 54826331204890996932482657 3 [((.small 2),5),((.small 63199),1),((.small 147083),1),((.small 10508779),1),((.small 17539381),1)])),
   (1311,(.node 43087993188101372013463297 5 [((.small 2),8),((.small 3),2),((.small 7),1),((.small 149),1),((.small 217199),1),((.node 82552772384507 2 [((.small 2),1),((.small 404161),1),((.small 102128573),1)]),1)])),
   (1398,(.node 36513140425092743216591617 5 [((.small 2),8),((.small 3),1),((.small 43),1),((.small 6247),1),((.small 70621),1),((.small 133723),1),((.small 18741659),1)])),
   (1229,(.node 58047659104845918553190177 3 [((.small 2),5),((.small 203279),1),((.small 652339),1),((.small 887707),1),((.small 15409879),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1429 : checkRows 1429 rows1429 = true := by decide +kernel

private def rows1436 : List (ℕ × Cert) :=
  [(1204,(.node 64623339159088837617719777 3 [((.small 2),5),((.small 58613),1),((.small 42951049),1),((.node 802179742939 3 [((.small 2),1),((.small 3),1),((.small 7),2),((.small 2657),1),((.small 1026911),1)]),1)])),
   (1279,(.node 49259004590404736483383297 5 [((.small 2),11),((.small 3),2),((.small 47),1),((.small 167771),1),((.small 4608521),1),((.small 73542239),1)])),
   (1181,(.node 72239672258667041858351777 3 [((.small 2),5),((.small 7),1),((.small 11),1),((.small 8431),1),((.small 16529),1),((.small 1432957),1),((.small 146816963),1)])),
   (1309,(.node 45534716088216121242044321 3 [((.small 2),5),((.small 5),1),((.small 19),1),((.small 560113),1),((.small 115191001),1),((.small 232153291),1)])),
   (1262,(.node 53637471861633881563963937 3 [((.small 2),5),((.small 7),1),((.small 3037),1),((.small 1578701),1),((.small 4304903),1),((.small 11601449),1)])),
   (1234,(.node 60048803465400847095124097 3 [((.small 2),7),((.small 79804903),1),((.node 5878476878462519 7 [((.small 2),1),((.small 11),1),((.small 881),1),((.small 22111),1),((.small 13716959),1)]),1)])),
   (1203,(.node 68449666803457617327887137 11 [((.small 2),5),((.small 3),2),((.small 137),1),((.small 3989),1),((.small 23227),1),((.small 647263),1),((.small 28928129),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1436 : checkRows 1436 rows1436 = true := by decide +kernel

private def rows1443 : List (ℕ × Cert) :=
  [(1241,(.node 59507042139222449425483457 5 [((.small 2),6),((.small 11),2),((.small 29),2),((.small 11317),1),((.small 16931),1),((.small 21863),1),((.small 2181139),1)])),
   (1303,(.node 48342801067816821794449217 3 [((.small 2),6),((.small 92861),1),((.small 60568567),1),((.node 134298506087 5 [((.small 2),1),((.small 23),1),((.small 569),1),((.small 5130989),1)]),1)])),
   (1182,(.node 76577470518906451924478497 5 [((.small 2),5),((.small 3),2),((.small 101),1),((.small 4987),1),((.small 111893),1),((.small 138071),1),((.small 34169797),1)])),
   (1326,(.node 45911566168726199793647617 5 [((.small 2),15),((.small 3),3),((.small 761),1),((.small 33287),1),((.small 252881),1),((.small 8100893),1)])),
   (1381,(.node 40835906314350762039203297 5 [((.small 2),5),((.small 7),1),((.small 271),1),((.small 4900087),1),((.node 137284371138977 3 [((.small 2),5),((.node 4290136598093 2 [((.small 2),2),((.small 34781),1),((.small 30836783),1)]),1)]),1)])),
   (1232,(.node 64370229408353252932531201 47 [((.small 2),10),((.small 3),2),((.small 5),2),((.small 7),2),((.small 59951),1),((.small 2288929),1),((.small 41550643),1)])),
   (1255,(.node 59513729495957351797295041 13 [((.small 2),6),((.small 3),1),((.small 5),1),((.small 4357),1),((.small 907471),1),((.node 15679262046067 3 [((.small 2),1),((.small 3),1),((.small 19),1),((.small 1301),1),((.small 105716669),1)]),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1443 : checkRows 1443 rows1443 = true := by decide +kernel

private def rows1450 : List (ℕ × Cert) :=
  [(1196,(.node 75602409170708521999389761 3 [((.small 2),6),((.small 5),1),((.small 29),1),((.small 223),1),((.small 415087),1),((.small 1386731),1),((.small 63467507),1)])),
   (1329,(.node 47405610402387604382238337 15 [((.small 2),7),((.small 3),2),((.small 24419),1),((.small 182129),1),((.small 2478731),1),((.small 3732853),1)])),
   (1206,(.node 73904828326858515779891617 10 [((.small 2),5),((.small 3),1),((.small 7),1),((.small 9239),1),((.small 268813),1),((.small 1792039),1),((.small 24710461),1)])),
   (1316,(.node 50050515012151889404753217 3 [((.small 2),6),((.small 31),1),((.small 883),1),((.small 1039),1),((.small 8513),1),((.small 31033),1),((.small 104084063),1)])),
   (1428,(.node 40435330033653623862547777 5 [((.small 2),6),((.small 3),1),((.small 11),2),((.small 17),1),((.small 743),1),((.small 4297),1),((.small 871459),1),((.small 36798011),1)])),
   (1362,(.node 44986266610538017936785697 5 [((.small 2),5),((.small 3),2),((.small 10433),1),((.small 10723),1),((.small 30960311),1),((.small 45097933),1)])),
   (1294,(.node 55064499067669443536167457 3 [((.small 2),5),((.small 11),2),((.small 1859489),1),((.small 75537401),1),((.small 101246657),1)]))]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem checked1450 : checkRows 1450 rows1450 = true := by decide +kernel

private theorem interval_result (n : ℕ) (lo : 728 < n) (hi : n ≤ 1456) : good n := by
  by_cases h1093 : n < 1093
  · by_cases h911 : n < 911
    · by_cases h820 : n < 820
      · by_cases h771 : n < 771
        · by_cases h750 : n < 750
          · by_cases h736 : n < 736
            · exact rows_sound checked729 n (by omega) (by change n < 729 + 7; omega)
            · by_cases h743 : n < 743
              · exact rows_sound checked736 n (by omega) (by change n < 736 + 7; omega)
              · exact rows_sound checked743 n (by omega) (by change n < 743 + 7; omega)
          · by_cases h757 : n < 757
            · exact rows_sound checked750 n (by omega) (by change n < 750 + 7; omega)
            · by_cases h764 : n < 764
              · exact rows_sound checked757 n (by omega) (by change n < 757 + 7; omega)
              · exact rows_sound checked764 n (by omega) (by change n < 764 + 7; omega)
        · by_cases h792 : n < 792
          · by_cases h778 : n < 778
            · exact rows_sound checked771 n (by omega) (by change n < 771 + 7; omega)
            · by_cases h785 : n < 785
              · exact rows_sound checked778 n (by omega) (by change n < 778 + 7; omega)
              · exact rows_sound checked785 n (by omega) (by change n < 785 + 7; omega)
          · by_cases h806 : n < 806
            · by_cases h799 : n < 799
              · exact rows_sound checked792 n (by omega) (by change n < 792 + 7; omega)
              · exact rows_sound checked799 n (by omega) (by change n < 799 + 7; omega)
            · by_cases h813 : n < 813
              · exact rows_sound checked806 n (by omega) (by change n < 806 + 7; omega)
              · exact rows_sound checked813 n (by omega) (by change n < 813 + 7; omega)
      · by_cases h862 : n < 862
        · by_cases h841 : n < 841
          · by_cases h827 : n < 827
            · exact rows_sound checked820 n (by omega) (by change n < 820 + 7; omega)
            · by_cases h834 : n < 834
              · exact rows_sound checked827 n (by omega) (by change n < 827 + 7; omega)
              · exact rows_sound checked834 n (by omega) (by change n < 834 + 7; omega)
          · by_cases h848 : n < 848
            · exact rows_sound checked841 n (by omega) (by change n < 841 + 7; omega)
            · by_cases h855 : n < 855
              · exact rows_sound checked848 n (by omega) (by change n < 848 + 7; omega)
              · exact rows_sound checked855 n (by omega) (by change n < 855 + 7; omega)
        · by_cases h883 : n < 883
          · by_cases h869 : n < 869
            · exact rows_sound checked862 n (by omega) (by change n < 862 + 7; omega)
            · by_cases h876 : n < 876
              · exact rows_sound checked869 n (by omega) (by change n < 869 + 7; omega)
              · exact rows_sound checked876 n (by omega) (by change n < 876 + 7; omega)
          · by_cases h897 : n < 897
            · by_cases h890 : n < 890
              · exact rows_sound checked883 n (by omega) (by change n < 883 + 7; omega)
              · exact rows_sound checked890 n (by omega) (by change n < 890 + 7; omega)
            · by_cases h904 : n < 904
              · exact rows_sound checked897 n (by omega) (by change n < 897 + 7; omega)
              · exact rows_sound checked904 n (by omega) (by change n < 904 + 7; omega)
    · by_cases h1002 : n < 1002
      · by_cases h953 : n < 953
        · by_cases h932 : n < 932
          · by_cases h918 : n < 918
            · exact rows_sound checked911 n (by omega) (by change n < 911 + 7; omega)
            · by_cases h925 : n < 925
              · exact rows_sound checked918 n (by omega) (by change n < 918 + 7; omega)
              · exact rows_sound checked925 n (by omega) (by change n < 925 + 7; omega)
          · by_cases h939 : n < 939
            · exact rows_sound checked932 n (by omega) (by change n < 932 + 7; omega)
            · by_cases h946 : n < 946
              · exact rows_sound checked939 n (by omega) (by change n < 939 + 7; omega)
              · exact rows_sound checked946 n (by omega) (by change n < 946 + 7; omega)
        · by_cases h974 : n < 974
          · by_cases h960 : n < 960
            · exact rows_sound checked953 n (by omega) (by change n < 953 + 7; omega)
            · by_cases h967 : n < 967
              · exact rows_sound checked960 n (by omega) (by change n < 960 + 7; omega)
              · exact rows_sound checked967 n (by omega) (by change n < 967 + 7; omega)
          · by_cases h988 : n < 988
            · by_cases h981 : n < 981
              · exact rows_sound checked974 n (by omega) (by change n < 974 + 7; omega)
              · exact rows_sound checked981 n (by omega) (by change n < 981 + 7; omega)
            · by_cases h995 : n < 995
              · exact rows_sound checked988 n (by omega) (by change n < 988 + 7; omega)
              · exact rows_sound checked995 n (by omega) (by change n < 995 + 7; omega)
      · by_cases h1044 : n < 1044
        · by_cases h1023 : n < 1023
          · by_cases h1009 : n < 1009
            · exact rows_sound checked1002 n (by omega) (by change n < 1002 + 7; omega)
            · by_cases h1016 : n < 1016
              · exact rows_sound checked1009 n (by omega) (by change n < 1009 + 7; omega)
              · exact rows_sound checked1016 n (by omega) (by change n < 1016 + 7; omega)
          · by_cases h1030 : n < 1030
            · exact rows_sound checked1023 n (by omega) (by change n < 1023 + 7; omega)
            · by_cases h1037 : n < 1037
              · exact rows_sound checked1030 n (by omega) (by change n < 1030 + 7; omega)
              · exact rows_sound checked1037 n (by omega) (by change n < 1037 + 7; omega)
        · by_cases h1065 : n < 1065
          · by_cases h1051 : n < 1051
            · exact rows_sound checked1044 n (by omega) (by change n < 1044 + 7; omega)
            · by_cases h1058 : n < 1058
              · exact rows_sound checked1051 n (by omega) (by change n < 1051 + 7; omega)
              · exact rows_sound checked1058 n (by omega) (by change n < 1058 + 7; omega)
          · by_cases h1079 : n < 1079
            · by_cases h1072 : n < 1072
              · exact rows_sound checked1065 n (by omega) (by change n < 1065 + 7; omega)
              · exact rows_sound checked1072 n (by omega) (by change n < 1072 + 7; omega)
            · by_cases h1086 : n < 1086
              · exact rows_sound checked1079 n (by omega) (by change n < 1079 + 7; omega)
              · exact rows_sound checked1086 n (by omega) (by change n < 1086 + 7; omega)
  · by_cases h1275 : n < 1275
    · by_cases h1184 : n < 1184
      · by_cases h1135 : n < 1135
        · by_cases h1114 : n < 1114
          · by_cases h1100 : n < 1100
            · exact rows_sound checked1093 n (by omega) (by change n < 1093 + 7; omega)
            · by_cases h1107 : n < 1107
              · exact rows_sound checked1100 n (by omega) (by change n < 1100 + 7; omega)
              · exact rows_sound checked1107 n (by omega) (by change n < 1107 + 7; omega)
          · by_cases h1121 : n < 1121
            · exact rows_sound checked1114 n (by omega) (by change n < 1114 + 7; omega)
            · by_cases h1128 : n < 1128
              · exact rows_sound checked1121 n (by omega) (by change n < 1121 + 7; omega)
              · exact rows_sound checked1128 n (by omega) (by change n < 1128 + 7; omega)
        · by_cases h1156 : n < 1156
          · by_cases h1142 : n < 1142
            · exact rows_sound checked1135 n (by omega) (by change n < 1135 + 7; omega)
            · by_cases h1149 : n < 1149
              · exact rows_sound checked1142 n (by omega) (by change n < 1142 + 7; omega)
              · exact rows_sound checked1149 n (by omega) (by change n < 1149 + 7; omega)
          · by_cases h1170 : n < 1170
            · by_cases h1163 : n < 1163
              · exact rows_sound checked1156 n (by omega) (by change n < 1156 + 7; omega)
              · exact rows_sound checked1163 n (by omega) (by change n < 1163 + 7; omega)
            · by_cases h1177 : n < 1177
              · exact rows_sound checked1170 n (by omega) (by change n < 1170 + 7; omega)
              · exact rows_sound checked1177 n (by omega) (by change n < 1177 + 7; omega)
      · by_cases h1226 : n < 1226
        · by_cases h1205 : n < 1205
          · by_cases h1191 : n < 1191
            · exact rows_sound checked1184 n (by omega) (by change n < 1184 + 7; omega)
            · by_cases h1198 : n < 1198
              · exact rows_sound checked1191 n (by omega) (by change n < 1191 + 7; omega)
              · exact rows_sound checked1198 n (by omega) (by change n < 1198 + 7; omega)
          · by_cases h1212 : n < 1212
            · exact rows_sound checked1205 n (by omega) (by change n < 1205 + 7; omega)
            · by_cases h1219 : n < 1219
              · exact rows_sound checked1212 n (by omega) (by change n < 1212 + 7; omega)
              · exact rows_sound checked1219 n (by omega) (by change n < 1219 + 7; omega)
        · by_cases h1247 : n < 1247
          · by_cases h1233 : n < 1233
            · exact rows_sound checked1226 n (by omega) (by change n < 1226 + 7; omega)
            · by_cases h1240 : n < 1240
              · exact rows_sound checked1233 n (by omega) (by change n < 1233 + 7; omega)
              · exact rows_sound checked1240 n (by omega) (by change n < 1240 + 7; omega)
          · by_cases h1261 : n < 1261
            · by_cases h1254 : n < 1254
              · exact rows_sound checked1247 n (by omega) (by change n < 1247 + 7; omega)
              · exact rows_sound checked1254 n (by omega) (by change n < 1254 + 7; omega)
            · by_cases h1268 : n < 1268
              · exact rows_sound checked1261 n (by omega) (by change n < 1261 + 7; omega)
              · exact rows_sound checked1268 n (by omega) (by change n < 1268 + 7; omega)
    · by_cases h1366 : n < 1366
      · by_cases h1317 : n < 1317
        · by_cases h1296 : n < 1296
          · by_cases h1282 : n < 1282
            · exact rows_sound checked1275 n (by omega) (by change n < 1275 + 7; omega)
            · by_cases h1289 : n < 1289
              · exact rows_sound checked1282 n (by omega) (by change n < 1282 + 7; omega)
              · exact rows_sound checked1289 n (by omega) (by change n < 1289 + 7; omega)
          · by_cases h1303 : n < 1303
            · exact rows_sound checked1296 n (by omega) (by change n < 1296 + 7; omega)
            · by_cases h1310 : n < 1310
              · exact rows_sound checked1303 n (by omega) (by change n < 1303 + 7; omega)
              · exact rows_sound checked1310 n (by omega) (by change n < 1310 + 7; omega)
        · by_cases h1338 : n < 1338
          · by_cases h1324 : n < 1324
            · exact rows_sound checked1317 n (by omega) (by change n < 1317 + 7; omega)
            · by_cases h1331 : n < 1331
              · exact rows_sound checked1324 n (by omega) (by change n < 1324 + 7; omega)
              · exact rows_sound checked1331 n (by omega) (by change n < 1331 + 7; omega)
          · by_cases h1352 : n < 1352
            · by_cases h1345 : n < 1345
              · exact rows_sound checked1338 n (by omega) (by change n < 1338 + 7; omega)
              · exact rows_sound checked1345 n (by omega) (by change n < 1345 + 7; omega)
            · by_cases h1359 : n < 1359
              · exact rows_sound checked1352 n (by omega) (by change n < 1352 + 7; omega)
              · exact rows_sound checked1359 n (by omega) (by change n < 1359 + 7; omega)
      · by_cases h1408 : n < 1408
        · by_cases h1387 : n < 1387
          · by_cases h1373 : n < 1373
            · exact rows_sound checked1366 n (by omega) (by change n < 1366 + 7; omega)
            · by_cases h1380 : n < 1380
              · exact rows_sound checked1373 n (by omega) (by change n < 1373 + 7; omega)
              · exact rows_sound checked1380 n (by omega) (by change n < 1380 + 7; omega)
          · by_cases h1394 : n < 1394
            · exact rows_sound checked1387 n (by omega) (by change n < 1387 + 7; omega)
            · by_cases h1401 : n < 1401
              · exact rows_sound checked1394 n (by omega) (by change n < 1394 + 7; omega)
              · exact rows_sound checked1401 n (by omega) (by change n < 1401 + 7; omega)
        · by_cases h1429 : n < 1429
          · by_cases h1415 : n < 1415
            · exact rows_sound checked1408 n (by omega) (by change n < 1408 + 7; omega)
            · by_cases h1422 : n < 1422
              · exact rows_sound checked1415 n (by omega) (by change n < 1415 + 7; omega)
              · exact rows_sound checked1422 n (by omega) (by change n < 1422 + 7; omega)
          · by_cases h1443 : n < 1443
            · by_cases h1436 : n < 1436
              · exact rows_sound checked1429 n (by omega) (by change n < 1429 + 7; omega)
              · exact rows_sound checked1436 n (by omega) (by change n < 1436 + 7; omega)
            · by_cases h1450 : n < 1450
              · exact rows_sound checked1443 n (by omega) (by change n < 1443 + 7; omega)
              · exact rows_sound checked1450 n (by omega) (by change n < 1450 + 7; omega)

theorem OMA.solution : OMA.R_OeisA218656_conjecture_3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  exact interval_result
