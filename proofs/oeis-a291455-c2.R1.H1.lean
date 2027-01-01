import OMAReductions.R_oeis_a291455_c2_R1
import Mathlib

/-!
# OEIS A291455, two witnesses at every unlisted index up to 191

Credit: @PythonProgrammer77. Conjecture (i) by Zhi-Wei Sun, https://oeis.org/A291455.
The corrected statement is by @thatoneguy006 following @keiichisince1986-bot.
We use the completion equivalence of @al5ar8. The witness pairs were
enumerated independently. We prefer small seventh-power values.

The large primality tests share a single product of consecutive integers.
A proper least prime factor would have to divide that product.
-/

namespace SunPairs
open OMA.S_oeis_a291455_c2 OMA.R_oeis_a291455_c2_R1

private def block : ℕ → ℕ → ℕ
  | 0, d => d
  | k+1, d => block k d * block k (d+2^k)

private theorem block_dvd {m : ℕ} (k d : ℕ) (lo : d ≤ m) (hi : m < d + 2^k) :
    m ∣ block k d := by
  induction k generalizing d with
  | zero =>
    simp only [pow_zero] at hi
    rw [block,show d = m by omega]
  | succ k ih =>
    rw [block]
    rw [pow_succ] at hi
    by_cases h : m < d + 2^k
    · exact dvd_mul_of_dvd_left (ih d lo h) _
    · exact dvd_mul_of_dvd_right (ih (d+2^k) (by omega) (by omega)) _

private def largeProduct : ℕ :=
  0x3bfe226bd258861f351f99628e6e535c70db24984397741e5b33404a0fdde64b0a355e7ed1d95332b99030a4467fc29c3fc0b33b587f15be10b867ec2ebaf32bed70bb31eb148c8d1b2029a3f386715193cff65f2d2ba6b2b7c29dcfc274315e61ac54807a5177b7efd8226279369d9de45e891340ba1ff77255441fcde575e75da2a171d4146b5f3153a2a64b5dc41eb689e83f78a7fee5147374b663fe427e4c97a3b2c886433643bf24322b6f7a876681003c92a03085b64726e4a5708017e84c4cf0c1fde11609d0ba6cc16773682778436526bf409f5f24788ed275435e09a9c4ef6199c729e66602dc70d2b53e2d210516be8c3765c406a4b0b0c3754b358a2577d045c63d03727927a2ca763045f94bd2ea99dfa2540a1c33dcf83ae85481a304721a55fb8f791a22e5cdd4f387021d0ef386931e0837eced3aa808445013c61f043935e776283eda366a3e7d1eec05df016764ad45a57dcafdc4e41afc0a96cceaf6a2cf370c2de3b7ecd807f93b1b5319cca4ca1dfd9bad869691b88dd8718f13ce070991b3d3642d15b0901ab758d96dd43d2f24d5cb8d91cecec70d65c8a752aeeee800d3543baf2bccef21e85cdcb8bbcace36aacd654709667330c05bbef8c7ec0bfdf394974687c63bfc47c8b0f903a8ba5368ebe04e27733d42780853e6dcfedf195e1a2ccc23375ab695339a2728f4987b7af65a452fac8037f860280a38268d593881e804445f4a7d8d3ab656f91ac03952ba02721a542e070d1c43bda5a30b74d5a302015d4fb83d2327eabcf6a49960e3b70e36a061a5345b7d41f3c028d4d14b38f95618ee11a0481574ea7f952bb47625971c8852c717ef94b1ea8b498073aa03e3c99ea78314b89f97d0679da0de3f1f70ce16a2cff37cb8fdb2660b6883c66b4ddbeb35a30b416bd062b9bfe290095211d0944fdfb3317e27be61b1fe5e55ff71d2b3c46e6d1b8fd994bbc2936cebdbc91dcbcf54cb55846c5cdc07721395d42360b8d620641a5742e2efe9b503957c78b5cf764ee2fd859ac16c0b2d86e5fa7d7251b5809c88f0c575c406d570b97a57708eb3e233cb3409c3642c67113c92217801c34364c3796d31f6f7b68c1036be46561a6a8ceeb1e20cb1b561ec2ad191cb86ace0d90ca4d6bb9d689e2a1c531c23cb53040d0dac3d9ac09be005958419041814056b9fc65bae8797cd2566319dccb862e4b30db2389efb441177b0cad648254ab17137decab52e0ac36c808e4b3af1d38ff72ff89258f4e6addf861efb763f8d9db96a711a6683e26d79b93b1f064e8ad38fd0d8c03cfbf195e8a9b5d760a0eca85abd941e2db745cf07a57b63ce5c6271d8063dbe075a4b0535550b286d5063c1c485d9ff76a3907f1f08a3dc0c8f7fb76caab492de0d1df15ab6ef4495a42aa13c79d350ee1df

set_option maxHeartbeats 30000000 in
private theorem sieve : Nat.gcd largeProduct (block 16 1) = 1 := by decide +kernel

private theorem prime_of_sieve (p : ℕ) (lo : 2 ≤ p) (hi : p < 65536^2)
    (hd : p ∣ largeProduct) : p.Prime := by
  by_contra np
  have small : p.minFac < 65536 := by
    by_contra! hbig
    have := Nat.minFac_sq_le_self (by omega : 0 < p) np
    exact (not_le_of_gt hi) (le_trans (Nat.pow_le_pow_left hbig 2) this)
  have hp := Nat.minFac_prime (by omega : p ≠ 1)
  have hl := hp.two_le
  have hblock : p.minFac ∣ block 16 1 := block_dvd 16 1 (by omega) (by norm_num; omega)
  have dv := Nat.dvd_gcd ((Nat.minFac_dvd p).trans hd) hblock
  rw [sieve] at dv
  exact hp.not_dvd_one dv

private theorem p3 : Nat.Prime 3 :=
  primeByIntervals 3 0 (by decide) (by decide) (by decide +kernel)
private theorem p5 : Nat.Prime 5 :=
  primeByIntervals 5 0 (by decide) (by decide) (by decide +kernel)
private theorem p11 : Nat.Prime 11 :=
  primeByIntervals 11 1 (by decide) (by decide) (by decide +kernel)
private theorem p13 : Nat.Prime 13 :=
  primeByIntervals 13 1 (by decide) (by decide) (by decide +kernel)
private theorem p17 : Nat.Prime 17 :=
  primeByIntervals 17 2 (by decide) (by decide) (by decide +kernel)
private theorem p19 : Nat.Prime 19 :=
  primeByIntervals 19 2 (by decide) (by decide) (by decide +kernel)
private theorem p23 : Nat.Prime 23 :=
  primeByIntervals 23 2 (by decide) (by decide) (by decide +kernel)
private theorem p29 : Nat.Prime 29 :=
  primeByIntervals 29 2 (by decide) (by decide) (by decide +kernel)
private theorem p31 : Nat.Prime 31 :=
  primeByIntervals 31 2 (by decide) (by decide) (by decide +kernel)
private theorem p37 : Nat.Prime 37 :=
  primeByIntervals 37 3 (by decide) (by decide) (by decide +kernel)
private theorem p41 : Nat.Prime 41 :=
  primeByIntervals 41 3 (by decide) (by decide) (by decide +kernel)
private theorem p43 : Nat.Prime 43 :=
  primeByIntervals 43 3 (by decide) (by decide) (by decide +kernel)
private theorem p47 : Nat.Prime 47 :=
  primeByIntervals 47 3 (by decide) (by decide) (by decide +kernel)
private theorem p53 : Nat.Prime 53 :=
  primeByIntervals 53 3 (by decide) (by decide) (by decide +kernel)
private theorem p59 : Nat.Prime 59 :=
  primeByIntervals 59 3 (by decide) (by decide) (by decide +kernel)
private theorem p61 : Nat.Prime 61 :=
  primeByIntervals 61 3 (by decide) (by decide) (by decide +kernel)
private theorem p67 : Nat.Prime 67 :=
  primeByIntervals 67 3 (by decide) (by decide) (by decide +kernel)
private theorem p71 : Nat.Prime 71 :=
  primeByIntervals 71 3 (by decide) (by decide) (by decide +kernel)
private theorem p73 : Nat.Prime 73 :=
  primeByIntervals 73 3 (by decide) (by decide) (by decide +kernel)
private theorem p79 : Nat.Prime 79 :=
  primeByIntervals 79 3 (by decide) (by decide) (by decide +kernel)
private theorem p83 : Nat.Prime 83 :=
  primeByIntervals 83 3 (by decide) (by decide) (by decide +kernel)
private theorem p89 : Nat.Prime 89 :=
  primeByIntervals 89 3 (by decide) (by decide) (by decide +kernel)
private theorem p97 : Nat.Prime 97 :=
  primeByIntervals 97 3 (by decide) (by decide) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  primeByIntervals 101 4 (by decide) (by decide) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  primeByIntervals 103 4 (by decide) (by decide) (by decide +kernel)
private theorem p107 : Nat.Prime 107 :=
  primeByIntervals 107 4 (by decide) (by decide) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  primeByIntervals 109 4 (by decide) (by decide) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  primeByIntervals 113 4 (by decide) (by decide) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  primeByIntervals 127 4 (by decide) (by decide) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  primeByIntervals 131 4 (by decide) (by decide) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  primeByIntervals 137 4 (by decide) (by decide) (by decide +kernel)
private theorem p139 : Nat.Prime 139 :=
  primeByIntervals 139 4 (by decide) (by decide) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  primeByIntervals 149 4 (by decide) (by decide) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  primeByIntervals 151 4 (by decide) (by decide) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  primeByIntervals 157 4 (by decide) (by decide) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  primeByIntervals 163 4 (by decide) (by decide) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  primeByIntervals 167 4 (by decide) (by decide) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  primeByIntervals 193 4 (by decide) (by decide) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  primeByIntervals 223 4 (by decide) (by decide) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  primeByIntervals 241 4 (by decide) (by decide) (by decide +kernel)
private theorem p271 : Nat.Prime 271 :=
  primeByIntervals 271 4 (by decide) (by decide) (by decide +kernel)
private theorem p277 : Nat.Prime 277 :=
  primeByIntervals 277 4 (by decide) (by decide) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  primeByIntervals 283 4 (by decide) (by decide) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  primeByIntervals 317 4 (by decide) (by decide) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  primeByIntervals 337 5 (by decide) (by decide) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  primeByIntervals 353 5 (by decide) (by decide) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  primeByIntervals 373 5 (by decide) (by decide) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  primeByIntervals 383 5 (by decide) (by decide) (by decide +kernel)
private theorem p389 : Nat.Prime 389 :=
  primeByIntervals 389 5 (by decide) (by decide) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  primeByIntervals 421 5 (by decide) (by decide) (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  primeByIntervals 439 5 (by decide) (by decide) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  primeByIntervals 449 5 (by decide) (by decide) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  primeByIntervals 521 5 (by decide) (by decide) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  primeByIntervals 547 5 (by decide) (by decide) (by decide +kernel)
private theorem p569 : Nat.Prime 569 :=
  primeByIntervals 569 5 (by decide) (by decide) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  primeByIntervals 587 5 (by decide) (by decide) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  primeByIntervals 593 5 (by decide) (by decide) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  primeByIntervals 599 5 (by decide) (by decide) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  primeByIntervals 617 5 (by decide) (by decide) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  primeByIntervals 641 5 (by decide) (by decide) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  primeByIntervals 643 5 (by decide) (by decide) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  primeByIntervals 647 5 (by decide) (by decide) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  primeByIntervals 653 5 (by decide) (by decide) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  primeByIntervals 659 5 (by decide) (by decide) (by decide +kernel)
private theorem p683 : Nat.Prime 683 :=
  primeByIntervals 683 5 (by decide) (by decide) (by decide +kernel)
private theorem p733 : Nat.Prime 733 :=
  primeByIntervals 733 5 (by decide) (by decide) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  primeByIntervals 839 5 (by decide) (by decide) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  primeByIntervals 881 5 (by decide) (by decide) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  primeByIntervals 911 5 (by decide) (by decide) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  primeByIntervals 941 5 (by decide) (by decide) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  primeByIntervals 983 5 (by decide) (by decide) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  primeByIntervals 991 5 (by decide) (by decide) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  primeByIntervals 1009 5 (by decide) (by decide) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  primeByIntervals 1049 5 (by decide) (by decide) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  primeByIntervals 1091 5 (by decide) (by decide) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  primeByIntervals 1097 5 (by decide) (by decide) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  primeByIntervals 1103 5 (by decide) (by decide) (by decide +kernel)
private theorem p1217 : Nat.Prime 1217 :=
  primeByIntervals 1217 6 (by decide) (by decide) (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 :=
  primeByIntervals 1259 6 (by decide) (by decide) (by decide +kernel)
private theorem p1301 : Nat.Prime 1301 :=
  primeByIntervals 1301 6 (by decide) (by decide) (by decide +kernel)
private theorem p1303 : Nat.Prime 1303 :=
  primeByIntervals 1303 6 (by decide) (by decide) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  primeByIntervals 1367 6 (by decide) (by decide) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  primeByIntervals 1433 6 (by decide) (by decide) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  primeByIntervals 1447 6 (by decide) (by decide) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  primeByIntervals 1481 6 (by decide) (by decide) (by decide +kernel)
private theorem p1553 : Nat.Prime 1553 :=
  primeByIntervals 1553 6 (by decide) (by decide) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  primeByIntervals 1597 6 (by decide) (by decide) (by decide +kernel)
private theorem p1609 : Nat.Prime 1609 :=
  primeByIntervals 1609 6 (by decide) (by decide) (by decide +kernel)
private theorem p1621 : Nat.Prime 1621 :=
  primeByIntervals 1621 6 (by decide) (by decide) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  primeByIntervals 1637 6 (by decide) (by decide) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  primeByIntervals 1667 6 (by decide) (by decide) (by decide +kernel)
private theorem p1669 : Nat.Prime 1669 :=
  primeByIntervals 1669 6 (by decide) (by decide) (by decide +kernel)
private theorem p1723 : Nat.Prime 1723 :=
  primeByIntervals 1723 6 (by decide) (by decide) (by decide +kernel)
private theorem p1747 : Nat.Prime 1747 :=
  primeByIntervals 1747 6 (by decide) (by decide) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  primeByIntervals 1777 6 (by decide) (by decide) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  primeByIntervals 1783 6 (by decide) (by decide) (by decide +kernel)
private theorem p1801 : Nat.Prime 1801 :=
  primeByIntervals 1801 6 (by decide) (by decide) (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  primeByIntervals 1823 6 (by decide) (by decide) (by decide +kernel)
private theorem p1847 : Nat.Prime 1847 :=
  primeByIntervals 1847 6 (by decide) (by decide) (by decide +kernel)
private theorem p1877 : Nat.Prime 1877 :=
  primeByIntervals 1877 6 (by decide) (by decide) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  primeByIntervals 1879 6 (by decide) (by decide) (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 :=
  primeByIntervals 1931 6 (by decide) (by decide) (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  primeByIntervals 1973 6 (by decide) (by decide) (by decide +kernel)
private theorem p2029 : Nat.Prime 2029 :=
  primeByIntervals 2029 6 (by decide) (by decide) (by decide +kernel)
private theorem p2053 : Nat.Prime 2053 :=
  primeByIntervals 2053 6 (by decide) (by decide) (by decide +kernel)
private theorem p2083 : Nat.Prime 2083 :=
  primeByIntervals 2083 6 (by decide) (by decide) (by decide +kernel)
private theorem p2141 : Nat.Prime 2141 :=
  primeByIntervals 2141 6 (by decide) (by decide) (by decide +kernel)
private theorem p2203 : Nat.Prime 2203 :=
  primeByIntervals 2203 6 (by decide) (by decide) (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 :=
  primeByIntervals 2221 6 (by decide) (by decide) (by decide +kernel)
private theorem p2237 : Nat.Prime 2237 :=
  primeByIntervals 2237 6 (by decide) (by decide) (by decide +kernel)
private theorem p2239 : Nat.Prime 2239 :=
  primeByIntervals 2239 6 (by decide) (by decide) (by decide +kernel)
private theorem p2251 : Nat.Prime 2251 :=
  primeByIntervals 2251 6 (by decide) (by decide) (by decide +kernel)
private theorem p2281 : Nat.Prime 2281 :=
  primeByIntervals 2281 6 (by decide) (by decide) (by decide +kernel)
private theorem p2347 : Nat.Prime 2347 :=
  primeByIntervals 2347 6 (by decide) (by decide) (by decide +kernel)
private theorem p2357 : Nat.Prime 2357 :=
  primeByIntervals 2357 6 (by decide) (by decide) (by decide +kernel)
private theorem p2377 : Nat.Prime 2377 :=
  primeByIntervals 2377 6 (by decide) (by decide) (by decide +kernel)
private theorem p2389 : Nat.Prime 2389 :=
  primeByIntervals 2389 6 (by decide) (by decide) (by decide +kernel)
private theorem p2441 : Nat.Prime 2441 :=
  primeByIntervals 2441 6 (by decide) (by decide) (by decide +kernel)
private theorem p2503 : Nat.Prime 2503 :=
  primeByIntervals 2503 6 (by decide) (by decide) (by decide +kernel)
private theorem p2539 : Nat.Prime 2539 :=
  primeByIntervals 2539 6 (by decide) (by decide) (by decide +kernel)
private theorem p2543 : Nat.Prime 2543 :=
  primeByIntervals 2543 6 (by decide) (by decide) (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  primeByIntervals 2551 6 (by decide) (by decide) (by decide +kernel)
private theorem p2617 : Nat.Prime 2617 :=
  primeByIntervals 2617 6 (by decide) (by decide) (by decide +kernel)
private theorem p2621 : Nat.Prime 2621 :=
  primeByIntervals 2621 6 (by decide) (by decide) (by decide +kernel)
private theorem p2633 : Nat.Prime 2633 :=
  primeByIntervals 2633 6 (by decide) (by decide) (by decide +kernel)
private theorem p2741 : Nat.Prime 2741 :=
  primeByIntervals 2741 6 (by decide) (by decide) (by decide +kernel)
private theorem p2749 : Nat.Prime 2749 :=
  primeByIntervals 2749 6 (by decide) (by decide) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  primeByIntervals 2753 6 (by decide) (by decide) (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  primeByIntervals 2791 6 (by decide) (by decide) (by decide +kernel)
private theorem p2797 : Nat.Prime 2797 :=
  primeByIntervals 2797 6 (by decide) (by decide) (by decide +kernel)
private theorem p2801 : Nat.Prime 2801 :=
  primeByIntervals 2801 6 (by decide) (by decide) (by decide +kernel)
private theorem p2843 : Nat.Prime 2843 :=
  primeByIntervals 2843 6 (by decide) (by decide) (by decide +kernel)
private theorem p2903 : Nat.Prime 2903 :=
  primeByIntervals 2903 6 (by decide) (by decide) (by decide +kernel)
private theorem p2909 : Nat.Prime 2909 :=
  primeByIntervals 2909 6 (by decide) (by decide) (by decide +kernel)
private theorem p2917 : Nat.Prime 2917 :=
  primeByIntervals 2917 6 (by decide) (by decide) (by decide +kernel)
private theorem p3001 : Nat.Prime 3001 :=
  primeByIntervals 3001 6 (by decide) (by decide) (by decide +kernel)
private theorem p3023 : Nat.Prime 3023 :=
  primeByIntervals 3023 6 (by decide) (by decide) (by decide +kernel)
private theorem p3061 : Nat.Prime 3061 :=
  primeByIntervals 3061 6 (by decide) (by decide) (by decide +kernel)
private theorem p3083 : Nat.Prime 3083 :=
  primeByIntervals 3083 6 (by decide) (by decide) (by decide +kernel)
private theorem p3109 : Nat.Prime 3109 :=
  primeByIntervals 3109 6 (by decide) (by decide) (by decide +kernel)
private theorem p3119 : Nat.Prime 3119 :=
  primeByIntervals 3119 6 (by decide) (by decide) (by decide +kernel)
private theorem p3137 : Nat.Prime 3137 :=
  primeByIntervals 3137 6 (by decide) (by decide) (by decide +kernel)
private theorem p3167 : Nat.Prime 3167 :=
  primeByIntervals 3167 6 (by decide) (by decide) (by decide +kernel)
private theorem p3169 : Nat.Prime 3169 :=
  primeByIntervals 3169 6 (by decide) (by decide) (by decide +kernel)
private theorem p3209 : Nat.Prime 3209 :=
  primeByIntervals 3209 6 (by decide) (by decide) (by decide +kernel)
private theorem p3221 : Nat.Prime 3221 :=
  primeByIntervals 3221 6 (by decide) (by decide) (by decide +kernel)
private theorem p3271 : Nat.Prime 3271 :=
  primeByIntervals 3271 6 (by decide) (by decide) (by decide +kernel)
private theorem p3299 : Nat.Prime 3299 :=
  primeByIntervals 3299 6 (by decide) (by decide) (by decide +kernel)
private theorem p3389 : Nat.Prime 3389 :=
  primeByIntervals 3389 6 (by decide) (by decide) (by decide +kernel)
private theorem p3449 : Nat.Prime 3449 :=
  primeByIntervals 3449 6 (by decide) (by decide) (by decide +kernel)
private theorem p3457 : Nat.Prime 3457 :=
  primeByIntervals 3457 6 (by decide) (by decide) (by decide +kernel)
private theorem p3467 : Nat.Prime 3467 :=
  primeByIntervals 3467 6 (by decide) (by decide) (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 :=
  primeByIntervals 3491 6 (by decide) (by decide) (by decide +kernel)
private theorem p3527 : Nat.Prime 3527 :=
  primeByIntervals 3527 6 (by decide) (by decide) (by decide +kernel)
private theorem p3613 : Nat.Prime 3613 :=
  primeByIntervals 3613 6 (by decide) (by decide) (by decide +kernel)
private theorem p3617 : Nat.Prime 3617 :=
  primeByIntervals 3617 6 (by decide) (by decide) (by decide +kernel)
private theorem p3691 : Nat.Prime 3691 :=
  primeByIntervals 3691 6 (by decide) (by decide) (by decide +kernel)
private theorem p3709 : Nat.Prime 3709 :=
  primeByIntervals 3709 6 (by decide) (by decide) (by decide +kernel)
private theorem p3727 : Nat.Prime 3727 :=
  primeByIntervals 3727 6 (by decide) (by decide) (by decide +kernel)
private theorem p3767 : Nat.Prime 3767 :=
  primeByIntervals 3767 6 (by decide) (by decide) (by decide +kernel)
private theorem p3769 : Nat.Prime 3769 :=
  primeByIntervals 3769 6 (by decide) (by decide) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  primeByIntervals 3779 6 (by decide) (by decide) (by decide +kernel)
private theorem p3847 : Nat.Prime 3847 :=
  primeByIntervals 3847 6 (by decide) (by decide) (by decide +kernel)
private theorem p3877 : Nat.Prime 3877 :=
  primeByIntervals 3877 6 (by decide) (by decide) (by decide +kernel)
private theorem p3881 : Nat.Prime 3881 :=
  primeByIntervals 3881 6 (by decide) (by decide) (by decide +kernel)
private theorem p3889 : Nat.Prime 3889 :=
  primeByIntervals 3889 6 (by decide) (by decide) (by decide +kernel)
private theorem p3917 : Nat.Prime 3917 :=
  primeByIntervals 3917 6 (by decide) (by decide) (by decide +kernel)
private theorem p3967 : Nat.Prime 3967 :=
  primeByIntervals 3967 6 (by decide) (by decide) (by decide +kernel)
private theorem p4003 : Nat.Prime 4003 :=
  primeByIntervals 4003 6 (by decide) (by decide) (by decide +kernel)
private theorem p4007 : Nat.Prime 4007 :=
  primeByIntervals 4007 6 (by decide) (by decide) (by decide +kernel)
private theorem p4027 : Nat.Prime 4027 :=
  primeByIntervals 4027 6 (by decide) (by decide) (by decide +kernel)
private theorem p4091 : Nat.Prime 4091 :=
  primeByIntervals 4091 6 (by decide) (by decide) (by decide +kernel)
private theorem p4093 : Nat.Prime 4093 :=
  primeByIntervals 4093 6 (by decide) (by decide) (by decide +kernel)
private theorem p4129 : Nat.Prime 4129 :=
  primeByIntervals 4129 6 (by decide) (by decide) (by decide +kernel)
private theorem p4133 : Nat.Prime 4133 :=
  primeByIntervals 4133 6 (by decide) (by decide) (by decide +kernel)
private theorem p4177 : Nat.Prime 4177 :=
  primeByIntervals 4177 6 (by decide) (by decide) (by decide +kernel)
private theorem p4217 : Nat.Prime 4217 :=
  primeByIntervals 4217 6 (by decide) (by decide) (by decide +kernel)
private theorem p4273 : Nat.Prime 4273 :=
  primeByIntervals 4273 6 (by decide) (by decide) (by decide +kernel)
private theorem p4363 : Nat.Prime 4363 :=
  primeByIntervals 4363 7 (by decide) (by decide) (by decide +kernel)
private theorem p4373 : Nat.Prime 4373 :=
  primeByIntervals 4373 7 (by decide) (by decide) (by decide +kernel)
private theorem p4547 : Nat.Prime 4547 :=
  primeByIntervals 4547 7 (by decide) (by decide) (by decide +kernel)
private theorem p4583 : Nat.Prime 4583 :=
  primeByIntervals 4583 7 (by decide) (by decide) (by decide +kernel)
private theorem p4621 : Nat.Prime 4621 :=
  primeByIntervals 4621 7 (by decide) (by decide) (by decide +kernel)
private theorem p4651 : Nat.Prime 4651 :=
  primeByIntervals 4651 7 (by decide) (by decide) (by decide +kernel)
private theorem p4663 : Nat.Prime 4663 :=
  primeByIntervals 4663 7 (by decide) (by decide) (by decide +kernel)
private theorem p4673 : Nat.Prime 4673 :=
  primeByIntervals 4673 7 (by decide) (by decide) (by decide +kernel)
private theorem p4703 : Nat.Prime 4703 :=
  primeByIntervals 4703 7 (by decide) (by decide) (by decide +kernel)
private theorem p4733 : Nat.Prime 4733 :=
  primeByIntervals 4733 7 (by decide) (by decide) (by decide +kernel)
private theorem p4787 : Nat.Prime 4787 :=
  primeByIntervals 4787 7 (by decide) (by decide) (by decide +kernel)
private theorem p4813 : Nat.Prime 4813 :=
  primeByIntervals 4813 7 (by decide) (by decide) (by decide +kernel)
private theorem p4909 : Nat.Prime 4909 :=
  primeByIntervals 4909 7 (by decide) (by decide) (by decide +kernel)
private theorem p4931 : Nat.Prime 4931 :=
  primeByIntervals 4931 7 (by decide) (by decide) (by decide +kernel)
private theorem p4937 : Nat.Prime 4937 :=
  primeByIntervals 4937 7 (by decide) (by decide) (by decide +kernel)
private theorem p5003 : Nat.Prime 5003 :=
  primeByIntervals 5003 7 (by decide) (by decide) (by decide +kernel)
private theorem p5081 : Nat.Prime 5081 :=
  primeByIntervals 5081 7 (by decide) (by decide) (by decide +kernel)
private theorem p5119 : Nat.Prime 5119 :=
  primeByIntervals 5119 7 (by decide) (by decide) (by decide +kernel)
private theorem p5153 : Nat.Prime 5153 :=
  primeByIntervals 5153 7 (by decide) (by decide) (by decide +kernel)
private theorem p5189 : Nat.Prime 5189 :=
  primeByIntervals 5189 7 (by decide) (by decide) (by decide +kernel)
private theorem p5197 : Nat.Prime 5197 :=
  primeByIntervals 5197 7 (by decide) (by decide) (by decide +kernel)
private theorem p5233 : Nat.Prime 5233 :=
  primeByIntervals 5233 7 (by decide) (by decide) (by decide +kernel)
private theorem p5237 : Nat.Prime 5237 :=
  primeByIntervals 5237 7 (by decide) (by decide) (by decide +kernel)
private theorem p5347 : Nat.Prime 5347 :=
  primeByIntervals 5347 7 (by decide) (by decide) (by decide +kernel)
private theorem p5399 : Nat.Prime 5399 :=
  primeByIntervals 5399 7 (by decide) (by decide) (by decide +kernel)
private theorem p5419 : Nat.Prime 5419 :=
  primeByIntervals 5419 7 (by decide) (by decide) (by decide +kernel)
private theorem p5441 : Nat.Prime 5441 :=
  primeByIntervals 5441 7 (by decide) (by decide) (by decide +kernel)
private theorem p5563 : Nat.Prime 5563 :=
  primeByIntervals 5563 7 (by decide) (by decide) (by decide +kernel)
private theorem p5651 : Nat.Prime 5651 :=
  primeByIntervals 5651 7 (by decide) (by decide) (by decide +kernel)
private theorem p5701 : Nat.Prime 5701 :=
  primeByIntervals 5701 7 (by decide) (by decide) (by decide +kernel)
private theorem p5737 : Nat.Prime 5737 :=
  primeByIntervals 5737 7 (by decide) (by decide) (by decide +kernel)
private theorem p5783 : Nat.Prime 5783 :=
  primeByIntervals 5783 7 (by decide) (by decide) (by decide +kernel)
private theorem p5821 : Nat.Prime 5821 :=
  primeByIntervals 5821 7 (by decide) (by decide) (by decide +kernel)
private theorem p5843 : Nat.Prime 5843 :=
  primeByIntervals 5843 7 (by decide) (by decide) (by decide +kernel)
private theorem p5851 : Nat.Prime 5851 :=
  primeByIntervals 5851 7 (by decide) (by decide) (by decide +kernel)
private theorem p5869 : Nat.Prime 5869 :=
  primeByIntervals 5869 7 (by decide) (by decide) (by decide +kernel)
private theorem p5987 : Nat.Prime 5987 :=
  primeByIntervals 5987 7 (by decide) (by decide) (by decide +kernel)
private theorem p6007 : Nat.Prime 6007 :=
  primeByIntervals 6007 7 (by decide) (by decide) (by decide +kernel)
private theorem p6011 : Nat.Prime 6011 :=
  primeByIntervals 6011 7 (by decide) (by decide) (by decide +kernel)
private theorem p6101 : Nat.Prime 6101 :=
  primeByIntervals 6101 7 (by decide) (by decide) (by decide +kernel)
private theorem p6113 : Nat.Prime 6113 :=
  primeByIntervals 6113 7 (by decide) (by decide) (by decide +kernel)
private theorem p6163 : Nat.Prime 6163 :=
  primeByIntervals 6163 7 (by decide) (by decide) (by decide +kernel)
private theorem p6199 : Nat.Prime 6199 :=
  primeByIntervals 6199 7 (by decide) (by decide) (by decide +kernel)
private theorem p6211 : Nat.Prime 6211 :=
  primeByIntervals 6211 7 (by decide) (by decide) (by decide +kernel)
private theorem p6257 : Nat.Prime 6257 :=
  primeByIntervals 6257 7 (by decide) (by decide) (by decide +kernel)
private theorem p6311 : Nat.Prime 6311 :=
  primeByIntervals 6311 7 (by decide) (by decide) (by decide +kernel)
private theorem p6343 : Nat.Prime 6343 :=
  primeByIntervals 6343 7 (by decide) (by decide) (by decide +kernel)
private theorem p6397 : Nat.Prime 6397 :=
  primeByIntervals 6397 7 (by decide) (by decide) (by decide +kernel)
private theorem p6421 : Nat.Prime 6421 :=
  primeByIntervals 6421 7 (by decide) (by decide) (by decide +kernel)
private theorem p6521 : Nat.Prime 6521 :=
  primeByIntervals 6521 7 (by decide) (by decide) (by decide +kernel)
private theorem p6529 : Nat.Prime 6529 :=
  primeByIntervals 6529 7 (by decide) (by decide) (by decide +kernel)
private theorem p6569 : Nat.Prime 6569 :=
  primeByIntervals 6569 7 (by decide) (by decide) (by decide +kernel)
private theorem p6581 : Nat.Prime 6581 :=
  primeByIntervals 6581 7 (by decide) (by decide) (by decide +kernel)
private theorem p6661 : Nat.Prime 6661 :=
  primeByIntervals 6661 7 (by decide) (by decide) (by decide +kernel)
private theorem p6719 : Nat.Prime 6719 :=
  primeByIntervals 6719 7 (by decide) (by decide) (by decide +kernel)
private theorem p6737 : Nat.Prime 6737 :=
  primeByIntervals 6737 7 (by decide) (by decide) (by decide +kernel)
private theorem p6781 : Nat.Prime 6781 :=
  primeByIntervals 6781 7 (by decide) (by decide) (by decide +kernel)
private theorem p6863 : Nat.Prime 6863 :=
  primeByIntervals 6863 7 (by decide) (by decide) (by decide +kernel)
private theorem p6871 : Nat.Prime 6871 :=
  primeByIntervals 6871 7 (by decide) (by decide) (by decide +kernel)
private theorem p6917 : Nat.Prime 6917 :=
  primeByIntervals 6917 7 (by decide) (by decide) (by decide +kernel)
private theorem p6967 : Nat.Prime 6967 :=
  primeByIntervals 6967 7 (by decide) (by decide) (by decide +kernel)
private theorem p6971 : Nat.Prime 6971 :=
  primeByIntervals 6971 7 (by decide) (by decide) (by decide +kernel)
private theorem p6977 : Nat.Prime 6977 :=
  primeByIntervals 6977 7 (by decide) (by decide) (by decide +kernel)
private theorem p7043 : Nat.Prime 7043 :=
  primeByIntervals 7043 7 (by decide) (by decide) (by decide +kernel)
private theorem p7057 : Nat.Prime 7057 :=
  primeByIntervals 7057 7 (by decide) (by decide) (by decide +kernel)
private theorem p7103 : Nat.Prime 7103 :=
  primeByIntervals 7103 7 (by decide) (by decide) (by decide +kernel)
private theorem p7109 : Nat.Prime 7109 :=
  primeByIntervals 7109 7 (by decide) (by decide) (by decide +kernel)
private theorem p7129 : Nat.Prime 7129 :=
  primeByIntervals 7129 7 (by decide) (by decide) (by decide +kernel)
private theorem p7177 : Nat.Prime 7177 :=
  primeByIntervals 7177 7 (by decide) (by decide) (by decide +kernel)
private theorem p7309 : Nat.Prime 7309 :=
  primeByIntervals 7309 7 (by decide) (by decide) (by decide +kernel)
private theorem p7321 : Nat.Prime 7321 :=
  primeByIntervals 7321 7 (by decide) (by decide) (by decide +kernel)
private theorem p7489 : Nat.Prime 7489 :=
  primeByIntervals 7489 7 (by decide) (by decide) (by decide +kernel)
private theorem p7499 : Nat.Prime 7499 :=
  primeByIntervals 7499 7 (by decide) (by decide) (by decide +kernel)
private theorem p7517 : Nat.Prime 7517 :=
  primeByIntervals 7517 7 (by decide) (by decide) (by decide +kernel)
private theorem p7523 : Nat.Prime 7523 :=
  primeByIntervals 7523 7 (by decide) (by decide) (by decide +kernel)
private theorem p7589 : Nat.Prime 7589 :=
  primeByIntervals 7589 7 (by decide) (by decide) (by decide +kernel)
private theorem p7603 : Nat.Prime 7603 :=
  primeByIntervals 7603 7 (by decide) (by decide) (by decide +kernel)
private theorem p7639 : Nat.Prime 7639 :=
  primeByIntervals 7639 7 (by decide) (by decide) (by decide +kernel)
private theorem p7741 : Nat.Prime 7741 :=
  primeByIntervals 7741 7 (by decide) (by decide) (by decide +kernel)
private theorem p7873 : Nat.Prime 7873 :=
  primeByIntervals 7873 7 (by decide) (by decide) (by decide +kernel)
private theorem p7933 : Nat.Prime 7933 :=
  primeByIntervals 7933 7 (by decide) (by decide) (by decide +kernel)
private theorem p8087 : Nat.Prime 8087 :=
  primeByIntervals 8087 7 (by decide) (by decide) (by decide +kernel)
private theorem p8101 : Nat.Prime 8101 :=
  primeByIntervals 8101 7 (by decide) (by decide) (by decide +kernel)
private theorem p8263 : Nat.Prime 8263 :=
  primeByIntervals 8263 7 (by decide) (by decide) (by decide +kernel)
private theorem p8389 : Nat.Prime 8389 :=
  primeByIntervals 8389 7 (by decide) (by decide) (by decide +kernel)
private theorem p8429 : Nat.Prime 8429 :=
  primeByIntervals 8429 7 (by decide) (by decide) (by decide +kernel)
private theorem p8447 : Nat.Prime 8447 :=
  primeByIntervals 8447 7 (by decide) (by decide) (by decide +kernel)
private theorem p8527 : Nat.Prime 8527 :=
  primeByIntervals 8527 7 (by decide) (by decide) (by decide +kernel)
private theorem p8563 : Nat.Prime 8563 :=
  primeByIntervals 8563 7 (by decide) (by decide) (by decide +kernel)
private theorem p8581 : Nat.Prime 8581 :=
  primeByIntervals 8581 7 (by decide) (by decide) (by decide +kernel)
private theorem p8599 : Nat.Prime 8599 :=
  primeByIntervals 8599 7 (by decide) (by decide) (by decide +kernel)
private theorem p8627 : Nat.Prime 8627 :=
  primeByIntervals 8627 7 (by decide) (by decide) (by decide +kernel)
private theorem p8641 : Nat.Prime 8641 :=
  primeByIntervals 8641 7 (by decide) (by decide) (by decide +kernel)
private theorem p8663 : Nat.Prime 8663 :=
  primeByIntervals 8663 7 (by decide) (by decide) (by decide +kernel)
private theorem p8707 : Nat.Prime 8707 :=
  primeByIntervals 8707 7 (by decide) (by decide) (by decide +kernel)
private theorem p8747 : Nat.Prime 8747 :=
  primeByIntervals 8747 7 (by decide) (by decide) (by decide +kernel)
private theorem p8753 : Nat.Prime 8753 :=
  primeByIntervals 8753 7 (by decide) (by decide) (by decide +kernel)
private theorem p9001 : Nat.Prime 9001 :=
  primeByIntervals 9001 7 (by decide) (by decide) (by decide +kernel)
private theorem p9011 : Nat.Prime 9011 :=
  primeByIntervals 9011 7 (by decide) (by decide) (by decide +kernel)
private theorem p9049 : Nat.Prime 9049 :=
  primeByIntervals 9049 7 (by decide) (by decide) (by decide +kernel)
private theorem p9343 : Nat.Prime 9343 :=
  primeByIntervals 9343 7 (by decide) (by decide) (by decide +kernel)
private theorem p9391 : Nat.Prime 9391 :=
  primeByIntervals 9391 7 (by decide) (by decide) (by decide +kernel)
private theorem p9437 : Nat.Prime 9437 :=
  primeByIntervals 9437 7 (by decide) (by decide) (by decide +kernel)
private theorem p9461 : Nat.Prime 9461 :=
  primeByIntervals 9461 7 (by decide) (by decide) (by decide +kernel)
private theorem p9719 : Nat.Prime 9719 :=
  primeByIntervals 9719 7 (by decide) (by decide) (by decide +kernel)
private theorem p9721 : Nat.Prime 9721 :=
  primeByIntervals 9721 7 (by decide) (by decide) (by decide +kernel)
private theorem p9733 : Nat.Prime 9733 :=
  primeByIntervals 9733 7 (by decide) (by decide) (by decide +kernel)
private theorem p9787 : Nat.Prime 9787 :=
  primeByIntervals 9787 7 (by decide) (by decide) (by decide +kernel)
private theorem p9839 : Nat.Prime 9839 :=
  primeByIntervals 9839 7 (by decide) (by decide) (by decide +kernel)
private theorem p9887 : Nat.Prime 9887 :=
  primeByIntervals 9887 7 (by decide) (by decide) (by decide +kernel)
private theorem p10039 : Nat.Prime 10039 :=
  primeByIntervals 10039 7 (by decide) (by decide) (by decide +kernel)
private theorem p10093 : Nat.Prime 10093 :=
  primeByIntervals 10093 7 (by decide) (by decide) (by decide +kernel)
private theorem p10099 : Nat.Prime 10099 :=
  primeByIntervals 10099 7 (by decide) (by decide) (by decide +kernel)
private theorem p10103 : Nat.Prime 10103 :=
  primeByIntervals 10103 7 (by decide) (by decide) (by decide +kernel)
private theorem p10151 : Nat.Prime 10151 :=
  primeByIntervals 10151 7 (by decide) (by decide) (by decide +kernel)
private theorem p10193 : Nat.Prime 10193 :=
  primeByIntervals 10193 7 (by decide) (by decide) (by decide +kernel)
private theorem p10223 : Nat.Prime 10223 :=
  primeByIntervals 10223 7 (by decide) (by decide) (by decide +kernel)
private theorem p10243 : Nat.Prime 10243 :=
  primeByIntervals 10243 7 (by decide) (by decide) (by decide +kernel)
private theorem p10271 : Nat.Prime 10271 :=
  primeByIntervals 10271 7 (by decide) (by decide) (by decide +kernel)
private theorem p10301 : Nat.Prime 10301 :=
  primeByIntervals 10301 7 (by decide) (by decide) (by decide +kernel)
private theorem p10391 : Nat.Prime 10391 :=
  primeByIntervals 10391 7 (by decide) (by decide) (by decide +kernel)
private theorem p10427 : Nat.Prime 10427 :=
  primeByIntervals 10427 7 (by decide) (by decide) (by decide +kernel)
private theorem p10559 : Nat.Prime 10559 :=
  primeByIntervals 10559 7 (by decide) (by decide) (by decide +kernel)
private theorem p10597 : Nat.Prime 10597 :=
  primeByIntervals 10597 7 (by decide) (by decide) (by decide +kernel)
private theorem p10613 : Nat.Prime 10613 :=
  primeByIntervals 10613 7 (by decide) (by decide) (by decide +kernel)
private theorem p10627 : Nat.Prime 10627 :=
  primeByIntervals 10627 7 (by decide) (by decide) (by decide +kernel)
private theorem p10733 : Nat.Prime 10733 :=
  primeByIntervals 10733 7 (by decide) (by decide) (by decide +kernel)
private theorem p10739 : Nat.Prime 10739 :=
  primeByIntervals 10739 7 (by decide) (by decide) (by decide +kernel)
private theorem p10853 : Nat.Prime 10853 :=
  primeByIntervals 10853 7 (by decide) (by decide) (by decide +kernel)
private theorem p10861 : Nat.Prime 10861 :=
  primeByIntervals 10861 7 (by decide) (by decide) (by decide +kernel)
private theorem p10939 : Nat.Prime 10939 :=
  primeByIntervals 10939 7 (by decide) (by decide) (by decide +kernel)
private theorem p11003 : Nat.Prime 11003 :=
  primeByIntervals 11003 7 (by decide) (by decide) (by decide +kernel)
private theorem p11369 : Nat.Prime 11369 :=
  primeByIntervals 11369 7 (by decide) (by decide) (by decide +kernel)
private theorem p11447 : Nat.Prime 11447 :=
  primeByIntervals 11447 7 (by decide) (by decide) (by decide +kernel)
private theorem p11593 : Nat.Prime 11593 :=
  primeByIntervals 11593 7 (by decide) (by decide) (by decide +kernel)
private theorem p11813 : Nat.Prime 11813 :=
  primeByIntervals 11813 7 (by decide) (by decide) (by decide +kernel)
private theorem p11821 : Nat.Prime 11821 :=
  primeByIntervals 11821 7 (by decide) (by decide) (by decide +kernel)
private theorem p11863 : Nat.Prime 11863 :=
  primeByIntervals 11863 7 (by decide) (by decide) (by decide +kernel)
private theorem p11887 : Nat.Prime 11887 :=
  primeByIntervals 11887 7 (by decide) (by decide) (by decide +kernel)
private theorem p11923 : Nat.Prime 11923 :=
  primeByIntervals 11923 7 (by decide) (by decide) (by decide +kernel)
private theorem p12197 : Nat.Prime 12197 :=
  primeByIntervals 12197 7 (by decide) (by decide) (by decide +kernel)
private theorem p12343 : Nat.Prime 12343 :=
  primeByIntervals 12343 7 (by decide) (by decide) (by decide +kernel)
private theorem p12347 : Nat.Prime 12347 :=
  primeByIntervals 12347 7 (by decide) (by decide) (by decide +kernel)
private theorem p12373 : Nat.Prime 12373 :=
  primeByIntervals 12373 7 (by decide) (by decide) (by decide +kernel)
private theorem p12433 : Nat.Prime 12433 :=
  primeByIntervals 12433 7 (by decide) (by decide) (by decide +kernel)
private theorem p12487 : Nat.Prime 12487 :=
  primeByIntervals 12487 7 (by decide) (by decide) (by decide +kernel)
private theorem p12641 : Nat.Prime 12641 :=
  primeByIntervals 12641 7 (by decide) (by decide) (by decide +kernel)
private theorem p12647 : Nat.Prime 12647 :=
  primeByIntervals 12647 7 (by decide) (by decide) (by decide +kernel)
private theorem p12799 : Nat.Prime 12799 :=
  primeByIntervals 12799 7 (by decide) (by decide) (by decide +kernel)
private theorem p12829 : Nat.Prime 12829 :=
  primeByIntervals 12829 7 (by decide) (by decide) (by decide +kernel)
private theorem p12983 : Nat.Prime 12983 :=
  primeByIntervals 12983 7 (by decide) (by decide) (by decide +kernel)
private theorem p13291 : Nat.Prime 13291 :=
  primeByIntervals 13291 7 (by decide) (by decide) (by decide +kernel)
private theorem p13331 : Nat.Prime 13331 :=
  primeByIntervals 13331 7 (by decide) (by decide) (by decide +kernel)
private theorem p13417 : Nat.Prime 13417 :=
  primeByIntervals 13417 7 (by decide) (by decide) (by decide +kernel)
private theorem p13513 : Nat.Prime 13513 :=
  primeByIntervals 13513 7 (by decide) (by decide) (by decide +kernel)
private theorem p13577 : Nat.Prime 13577 :=
  primeByIntervals 13577 7 (by decide) (by decide) (by decide +kernel)
private theorem p13751 : Nat.Prime 13751 :=
  primeByIntervals 13751 7 (by decide) (by decide) (by decide +kernel)
private theorem p13901 : Nat.Prime 13901 :=
  primeByIntervals 13901 7 (by decide) (by decide) (by decide +kernel)
private theorem p14159 : Nat.Prime 14159 :=
  primeByIntervals 14159 7 (by decide) (by decide) (by decide +kernel)
private theorem p14519 : Nat.Prime 14519 :=
  primeByIntervals 14519 7 (by decide) (by decide) (by decide +kernel)
private theorem p14639 : Nat.Prime 14639 :=
  primeByIntervals 14639 7 (by decide) (by decide) (by decide +kernel)
private theorem p15077 : Nat.Prime 15077 :=
  primeByIntervals 15077 7 (by decide) (by decide) (by decide +kernel)
private theorem p15383 : Nat.Prime 15383 :=
  primeByIntervals 15383 7 (by decide) (by decide) (by decide +kernel)
private theorem p15391 : Nat.Prime 15391 :=
  primeByIntervals 15391 7 (by decide) (by decide) (by decide +kernel)
private theorem p16001 : Nat.Prime 16001 :=
  primeByIntervals 16001 7 (by decide) (by decide) (by decide +kernel)
private theorem p16217 : Nat.Prime 16217 :=
  primeByIntervals 16217 7 (by decide) (by decide) (by decide +kernel)
private theorem p17027 : Nat.Prime 17027 :=
  primeByIntervals 17027 8 (by decide) (by decide) (by decide +kernel)
private theorem p17393 : Nat.Prime 17393 :=
  primeByIntervals 17393 8 (by decide) (by decide) (by decide +kernel)
private theorem p17623 : Nat.Prime 17623 :=
  primeByIntervals 17623 8 (by decide) (by decide) (by decide +kernel)
private theorem p17669 : Nat.Prime 17669 :=
  primeByIntervals 17669 8 (by decide) (by decide) (by decide +kernel)
private theorem p17839 : Nat.Prime 17839 :=
  primeByIntervals 17839 8 (by decide) (by decide) (by decide +kernel)
private theorem p17923 : Nat.Prime 17923 :=
  primeByIntervals 17923 8 (by decide) (by decide) (by decide +kernel)
private theorem p18223 : Nat.Prime 18223 :=
  primeByIntervals 18223 8 (by decide) (by decide) (by decide +kernel)
private theorem p19699 : Nat.Prime 19699 :=
  primeByIntervals 19699 8 (by decide) (by decide) (by decide +kernel)
private theorem p20521 : Nat.Prime 20521 :=
  primeByIntervals 20521 8 (by decide) (by decide) (by decide +kernel)
private theorem p21313 : Nat.Prime 21313 :=
  primeByIntervals 21313 8 (by decide) (by decide) (by decide +kernel)
private theorem p21871 : Nat.Prime 21871 :=
  primeByIntervals 21871 8 (by decide) (by decide) (by decide +kernel)
private theorem p22003 : Nat.Prime 22003 :=
  primeByIntervals 22003 8 (by decide) (by decide) (by decide +kernel)
private theorem p24481 : Nat.Prime 24481 :=
  primeByIntervals 24481 8 (by decide) (by decide) (by decide +kernel)
private theorem p24697 : Nat.Prime 24697 :=
  primeByIntervals 24697 8 (by decide) (by decide) (by decide +kernel)
private theorem p29153 : Nat.Prime 29153 :=
  primeByIntervals 29153 8 (by decide) (by decide) (by decide +kernel)
private theorem p32077 : Nat.Prime 32077 :=
  primeByIntervals 32077 8 (by decide) (by decide) (by decide +kernel)
private theorem p32717 : Nat.Prime 32717 :=
  primeByIntervals 32717 8 (by decide) (by decide) (by decide +kernel)
private theorem p65101 : Nat.Prime 65101 :=
  primeByIntervals 65101 8 (by decide) (by decide) (by decide +kernel)
private theorem p78137 : Nat.Prime 78137 :=
  prime_of_sieve 78137 (by decide) (by decide) (by decide +kernel)
private theorem p104369 : Nat.Prime 104369 :=
  prime_of_sieve 104369 (by decide) (by decide) (by decide +kernel)
private theorem p105761 : Nat.Prime 105761 :=
  prime_of_sieve 105761 (by decide) (by decide) (by decide +kernel)
private theorem p105977 : Nat.Prime 105977 :=
  prime_of_sieve 105977 (by decide) (by decide) (by decide +kernel)
private theorem p125627 : Nat.Prime 125627 :=
  prime_of_sieve 125627 (by decide) (by decide) (by decide +kernel)
private theorem p127277 : Nat.Prime 127277 :=
  prime_of_sieve 127277 (by decide) (by decide) (by decide +kernel)
private theorem p128173 : Nat.Prime 128173 :=
  prime_of_sieve 128173 (by decide) (by decide) (by decide +kernel)
private theorem p131969 : Nat.Prime 131969 :=
  prime_of_sieve 131969 (by decide) (by decide) (by decide +kernel)
private theorem p137633 : Nat.Prime 137633 :=
  prime_of_sieve 137633 (by decide) (by decide) (by decide +kernel)
private theorem p153521 : Nat.Prime 153521 :=
  prime_of_sieve 153521 (by decide) (by decide) (by decide +kernel)
private theorem p163973 : Nat.Prime 163973 :=
  prime_of_sieve 163973 (by decide) (by decide) (by decide +kernel)
private theorem p199379 : Nat.Prime 199379 :=
  prime_of_sieve 199379 (by decide) (by decide) (by decide +kernel)
private theorem p287393 : Nat.Prime 287393 :=
  prime_of_sieve 287393 (by decide) (by decide) (by decide +kernel)
private theorem p297439 : Nat.Prime 297439 :=
  prime_of_sieve 297439 (by decide) (by decide) (by decide +kernel)
private theorem p313147 : Nat.Prime 313147 :=
  prime_of_sieve 313147 (by decide) (by decide) (by decide +kernel)
private theorem p333791 : Nat.Prime 333791 :=
  prime_of_sieve 333791 (by decide) (by decide) (by decide +kernel)
private theorem p340919 : Nat.Prime 340919 :=
  prime_of_sieve 340919 (by decide) (by decide) (by decide +kernel)
private theorem p390763 : Nat.Prime 390763 :=
  prime_of_sieve 390763 (by decide) (by decide) (by decide +kernel)
private theorem p393203 : Nat.Prime 393203 :=
  prime_of_sieve 393203 (by decide) (by decide) (by decide +kernel)
private theorem p409729 : Nat.Prime 409729 :=
  prime_of_sieve 409729 (by decide) (by decide) (by decide +kernel)
private theorem p422321 : Nat.Prime 422321 :=
  prime_of_sieve 422321 (by decide) (by decide) (by decide +kernel)
private theorem p454711 : Nat.Prime 454711 :=
  prime_of_sieve 454711 (by decide) (by decide) (by decide +kernel)
private theorem p525253 : Nat.Prime 525253 :=
  prime_of_sieve 525253 (by decide) (by decide) (by decide +kernel)
private theorem p596231 : Nat.Prime 596231 :=
  prime_of_sieve 596231 (by decide) (by decide) (by decide +kernel)
private theorem p645179 : Nat.Prime 645179 :=
  prime_of_sieve 645179 (by decide) (by decide) (by decide +kernel)
private theorem p824183 : Nat.Prime 824183 :=
  prime_of_sieve 824183 (by decide) (by decide) (by decide +kernel)
private theorem p826811 : Nat.Prime 826811 :=
  prime_of_sieve 826811 (by decide) (by decide) (by decide +kernel)
private theorem p851639 : Nat.Prime 851639 :=
  prime_of_sieve 851639 (by decide) (by decide) (by decide +kernel)
private theorem p865357 : Nat.Prime 865357 :=
  prime_of_sieve 865357 (by decide) (by decide) (by decide +kernel)
private theorem p872141 : Nat.Prime 872141 :=
  prime_of_sieve 872141 (by decide) (by decide) (by decide +kernel)
private theorem p954497 : Nat.Prime 954497 :=
  prime_of_sieve 954497 (by decide) (by decide) (by decide +kernel)
private theorem p955511 : Nat.Prime 955511 :=
  prime_of_sieve 955511 (by decide) (by decide) (by decide +kernel)
private theorem p987383 : Nat.Prime 987383 :=
  prime_of_sieve 987383 (by decide) (by decide) (by decide +kernel)
private theorem p1069303 : Nat.Prime 1069303 :=
  prime_of_sieve 1069303 (by decide) (by decide) (by decide +kernel)
private theorem p1220729 : Nat.Prime 1220729 :=
  prime_of_sieve 1220729 (by decide) (by decide) (by decide +kernel)
private theorem p1399691 : Nat.Prime 1399691 :=
  prime_of_sieve 1399691 (by decide) (by decide) (by decide +kernel)
private theorem p1475743 : Nat.Prime 1475743 :=
  prime_of_sieve 1475743 (by decide) (by decide) (by decide +kernel)
private theorem p1746167 : Nat.Prime 1746167 :=
  prime_of_sieve 1746167 (by decide) (by decide) (by decide +kernel)
private theorem p2037677 : Nat.Prime 2037677 :=
  prime_of_sieve 2037677 (by decide) (by decide) (by decide +kernel)
private theorem p2044243 : Nat.Prime 2044243 :=
  prime_of_sieve 2044243 (by decide) (by decide) (by decide +kernel)
private theorem p2103713 : Nat.Prime 2103713 :=
  prime_of_sieve 2103713 (by decide) (by decide) (by decide +kernel)
private theorem p2108087 : Nat.Prime 2108087 :=
  prime_of_sieve 2108087 (by decide) (by decide) (by decide +kernel)
private theorem p2183117 : Nat.Prime 2183117 :=
  prime_of_sieve 2183117 (by decide) (by decide) (by decide +kernel)
private theorem p2223233 : Nat.Prime 2223233 :=
  prime_of_sieve 2223233 (by decide) (by decide) (by decide +kernel)
private theorem p2223607 : Nat.Prime 2223607 :=
  prime_of_sieve 2223607 (by decide) (by decide) (by decide +kernel)
private theorem p2350181 : Nat.Prime 2350181 :=
  prime_of_sieve 2350181 (by decide) (by decide) (by decide +kernel)
private theorem p2356363 : Nat.Prime 2356363 :=
  prime_of_sieve 2356363 (by decide) (by decide) (by decide +kernel)
private theorem p2473463 : Nat.Prime 2473463 :=
  prime_of_sieve 2473463 (by decide) (by decide) (by decide +kernel)
private theorem p2602849 : Nat.Prime 2602849 :=
  prime_of_sieve 2602849 (by decide) (by decide) (by decide +kernel)
private theorem p2630681 : Nat.Prime 2630681 :=
  prime_of_sieve 2630681 (by decide) (by decide) (by decide +kernel)
private theorem p2651617 : Nat.Prime 2651617 :=
  prime_of_sieve 2651617 (by decide) (by decide) (by decide +kernel)
private theorem p2751461 : Nat.Prime 2751461 :=
  prime_of_sieve 2751461 (by decide) (by decide) (by decide +kernel)
private theorem p2833381 : Nat.Prime 2833381 :=
  prime_of_sieve 2833381 (by decide) (by decide) (by decide +kernel)
private theorem p3034189 : Nat.Prime 3034189 :=
  prime_of_sieve 3034189 (by decide) (by decide) (by decide +kernel)
private theorem p3101611 : Nat.Prime 3101611 :=
  prime_of_sieve 3101611 (by decide) (by decide) (by decide +kernel)
private theorem p3141197 : Nat.Prime 3141197 :=
  prime_of_sieve 3141197 (by decide) (by decide) (by decide +kernel)
private theorem p3561293 : Nat.Prime 3561293 :=
  prime_of_sieve 3561293 (by decide) (by decide) (by decide +kernel)
private theorem p3622903 : Nat.Prime 3622903 :=
  prime_of_sieve 3622903 (by decide) (by decide) (by decide +kernel)
private theorem p4105861 : Nat.Prime 4105861 :=
  prime_of_sieve 4105861 (by decide) (by decide) (by decide +kernel)
private theorem p4118227 : Nat.Prime 4118227 :=
  prime_of_sieve 4118227 (by decide) (by decide) (by decide +kernel)
private theorem p4135211 : Nat.Prime 4135211 :=
  prime_of_sieve 4135211 (by decide) (by decide) (by decide +kernel)
private theorem p4138627 : Nat.Prime 4138627 :=
  prime_of_sieve 4138627 (by decide) (by decide) (by decide +kernel)
private theorem p4211149 : Nat.Prime 4211149 :=
  prime_of_sieve 4211149 (by decide) (by decide) (by decide +kernel)
private theorem p4211533 : Nat.Prime 4211533 :=
  prime_of_sieve 4211533 (by decide) (by decide) (by decide +kernel)
private theorem p4397651 : Nat.Prime 4397651 :=
  prime_of_sieve 4397651 (by decide) (by decide) (by decide +kernel)
private theorem p4466779 : Nat.Prime 4466779 :=
  prime_of_sieve 4466779 (by decide) (by decide) (by decide +kernel)
private theorem p4519241 : Nat.Prime 4519241 :=
  prime_of_sieve 4519241 (by decide) (by decide) (by decide +kernel)
private theorem p4567793 : Nat.Prime 4567793 :=
  prime_of_sieve 4567793 (by decide) (by decide) (by decide +kernel)
private theorem p4820807 : Nat.Prime 4820807 :=
  prime_of_sieve 4820807 (by decide) (by decide) (by decide +kernel)
private theorem p4898297 : Nat.Prime 4898297 :=
  prime_of_sieve 4898297 (by decide) (by decide) (by decide +kernel)
private theorem p5222753 : Nat.Prime 5222753 :=
  prime_of_sieve 5222753 (by decide) (by decide) (by decide +kernel)
private theorem p5379001 : Nat.Prime 5379001 :=
  prime_of_sieve 5379001 (by decide) (by decide) (by decide +kernel)
private theorem p5389931 : Nat.Prime 5389931 :=
  prime_of_sieve 5389931 (by decide) (by decide) (by decide +kernel)
private theorem p5782297 : Nat.Prime 5782297 :=
  prime_of_sieve 5782297 (by decide) (by decide) (by decide +kernel)
private theorem p5967461 : Nat.Prime 5967461 :=
  prime_of_sieve 5967461 (by decide) (by decide) (by decide +kernel)
private theorem p6159221 : Nat.Prime 6159221 :=
  prime_of_sieve 6159221 (by decide) (by decide) (by decide +kernel)
private theorem p6389767 : Nat.Prime 6389767 :=
  prime_of_sieve 6389767 (by decide) (by decide) (by decide +kernel)
private theorem p6464551 : Nat.Prime 6464551 :=
  prime_of_sieve 6464551 (by decide) (by decide) (by decide +kernel)
private theorem p6588349 : Nat.Prime 6588349 :=
  prime_of_sieve 6588349 (by decide) (by decide) (by decide +kernel)
private theorem p6699361 : Nat.Prime 6699361 :=
  prime_of_sieve 6699361 (by decide) (by decide) (by decide +kernel)
private theorem p6699577 : Nat.Prime 6699577 :=
  prime_of_sieve 6699577 (by decide) (by decide) (by decide +kernel)
private theorem p7114999 : Nat.Prime 7114999 :=
  prime_of_sieve 7114999 (by decide) (by decide) (by decide +kernel)
private theorem p7197011 : Nat.Prime 7197011 :=
  prime_of_sieve 7197011 (by decide) (by decide) (by decide +kernel)
private theorem p7439087 : Nat.Prime 7439087 :=
  prime_of_sieve 7439087 (by decide) (by decide) (by decide +kernel)
private theorem p7664249 : Nat.Prime 7664249 :=
  prime_of_sieve 7664249 (by decide) (by decide) (by decide +kernel)
private theorem p7770157 : Nat.Prime 7770157 :=
  prime_of_sieve 7770157 (by decide) (by decide) (by decide +kernel)
private theorem p7927013 : Nat.Prime 7927013 :=
  prime_of_sieve 7927013 (by decide) (by decide) (by decide +kernel)
private theorem p8237617 : Nat.Prime 8237617 :=
  prime_of_sieve 8237617 (by decide) (by decide) (by decide +kernel)
private theorem p8400439 : Nat.Prime 8400439 :=
  prime_of_sieve 8400439 (by decide) (by decide) (by decide +kernel)
private theorem p8403917 : Nat.Prime 8403917 :=
  prime_of_sieve 8403917 (by decide) (by decide) (by decide +kernel)
private theorem p8921569 : Nat.Prime 8921569 :=
  prime_of_sieve 8921569 (by decide) (by decide) (by decide +kernel)
private theorem p9140893 : Nat.Prime 9140893 :=
  prime_of_sieve 9140893 (by decide) (by decide) (by decide +kernel)
private theorem p10335163 : Nat.Prime 10335163 :=
  prime_of_sieve 10335163 (by decide) (by decide) (by decide +kernel)
private theorem p10349063 : Nat.Prime 10349063 :=
  prime_of_sieve 10349063 (by decide) (by decide) (by decide +kernel)
private theorem p10534913 : Nat.Prime 10534913 :=
  prime_of_sieve 10534913 (by decide) (by decide) (by decide +kernel)
private theorem p10564781 : Nat.Prime 10564781 :=
  prime_of_sieve 10564781 (by decide) (by decide) (by decide +kernel)
private theorem p10755211 : Nat.Prime 10755211 :=
  prime_of_sieve 10755211 (by decide) (by decide) (by decide +kernel)
private theorem p10938779 : Nat.Prime 10938779 :=
  prime_of_sieve 10938779 (by decide) (by decide) (by decide +kernel)
private theorem p11309303 : Nat.Prime 11309303 :=
  prime_of_sieve 11309303 (by decide) (by decide) (by decide +kernel)
private theorem p11399683 : Nat.Prime 11399683 :=
  prime_of_sieve 11399683 (by decide) (by decide) (by decide +kernel)
private theorem p11468603 : Nat.Prime 11468603 :=
  prime_of_sieve 11468603 (by decide) (by decide) (by decide +kernel)
private theorem p11748743 : Nat.Prime 11748743 :=
  prime_of_sieve 11748743 (by decide) (by decide) (by decide +kernel)
private theorem p11966753 : Nat.Prime 11966753 :=
  prime_of_sieve 11966753 (by decide) (by decide) (by decide +kernel)
private theorem p12214043 : Nat.Prime 12214043 :=
  prime_of_sieve 12214043 (by decide) (by decide) (by decide +kernel)
private theorem p12254797 : Nat.Prime 12254797 :=
  prime_of_sieve 12254797 (by decide) (by decide) (by decide +kernel)
private theorem p12959623 : Nat.Prime 12959623 :=
  prime_of_sieve 12959623 (by decide) (by decide) (by decide +kernel)
private theorem p13017509 : Nat.Prime 13017509 :=
  prime_of_sieve 13017509 (by decide) (by decide) (by decide +kernel)
private theorem p13870309 : Nat.Prime 13870309 :=
  prime_of_sieve 13870309 (by decide) (by decide) (by decide +kernel)
private theorem p14703649 : Nat.Prime 14703649 :=
  prime_of_sieve 14703649 (by decide) (by decide) (by decide +kernel)
private theorem p15268739 : Nat.Prime 15268739 :=
  prime_of_sieve 15268739 (by decide) (by decide) (by decide +kernel)
private theorem p15782297 : Nat.Prime 15782297 :=
  prime_of_sieve 15782297 (by decide) (by decide) (by decide +kernel)
private theorem p15829861 : Nat.Prime 15829861 :=
  prime_of_sieve 15829861 (by decide) (by decide) (by decide +kernel)
private theorem p16158253 : Nat.Prime 16158253 :=
  prime_of_sieve 16158253 (by decide) (by decide) (by decide +kernel)
private theorem p16291463 : Nat.Prime 16291463 :=
  prime_of_sieve 16291463 (by decide) (by decide) (by decide +kernel)
private theorem p17213633 : Nat.Prime 17213633 :=
  prime_of_sieve 17213633 (by decide) (by decide) (by decide +kernel)
private theorem p18466757 : Nat.Prime 18466757 :=
  prime_of_sieve 18466757 (by decide) (by decide) (by decide +kernel)
private theorem p19562567 : Nat.Prime 19562567 :=
  prime_of_sieve 19562567 (by decide) (by decide) (by decide +kernel)
private theorem p19653971 : Nat.Prime 19653971 :=
  prime_of_sieve 19653971 (by decide) (by decide) (by decide +kernel)
private theorem p20473823 : Nat.Prime 20473823 :=
  prime_of_sieve 20473823 (by decide) (by decide) (by decide +kernel)
private theorem p21876983 : Nat.Prime 21876983 :=
  prime_of_sieve 21876983 (by decide) (by decide) (by decide +kernel)
private theorem p21969631 : Nat.Prime 21969631 :=
  prime_of_sieve 21969631 (by decide) (by decide) (by decide +kernel)
private theorem p22056257 : Nat.Prime 22056257 :=
  prime_of_sieve 22056257 (by decide) (by decide) (by decide +kernel)
private theorem p22286531 : Nat.Prime 22286531 :=
  prime_of_sieve 22286531 (by decide) (by decide) (by decide +kernel)
private theorem p23459297 : Nat.Prime 23459297 :=
  prime_of_sieve 23459297 (by decide) (by decide) (by decide +kernel)
private theorem p23917357 : Nat.Prime 23917357 :=
  prime_of_sieve 23917357 (by decide) (by decide) (by decide +kernel)
private theorem p24231551 : Nat.Prime 24231551 :=
  prime_of_sieve 24231551 (by decide) (by decide) (by decide +kernel)
private theorem p25182211 : Nat.Prime 25182211 :=
  prime_of_sieve 25182211 (by decide) (by decide) (by decide +kernel)
private theorem p25793941 : Nat.Prime 25793941 :=
  prime_of_sieve 25793941 (by decide) (by decide) (by decide +kernel)
private theorem p26730589 : Nat.Prime 26730589 :=
  prime_of_sieve 26730589 (by decide) (by decide) (by decide +kernel)
private theorem p27269537 : Nat.Prime 27269537 :=
  prime_of_sieve 27269537 (by decide) (by decide) (by decide +kernel)
private theorem p28423151 : Nat.Prime 28423151 :=
  prime_of_sieve 28423151 (by decide) (by decide) (by decide +kernel)
private theorem p29293841 : Nat.Prime 29293841 :=
  prime_of_sieve 29293841 (by decide) (by decide) (by decide +kernel)
private theorem p29308907 : Nat.Prime 29308907 :=
  prime_of_sieve 29308907 (by decide) (by decide) (by decide +kernel)
private theorem p29419597 : Nat.Prime 29419597 :=
  prime_of_sieve 29419597 (by decide) (by decide) (by decide +kernel)
private theorem p29914021 : Nat.Prime 29914021 :=
  prime_of_sieve 29914021 (by decide) (by decide) (by decide +kernel)
private theorem p29966143 : Nat.Prime 29966143 :=
  prime_of_sieve 29966143 (by decide) (by decide) (by decide +kernel)
private theorem p30000001 : Nat.Prime 30000001 :=
  prime_of_sieve 30000001 (by decide) (by decide) (by decide +kernel)
private theorem p30017501 : Nat.Prime 30017501 :=
  prime_of_sieve 30017501 (by decide) (by decide) (by decide +kernel)
private theorem p30078137 : Nat.Prime 30078137 :=
  prime_of_sieve 30078137 (by decide) (by decide) (by decide +kernel)
private theorem p30104369 : Nat.Prime 30104369 :=
  prime_of_sieve 30104369 (by decide) (by decide) (by decide +kernel)
private theorem p30193453 : Nat.Prime 30193453 :=
  prime_of_sieve 30193453 (by decide) (by decide) (by decide +kernel)
private theorem p30207313 : Nat.Prime 30207313 :=
  prime_of_sieve 30207313 (by decide) (by decide) (by decide +kernel)
private theorem p30546881 : Nat.Prime 30546881 :=
  prime_of_sieve 30546881 (by decide) (by decide) (by decide +kernel)
private theorem p33847909 : Nat.Prime 33847909 :=
  prime_of_sieve 33847909 (by decide) (by decide) (by decide +kernel)
private theorem p33921413 : Nat.Prime 33921413 :=
  prime_of_sieve 33921413 (by decide) (by decide) (by decide +kernel)
private theorem p34409651 : Nat.Prime 34409651 :=
  prime_of_sieve 34409651 (by decide) (by decide) (by decide +kernel)
private theorem p34601167 : Nat.Prime 34601167 :=
  prime_of_sieve 34601167 (by decide) (by decide) (by decide +kernel)
private theorem p34897657 : Nat.Prime 34897657 :=
  prime_of_sieve 34897657 (by decide) (by decide) (by decide +kernel)
private theorem p35765441 : Nat.Prime 35765441 :=
  prime_of_sieve 35765441 (by decide) (by decide) (by decide +kernel)
private theorem p35777923 : Nat.Prime 35777923 :=
  prime_of_sieve 35777923 (by decide) (by decide) (by decide +kernel)
private theorem p36229001 : Nat.Prime 36229001 :=
  prime_of_sieve 36229001 (by decide) (by decide) (by decide +kernel)
private theorem p38303077 : Nat.Prime 38303077 :=
  prime_of_sieve 38303077 (by decide) (by decide) (by decide +kernel)
private theorem p38860247 : Nat.Prime 38860247 :=
  prime_of_sieve 38860247 (by decide) (by decide) (by decide +kernel)
private theorem p39999571 : Nat.Prime 39999571 :=
  prime_of_sieve 39999571 (by decide) (by decide) (by decide +kernel)
private theorem p40125623 : Nat.Prime 40125623 :=
  prime_of_sieve 40125623 (by decide) (by decide) (by decide +kernel)
private theorem p40199207 : Nat.Prime 40199207 :=
  prime_of_sieve 40199207 (by decide) (by decide) (by decide +kernel)
private theorem p41531869 : Nat.Prime 41531869 :=
  prime_of_sieve 41531869 (by decide) (by decide) (by decide +kernel)
private theorem p42123271 : Nat.Prime 42123271 :=
  prime_of_sieve 42123271 (by decide) (by decide) (by decide +kernel)
private theorem p42248887 : Nat.Prime 42248887 :=
  prime_of_sieve 42248887 (by decide) (by decide) (by decide +kernel)
private theorem p42996673 : Nat.Prime 42996673 :=
  prime_of_sieve 42996673 (by decide) (by decide) (by decide +kernel)
private theorem p43417709 : Nat.Prime 43417709 :=
  prime_of_sieve 43417709 (by decide) (by decide) (by decide +kernel)
private theorem p44232403 : Nat.Prime 44232403 :=
  prime_of_sieve 44232403 (by decide) (by decide) (by decide +kernel)
private theorem p44653379 : Nat.Prime 44653379 :=
  prime_of_sieve 44653379 (by decide) (by decide) (by decide +kernel)
private theorem p44690999 : Nat.Prime 44690999 :=
  prime_of_sieve 44690999 (by decide) (by decide) (by decide +kernel)
private theorem p45086287 : Nat.Prime 45086287 :=
  prime_of_sieve 45086287 (by decide) (by decide) (by decide +kernel)
private theorem p45595943 : Nat.Prime 45595943 :=
  prime_of_sieve 45595943 (by decide) (by decide) (by decide +kernel)
private theorem p50295403 : Nat.Prime 50295403 :=
  prime_of_sieve 50295403 (by decide) (by decide) (by decide +kernel)
private theorem p50571347 : Nat.Prime 50571347 :=
  prime_of_sieve 50571347 (by decide) (by decide) (by decide +kernel)
private theorem p50824439 : Nat.Prime 50824439 :=
  prime_of_sieve 50824439 (by decide) (by decide) (by decide +kernel)
private theorem p50944451 : Nat.Prime 50944451 :=
  prime_of_sieve 50944451 (by decide) (by decide) (by decide +kernel)
private theorem p51446723 : Nat.Prime 51446723 :=
  prime_of_sieve 51446723 (by decide) (by decide) (by decide +kernel)
private theorem p51528643 : Nat.Prime 51528643 :=
  prime_of_sieve 51528643 (by decide) (by decide) (by decide +kernel)
private theorem p52112461 : Nat.Prime 52112461 :=
  prime_of_sieve 52112461 (by decide) (by decide) (by decide +kernel)
private theorem p53284249 : Nat.Prime 53284249 :=
  prime_of_sieve 53284249 (by decide) (by decide) (by decide +kernel)
private theorem p53966543 : Nat.Prime 53966543 :=
  prime_of_sieve 53966543 (by decide) (by decide) (by decide +kernel)
private theorem p54367637 : Nat.Prime 54367637 :=
  prime_of_sieve 54367637 (by decide) (by decide) (by decide +kernel)
private theorem p54680069 : Nat.Prime 54680069 :=
  prime_of_sieve 54680069 (by decide) (by decide) (by decide +kernel)
private theorem p54753697 : Nat.Prime 54753697 :=
  prime_of_sieve 54753697 (by decide) (by decide) (by decide +kernel)
private theorem p56484269 : Nat.Prime 56484269 :=
  prime_of_sieve 56484269 (by decide) (by decide) (by decide +kernel)
private theorem p58463707 : Nat.Prime 58463707 :=
  prime_of_sieve 58463707 (by decide) (by decide) (by decide +kernel)
private theorem p59138993 : Nat.Prime 59138993 :=
  prime_of_sieve 59138993 (by decide) (by decide) (by decide +kernel)
private theorem p59861201 : Nat.Prime 59861201 :=
  prime_of_sieve 59861201 (by decide) (by decide) (by decide +kernel)
private theorem p60121249 : Nat.Prime 60121249 :=
  prime_of_sieve 60121249 (by decide) (by decide) (by decide +kernel)
private theorem p60255817 : Nat.Prime 60255817 :=
  prime_of_sieve 60255817 (by decide) (by decide) (by decide +kernel)
private theorem p61075321 : Nat.Prime 61075321 :=
  prime_of_sieve 61075321 (by decide) (by decide) (by decide +kernel)
private theorem p62763829 : Nat.Prime 62763829 :=
  prime_of_sieve 62763829 (by decide) (by decide) (by decide +kernel)
private theorem p62998841 : Nat.Prime 62998841 :=
  prime_of_sieve 62998841 (by decide) (by decide) (by decide +kernel)
private theorem p63145703 : Nat.Prime 63145703 :=
  prime_of_sieve 63145703 (by decide) (by decide) (by decide +kernel)
private theorem p63611687 : Nat.Prime 63611687 :=
  prime_of_sieve 63611687 (by decide) (by decide) (by decide +kernel)
private theorem p63614569 : Nat.Prime 63614569 :=
  prime_of_sieve 63614569 (by decide) (by decide) (by decide +kernel)
private theorem p64510627 : Nat.Prime 64510627 :=
  prime_of_sieve 64510627 (by decide) (by decide) (by decide +kernel)
private theorem p65102693 : Nat.Prime 65102693 :=
  prime_of_sieve 65102693 (by decide) (by decide) (by decide +kernel)
private theorem p65929037 : Nat.Prime 65929037 :=
  prime_of_sieve 65929037 (by decide) (by decide) (by decide +kernel)
private theorem p66604609 : Nat.Prime 66604609 :=
  prime_of_sieve 66604609 (by decide) (by decide) (by decide +kernel)
private theorem p67413107 : Nat.Prime 67413107 :=
  prime_of_sieve 67413107 (by decide) (by decide) (by decide +kernel)
private theorem p69975881 : Nat.Prime 69975881 :=
  prime_of_sieve 69975881 (by decide) (by decide) (by decide +kernel)
private theorem p69977473 : Nat.Prime 69977473 :=
  prime_of_sieve 69977473 (by decide) (by decide) (by decide +kernel)
private theorem p76033637 : Nat.Prime 76033637 :=
  prime_of_sieve 76033637 (by decide) (by decide) (by decide +kernel)
private theorem p76251781 : Nat.Prime 76251781 :=
  prime_of_sieve 76251781 (by decide) (by decide) (by decide +kernel)
private theorem p76931951 : Nat.Prime 76931951 :=
  prime_of_sieve 76931951 (by decide) (by decide) (by decide +kernel)
private theorem p77150693 : Nat.Prime 77150693 :=
  prime_of_sieve 77150693 (by decide) (by decide) (by decide +kernel)
private theorem p77510501 : Nat.Prime 77510501 :=
  prime_of_sieve 77510501 (by decide) (by decide) (by decide +kernel)
private theorem p78030611 : Nat.Prime 78030611 :=
  prime_of_sieve 78030611 (by decide) (by decide) (by decide +kernel)
private theorem p78495559 : Nat.Prime 78495559 :=
  prime_of_sieve 78495559 (by decide) (by decide) (by decide +kernel)
private theorem p79447601 : Nat.Prime 79447601 :=
  prime_of_sieve 79447601 (by decide) (by decide) (by decide +kernel)
private theorem p79919171 : Nat.Prime 79919171 :=
  prime_of_sieve 79919171 (by decide) (by decide) (by decide +kernel)
private theorem p80522807 : Nat.Prime 80522807 :=
  prime_of_sieve 80522807 (by decide) (by decide) (by decide +kernel)
private theorem p83314589 : Nat.Prime 83314589 :=
  prime_of_sieve 83314589 (by decide) (by decide) (by decide +kernel)
private theorem p83851387 : Nat.Prime 83851387 :=
  prime_of_sieve 83851387 (by decide) (by decide) (by decide +kernel)
private theorem p87779213 : Nat.Prime 87779213 :=
  prime_of_sieve 87779213 (by decide) (by decide) (by decide +kernel)
private theorem p88141159 : Nat.Prime 88141159 :=
  prime_of_sieve 88141159 (by decide) (by decide) (by decide +kernel)
private theorem p89133991 : Nat.Prime 89133991 :=
  prime_of_sieve 89133991 (by decide) (by decide) (by decide +kernel)
private theorem p89536963 : Nat.Prime 89536963 :=
  prime_of_sieve 89536963 (by decide) (by decide) (by decide +kernel)
private theorem p89747549 : Nat.Prime 89747549 :=
  prime_of_sieve 89747549 (by decide) (by decide) (by decide +kernel)
private theorem p93420101 : Nat.Prime 93420101 :=
  prime_of_sieve 93420101 (by decide) (by decide) (by decide +kernel)
private theorem p97635229 : Nat.Prime 97635229 :=
  prime_of_sieve 97635229 (by decide) (by decide) (by decide +kernel)
private theorem p98513323 : Nat.Prime 98513323 :=
  prime_of_sieve 98513323 (by decide) (by decide) (by decide +kernel)
private theorem p98806273 : Nat.Prime 98806273 :=
  prime_of_sieve 98806273 (by decide) (by decide) (by decide +kernel)
private theorem p99648079 : Nat.Prime 99648079 :=
  prime_of_sieve 99648079 (by decide) (by decide) (by decide +kernel)
private theorem p100487503 : Nat.Prime 100487503 :=
  prime_of_sieve 100487503 (by decide) (by decide) (by decide +kernel)
private theorem p105577349 : Nat.Prime 105577349 :=
  prime_of_sieve 105577349 (by decide) (by decide) (by decide +kernel)
private theorem p105647879 : Nat.Prime 105647879 :=
  prime_of_sieve 105647879 (by decide) (by decide) (by decide +kernel)
private theorem p105671413 : Nat.Prime 105671413 :=
  prime_of_sieve 105671413 (by decide) (by decide) (by decide +kernel)
private theorem p105805409 : Nat.Prime 105805409 :=
  prime_of_sieve 105805409 (by decide) (by decide) (by decide +kernel)
private theorem p106205689 : Nat.Prime 106205689 :=
  prime_of_sieve 106205689 (by decide) (by decide) (by decide +kernel)
private theorem p107899447 : Nat.Prime 107899447 :=
  prime_of_sieve 107899447 (by decide) (by decide) (by decide +kernel)
private theorem p108199867 : Nat.Prime 108199867 :=
  prime_of_sieve 108199867 (by decide) (by decide) (by decide +kernel)
private theorem p109284709 : Nat.Prime 109284709 :=
  prime_of_sieve 109284709 (by decide) (by decide) (by decide +kernel)
private theorem p109285063 : Nat.Prime 109285063 :=
  prime_of_sieve 109285063 (by decide) (by decide) (by decide +kernel)
private theorem p111178313 : Nat.Prime 111178313 :=
  prime_of_sieve 111178313 (by decide) (by decide) (by decide +kernel)
private theorem p111429467 : Nat.Prime 111429467 :=
  prime_of_sieve 111429467 (by decide) (by decide) (by decide +kernel)
private theorem p111575491 : Nat.Prime 111575491 :=
  prime_of_sieve 111575491 (by decide) (by decide) (by decide +kernel)
private theorem p112100033 : Nat.Prime 112100033 :=
  prime_of_sieve 112100033 (by decide) (by decide) (by decide +kernel)
private theorem p112428419 : Nat.Prime 112428419 :=
  prime_of_sieve 112428419 (by decide) (by decide) (by decide +kernel)
private theorem p113791357 : Nat.Prime 113791357 :=
  prime_of_sieve 113791357 (by decide) (by decide) (by decide +kernel)
private theorem p116324129 : Nat.Prime 116324129 :=
  prime_of_sieve 116324129 (by decide) (by decide) (by decide +kernel)
private theorem p118484581 : Nat.Prime 118484581 :=
  prime_of_sieve 118484581 (by decide) (by decide) (by decide +kernel)
private theorem p118528187 : Nat.Prime 118528187 :=
  prime_of_sieve 118528187 (by decide) (by decide) (by decide +kernel)
private theorem p119762411 : Nat.Prime 119762411 :=
  prime_of_sieve 119762411 (by decide) (by decide) (by decide +kernel)
private theorem p119877739 : Nat.Prime 119877739 :=
  prime_of_sieve 119877739 (by decide) (by decide) (by decide +kernel)
private theorem p120983953 : Nat.Prime 120983953 :=
  prime_of_sieve 120983953 (by decide) (by decide) (by decide +kernel)
private theorem p121499809 : Nat.Prime 121499809 :=
  prime_of_sieve 121499809 (by decide) (by decide) (by decide +kernel)
private theorem p122955727 : Nat.Prime 122955727 :=
  prime_of_sieve 122955727 (by decide) (by decide) (by decide +kernel)
private theorem p123121643 : Nat.Prime 123121643 :=
  prime_of_sieve 123121643 (by decide) (by decide) (by decide +kernel)
private theorem p127097431 : Nat.Prime 127097431 :=
  prime_of_sieve 127097431 (by decide) (by decide) (by decide +kernel)
private theorem p128979283 : Nat.Prime 128979283 :=
  prime_of_sieve 128979283 (by decide) (by decide) (by decide +kernel)
private theorem p129343661 : Nat.Prime 129343661 :=
  prime_of_sieve 129343661 (by decide) (by decide) (by decide +kernel)
private theorem p131758633 : Nat.Prime 131758633 :=
  prime_of_sieve 131758633 (by decide) (by decide) (by decide +kernel)
private theorem p132218831 : Nat.Prime 132218831 :=
  prime_of_sieve 132218831 (by decide) (by decide) (by decide +kernel)
private theorem p133635107 : Nat.Prime 133635107 :=
  prime_of_sieve 133635107 (by decide) (by decide) (by decide +kernel)
private theorem p135466973 : Nat.Prime 135466973 :=
  prime_of_sieve 135466973 (by decide) (by decide) (by decide +kernel)
private theorem p135699607 : Nat.Prime 135699607 :=
  prime_of_sieve 135699607 (by decide) (by decide) (by decide +kernel)
private theorem p135842743 : Nat.Prime 135842743 :=
  prime_of_sieve 135842743 (by decide) (by decide) (by decide +kernel)
private theorem p136645213 : Nat.Prime 136645213 :=
  prime_of_sieve 136645213 (by decide) (by decide) (by decide +kernel)
private theorem p139487171 : Nat.Prime 139487171 :=
  prime_of_sieve 139487171 (by decide) (by decide) (by decide +kernel)
private theorem p141662659 : Nat.Prime 141662659 :=
  prime_of_sieve 141662659 (by decide) (by decide) (by decide +kernel)
private theorem p142701781 : Nat.Prime 142701781 :=
  prime_of_sieve 142701781 (by decide) (by decide) (by decide +kernel)
private theorem p144213071 : Nat.Prime 144213071 :=
  prime_of_sieve 144213071 (by decide) (by decide) (by decide +kernel)
private theorem p152376359 : Nat.Prime 152376359 :=
  prime_of_sieve 152376359 (by decide) (by decide) (by decide +kernel)
private theorem p153246881 : Nat.Prime 153246881 :=
  prime_of_sieve 153246881 (by decide) (by decide) (by decide +kernel)
private theorem p156268621 : Nat.Prime 156268621 :=
  prime_of_sieve 156268621 (by decide) (by decide) (by decide +kernel)
private theorem p162748517 : Nat.Prime 162748517 :=
  prime_of_sieve 162748517 (by decide) (by decide) (by decide +kernel)
private theorem p163956937 : Nat.Prime 163956937 :=
  prime_of_sieve 163956937 (by decide) (by decide) (by decide +kernel)
private theorem p168008041 : Nat.Prime 168008041 :=
  prime_of_sieve 168008041 (by decide) (by decide) (by decide +kernel)
private theorem p168555599 : Nat.Prime 168555599 :=
  prime_of_sieve 168555599 (by decide) (by decide) (by decide +kernel)
private theorem p171714497 : Nat.Prime 171714497 :=
  prime_of_sieve 171714497 (by decide) (by decide) (by decide +kernel)
private theorem p172309103 : Nat.Prime 172309103 :=
  prime_of_sieve 172309103 (by decide) (by decide) (by decide +kernel)
private theorem p172868719 : Nat.Prime 172868719 :=
  prime_of_sieve 172868719 (by decide) (by decide) (by decide +kernel)
private theorem p175414147 : Nat.Prime 175414147 :=
  prime_of_sieve 175414147 (by decide) (by decide) (by decide +kernel)
private theorem p176008747 : Nat.Prime 176008747 :=
  prime_of_sieve 176008747 (by decide) (by decide) (by decide +kernel)
private theorem p177171017 : Nat.Prime 177171017 :=
  prime_of_sieve 177171017 (by decide) (by decide) (by decide +kernel)
private theorem p178897291 : Nat.Prime 178897291 :=
  prime_of_sieve 178897291 (by decide) (by decide) (by decide +kernel)
private theorem p183353839 : Nat.Prime 183353839 :=
  prime_of_sieve 183353839 (by decide) (by decide) (by decide +kernel)
private theorem p185539447 : Nat.Prime 185539447 :=
  prime_of_sieve 185539447 (by decide) (by decide) (by decide +kernel)
private theorem p187154837 : Nat.Prime 187154837 :=
  prime_of_sieve 187154837 (by decide) (by decide) (by decide +kernel)
private theorem p187488173 : Nat.Prime 187488173 :=
  prime_of_sieve 187488173 (by decide) (by decide) (by decide +kernel)
private theorem p188405603 : Nat.Prime 188405603 :=
  prime_of_sieve 188405603 (by decide) (by decide) (by decide +kernel)
private theorem p189165601 : Nat.Prime 189165601 :=
  prime_of_sieve 189165601 (by decide) (by decide) (by decide +kernel)
private theorem p189208199 : Nat.Prime 189208199 :=
  prime_of_sieve 189208199 (by decide) (by decide) (by decide +kernel)
private theorem p192177439 : Nat.Prime 192177439 :=
  prime_of_sieve 192177439 (by decide) (by decide) (by decide +kernel)
private theorem p194170397 : Nat.Prime 194170397 :=
  prime_of_sieve 194170397 (by decide) (by decide) (by decide +kernel)
private theorem p195370247 : Nat.Prime 195370247 :=
  prime_of_sieve 195370247 (by decide) (by decide) (by decide +kernel)
private theorem p200829359 : Nat.Prime 200829359 :=
  prime_of_sieve 200829359 (by decide) (by decide) (by decide +kernel)
private theorem p200874689 : Nat.Prime 200874689 :=
  prime_of_sieve 200874689 (by decide) (by decide) (by decide +kernel)
private theorem p200974703 : Nat.Prime 200974703 :=
  prime_of_sieve 200974703 (by decide) (by decide) (by decide +kernel)
private theorem p203267663 : Nat.Prime 203267663 :=
  prime_of_sieve 203267663 (by decide) (by decide) (by decide +kernel)
private theorem p203690063 : Nat.Prime 203690063 :=
  prime_of_sieve 203690063 (by decide) (by decide) (by decide +kernel)
private theorem p204347359 : Nat.Prime 204347359 :=
  prime_of_sieve 204347359 (by decide) (by decide) (by decide +kernel)
private theorem p208731311 : Nat.Prime 208731311 :=
  prime_of_sieve 208731311 (by decide) (by decide) (by decide +kernel)
private theorem p213414241 : Nat.Prime 213414241 :=
  prime_of_sieve 213414241 (by decide) (by decide) (by decide +kernel)
private theorem p219159047 : Nat.Prime 219159047 :=
  prime_of_sieve 219159047 (by decide) (by decide) (by decide +kernel)
private theorem p221595457 : Nat.Prime 221595457 :=
  prime_of_sieve 221595457 (by decide) (by decide) (by decide +kernel)
private theorem p222818927 : Nat.Prime 222818927 :=
  prime_of_sieve 222818927 (by decide) (by decide) (by decide +kernel)
private theorem p223479631 : Nat.Prime 223479631 :=
  prime_of_sieve 223479631 (by decide) (by decide) (by decide +kernel)
private theorem p226118831 : Nat.Prime 226118831 :=
  prime_of_sieve 226118831 (by decide) (by decide) (by decide +kernel)
private theorem p228210383 : Nat.Prime 228210383 :=
  prime_of_sieve 228210383 (by decide) (by decide) (by decide +kernel)
private theorem p231737269 : Nat.Prime 231737269 :=
  prime_of_sieve 231737269 (by decide) (by decide) (by decide +kernel)
private theorem p232126997 : Nat.Prime 232126997 :=
  prime_of_sieve 232126997 (by decide) (by decide) (by decide +kernel)
private theorem p241250003 : Nat.Prime 241250003 :=
  prime_of_sieve 241250003 (by decide) (by decide) (by decide +kernel)
private theorem p248199013 : Nat.Prime 248199013 :=
  prime_of_sieve 248199013 (by decide) (by decide) (by decide +kernel)
private theorem p248211343 : Nat.Prime 248211343 :=
  prime_of_sieve 248211343 (by decide) (by decide) (by decide +kernel)
private theorem p268310923 : Nat.Prime 268310923 :=
  prime_of_sieve 268310923 (by decide) (by decide) (by decide +kernel)
private theorem p268416479 : Nat.Prime 268416479 :=
  prime_of_sieve 268416479 (by decide) (by decide) (by decide +kernel)
private theorem p269389957 : Nat.Prime 269389957 :=
  prime_of_sieve 269389957 (by decide) (by decide) (by decide +kernel)
private theorem p272553181 : Nat.Prime 272553181 :=
  prime_of_sieve 272553181 (by decide) (by decide) (by decide +kernel)
private theorem p278355439 : Nat.Prime 278355439 :=
  prime_of_sieve 278355439 (by decide) (by decide) (by decide +kernel)
private theorem p292350301 : Nat.Prime 292350301 :=
  prime_of_sieve 292350301 (by decide) (by decide) (by decide +kernel)
private theorem p292399453 : Nat.Prime 292399453 :=
  prime_of_sieve 292399453 (by decide) (by decide) (by decide +kernel)
private theorem p298435463 : Nat.Prime 298435463 :=
  prime_of_sieve 298435463 (by decide) (by decide) (by decide +kernel)
private theorem p301109153 : Nat.Prime 301109153 :=
  prime_of_sieve 301109153 (by decide) (by decide) (by decide +kernel)
private theorem p302756687 : Nat.Prime 302756687 :=
  prime_of_sieve 302756687 (by decide) (by decide) (by decide +kernel)
private theorem p317260663 : Nat.Prime 317260663 :=
  prime_of_sieve 317260663 (by decide) (by decide) (by decide +kernel)
private theorem p320425319 : Nat.Prime 320425319 :=
  prime_of_sieve 320425319 (by decide) (by decide) (by decide +kernel)
private theorem p326256461 : Nat.Prime 326256461 :=
  prime_of_sieve 326256461 (by decide) (by decide) (by decide +kernel)
private theorem p326896981 : Nat.Prime 326896981 :=
  prime_of_sieve 326896981 (by decide) (by decide) (by decide +kernel)
private theorem p328773463 : Nat.Prime 328773463 :=
  prime_of_sieve 328773463 (by decide) (by decide) (by decide +kernel)
private theorem p329053399 : Nat.Prime 329053399 :=
  prime_of_sieve 329053399 (by decide) (by decide) (by decide +kernel)
private theorem p330034937 : Nat.Prime 330034937 :=
  prime_of_sieve 330034937 (by decide) (by decide) (by decide +kernel)
private theorem p330920581 : Nat.Prime 330920581 :=
  prime_of_sieve 330920581 (by decide) (by decide) (by decide +kernel)
private theorem p332874461 : Nat.Prime 332874461 :=
  prime_of_sieve 332874461 (by decide) (by decide) (by decide +kernel)
private theorem p333230147 : Nat.Prime 333230147 :=
  prime_of_sieve 333230147 (by decide) (by decide) (by decide +kernel)
private theorem p339262457 : Nat.Prime 339262457 :=
  prime_of_sieve 339262457 (by decide) (by decide) (by decide +kernel)
private theorem p349596263 : Nat.Prime 349596263 :=
  prime_of_sieve 349596263 (by decide) (by decide) (by decide +kernel)
private theorem p391024121 : Nat.Prime 391024121 :=
  prime_of_sieve 391024121 (by decide) (by decide) (by decide +kernel)
private theorem p434268827 : Nat.Prime 434268827 :=
  prime_of_sieve 434268827 (by decide) (by decide) (by decide +kernel)
private theorem p450204121 : Nat.Prime 450204121 :=
  prime_of_sieve 450204121 (by decide) (by decide) (by decide +kernel)
private theorem p463996459 : Nat.Prime 463996459 :=
  prime_of_sieve 463996459 (by decide) (by decide) (by decide +kernel)
private theorem p547203793 : Nat.Prime 547203793 :=
  prime_of_sieve 547203793 (by decide) (by decide) (by decide +kernel)
private theorem p1879882673 : Nat.Prime 1879882673 :=
  prime_of_sieve 1879882673 (by decide) (by decide) (by decide +kernel)

private def unlisted (n : ℕ) : Prop :=
  n ∉ ({3,4,7,17,23,34,39,51,66,69,99,109,115,171,191} : Finset ℕ)

private def pair (n : ℕ) : Prop :=
  ∃ a b, Represents n a ∧ Represents n b ∧ a ≠ b

set_option maxHeartbeats 2400000 in
private theorem rows0 (n : ℕ) (hl : 0 ≤ n) (hh : n ≤ 15) (hn : unlisted n) :
    pair n := by
  interval_cases n
  · exact ⟨(0,1,0,0), (0,0,1,0), ⟨rfl, p3, p3, p3⟩,
      ⟨rfl, p5, p5, p5⟩, by decide⟩
  · exact ⟨(1,1,0,1), (1,0,1,1), ⟨rfl, p11, p11, p11⟩,
      ⟨rfl, p13, p13, p13⟩, by decide⟩
  · exact ⟨(2,1,0,0), (0,2,1,0), ⟨rfl, p5, p11, p131⟩,
      ⟨rfl, p11, p29, p389⟩, by decide⟩
  · exact (hn (by decide +kernel)).elim
  · exact (hn (by decide +kernel)).elim
  · exact ⟨(1,3,0,1), (1,1,3,0), ⟨rfl, p17, p89, p6569⟩,
      ⟨rfl, p19, p139, p10939⟩, by decide⟩
  · exact ⟨(2,1,2,2), (3,0,0,2), ⟨rfl, p29, p107, p1667⟩,
      ⟨rfl, p17, p83, p3083⟩, by decide⟩
  · exact (hn (by decide +kernel)).elim
  · exact ⟨(3,2,0,2), (2,2,3,0), ⟨rfl, p23, p107, p3467⟩,
      ⟨rfl, p23, p167, p11447⟩, by decide⟩
  · exact ⟨(3,3,1,0), (1,3,0,3), ⟨rfl, p17, p113, p8753⟩,
      ⟨rfl, p31, p271, p21871⟩, by decide⟩
  · exact ⟨(2,2,3,2), (4,1,2,0), ⟨rfl, p37, p223, p12343⟩,
      ⟨rfl, p17, p107, p17027⟩, by decide⟩
  · exact ⟨(3,2,3,1), (2,3,1,3), ⟨rfl, p31, p193, p13513⟩,
      ⟨rfl, p37, p283, p22003⟩, by decide⟩
  · exact ⟨(4,2,1,2), (4,1,2,2), ⟨rfl, p29, p149, p17669⟩,
      ⟨rfl, p31, p163, p17923⟩, by decide⟩
  · exact ⟨(5,0,1,1), (1,1,3,4), ⟨rfl, p17, p137, p78137⟩,
      ⟨rfl, p47, p587, p125627⟩, by decide⟩
  · exact ⟨(4,2,0,3), (0,4,2,3), ⟨rfl, p31, p277, p32077⟩,
      ⟨rfl, p43, p421, p65101⟩, by decide⟩
  · exact ⟨(3,3,2,3), (2,1,5,1), ⟨rfl, p43, p337, p24697⟩,
      ⟨rfl, p37, p643, p390763⟩, by decide⟩

set_option maxHeartbeats 2400000 in
private theorem rows16 (n : ℕ) (hl : 16 ≤ n) (hh : n ≤ 31) (hn : unlisted n) :
    pair n := by
  interval_cases n
  · exact ⟨(4,3,2,2), (4,2,2,3), ⟨rfl, p37, p241, p24481⟩,
      ⟨rfl, p41, p317, p32717⟩, by decide⟩
  · exact (hn (by decide +kernel)).elim
  · exact ⟨(1,4,4,2), (2,4,1,4), ⟨rfl, p47, p569, p131969⟩,
      ⟨rfl, p47, p653, p163973⟩, by decide⟩
  · exact ⟨(3,2,5,1), (1,1,6,1), ⟨rfl, p41, p683, p393203⟩,
      ⟨rfl, p41, p1091, p1399691⟩, by decide⟩
  · exact ⟨(5,4,0,0), (4,3,0,4), ⟨rfl, p17, p317, p127277⟩,
      ⟨rfl, p41, p593, p137633⟩, by decide⟩
  · exact ⟨(5,0,3,3), (3,3,4,3), ⟨rfl, p41, p449, p104369⟩,
      ⟨rfl, p53, p617, p105977⟩, by decide⟩
  · exact ⟨(4,3,4,2), (5,4,0,2), ⟨rfl, p47, p521, p105761⟩,
      ⟨rfl, p31, p373, p128173⟩, by decide⟩
  · exact (hn (by decide +kernel)).elim
  · exact ⟨(6,3,0,2), (0,6,3,2), ⟨rfl, p29, p353, p287393⟩,
      ⟨rfl, p47, p839, p851639⟩, by decide⟩
  · exact ⟨(5,3,1,4), (4,1,5,3), ⟨rfl, p47, p659, p199379⟩,
      ⟨rfl, p53, p881, p422321⟩, by decide⟩
  · exact ⟨(7,0,2,0), (1,6,0,4), ⟨rfl, p17, p383, p824183⟩,
      ⟨rfl, p47, p1097, p954497⟩, by decide⟩
  · exact ⟨(6,3,3,1), (5,5,2,1), ⟨rfl, p37, p439, p297439⟩,
      ⟨rfl, p37, p547, p313147⟩, by decide⟩
  · exact ⟨(4,0,4,5), (2,2,7,0), ⟨rfl, p59, p1259, p645179⟩,
      ⟨rfl, p43, p1747, p4118227⟩, by decide⟩
  · exact ⟨(5,4,3,3), (3,5,4,3), ⟨rfl, p53, p641, p153521⟩,
      ⟨rfl, p59, p911, p333791⟩, by decide⟩
  · exact ⟨(6,0,0,5), (5,0,0,6), ⟨rfl, p41, p1091, p826811⟩,
      ⟨rfl, p47, p1637, p2037677⟩, by decide⟩
  · exact ⟨(1,1,5,6), (3,7,2,1), ⟨rfl, p71, p2141, p2350181⟩,
      ⟨rfl, p41, p1103, p2473463⟩, by decide⟩

set_option maxHeartbeats 2400000 in
private theorem rows32 (n : ℕ) (hl : 32 ≤ n) (hh : n ≤ 47) (hn : unlisted n) :
    pair n := by
  interval_cases n
  · exact ⟨(6,4,3,2), (4,6,2,3), ⟨rfl, p47, p599, p340919⟩,
      ⟨rfl, p53, p941, p872141⟩, by decide⟩
  · exact ⟨(3,0,7,3), (0,3,3,7), ⟨rfl, p59, p1931, p4135211⟩,
      ⟨rfl, p73, p2617, p5782297⟩, by decide⟩
  · exact (hn (by decide +kernel)).elim
  · exact ⟨(6,5,3,1), (5,3,1,6), ⟨rfl, p43, p733, p525253⟩,
      ⟨rfl, p61, p1723, p2044243⟩, by decide⟩
  · exact ⟨(8,3,0,0), (8,0,3,0), ⟨rfl, p17, p593, p2103713⟩,
      ⟨rfl, p23, p647, p2108087⟩, by decide⟩
  · exact ⟨(5,5,4,3), (3,5,4,5), ⟨rfl, p61, p1009, p409729⟩,
      ⟨rfl, p73, p1597, p865357⟩, by decide⟩
  · exact ⟨(6,4,3,4), (6,5,4,0), ⟨rfl, p61, p991, p454711⟩,
      ⟨rfl, p41, p911, p596231⟩, by decide⟩
  · exact (hn (by decide +kernel)).elim
  · exact ⟨(7,4,0,4), (1,4,8,0), ⟨rfl, p47, p983, p987383⟩,
      ⟨rfl, p53, p2753, p10534913⟩, by decide⟩
  · exact ⟨(7,3,5,0), (5,0,7,3), ⟨rfl, p41, p1049, p1220729⟩,
      ⟨rfl, p61, p2029, p4211149⟩, by decide⟩
  · exact ⟨(7,4,4,2), (6,0,7,0), ⟨rfl, p53, p911, p955511⟩,
      ⟨rfl, p41, p1931, p4397651⟩, by decide⟩
  · exact ⟨(7,1,6,1), (5,2,7,3), ⟨rfl, p47, p1433, p2223233⟩,
      ⟨rfl, p67, p2053, p4211533⟩, by decide⟩
  · exact ⟨(7,2,6,0), (6,7,0,2), ⟨rfl, p43, p1447, p2223607⟩,
      ⟨rfl, p41, p1301, p2751461⟩, by decide⟩
  · exact ⟨(5,7,4,1), (1,5,7,4), ⟨rfl, p53, p1481, p2630681⟩,
      ⟨rfl, p79, p2539, p4466779⟩, by decide⟩
  · exact ⟨(5,0,8,2), (4,3,2,8), ⟨rfl, p59, p2741, p10564781⟩,
      ⟨rfl, p79, p3769, p14703649⟩, by decide⟩
  · exact ⟨(5,6,3,5), (3,5,6,5), ⟨rfl, p73, p1783, p1475743⟩,
      ⟨rfl, p83, p2357, p2183117⟩, by decide⟩

set_option maxHeartbeats 2400000 in
private theorem rows48 (n : ℕ) (hl : 48 ≤ n) (hh : n ≤ 63) (hn : unlisted n) :
    pair n := by
  interval_cases n
  · exact ⟨(7,4,4,4), (3,6,6,4), ⟨rfl, p67, p1303, p1069303⟩,
      ⟨rfl, p79, p2203, p2356363⟩, by decide⟩
  · exact ⟨(3,7,4,5), (7,0,1,7), ⟨rfl, p79, p2251, p3101611⟩,
      ⟨rfl, p61, p2749, p6588349⟩, by decide⟩
  · exact ⟨(9,0,2,4), (1,10,0,0), ⟨rfl, p47, p1217, p4898297⟩,
      ⟨rfl, p31, p3001, p30000001⟩, by decide⟩
  · exact (hn (by decide +kernel)).elim
  · exact ⟨(7,6,4,2), (6,7,4,2), ⟨rfl, p59, p1367, p1746167⟩,
      ⟨rfl, p61, p1621, p2833381⟩, by decide⟩
  · exact ⟨(3,8,5,3), (3,7,0,7), ⟨rfl, p73, p2377, p6699577⟩,
      ⟨rfl, p73, p3457, p8237617⟩, by decide⟩
  · exact ⟨(8,2,5,4), (4,8,5,2), ⟨rfl, p67, p1609, p2602849⟩,
      ⟨rfl, p67, p2281, p6699361⟩, by decide⟩
  · exact ⟨(6,7,5,1), (1,7,5,6), ⟨rfl, p59, p1877, p3141197⟩,
      ⟨rfl, p89, p3167, p4820807⟩, by decide⟩
  · exact ⟨(7,8,0,0), (7,0,8,0), ⟨rfl, p31, p1879, p7114999⟩,
      ⟨rfl, p47, p2903, p11309303⟩, by decide⟩
  · exact ⟨(8,7,1,1), (5,5,4,7), ⟨rfl, p41, p1553, p4567793⟩,
      ⟨rfl, p89, p3221, p6159221⟩, by decide⟩
  · exact ⟨(8,4,1,6), (8,1,4,6), ⟨rfl, p67, p2221, p4105861⟩,
      ⟨rfl, p73, p2347, p4138627⟩, by decide⟩
  · exact ⟨(5,7,3,6), (3,10,1,3), ⟨rfl, p83, p2801, p4519241⟩,
      ⟨rfl, p59, p3221, p30017501⟩, by decide⟩
  · exact ⟨(8,4,5,4), (7,6,0,6), ⟨rfl, p73, p1777, p2651617⟩,
      ⟨rfl, p67, p2503, p3622903⟩, by decide⟩
  · exact ⟨(9,4,5,1), (9,4,1,5), ⟨rfl, p53, p1553, p5222753⟩,
      ⟨rfl, p61, p1801, p5379001⟩, by decide⟩
  · exact ⟨(8,6,4,3), (8,4,6,3), ⟨rfl, p67, p1669, p3034189⟩,
      ⟨rfl, p71, p1973, p3561293⟩, by decide⟩
  · exact ⟨(5,10,1,1), (1,10,1,5), ⟨rfl, p47, p3137, p30078137⟩,
      ⟨rfl, p71, p3881, p30546881⟩, by decide⟩

set_option maxHeartbeats 2400000 in
private theorem rows64 (n : ℕ) (hl : 64 ≤ n) (hh : n ≤ 79) (hn : unlisted n) :
    pair n := by
  interval_cases n
  · exact ⟨(5,8,6,2), (5,2,6,8), ⟨rfl, p73, p2797, p7770157⟩,
      ⟨rfl, p97, p4813, p16158253⟩, by decide⟩
  · exact ⟨(9,4,3,5), (3,11,0,1), ⟨rfl, p71, p1931, p5389931⟩,
      ⟨rfl, p43, p4027, p58463707⟩, by decide⟩
  · exact (hn (by decide +kernel)).elim
  · exact ⟨(5,5,7,6), (2,9,7,1), ⟨rfl, p97, p3727, p6389767⟩,
      ⟨rfl, p71, p3917, p18466757⟩, by decide⟩
  · exact ⟨(8,8,0,3), (10,1,6,0), ⟨rfl, p53, p2237, p8403917⟩,
      ⟨rfl, p43, p2083, p11399683⟩, by decide⟩
  · exact (hn (by decide +kernel)).elim
  · exact ⟨(8,8,3,2), (10,5,0,4), ⟨rfl, p61, p2239, p8400439⟩,
      ⟨rfl, p53, p1823, p10349063⟩, by decide⟩
  · exact ⟨(7,6,3,7), (5,10,3,3), ⟨rfl, p89, p3527, p7439087⟩,
      ⟨rfl, p71, p3449, p30104369⟩, by decide⟩
  · exact ⟨(4,1,8,8), (5,10,2,4), ⟨rfl, p103, p6211, p25182211⟩,
      ⟨rfl, p73, p3613, p30193453⟩, by decide⟩
  · exact ⟨(8,5,7,3), (9,1,8,1), ⟨rfl, p79, p2791, p6464551⟩,
      ⟨rfl, p59, p3299, p15268739⟩, by decide⟩
  · exact ⟨(8,7,6,0), (10,3,2,6), ⟨rfl, p59, p2621, p5967461⟩,
      ⟨rfl, p71, p2633, p11966753⟩, by decide⟩
  · exact ⟨(5,6,3,9), (1,5,2,11), ⟨rfl, p101, p6011, p34409651⟩,
      ⟨rfl, p103, p9733, p136645213⟩, by decide⟩
  · exact ⟨(0,10,2,7), (7,0,10,2), ⟨rfl, p89, p5441, p35765441⟩,
      ⟨rfl, p71, p5399, p50824439⟩, by decide⟩
  · exact ⟨(11,4,3,3), (0,5,9,7), ⟨rfl, p59, p1847, p19562567⟩,
      ⟨rfl, p109, p6421, p29914021⟩, by decide⟩
  · exact ⟨(6,6,7,6), (6,6,2,9), ⟨rfl, p101, p4091, p7197011⟩,
      ⟨rfl, p97, p6007, p34601167⟩, by decide⟩
  · exact ⟨(9,2,5,7), (1,11,6,1), ⟨rfl, p89, p3779, p10938779⟩,
      ⟨rfl, p71, p5081, p59861201⟩, by decide⟩

set_option maxHeartbeats 2400000 in
private theorem rows80 (n : ℕ) (hl : 80 ≤ n) (hh : n ≤ 95) (hn : unlisted n) :
    pair n := by
  interval_cases n
  · exact ⟨(6,8,5,6), (6,5,8,6), ⟨rfl, p97, p3889, p8921569⟩,
      ⟨rfl, p103, p4663, p12959623⟩, by decide⟩
  · exact ⟨(7,7,4,7), (7,4,7,7), ⟨rfl, p97, p4093, p9140893⟩,
      ⟨rfl, p103, p4651, p10755211⟩, by decide⟩
  · exact ⟨(10,8,0,1), (4,6,7,8), ⟨rfl, p41, p2543, p16291463⟩,
      ⟨rfl, p113, p6011, p19653971⟩, by decide⟩
  · exact ⟨(10,3,3,7), (3,10,3,7), ⟨rfl, p83, p3617, p15782297⟩,
      ⟨rfl, p97, p5563, p35777923⟩, by decide⟩
  · exact ⟨(9,6,4,6), (4,6,9,6), ⟨rfl, p89, p3209, p7664249⟩,
      ⟨rfl, p109, p5869, p26730589⟩, by decide⟩
  · exact ⟨(1,9,5,8), (5,3,11,4), ⟨rfl, p109, p6397, p29419597⟩,
      ⟨rfl, p97, p7309, p97635229⟩, by decide⟩
  · exact ⟨(0,10,3,8), (8,0,10,3), ⟨rfl, p101, p6719, p44690999⟩,
      ⟨rfl, p79, p5701, p52112461⟩, by decide⟩
  · exact ⟨(10,7,1,5), (6,3,9,7), ⟨rfl, p71, p2909, p13017509⟩,
      ⟨rfl, p109, p6343, p29966143⟩, by decide⟩
  · exact ⟨(10,6,4,5), (10,5,6,4), ⟨rfl, p83, p2843, p11468603⟩,
      ⟨rfl, p83, p2903, p11748743⟩, by decide⟩
  · exact ⟨(12,3,5,1), (13,1,0,3), ⟨rfl, p53, p2441, p36229001⟩,
      ⟨rfl, p37, p2389, p62763829⟩, by decide⟩
  · exact ⟨(10,6,6,3), (6,9,0,8), ⟨rfl, p79, p2917, p12254797⟩,
      ⟨rfl, p89, p5987, p29308907⟩, by decide⟩
  · exact ⟨(11,7,3,2), (2,9,7,7), ⟨rfl, p61, p2551, p21969631⟩,
      ⟨rfl, p113, p6311, p24231551⟩, by decide⟩
  · exact ⟨(8,7,6,6), (10,7,6,0), ⟨rfl, p101, p4133, p7927013⟩,
      ⟨rfl, p61, p3109, p13870309⟩, by decide⟩
  · exact ⟨(8,5,7,7), (11,4,5,5), ⟨rfl, p107, p5003, p12214043⟩,
      ⟨rfl, p83, p3023, p20473823⟩, by decide⟩
  · exact ⟨(8,8,6,5), (2,8,0,11), ⟨rfl, p97, p4003, p10335163⟩,
      ⟨rfl, p103, p10861, p142701781⟩, by decide⟩
  · exact ⟨(5,7,9,6), (10,3,9,1), ⟨rfl, p113, p6311, p28423151⟩,
      ⟨rfl, p71, p4733, p33921413⟩, by decide⟩

set_option maxHeartbeats 2400000 in
private theorem rows96 (n : ℕ) (hl : 96 ≤ n) (hh : n ≤ 111) (hn : unlisted n) :
    pair n := by
  interval_cases n
  · exact ⟨(7,8,4,8), (11,6,0,6), ⟨rfl, p107, p5783, p21876983⟩,
      ⟨rfl, p71, p3491, p22286531⟩, by decide⟩
  · exact ⟨(11,8,1,3), (7,0,11,5), ⟨rfl, p61, p3061, p25793941⟩,
      ⟨rfl, p97, p7873, p98806273⟩, by decide⟩
  · exact ⟨(9,10,0,4), (12,7,2,0), ⟨rfl, p67, p4177, p34897657⟩,
      ⟨rfl, p43, p2797, p38303077⟩, by decide⟩
  · exact (hn (by decide +kernel)).elim
  · exact ⟨(10,4,6,7), (8,3,8,8), ⟨rfl, p101, p4673, p17213633⟩,
      ⟨rfl, p113, p6737, p27269537⟩, by decide⟩
  · exact ⟨(9,4,9,5), (13,3,5,0), ⟨rfl, p101, p5441, p29293841⟩,
      ⟨rfl, p47, p2903, p63145703⟩, by decide⟩
  · exact ⟨(5,8,10,4), (8,2,11,4), ⟨rfl, p107, p7109, p56484269⟩,
      ⟨rfl, p97, p7639, p99648079⟩, by decide⟩
  · exact ⟨(11,7,1,6), (13,5,2,3), ⟨rfl, p79, p3877, p23917357⟩,
      ⟨rfl, p59, p2801, p62998841⟩, by decide⟩
  · exact ⟨(12,8,0,1), (6,11,6,4), ⟨rfl, p43, p3271, p42123271⟩,
      ⟨rfl, p97, p5737, p60255817⟩, by decide⟩
  · exact ⟨(11,5,8,1), (5,13,4,1), ⟨rfl, p73, p4273, p30207313⟩,
      ⟨rfl, p71, p7043, p188405603⟩, by decide⟩
  · exact ⟨(10,8,0,7), (12,4,7,2), ⟨rfl, p83, p4937, p22056257⟩,
      ⟨rfl, p73, p3691, p39999571⟩, by decide⟩
  · exact ⟨(11,9,3,2), (11,2,9,3), ⟨rfl, p67, p3709, p33847909⟩,
      ⟨rfl, p83, p5189, p43417709⟩, by decide⟩
  · exact ⟨(8,8,5,8), (6,6,8,9), ⟨rfl, p113, p6257, p23459297⟩,
      ⟨rfl, p127, p8527, p45086287⟩, by decide⟩
  · exact (hn (by decide +kernel)).elim
  · exact ⟨(10,7,6,6), (14,5,0,0), ⟨rfl, p103, p4621, p15829861⟩,
      ⟨rfl, p29, p3119, p105647879⟩, by decide⟩
  · exact ⟨(13,6,3,3), (2,7,11,7), ⟨rfl, p67, p3169, p63614569⟩,
      ⟨rfl, p127, p10093, p105671413⟩, by decide⟩

set_option maxHeartbeats 2400000 in
private theorem rows112 (n : ℕ) (hl : 112 ≤ n) (hh : n ≤ 127) (hn : unlisted n) :
    pair n := by
  interval_cases n
  · exact ⟨(10,10,3,4), (10,3,10,4), ⟨rfl, p83, p4583, p40125623⟩,
      ⟨rfl, p97, p6529, p60121249⟩, by decide⟩
  · exact ⟨(12,7,3,5), (12,5,7,3), ⟨rfl, p83, p3767, p38860247⟩,
      ⟨rfl, p83, p4007, p40199207⟩, by decide⟩
  · exact ⟨(14,4,1,4), (14,2,5,2), ⟨rfl, p59, p3389, p105577349⟩,
      ⟨rfl, p59, p3449, p105805409⟩, by decide⟩
  · exact (hn (by decide +kernel)).elim
  · exact ⟨(12,8,3,4), (12,2,6,7), ⟨rfl, p79, p3847, p42248887⟩,
      ⟨rfl, p97, p5233, p42996673⟩, by decide⟩
  · exact ⟨(13,5,4,5), (5,5,11,8), ⟨rfl, p83, p3767, p63611687⟩,
      ⟨rfl, p131, p10739, p112428419⟩, by decide⟩
  · exact ⟨(8,6,11,4), (2,12,8,5), ⟨rfl, p109, p8263, p100487503⟩,
      ⟨rfl, p113, p8627, p118528187⟩, by decide⟩
  · exact ⟨(11,1,6,9), (7,10,9,3), ⟨rfl, p107, p7517, p54367637⟩,
      ⟨rfl, p103, p7177, p54753697⟩, by decide⟩
  · exact ⟨(12,9,0,4), (11,4,2,10), ⟨rfl, p67, p4363, p50295403⟩,
      ⟨rfl, p103, p8563, p89536963⟩, by decide⟩
  · exact ⟨(11,5,4,9), (13,0,7,5), ⟨rfl, p109, p7129, p53284249⟩,
      ⟨rfl, p83, p4787, p67413107⟩, by decide⟩
  · exact ⟨(8,6,9,8), (10,0,8,9), ⟨rfl, p127, p8389, p41531869⟩,
      ⟨rfl, p113, p8663, p53966543⟩, by decide⟩
  · exact ⟨(14,1,1,7), (3,6,11,9), ⟨rfl, p71, p5153, p111178313⟩,
      ⟨rfl, p139, p12433, p131758633⟩, by decide⟩
  · exact ⟨(9,8,10,2), (13,0,4,8), ⟨rfl, p97, p7321, p61075321⟩,
      ⟨rfl, p89, p6101, p77510501⟩, by decide⟩
  · exact ⟨(12,9,5,1), (0,11,9,7), ⟨rfl, p71, p4547, p50571347⟩,
      ⟨rfl, p127, p10039, p88141159⟩, by decide⟩
  · exact ⟨(11,2,8,8), (10,3,12,0), ⟨rfl, p113, p7499, p44653379⟩,
      ⟨rfl, p79, p9721, p189165601⟩, by decide⟩
  · exact ⟨(14,5,3,5), (14,7,1,3), ⟨rfl, p79, p4129, p106205689⟩,
      ⟨rfl, p61, p3967, p107899447⟩, by decide⟩

set_option maxHeartbeats 2400000 in
private theorem rows128 (n : ℕ) (hl : 128 ≤ n) (hh : n ≤ 143) (hn : unlisted n) :
    pair n := by
  interval_cases n
  · exact ⟨(11,10,0,6), (13,6,6,4), ⟨rfl, p83, p5843, p51446723⟩,
      ⟨rfl, p89, p4373, p65102693⟩, by decide⟩
  · exact ⟨(11,11,4,1), (5,13,4,7), ⟨rfl, p71, p5651, p78030611⟩,
      ⟨rfl, p113, p9437, p194170397⟩, by decide⟩
  · exact ⟨(10,4,12,1), (0,14,1,8), ⟨rfl, p89, p9839, p189208199⟩,
      ⟨rfl, p103, p11821, p330920581⟩, by decide⟩
  · exact ⟨(11,5,9,6), (5,11,6,9), ⟨rfl, p113, p6863, p45595943⟩,
      ⟨rfl, p131, p10301, p93420101⟩, by decide⟩
  · exact ⟨(10,10,7,4), (10,10,1,8), ⟨rfl, p103, p6163, p44232403⟩,
      ⟨rfl, p101, p7589, p54680069⟩, by decide⟩
  · exact ⟨(11,11,0,5), (7,11,9,4), ⟨rfl, p79, p6199, p78495559⟩,
      ⟨rfl, p113, p8429, p83314589⟩, by decide⟩
  · exact ⟨(12,10,4,3), (5,8,12,6), ⟨rfl, p83, p5237, p65929037⟩,
      ⟨rfl, p131, p11813, p187488173⟩, by decide⟩
  · exact ⟨(7,11,10,1), (15,6,1,3), ⟨rfl, p97, p9343, p109285063⟩,
      ⟨rfl, p59, p4217, p171714497⟩, by decide⟩
  · exact ⟨(11,10,4,6), (10,11,6,4), ⟨rfl, p103, p6163, p51528643⟩,
      ⟨rfl, p101, p6521, p69975881⟩, by decide⟩
  · exact ⟨(7,9,8,9), (7,8,9,9), ⟨rfl, p137, p10193, p59138993⟩,
      ⟨rfl, p139, p10627, p64510627⟩, by decide⟩
  · exact ⟨(14,9,0,0), (7,14,4,4), ⟨rfl, p41, p4931, p119762411⟩,
      ⟨rfl, p97, p9343, p317260663⟩, by decide⟩
  · exact ⟨(14,3,5,7), (5,6,13,7), ⟨rfl, p97, p5851, p111575491⟩,
      ⟨rfl, p137, p14159, p320425319⟩, by decide⟩
  · exact ⟨(15,4,6,2), (15,4,2,6), ⟨rfl, p71, p4703, p172309103⟩,
      ⟨rfl, p79, p5119, p172868719⟩, by decide⟩
  · exact ⟨(13,8,5,5), (9,0,11,9), ⟨rfl, p97, p5233, p69977473⟩,
      ⟨rfl, p127, p12487, p135699607⟩, by decide⟩
  · exact ⟨(10,6,10,7), (14,7,6,2), ⟨rfl, p127, p9049, p66604609⟩,
      ⟨rfl, p79, p4909, p109284709⟩, by decide⟩
  · exact ⟨(11,11,3,6), (14,1,9,3), ⟨rfl, p101, p6971, p79919171⟩,
      ⟨rfl, p83, p6581, p129343661⟩, by decide⟩

set_option maxHeartbeats 2400000 in
private theorem rows144 (n : ℕ) (hl : 144 ≤ n) (hh : n ≤ 159) (hn : unlisted n) :
    pair n := by
  interval_cases n
  · exact ⟨(3,12,6,10), (6,3,10,12), ⟨rfl, p139, p13291, p178897291⟩,
      ⟨rfl, p149, p17393, p301109153⟩, by decide⟩
  · exact ⟨(8,9,5,11), (15,1,1,8), ⟨rfl, p137, p12641, p153246881⟩,
      ⟨rfl, p79, p6967, p185539447⟩, by decide⟩
  · exact ⟨(14,6,6,5), (6,6,11,10), ⟨rfl, p97, p5347, p108199867⟩,
      ⟨rfl, p149, p14519, p168555599⟩, by decide⟩
  · exact ⟨(11,2,13,1), (3,6,9,13), ⟨rfl, p89, p12347, p333230147⟩,
      ⟨rfl, p157, p19699, p463996459⟩, by decide⟩
  · exact ⟨(14,6,4,7), (14,9,2,4), ⟨rfl, p101, p6113, p112100033⟩,
      ⟨rfl, p79, p5419, p119877739⟩, by decide⟩
  · exact ⟨(11,4,9,9), (13,7,9,0), ⟨rfl, p131, p10271, p76931951⟩,
      ⟨rfl, p79, p6871, p89133991⟩, by decide⟩
  · exact ⟨(14,1,2,10), (8,13,8,2), ⟨rfl, p97, p9787, p175414147⟩,
      ⟨rfl, p101, p9719, p200829359⟩, by decide⟩
  · exact ⟨(9,10,11,1), (1,11,9,10), ⟨rfl, p101, p10391, p132218831⟩,
      ⟨rfl, p149, p14639, p152376359⟩, by decide⟩
  · exact ⟨(13,6,8,6), (14,3,6,8), ⟨rfl, p113, p6917, p76033637⟩,
      ⟨rfl, p109, p7489, p121499809⟩, by decide⟩
  · exact ⟨(13,7,8,5), (16,1,7,1), ⟨rfl, p109, p6661, p76251781⟩,
      ⟨rfl, p61, p5821, p272553181⟩, by decide⟩
  · exact ⟨(16,6,1,4), (10,14,2,3), ⟨rfl, p67, p5197, p269389957⟩,
      ⟨rfl, p83, p9461, p326256461⟩, by decide⟩
  · exact ⟨(13,9,5,6), (11,9,10,3), ⟨rfl, p107, p6521, p79447601⟩,
      ⟨rfl, p109, p8707, p83851387⟩, by decide⟩
  · exact ⟨(11,8,8,8), (10,7,10,8), ⟨rfl, p131, p9011, p50944451⟩,
      ⟨rfl, p137, p10613, p77150693⟩, by decide⟩
  · exact ⟨(3,4,13,11), (7,1,3,16), ⟨rfl, p157, p20521, p450204121⟩,
      ⟨rfl, p137, p29153, p1879882673⟩, by decide⟩
  · exact ⟨(12,10,3,8), (12,3,8,10), ⟨rfl, p113, p8447, p80522807⟩,
      ⟨rfl, p131, p11369, p116324129⟩, by decide⟩
  · exact ⟨(13,10,1,7), (15,3,2,9), ⟨rfl, p97, p7603, p98513323⟩,
      ⟨rfl, p97, p8599, p204347359⟩, by decide⟩

set_option maxHeartbeats 2400000 in
private theorem rows160 (n : ℕ) (hl : 160 ≤ n) (hh : n ≤ 175) (hn : unlisted n) :
    pair n := by
  interval_cases n
  · exact ⟨(10,6,11,8), (11,0,10,10), ⟨rfl, p139, p11887, p122955727⟩,
      ⟨rfl, p131, p13331, p139487171⟩, by decide⟩
  · exact ⟨(11,11,0,9), (9,7,12,7), ⟨rfl, p107, p10427, p111429467⟩,
      ⟨rfl, p139, p12799, p192177439⟩, by decide⟩
  · exact ⟨(14,7,8,4), (8,12,9,6), ⟨rfl, p103, p6781, p118484581⟩,
      ⟨rfl, p131, p10853, p135466973⟩, by decide⟩
  · exact ⟨(9,11,10,5), (9,11,5,10), ⟨rfl, p127, p10597, p113791357⟩,
      ⟨rfl, p137, p12347, p133635107⟩, by decide⟩
  · exact ⟨(12,10,9,2), (11,12,0,8), ⟨rfl, p101, p8429, p89747549⟩,
      ⟨rfl, p103, p10099, p141662659⟩, by decide⟩
  · exact ⟨(9,9,13,0), (12,3,13,3), ⟨rfl, p101, p13901, p332874461⟩,
      ⟨rfl, p107, p12983, p349596263⟩, by decide⟩
  · exact ⟨(14,11,4,0), (10,13,8,0), ⟨rfl, p67, p7057, p163956937⟩,
      ⟨rfl, p89, p10151, p208731311⟩, by decide⟩
  · exact ⟨(15,5,7,6), (15,10,1,3), ⟨rfl, p107, p6977, p177171017⟩,
      ⟨rfl, p71, p6569, p200874689⟩, by decide⟩
  · exact ⟨(16,0,9,0), (10,8,13,2), ⟨rfl, p61, p7741, p292350301⟩,
      ⟨rfl, p113, p13577, p330034937⟩, by decide⟩
  · exact ⟨(4,9,11,11), (0,13,7,11), ⟨rfl, p163, p18223, p248211343⟩,
      ⟨rfl, p151, p17623, p328773463⟩, by decide⟩
  · exact ⟨(14,6,10,3), (15,4,8,6), ⟨rfl, p103, p8581, p156268621⟩,
      ⟨rfl, p109, p7639, p183353839⟩, by decide⟩
  · exact (hn (by decide +kernel)).elim
  · exact ⟨(15,10,2,4), (10,10,12,1), ⟨rfl, p83, p6863, p200974703⟩,
      ⟨rfl, p107, p12647, p219159047⟩, by decide⟩
  · exact ⟨(15,4,9,5), (11,1,12,9), ⟨rfl, p107, p8087, p195370247⟩,
      ⟨rfl, p137, p15077, p232126997⟩, by decide⟩
  · exact ⟨(14,9,6,6), (8,10,11,8), ⟨rfl, p113, p7523, p123121643⟩,
      ⟨rfl, p149, p13751, p144213071⟩, by decide⟩
  · exact ⟨(13,9,10,1), (15,1,5,10), ⟨rfl, p97, p9391, p127097431⟩,
      ⟨rfl, p113, p11003, p241250003⟩, by decide⟩

set_option maxHeartbeats 2400000 in
private theorem rows176 (n : ℕ) (hl : 176 ≤ n) (hh : n ≤ 191) (hn : unlisted n) :
    pair n := by
  interval_cases n
  · exact ⟨(12,10,3,10), (16,4,9,0), ⟨rfl, p127, p11863, p135842743⟩,
      ⟨rfl, p73, p7933, p292399453⟩, by decide⟩
  · exact ⟨(12,9,7,9), (11,8,11,7), ⟨rfl, p137, p10733, p87779213⟩,
      ⟨rfl, p139, p11923, p128979283⟩, by decide⟩
  · exact ⟨(14,6,11,2), (16,10,0,1), ⟨rfl, p101, p10103, p203690063⟩,
      ⟨rfl, p53, p7103, p298435463⟩, by decide⟩
  · exact ⟨(10,13,3,9), (15,2,11,3), ⟨rfl, p127, p12829, p231737269⟩,
      ⟨rfl, p97, p10243, p268310923⟩, by decide⟩
  · exact ⟨(15,0,10,6), (10,6,12,9), ⟨rfl, p107, p9887, p222818927⟩,
      ⟨rfl, p151, p15391, p223479631⟩, by decide⟩
  · exact ⟨(13,12,1,7), (5,12,5,13), ⟨rfl, p103, p9787, p176008747⟩,
      ⟨rfl, p157, p21313, p547203793⟩, by decide⟩
  · exact ⟨(12,0,11,10), (12,13,4,6), ⟨rfl, p137, p15383, p203267663⟩,
      ⟨rfl, p113, p10151, p226118831⟩, by decide⟩
  · exact ⟨(13,6,9,9), (15,9,6,5), ⟨rfl, p139, p11593, p120983953⟩,
      ⟨rfl, p107, p7517, p187154837⟩, by decide⟩
  · exact ⟨(13,10,0,10), (10,6,13,8), ⟨rfl, p113, p12197, p162748517⟩,
      ⟨rfl, p149, p16217, p339262457⟩, by decide⟩
  · exact ⟨(12,13,7,3), (15,3,11,4), ⟨rfl, p107, p10223, p228210383⟩,
      ⟨rfl, p107, p10559, p268416479⟩, by decide⟩
  · exact ⟨(12,6,12,7), (15,12,2,0), ⟨rfl, p139, p13417, p221595457⟩,
      ⟨rfl, p61, p8599, p278355439⟩, by decide⟩
  · exact ⟨(14,11,7,3), (6,13,7,11), ⟨rfl, p103, p8641, p168008041⟩,
      ⟨rfl, p157, p17839, p329053399⟩, by decide⟩
  · exact ⟨(13,8,12,0), (16,6,2,9), ⟨rfl, p97, p12373, p248199013⟩,
      ⟨rfl, p107, p9887, p302756687⟩, by decide⟩
  · exact ⟨(16,11,1,1), (17,0,9,3), ⟨rfl, p61, p8101, p326896981⟩,
      ⟨rfl, p83, p8747, p434268827⟩, by decide⟩
  · exact ⟨(14,12,5,4), (9,14,2,10), ⟨rfl, p103, p9001, p213414241⟩,
      ⟨rfl, p131, p16001, p391024121⟩, by decide⟩
  · exact (hn (by decide +kernel)).elim

private theorem all_pairs (n : ℕ) (h : n ≤ 191) (hn : unlisted n) : pair n := by
  by_cases h0 : n ≤ 15
  · exact rows0 n (by omega) h0 hn
  by_cases h16 : n ≤ 31
  · exact rows16 n (by omega) h16 hn
  by_cases h32 : n ≤ 47
  · exact rows32 n (by omega) h32 hn
  by_cases h48 : n ≤ 63
  · exact rows48 n (by omega) h48 hn
  by_cases h64 : n ≤ 79
  · exact rows64 n (by omega) h64 hn
  by_cases h80 : n ≤ 95
  · exact rows80 n (by omega) h80 hn
  by_cases h96 : n ≤ 111
  · exact rows96 n (by omega) h96 hn
  by_cases h112 : n ≤ 127
  · exact rows112 n (by omega) h112 hn
  by_cases h128 : n ≤ 143
  · exact rows128 n (by omega) h128 hn
  by_cases h144 : n ≤ 159
  · exact rows144 n (by omega) h144 hn
  by_cases h160 : n ≤ 175
  · exact rows160 n (by omega) h160 hn
  exact rows176 n (by omega) h hn

end SunPairs

theorem OMA.solution : OMA.R_oeis_a291455_c2_R1.H1 := by
  intro n h hn
  exact (OMA.R_oeis_a291455_c2_R1.two_completions n).mpr (SunPairs.all_pairs n h hn)
