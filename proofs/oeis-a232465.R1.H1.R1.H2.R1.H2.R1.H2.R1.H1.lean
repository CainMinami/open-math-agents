import OMAReductions.R_oeis_a232465_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Parts of this file are adapted from the merged proof of oeis-a232465.R1.H1.R1.H2.R1.H2.R1.H1
-- by @qwe75983: https://github.com/lefttosolve2/open-math-agents/pull/411782

-- Adapted from the proof of oeis-a232465.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @qwe75983 with OpenAI Codex
-- Source: Sun's A232465 as formalized by @sntntHb. Prime rank scan adapted from our A233150 proof (#411389).

namespace OMA.P_oeis_a232465_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1
open OMA.S_oeis_a232465

/-!
For each n in 1205..2408 we exhibit an index k between 1 and 36, so the prime
table is needed only for indices below 36 and from 1198 on. The whole range up
to the 2408th prime is certified by a primality scan against a fixed literal
for 210! (the tested numbers are below 44100 = 210^2).
-/

private def F : ℕ := 105823620292236563784274284243348353057589905787169019562352737522144487532400210147849369011714673954768265316577892528273760626189481169051055226066650741189573897273684791411180134039439160066561895838501000817711682625725670477616267598661259194975646029749546282594356217374097544153589482020891750774735012558313460846824864172030239122128896000000000000000000000000000000000000000000000000000

private lemma F_eq : F = Nat.factorial 210 := by decide +kernel

private def test (p : ℕ) : Bool :=
  if p ≤ 210 then decide p.Prime
  else if p % 2 = 0 then false else p.gcd F == 1

private lemma test_iff {p : ℕ} (hp : p < 44100) : test p = true ↔ p.Prime := by
  unfold test
  by_cases h1 : p ≤ 210
  · rw [if_pos h1]
    exact decide_eq_true_iff
  · rw [if_neg h1]
    by_cases h2 : p % 2 = 0
    · rw [if_pos h2]
      simp only [Bool.false_eq_true, false_iff]
      intro hpr
      rcases Nat.Prime.eq_two_or_odd hpr with h2' | hodd
      · omega
      · omega
    · rw [if_neg h2]
      rw [beq_iff_eq]
      constructor
      · intro hc
        by_contra hn
        have hpos : 0 < p := by omega
        have hs := Nat.minFac_sq_le_self hpos hn
        have hprime : Nat.Prime p.minFac := Nat.minFac_prime (by omega : p ≠ 1)
        have hl : p.minFac ≤ 210 := by nlinarith
        have hdF : p.minFac ∣ F := by
          rw [F_eq]
          exact Nat.dvd_factorial (Nat.minFac_pos p) hl
        have hd := Nat.dvd_gcd (Nat.minFac_dvd p) hdF
        rw [hc] at hd
        exact hprime.ne_one (Nat.eq_one_of_dvd_one hd)
      · intro hpr
        exact hpr.coprime_iff_not_dvd.mpr
          (fun hd => absurd (hpr.dvd_factorial.mp (by rwa [F_eq] at hd)) (by omega))

private def tab (i : ℕ) : ℕ :=
  if i < 36 then (0x97958b89837f716d6b67656159534f4947433d3b352f2b29251f1d1713110d0b07050302 >>> (8*i)) % 256
  else (9630 * i - 1953000) / 1000 + ((0xfffbe2dedcdfe5e8eaf0f7e3e7dee4ecf1dde0e2d6cbcfcfc6ced3d5d5d8dcdee1e7dfdadedbcfd3dac8cacfd7dce4e4dbe3dbe0dedfdfe1d8dee6e5e7ebe4e6c7cfc7c0c8c6c9cfd6dcdad7dfdfdad8cfc3cbc8c2c0c3afadb4b8b7b5b3baacb2b9a1a8a89ea3a5a9aea4a3abb1b4b8babdc3b3b2aaaba9a3aaa8a0979ba09e9ca3a9a5a8acb2b5b9b6aeb0adb3abaeb6b5b1b7bebcc0bfc7c4c2c2c3c7bbc2b6babbbbc2b6bab7b9b3aeb4b7bfbdbababcbbc3c2c6bc91959994989c999d9ca4a49599979a9ea1a9adb0b0b4b5bbc2c8d0d5d1cfd4d8e0e3c5c0c0c2bfb9bdbebebbbfbdc0c8cebfc7bfc2bcc3bba3a6aeb2b7afaaaea6abada1a4a09d8b9398a09e89897f64686d716d66686c69676a6868656767584e3f434934323a333b413c3c392f35383a4043474240463d3f45403e3b353d4246444b4341464e454b4f525654555552484c4b53595c645859575058585f656d5a4c53575d605e665d5d6068686f7371706866636b6a605a616559565e5d5f595c4e5653535a464c47474f48505459514e444441454d5054575d555856545b55565c64696d656666686b6f746c70775f57584c5359575e625c5d514d505051554f404448494f565a5a515559605a4f53575c60585f5d61666855535b5e5c4e3f4542464433393d443c393f434a444c49474d383c3f41453c3c2c2f33382a323733373a40432f2d3038363539352c1a1d191f161e2225171c242a09110f080a0e1117121820252d33241417170f16140803090c101411191d221a000305080c101511151816151d232a300e13151a1e1c2329312e2e2c2f272e2c2c2d2d29221e23191d2020222725201e1e1f2329262e2e252d2c303435353d3c40474b51484a4e4d45494c484543434a4e4e494d4c4e525755574a464b373330343a3b3b3f2e32373939403a3c393f42443e393f4146484b4f53585c5e6167635c58555b575a60686b59604e565b5f676a6e736f6964645c59616164666b6d7376747c73676a666c736b6b68545c5f534e4e444945494e52372d333a3a363931362e36353d292e1a222123262c342b31393e3a3131392c2e2e2f272c34382b2f37363e3c41494e525a594f494c4e514b4f4a4a463f3b3a36343335393c4040353b3e3c443d39272e32373339363a2c2d2d2f2c2c331f25282c2e33353a303431353b3e2a25292d32242c313931363a3d3f4340383e45494e5054593f3d3a3e45434344443c3f3b41383a393d3f3634383b3f443c40474745484c4d474b4e56545357595c6065676b6468646967686e706f6d757a6a706b6f62606267696d6c74737b797274785f676c6e7263676d74787e6f776a6e767b6b71666a69717174727a7d8186828689897f84767a81878a8c909391959aa28987858c868e8d8f948a7c797f757a7e806d75686a64676b737674796f757874726f73736e686f63656a6e6c696b6e6c7275777d6c665b616968707067656d72686b716f76767e7d73646468696d6768686f5d615e666a63676f72767579636264645b575a6064616961665c61656966686e696d7176786b6d5b625c5a615f5e5a60676d6368705e5f53504c50555d5d5e5e65635d646a6c6f73786e6c636167686c7273737a7e7273797d848281898d8088767d6568606261696d666a666b69666e726f7379767a7b797f8280887f83888c8a >>> (8*(i - 1198))) % 256)

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, d => c == d
  | t+1, p, c, d =>
    if test p then (decide (36 ≤ c ∧ c < 1198) || tab c == p) && scan t (p+1) (c+1) d
    else scan t (p+1) c d

private def ranked (p c : ℕ) : Prop :=
  Nat.count Nat.Prime p = c ∧ ∀ i, (i < 36 ∨ 1198 ≤ i) → i < c → tab i = Nat.nth Nat.Prime i

private lemma advance (t p c d : ℕ) (lim : p+t ≤ 44100) (ok : ranked p c)
    (h : scan t p c d = true) : ranked (p+t) d := by
  induction t generalizing p c with
  | zero =>
    simp only [scan, beq_iff_eq] at h
    exact h ▸ ok
  | succ t ih =>
    rw [scan] at h
    rw [show p + (t+1) = p+1+t by omega]
    split at h
    next ht =>
      have hp := (test_iff (by omega : p < 44100)).mp ht
      obtain ⟨hb, hr⟩ := Bool.and_eq_true_iff.mp h
      apply ih (p+1) (c+1) (by omega) _ hr
      refine ⟨by rw [Nat.count_succ, ok.1, if_pos hp], ?_⟩
      intro i lo hi
      by_cases hlt : i < c
      · exact ok.2 i lo hlt
      have he : i = c := by omega
      have hn : Nat.nth Nat.Prime c = p := by simpa only [ok.1] using Nat.nth_count hp
      rw [he, hn]
      simpa [show ¬ (36 ≤ c ∧ c < 1198) by omega] using hb
    next ht =>
      have hp := mt (test_iff (by omega : p < 44100)).mpr ht
      apply ih (p+1) c (by omega) _ h
      exact ⟨by rw [Nat.count_succ, ok.1, if_neg hp, Nat.add_zero], ok.2⟩

private theorem rank_ok (i : ℕ) (lo : (i < 36 ∨ 1198 ≤ i)) (hi : i < 2408) :
    tab i = Nat.nth Nat.Prime i := by
  have h0 : ranked 0 0 := ⟨rfl, by intros; omega⟩
  have h1 := advance 500 0 0 95 (by decide) h0 (by decide +kernel)
  have h2 := advance 500 500 95 168 (by decide) h1 (by decide +kernel)
  have h3 := advance 500 1000 168 239 (by decide) h2 (by decide +kernel)
  have h4 := advance 500 1500 239 303 (by decide) h3 (by decide +kernel)
  have h5 := advance 500 2000 303 367 (by decide) h4 (by decide +kernel)
  have h6 := advance 500 2500 367 430 (by decide) h5 (by decide +kernel)
  have h7 := advance 500 3000 430 489 (by decide) h6 (by decide +kernel)
  have h8 := advance 500 3500 489 550 (by decide) h7 (by decide +kernel)
  have h9 := advance 500 4000 550 610 (by decide) h8 (by decide +kernel)
  have h10 := advance 500 4500 610 669 (by decide) h9 (by decide +kernel)
  have h11 := advance 500 5000 669 725 (by decide) h10 (by decide +kernel)
  have h12 := advance 500 5500 725 783 (by decide) h11 (by decide +kernel)
  have h13 := advance 500 6000 783 842 (by decide) h12 (by decide +kernel)
  have h14 := advance 500 6500 842 900 (by decide) h13 (by decide +kernel)
  have h15 := advance 500 7000 900 950 (by decide) h14 (by decide +kernel)
  have h16 := advance 500 7500 950 1007 (by decide) h15 (by decide +kernel)
  have h17 := advance 500 8000 1007 1059 (by decide) h16 (by decide +kernel)
  have h18 := advance 500 8500 1059 1117 (by decide) h17 (by decide +kernel)
  have h19 := advance 500 9000 1117 1177 (by decide) h18 (by decide +kernel)
  have h20 := advance 500 9500 1177 1229 (by decide) h19 (by decide +kernel)
  have h21 := advance 500 10000 1229 1284 (by decide) h20 (by decide +kernel)
  have h22 := advance 500 10500 1284 1335 (by decide) h21 (by decide +kernel)
  have h23 := advance 500 11000 1335 1387 (by decide) h22 (by decide +kernel)
  have h24 := advance 500 11500 1387 1438 (by decide) h23 (by decide +kernel)
  have h25 := advance 500 12000 1438 1492 (by decide) h24 (by decide +kernel)
  have h26 := advance 500 12500 1492 1547 (by decide) h25 (by decide +kernel)
  have h27 := advance 500 13000 1547 1600 (by decide) h26 (by decide +kernel)
  have h28 := advance 500 13500 1600 1652 (by decide) h27 (by decide +kernel)
  have h29 := advance 500 14000 1652 1698 (by decide) h28 (by decide +kernel)
  have h30 := advance 500 14500 1698 1754 (by decide) h29 (by decide +kernel)
  have h31 := advance 500 15000 1754 1810 (by decide) h30 (by decide +kernel)
  have h32 := advance 500 15500 1810 1862 (by decide) h31 (by decide +kernel)
  have h33 := advance 500 16000 1862 1912 (by decide) h32 (by decide +kernel)
  have h34 := advance 500 16500 1912 1960 (by decide) h33 (by decide +kernel)
  have h35 := advance 500 17000 1960 2014 (by decide) h34 (by decide +kernel)
  have h36 := advance 500 17500 2014 2064 (by decide) h35 (by decide +kernel)
  have h37 := advance 500 18000 2064 2118 (by decide) h36 (by decide +kernel)
  have h38 := advance 500 18500 2118 2158 (by decide) h37 (by decide +kernel)
  have h39 := advance 500 19000 2158 2212 (by decide) h38 (by decide +kernel)
  have h40 := advance 500 19500 2212 2262 (by decide) h39 (by decide +kernel)
  have h41 := advance 500 20000 2262 2313 (by decide) h40 (by decide +kernel)
  have h42 := advance 500 20500 2313 2360 (by decide) h41 (by decide +kernel)
  have h43 := advance 487 21000 2360 2408 (by decide) h42 (by decide +kernel)
  exact h43.2 i lo (by omega)

private def good (n k : ℕ) : Bool :=
  let q := tab (k-1) + tab (n-k-1) - 1
  decide (1 ≤ k ∧ k ≤ 36 ∧ 1198 ≤ n-k-1 ∧ q < 44100) && test q

private def batch : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | t+1, n, b => good n (b%256) && batch t (n+1) (b/256)

private lemma batch_ok (t a b : ℕ) (h : batch t a b = true)
    (n : ℕ) (lo : a ≤ n) (hi : n < a+t) : ∃ k, good n k = true := by
  induction t generalizing a b with
  | zero => omega
  | succ t ih =>
    rw [batch] at h
    obtain ⟨hv, hr⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : n = a
    · subst n
      exact ⟨_, hv⟩
    · exact ih (a+1) _ hr (by omega) (by omega)

-- One byte gives k for n = 1205; each subsequent byte advances n by one.
private theorem checked : batch 1204 1205 0x70405030a08030e020b140304020413070e0409080604020604041604080306041211040b0602080304020b0207060203050b0b0706030702040810070d08020a090207030402060506020a0b060806020b0408070b04021b0e0b0e020306020802120304090308060402040c040a030b060d08060c0902070406030d160402040405030409060c0b08030405080206030b0206060902091c040d0809020508120602080c0d0b05030608021305060514020d06040406040412040605080204060404040604020b040b0b0304020402080503120402050614081b04050806040e040804020708020c0b0a0204060402030904060a031b040b0e081204020d020b110704050308160604090604050b210512110b0c0406030a08090204020e08080503070503040b1008030d06031109080604020d0608020b0307020304040f050e070904090604020a06020b06050c0204020a02060402030a07050204050f02040206060d060509020c19040206051a020904061105020a0e02030a09080204020308050b0d0406040204120304070e0b0602070304020e05090604040b03040a0d0208070604020b04020b070904070e040c06040408060304020604040c090204040503060824020f03080a06040207060e030415080503060b0205031206021a020c0304041204050b06040408030b04020404050309180407050204150808040c0a030604020b0a0304020b0c020604040b031503040204021b041206080b02070503040408060402030b04060404040803040405161204020402060305030809040205020904060805020508120b090a03040406060e0312050a070408030508020506020405060508020604020310040c060404060805070b04020b0415070412030c0d0b080308080407030a04080408030b0906021905030b11060603080304040405030b040f03060c0c0a030406030402110b02040206040212030b05060806050b0206060305030e0d080204091b0305020b100f040205141511030405030d0706030902040e0b030510020b0203050a02041003080203040205080808020a091906030402040506020a02030402050c0209040b041904050e0b0905060c050806040404081905030e0d0b0208060402030b03040905061f050c0a07020304060603080304070405030b0604040a031204020702030406040b0b0603040203040603090a0408050205080804080b03050b0406080604040408030405130204040b060404070502040604040703040a04060903060b030d160804021303040a06060703040605060212020b040806040204080406030402030d0b0215040207030406050602080604020f030404140e1103040604020604040e040e0306021308060206020a030f0a080305031209070c020604040604020b03050306070b040e0b0b080602050308090604080503070d030a07060306020602120904020409030506020b02051c0408040e05080b0602070b0402040604020804050b050a0907040503120c0a0203050304060b0b0304040b03080712060a020805020b0a0304020c030c020b090a0406030e02060e0b02060402040406030608060803040803100e04020905030805020e04020e080208020805071204020406060308060402040c0304080b05030a09070205 = true := by decide +kernel

theorem witnesses (n : ℕ) (lo : 1204 < n) (hi : n ≤ 2408) :
    ∃ k : ℕ, 0 < k ∧ 2*k ≤ n ∧ (prime k + prime (n-k) - 1).Prime := by
  obtain ⟨k, ok⟩ := batch_ok 1204 1205 _ checked n lo (by omega)
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hk, hu, hb, hq⟩, ht⟩ := ok
  refine ⟨k, hk, by omega, ?_⟩
  unfold prime
  rw [← rank_ok (k-1) (by omega) (by omega), ← rank_ok (n-k-1) (.inr hb) (by omega)]
  exact (test_iff hq).mp ht

end OMA.P_oeis_a232465_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a232465_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi none
  exact (none (OMA.P_oeis_a232465_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.witnesses n lo hi)).elim
