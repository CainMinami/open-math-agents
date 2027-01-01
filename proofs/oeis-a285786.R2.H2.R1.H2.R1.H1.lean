import OMAReductions.R_oeis_a285786_R2_H2_R1_H2_R1

namespace OMA.PrimeOffsets

-- Seven bits per entry encode the offset from the strict lower endpoint.
def candidate (i : ℕ) :=
  2 * (550+i)^2 + (((0x281062408b1e5cd830a54587122cc853644d83323d3850624f833a04a8f022459d122459506753852e0c581120c28506644970a54a8b066c3890a34283223c1851244683220448f022c1870a9c08b12141953a6c4990a0c5970a1c18902245811e5c289062ca853a0cd812a14889122ca8b160ce93362c0b3120459d0a74b85060c0830a147913a2508d160c5971e0448b3a2428d12142853665485166d68112443950a644830e3cea5062459d3a04d8f02b449d0a2cc830a2c18f0254a8d16bc285067c18926247871e0cb892a041830a247851e24389125c4a1020c4873a24583164c48902a4181067498b1e2c5912e442853a540953a1cb85022448b1e2e08b122c18b0a5c78106145851e0578932144810614083121d39d3e2c58512148911e0428902442810a2c08346054a31a3ce81365518b162c18f322448b0a44095062ce8932a4e9136145836674285163c899160cc891264b890274a85226c0832a65d8b020c487122468906142950e2428d2a749954e2c4910a2428106542892a747850244b9d120c2830a053891a7448b12743891e04189025c78d122c68b2a1c489022c58b064468b1614583260c2812e14b85121ce8f022419106142a71204185027418b120c28b4e141891a0c2810a2498f06042970e44581123c0890634589 : ℕ) >>> (7*i)) % 128)

def valid (i : ℕ) : Bool :=
  let p := candidate i
  2*(550+i)^2 < p && p ≤ 2*(551+i)^2 && Nat.gcd p (Nat.factorial 1556) == 1

set_option maxRecDepth 4096 in
lemma table : (List.range 550).all valid = true := by decide +kernel

lemma prime {p : ℕ} (h : 1 < p) (hu : p < 1556^2)
    (hg : Nat.gcd p (Nat.factorial 1556) = 1) : p.Prime := by
  by_contra hn
  have hp := Nat.minFac_prime (by omega : p ≠ 1)
  have he := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hl : p.minFac ≤ 1556 := by nlinarith
  have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (hp.dvd_factorial.mpr hl)
  rw [hg] at hd
  exact hp.not_dvd_one hd

lemma interval (n : ℕ) (hl : 550 < n) (hu : n ≤ 1100) :
    ∃ p : ℕ, p.Prime ∧ 2*(n-1)^2 < p ∧ p ∣ Nat.choose (2*n^2) (n^2) := by
  have h := List.all_eq_true.mp table (n-551) (List.mem_range.mpr (by omega))
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    show 550+(n-551)=n-1 by omega, show 551+(n-551)=n by omega] at h
  obtain ⟨⟨ha,hb⟩,hc⟩ := h
  let p := candidate (n-551)
  have big : n^2 < p := by
    have h1 : n = (n-1)+1 := by omega
    have h2 : 550 ≤ n-1 := by omega
    refine lt_of_le_of_lt ?_ ha
    conv_lhs => rw [h1]
    nlinarith
  have hp : p.Prime := prime (by nlinarith) (by
    change candidate (n-551) < _
    nlinarith [Nat.pow_le_pow_left hu 2]) hc
  refine ⟨p,hp,ha,?_⟩
  rw [two_mul]
  exact hp.dvd_choose_add big big (by rw [← two_mul]; exact hb)

end OMA.PrimeOffsets

theorem OMA.solution : OMA.R_oeis_a285786_R2_H2_R1_H2_R1.H1 := by
  intro n hl hu _ _ _
  exact OMA.PrimeOffsets.interval n hl hu
