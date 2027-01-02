import OMAReductions.R_oeis_a238940_R1_H4_R1

/-!
# Two decimal digits per step

After division by the known power of four, the last 2i decimal
digits give a state modulo 25^i. Every pair of nonzero digits adds
a transition, constrained modulo four by the preceding state. Thus
at most 23 children per state survive among the 25 lifts. The
remaining question is whether the exponential orbit escapes these
sparse sets before its full decimal length.
-/

namespace OMA.R_oeis_a238940_R1_H4_R1_H1_R1

def H1 : Prop := ∀ k i : ℕ, i < k → 10*100^i ≤ 4^k →
  0 ∉ Nat.digits 10 (4^k) →
  ∃ b : ℕ, 10 ≤ b ∧ b < 100 ∧ b % 10 ≠ 0 ∧
    4 * (4^(k-(i+1)) % 25^(i+1)) = 4^(k-i) % 25^i + b * 25^i

def H2 : Prop := ∀ z : ℕ, ((Finset.range 100).filter
  (fun b => 10 ≤ b ∧ b % 10 ≠ 0 ∧ (z%4+b)%4 = 0)).card ≤ 23

def H3 : Prop := ∀ T : ℕ → Finset ℕ, T 0 = {0} →
  (∀ i, T (i+1) = (T i).biUnion (fun z =>
    ((Finset.range 100).filter (fun b => 10 ≤ b ∧ b % 10 ≠ 0 ∧ (z%4+b)%4 = 0)).image
      (fun b => (z+b*25^i)/4))) →
  (∀ i, (T i).card ≤ 23^i) →
  ∀ k : ℕ, 43 < k → k % 2500 ∈ ([379,879,1379,1879,2379,380,880,1380,1880,2380,882,1382,1882,2382,383,883,1383,1883,2383,384,884,1384,1884,2384,385,885,1385,1885,2385,386,886,1386,2386,887,1387,1887,2387,388,888,1388,1888,2388,389,889,1389,1889,390,890,1390,1890,2390,893,1393,1893,2393,395,895,1395,1895,2395,896,1396,1896,2396,397,897,1397,1897,2397,398,1398,1898,2398,399,1399,1899,2399,400,900,1400,1900,2400,904,1404,1904,2404,407,907,1907,2407,408,908,1408,1908,2408,409,909,1409,1909,2409,410,910,1410,1910,2410,412,912,1412,1912,414,1414,1914,2414,415,915,1415,1915,2415,416,916,1416,1916,2416,417,917,1417,2417,418,918,1418,2418,419,919,1419,1919,2419,420,920,1420,1920,2420,422,922,1422,1922,2422,423,923,1923,2423,424,924,1424,1924,2424,425,925,1425,1925,2425,426,926,1426,1926,2426,427,927,1427,1927,2427,428,928,1428,1928,2428,929,1429,1929,2429,430,930,1430,1930,2430,432,932,1432,1932,2432,433,933,1433,1933,2433,434,934,1434,1934,2434,435,935,1435,1935,2435,436,1436,1936] : List ℕ) →
  ∃ i ≤ k, 10*100^(i-1) ≤ 4^k ∧ 4^(k-i) % 25^i ∉ T i

theorem main : H1 → H2 → H3 → OMA.R_oeis_a238940_R1_H4_R1.H1 := by
  intro h₁ h₂ h₃ k hk hmem
  by_contra hz
  let B := fun (z : ℕ) =>
    (Finset.range 100).filter (fun b => 10 ≤ b ∧ b % 10 ≠ 0 ∧ (z%4+b)%4 = 0)
  let T : ℕ → Finset ℕ := Nat.rec {0} (fun i t =>
    t.biUnion fun z => (B z).image (fun b => (z+b*25^i)/4))
  have step (i : ℕ) : T (i+1) =
      (T i).biUnion (fun z => (B z).image (fun b => (z+b*25^i)/4)) := rfl
  have size (i : ℕ) : (T i).card ≤ 23^i := by
    induction i with
    | zero => change ({0} : Finset ℕ).card ≤ 23^0; simp
    | succ i ih =>
      rw [step,pow_succ]
      apply Finset.card_biUnion_le.trans
      calc
        _ ≤ ∑ _z ∈ T i, 23 := Finset.sum_le_sum fun z _ => Finset.card_image_le.trans (h₂ z)
        _ = (T i).card * 23 := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ ih
  obtain ⟨i,hik,hi,hex⟩ := h₃ T rfl step size k hk hmem
  apply hex
  clear hex
  induction i with
  | zero => change 4^(k-0) % 25^0 ∈ ({0} : Finset ℕ); simp [Nat.mod_one]
  | succ i ih =>
    rw [Nat.add_sub_cancel] at hi
    have ht := ih (by omega) ((Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right
      (by decide : 0 < 100) (Nat.sub_le i 1))).trans hi)
    obtain ⟨b,hb,hb',hu,he⟩ := h₁ k i hik hi hz
    have hm : (4^(k-i)%25^i%4+b)%4 = 0 := by
      have hp : 25^i ≡ 1 [MOD 4] := by
        simpa using (show 25 ≡ 1 [MOD 4] by decide).pow i
      have hq := (hp.mul_left b).add_left (4^(k-i)%25^i)
      rw [← he,mul_one] at hq
      unfold Nat.ModEq at hq
      omega
    rw [step]
    refine Finset.mem_biUnion.mpr ⟨_,ht,Finset.mem_image.mpr ⟨b,?_,?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb',hb,hu,hm⟩
    · rw [← he,Nat.mul_div_cancel_left _ (by decide)]
end OMA.R_oeis_a238940_R1_H4_R1_H1_R1
