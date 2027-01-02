import OMAReductions.R_oeis_a240945_R1_H2_R1

/-!
# One forbidden decimal digit of the exponent at each stage

Starting at the fifth decimal place, increasing the exponent by
2500 times a power of ten adds one or minus one to the next digit.
The sign depends on parity. Each prefix of the exponent therefore
determines a single forbidden next digit. The remaining step asks
whether the successive digits of the exponent hit this forbidden
choice before the power runs out of decimal places.
-/

namespace OMA.R_oeis_a240945_R1_H2_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, ∃ u : ℕ,
  9^(2500*10^n) = 1 + 10^(n+5) * (1 + 10*u)

def H2 : Prop := ∀ (n r q u : ℕ),
  let m := 10^(n+5)
  let x := 9^r
  let b := x / m % 10
  x * (1 + m * (1+10*u))^q / m % 10 = 0 ↔
  q % 10 = if Even r then (10-b)%10 else b

def H3 : Prop := ∀ k : ℕ, 34 < k → k % 2500 ∈ ([128,628,1128,1628,2128,129,629,1129,1629,2129,132,632,1132,1632,2132,133,633,1133,1633,2133,134,634,1134,1634,2134,135,635,1635,2135,136,636,1136,1636,2136,137,637,1137,1637,638,1138,1638,2138,139,639,1139,1639,2139,142,642,1642,2142,143,1143,1643,2143,144,644,1144,2144,145,645,1145,1645,2145,147,647,1147,1647,2147,149,649,1149,2149,153,653,1153,1653,2153,154,654,1154,1654,2154,156,656,1156,1656,2156,157,657,1157,1657,2157,158,658,1158,1658,2158,159,659,1159,1659,2159,162,1162,1662,2162,163,663,1663,2163,165,1165,1665,2165,166,666,1166,1666,2166,168,1168,1668,2168,172,672,1172,1672,2172,673,1173,1673,2173,174,1174,1674,2174,675,1175,1675,2175,176,676,1176,1676,2176,177,677,1677,2177,178,678,1178,1678,2178,179,679,1179,1679,2179,182,682,1182,1682,2182,183,683,1183,1683,2183,184,684,1184,1684,2184,185,685,1185,1685,2185,186,686,1186,1686,2186] : List ℕ) →
  ∃ n : ℕ, 10^(n+6) ≤ 9^k ∧
    let p := 2500*10^n
    let r := k % p
    let b := 9^r / 10^(n+5) % 10
    k / p % 10 = if Even r then (10-b)%10 else b

theorem main : H1 → H2 → H3 → OMA.R_oeis_a240945_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ k hk hmem
  obtain ⟨n,hn,h⟩ := h₃ k hk hmem
  obtain ⟨u,hu⟩ := h₁ n
  apply OMA.R_oeis_a240945_R1_H2_R1.digit_mem (n+5) (9^k) hn
  let p := 2500*10^n
  have e : 9^k = 9^(k%p) * (1 + 10^(n+5) * (1 + 10*u))^(k/p) := by
    rw [← hu,← pow_mul,← pow_add]
    exact congrArg (fun a : ℕ => 9^a) (Nat.mod_add_div k p).symm
  rw [e]
  exact (h₂ n (k%p) (k/p) u).mpr h

end OMA.R_oeis_a240945_R1_H2_R1_H1_R1
