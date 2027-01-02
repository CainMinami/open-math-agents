import OMAReductions.R_oeis_a386885_R1_H1_R1_H2_R1

/-!
# Two-step compression and alternating signs

Pair each odd step with its compulsory halving. Starting negative, every even
index of this compressed orbit is negative. At those indices the affine term
in an odd step improves the upper bound, so only odd indices incur a penalty.
-/

namespace OMA.R_oeis_a386885_R1_H1_R1_H2_R1_H2_R1
open OMA.S_oeis_a386885 (step)

/-- Each compressed iterate occurs on the original orbit. -/
def H1 : Prop :=
  ∀ x : ℤ, let f := fun y : ℤ => -((if y%2=0 then y else 3*y+1)/2);
    ∀ i : ℕ, ∃ k : ℕ, f^[i] x = step^[k] x

/-- The sign of a compressed orbit alternates. -/
def H2 : Prop :=
  ∀ x : ℤ, x < 0 → let f := fun y : ℤ => -((if y%2=0 then y else 3*y+1)/2);
    ∀ i : ℕ, (f^[i] x < 0 ↔ i%2 = 0) ∧ f^[i] x ≠ 0

/-- Product bound up to the first strict drop. -/
def H3 : Prop :=
  ∀ x : ℤ, let f := fun y : ℤ => -((if y%2=0 then y else 3*y+1)/2);
    let a := x.natAbs
    (∀ i : ℕ, f^[i] x < 0 ↔ i%2 = 0) →
    (∀ i : ℕ, a ≤ (f^[i] x).natAbs) →
    ∀ n : ℕ, (2*a)^n * (f^[n] x).natAbs ≤
      (∏ i ∈ Finset.range n, if f^[i] x%2=0 then a else 3*a+i%2)*a

/-- A parity prefix with enough even terms on every remaining orbit. -/
def H4 : Prop :=
  ∀ x : ℤ,x % 32 = 3 →
  x % 8192 ∉ ([3,35,67,99,131,195,227,259,291,323,355,387,451,515,547,579,611,643,707,739,771,835,867,899,995,1027,1059,1091,1123,1155,1219,1283,1347,1379,1411,1539,1603,1635,1667,1763,1795,1859,1891,1923,2019,2051,2083,2115,2147,2179,2243,2307,2339,2371,2403,2435,2467,2531,2563,2595,2627,2659,2691,2755,2787,2819,2883,2915,2947,3075,3107,3139,3171,3203,3235,3267,3299,3331,3395,3427,3459,3491,3523,3587,3651,3683,3715,3811,3843,3907,3939,3971,4003,4067,4099,4131,4163,4195,4227,4291,4323,4355,4419,4451,4483,4547,4611,4643,4675,4707,4739,4835,4867,4931,4963,4995,5059,5123,5155,5187,5219,5251,5315,5379,5411,5443,5475,5507,5539,5635,5699,5731,5763,5827,5859,5891,5955,5987,6019,6115,6147,6179,6211,6243,6275,6339,6371,6403,6435,6467,6499,6531,6595,6659,6723,6755,6787,6851,6883,6915,6947,6979,7011,7043,7171,7203,7235,7267,7299,7363,7427,7491,7523,7555,7587,7683,7715,7747,7779,7811,7907,7939,8003,8035,8067] : List ℤ) →
  x % 65536 / 32 ∉ ([5,15,30,37,45,54,89,94,113,118,150,153,174,177,189,205,207,209,231,233,238,253,261,269,271,285,295,297,302,310,317,318,327,334,351,361,369,374,377,382,393,405,415,433,441,479,485,487,495,511,533,541,549,551,559,590,649,662,717,721,734,750,757,765,767,781,793,798,809,813,814,829,830,839,857,862,873,889,901,911,921,927,973,975,991,997,1007,1014,1029,1037,1039,1045,1061,1073,1078,1086,1109,1137,1142,1145,1174,1181,1191,1201,1233,1253,1255,1262,1263,1277,1309,1310,1317,1319,1321,1325,1326,1341,1351,1358,1369,1374,1385,1417,1430,1433,1439,1487,1489,1503,1518,1533,1535,1541,1551,1557,1577,1582,1590,1597,1605,1607,1641,1649,1654,1677,1695,1713,1726,1741,1759,1767,1785,1805,1813,1821,1822,1831,1837,1854,1870,1881,1885,1886,1903,1913,1929,1945,1957,1999,2021,2031,2047]: List ℤ) →
  x < 0 → let f := fun y : ℤ => -((if y%2=0 then y else 3*y+1)/2);
    let a := x.natAbs
    ∃ n : ℕ, (∏ i ∈ Finset.range n, if f^[i] x%2=0 then a else 3*a+i%2)<(2*a)^n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a386885_R1_H1_R1_H2_R1.H2 := by
  intro hreach hsign hbound hword x hr ha hb hx
  have hpos : 0 < x.natAbs := by omega
  let f := fun y : ℤ => -((if y%2=0 then y else 3*y+1)/2)
  obtain ⟨n,hn⟩ := hword x hr ha hb hx
  by_contra h
  push Not at h
  have hd (i : ℕ) : x.natAbs ≤ (f^[i] x).natAbs := by
    obtain ⟨k,hk⟩ := hreach x i
    change f^[i] x = step^[k] x at hk
    rw [hk]
    exact h k
  have hu := hbound x (fun i => (hsign x hx i).1) hd n
  have hl := Nat.mul_le_mul_left ((2*x.natAbs)^n) (hd n)
  exact (not_lt_of_ge (hl.trans hu)) (Nat.mul_lt_mul_of_pos_right hn hpos)

end OMA.R_oeis_a386885_R1_H1_R1_H2_R1_H2_R1
