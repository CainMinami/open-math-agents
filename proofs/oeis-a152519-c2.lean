import OMAStatements.S_oeis_a152519_c2

/- 本文件将 Peter Graham, The second-order asymptotic of the EKG sequence v3
https://doi.org/10.5281/zenodo.23493113 中的证明合并，移除文档属性和无关引理，
并将递归定义移至命题文件。用正整数候选集的 sInf 选取下项，
以候选存在性证明其规格。调整了素数定理部分的证明以兼容当前 Mathlib。
下列署名中的文件路径及改动说明均指原始归档。
# Source attributions

All file paths below are relative to this result's folder.

The EKG foundation sources derive from Tomer Haver, *Explicit rates for the
EKG sequence*, version 3, October 4, 2026,
[DOI 10.5281/zenodo.23129632](https://doi.org/10.5281/zenodo.23129632),
which retains the version 2 Lean archive. That deposit designates
Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ .

Relative to that archive, `EKG/PatternCount.lean` replaces a finite
native-evaluation proof with ordinary kernel proofs. The port makes two
tactic-only changes in `EKG/PrimeEstimates.lean` and
`EKG/PrimeStructureObstruction.lean`, and `EKG/PrimeStructureGlobal.lean`
has its module comment updated to match. The PartA, PartB, Counting and
Endpoint modules, together with the theorem adapters and public interface,
are additions. File-level attribution is listed below.
The mathematical argument also credits Lagarias, Rains and Sloane, and
Hofman and Pilipczuk in the manuscript.

Files under `lean/PrimeNumberTheoremAnd/` are an unchanged subset of
*PrimeNumberTheoremAnd* (Prime Number Theorem and More),
by A. Kontorovich, T. Tao et al., revision
`c39a751132c88b6e8080b74c74023fd95b3d8be0`,
https://github.com/AlexKontorovich/PrimeNumberTheoremAnd .
They retain their source copyright and author notices. They remain under [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0).
Every file under `lean/PrimeNumberTheoremAnd/` is covered by this attribution;
none has been changed.

Downloaded Lean, mathlib and other dependencies retain their respective
licenses and are not redistributed in this small source bundle.
The following files derive from Haver and retain Haver's CC BY 4.0 notice,
including the four modified files identified above:

```text
lean/EKG/Asymptotic.lean
lean/EKG/Basic.lean
lean/EKG/Bootstrap.lean
lean/EKG/Canonical.lean
lean/EKG/Clock.lean
lean/EKG/ClockRates.lean
lean/EKG/CompositePositions.lean
lean/EKG/CrossingBounds.lean
lean/EKG/Crossings.lean
lean/EKG/EarlyEvens.lean
lean/EKG/FiniteBase.lean
lean/EKG/Frontier.lean
lean/EKG/HoleCounting.lean
lean/EKG/MainRate.lean
lean/EKG/MissingComposites.lean
lean/EKG/OrdinaryPositions.lean
lean/EKG/PatternCount.lean
lean/EKG/PrimeEstimates.lean
lean/EKG/PrimePatternBase.lean
lean/EKG/PrimeStructure.lean
lean/EKG/PrimeStructureGlobal.lean
lean/EKG/PrimeStructureLarge.lean
lean/EKG/PrimeStructureLocal.lean
lean/EKG/PrimeStructureObstruction.lean
lean/EKG/PrimeStructurePermutation.lean
lean/EKG/RateAssembly.lean
lean/EKG/SelfPairing.lean
lean/EKG/SmoothedPositions.lean
lean/EKG/Span.lean
lean/EKG/Targets.lean
lean/EKG/VerifiedClock.lean
lean/EKG/VerifiedCounts.lean
lean/EKG/VerifiedSpans.lean
```

All other Lean files in `lean/`, except the PNT subtree identified
above, are new sources covered by the repository's root `LICENSE`. No proof source was changed
when adding these license notices.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

section
open OMA.S_oeis_a152519_c2

namespace EKG

open Real Filter Asymptotics
open scoped Topology

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def realPrimeCount (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def sqrtPrimeCount (x : ℝ) : ℝ := realPrimeCount (Real.sqrt x)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def logRate (x : ℝ) : ℝ := x / Real.log x
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def sqrtLogRate (x : ℝ) : ℝ := Real.sqrt x / Real.log x
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def logSqRate (x : ℝ) : ℝ := x / Real.log x ^ 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem logRate_nonneg {x : ℝ} (hx : 1 < x) : 0 ≤ logRate x :=
  div_nonneg (by linarith) (Real.log_pos hx).le

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem sqrtLogRate_nonneg {x : ℝ} (hx : 1 < x) : 0 ≤ sqrtLogRate x :=
  div_nonneg (Real.sqrt_nonneg x) (Real.log_pos hx).le

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem eventually_realPrimeCount_le :
    ∀ᶠ x : ℝ in atTop, realPrimeCount x ≤ 3 * logRate x := by
  have hlog : Real.log 4 ≤ (2 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have he : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  filter_upwards [Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num),
    eventually_gt_atTop (1 : ℝ)] with x hx hx1
  dsimp [realPrimeCount, logRate]
  calc
    _ ≤ (Real.log 4 + 1) * x / Real.log x := hx
    _ ≤ 3 * (x / Real.log x) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith)
        (div_nonneg (by linarith) (Real.log_pos hx1).le)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem realPrimeCount_isBigO : realPrimeCount =O[atTop] logRate := by
  apply IsBigO.of_bound 3
  filter_upwards [eventually_realPrimeCount_le, eventually_gt_atTop (1 : ℝ)]
    with x hx hx1
  simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ realPrimeCount x by
    unfold realPrimeCount; positivity),
    abs_of_nonneg (logRate_nonneg hx1)] using hx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem eventually_sqrtPrimeCount_le :
    ∀ᶠ x : ℝ in atTop, sqrtPrimeCount x ≤ 6 * sqrtLogRate x := by
  filter_upwards [Real.tendsto_sqrt_atTop.eventually eventually_realPrimeCount_le,
    eventually_gt_atTop (1 : ℝ)] with x hx hx1
  dsimp [sqrtPrimeCount, logRate] at hx
  dsimp [sqrtLogRate]
  rw [Real.log_sqrt (by linarith)] at hx
  convert hx using 1 <;> first | rfl | ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem sqrtPrimeCount_isBigO : sqrtPrimeCount =O[atTop] sqrtLogRate := by
  apply IsBigO.of_bound 6
  filter_upwards [eventually_sqrtPrimeCount_le, eventually_gt_atTop (1 : ℝ)]
    with x hx hx1
  simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ sqrtPrimeCount x by
    unfold sqrtPrimeCount realPrimeCount; positivity),
    abs_of_nonneg (sqrtLogRate_nonneg hx1)] using hx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem eventually_one_le_sqrtLogRate :
    ∀ᶠ x : ℝ in atTop, 1 ≤ sqrtLogRate x := by
  have h : Real.log =o[atTop] Real.sqrt := by
    change Real.log =o[atTop] (fun x : ℝ => Real.sqrt x)
    simpa only [Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num))
  filter_upwards [h.bound (show (0 : ℝ) < 1 by norm_num),
    eventually_gt_atTop (1 : ℝ)] with x hx hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.log_pos hx1), abs_of_nonneg (Real.sqrt_nonneg x), one_mul] at hx
  exact (le_div_iff₀ (Real.log_pos hx1)).mpr (by simpa [sqrtLogRate] using hx)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem const_isBigO_sqrtLogRate (A : ℝ) :
    (fun _ : ℝ => A) =O[atTop] sqrtLogRate := by
  apply IsBigO.of_bound ‖A‖
  filter_upwards [eventually_one_le_sqrtLogRate] with x hx
  have hn : 1 ≤ ‖sqrtLogRate x‖ := hx.trans (le_norm_self _)
  simpa using mul_le_mul_of_nonneg_left hn (norm_nonneg A)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem sqrtLogRate_sq {x : ℝ} (hx : 0 ≤ x) :
    sqrtLogRate x ^ 2 = logSqRate x := by
  unfold sqrtLogRate logSqRate
  rw [div_pow, Real.sq_sqrt hx]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem sqrtPrimeCount_affine_isBigO (c A : ℝ) :
    (fun x => c * sqrtPrimeCount x + A) =O[atTop] sqrtLogRate :=
  (sqrtPrimeCount_isBigO.const_mul_left c).add (const_isBigO_sqrtLogRate A)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem sqrtPrimeCount_product_isBigO (c A : ℝ) :
    (fun x => sqrtPrimeCount x * (c * sqrtPrimeCount x + A)) =O[atTop] logSqRate := by
  have h := sqrtPrimeCount_isBigO.mul (sqrtPrimeCount_affine_isBigO c A)
  apply h.congr' (Filter.EventuallyEq.rfl)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact (by simpa only [pow_two] using sqrtLogRate_sq hx)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem holes_majorant_isBigO :
    (fun x => sqrtPrimeCount x * (13 * sqrtPrimeCount x + 725))
      =O[atTop] logSqRate := sqrtPrimeCount_product_isBigO 13 725

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem eventually_holes_majorant_le :
    ∀ᶠ x : ℝ in atTop,
      sqrtPrimeCount x * (13 * sqrtPrimeCount x + 725) ≤ 4818 * logSqRate x := by
  filter_upwards [eventually_sqrtPrimeCount_le, eventually_one_le_sqrtLogRate,
    eventually_ge_atTop (0 : ℝ)] with x hp hr hx
  have hp0 : 0 ≤ sqrtPrimeCount x := by
    unfold sqrtPrimeCount realPrimeCount; positivity
  have hr0 : 0 ≤ sqrtLogRate x := by linarith
  calc
    _ ≤ (6 * sqrtLogRate x) * (803 * sqrtLogRate x) := by
      apply mul_le_mul hp (by linarith) (by positivity) (by positivity)
    _ = 4818 * logSqRate x := by rw [← sqrtLogRate_sq hx]; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem primeCounting_nat_bound : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (Nat.primeCounting n : ℝ) ≤ 3 * (n : ℝ) / Real.log (n : ℝ) := by
  have h := (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually eventually_realPrimeCount_le
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨N, fun n hn => ?_⟩
  simpa [realPrimeCount, logRate, mul_div_assoc] using hN n hn

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem primeCounting_sqrt_nat_le (n : ℕ) :
    (Nat.primeCounting (Nat.sqrt n) : ℝ) ≤ sqrtPrimeCount (n : ℝ) := by
  simp [sqrtPrimeCount, realPrimeCount]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem primeCounting_sqrt_nat_eq (n : ℕ) :
    (Nat.primeCounting (Nat.sqrt n) : ℝ) = sqrtPrimeCount (n : ℝ) := by
  simp [sqrtPrimeCount, realPrimeCount]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem primeCounting_sqrt_nat_bound : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (Nat.primeCounting (Nat.sqrt n) : ℝ) ≤
      6 * Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
  have h := (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually eventually_sqrtPrimeCount_le
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨N, fun n hn => ?_⟩
  exact (primeCounting_sqrt_nat_le n).trans (by
    simpa [sqrtLogRate, mul_div_assoc] using hN n hn)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem holes_majorant_nat_bound : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ((Nat.primeCounting (Nat.sqrt n) *
      (13 * Nat.primeCounting (Nat.sqrt n) + 725) : ℕ) : ℝ) ≤
      4818 * (n : ℝ) / Real.log (n : ℝ) ^ 2 := by
  have h := (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually eventually_holes_majorant_le
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨N, fun n hn => ?_⟩
  have hp := primeCounting_sqrt_nat_le n
  have hp0 : 0 ≤ (Nat.primeCounting (Nat.sqrt n) : ℝ) := by positivity
  push_cast
  calc
    _ ≤ sqrtPrimeCount n * (13 * sqrtPrimeCount n + 725) := by
      apply mul_le_mul hp (by linarith) (by positivity) (by linarith)
    _ ≤ _ := by simpa [logSqRate, mul_div_assoc] using hN n hn

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

open Real Filter Asymptotics
open scoped Topology

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem logSqRate_le_logRate {x : ℝ} (hx : 0 ≤ x) (hl : 1 ≤ Real.log x) :
    logSqRate x ≤ logRate x := by
  unfold logSqRate logRate
  apply div_le_div_of_nonneg_left hx (by linarith)
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem sqrtLogRate_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    sqrtLogRate x * Real.sqrt x = logRate x := by
  unfold sqrtLogRate logRate
  rw [div_mul_eq_mul_div, Real.mul_self_sqrt hx]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem span_bound_of_count_bound {x k D : ℝ}
    (hx : 0 ≤ x) (hk : 0 ≤ k) (hD : 0 ≤ D)
    (hl : 1 ≤ Real.log x) (hcount : k ≤ D * sqrtLogRate x) :
    2 * k ^ 2 + 2 * k * Real.sqrt (k ^ 2 + x) ≤
      (4 * D ^ 2 + 2 * D) * logRate x := by
  have hs : Real.sqrt (k ^ 2 + x) ≤ k + Real.sqrt x := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x,
        mul_nonneg hk (Real.sqrt_nonneg x)]
  have hr : 0 ≤ sqrtLogRate x := by
    unfold sqrtLogRate
    exact div_nonneg (Real.sqrt_nonneg x) (by linarith)
  have hk2 : k ^ 2 ≤ D ^ 2 * sqrtLogRate x ^ 2 := by
    simpa only [mul_pow] using
      (sq_le_sq₀ hk (mul_nonneg hD hr)).mpr hcount
  have hmul : k * Real.sqrt x ≤ D * logRate x := by
    calc
      _ ≤ (D * sqrtLogRate x) * Real.sqrt x :=
        mul_le_mul_of_nonneg_right hcount (Real.sqrt_nonneg x)
      _ = _ := by rw [mul_assoc, sqrtLogRate_mul_sqrt hx]
  have hsq : k ^ 2 ≤ D ^ 2 * logRate x := by
    calc
      _ ≤ D ^ 2 * logSqRate x := by simpa [sqrtLogRate_sq hx] using hk2
      _ ≤ _ := mul_le_mul_of_nonneg_left (logSqRate_le_logRate hx hl) (sq_nonneg D)
  have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * k by positivity)
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem eventually_bootstrap_count_bound : ∀ᶠ x : ℝ in atTop,
    12 * sqrtPrimeCount x + 721 ≤ 793 * sqrtLogRate x := by
  filter_upwards [eventually_sqrtPrimeCount_le, eventually_one_le_sqrtLogRate]
    with x hp hr
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def spanMajorant (x : ℝ) : ℝ :=
  let k := 12 * sqrtPrimeCount x + 721
  2 * k ^ 2 + 2 * k * Real.sqrt (k ^ 2 + x)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem eventually_spanMajorant_le : ∀ᶠ x : ℝ in atTop,
    spanMajorant x ≤ (4 * 793 ^ 2 + 2 * 793 : ℝ) * logRate x := by
  filter_upwards [eventually_bootstrap_count_bound,
    eventually_ge_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
    with x hk hx hl
  apply span_bound_of_count_bound hx ?_ (by norm_num) hl hk
  unfold sqrtPrimeCount realPrimeCount
  positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem spanMajorant_isBigO : spanMajorant =O[atTop] logRate := by
  apply IsBigO.of_bound (4 * 793 ^ 2 + 2 * 793)
  filter_upwards [eventually_spanMajorant_le, eventually_gt_atTop (1 : ℝ)]
    with x hx hx1
  have hs : 0 ≤ spanMajorant x := by
    unfold spanMajorant sqrtPrimeCount realPrimeCount
    positivity
  have hr : 0 ≤ logRate x := logRate_nonneg hx1
  simpa only [Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg hr] using hx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem logRate_isLittleO_self : logRate =o[atTop] (fun x : ℝ => x) := by
  apply (isLittleO_iff_tendsto'
    (Filter.Eventually.of_forall (fun x hx => by simp [logRate, hx]))).mpr
  apply Tendsto.congr' (f₁ := fun x : ℝ => (Real.log x)⁻¹) ?_
    Real.tendsto_log_atTop.inv_tendsto_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hn : x ≠ 0 := by linarith
  unfold logRate
  field_simp [hn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem logSqRate_isLittleO_logRate : logSqRate =o[atTop] logRate := by
  apply (isLittleO_iff_tendsto' (by simp [logSqRate, logRate])).mpr
  apply Tendsto.congr' (f₁ := fun x : ℝ => (Real.log x)⁻¹) ?_
    Real.tendsto_log_atTop.inv_tendsto_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hn : x ≠ 0 := by linarith
  have hl : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
  unfold logSqRate logRate
  field_simp [hn, hl]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem sqrtLogRate_isLittleO_logRate : sqrtLogRate =o[atTop] logRate := by
  have hzero : ∀ᶠ x : ℝ in atTop, logRate x = 0 → sqrtLogRate x = 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hn : logRate x ≠ 0 :=
      div_ne_zero (by linarith) (ne_of_gt (Real.log_pos hx))
    exact fun h => False.elim (hn h)
  apply (isLittleO_iff_tendsto' hzero).mpr
  apply Tendsto.congr' (f₁ := fun x : ℝ => (Real.sqrt x)⁻¹) ?_
    Real.tendsto_sqrt_atTop.inv_tendsto_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hs := Real.sq_sqrt (show 0 ≤ x by linarith)
  have hn : Real.sqrt x ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
  have hx0 : x ≠ 0 := by linarith
  have hl : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
  unfold sqrtLogRate logRate
  field_simp [hn, hl, hx0]
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem sqrtPrimeCount_isLittleO_logRate : sqrtPrimeCount =o[atTop] logRate :=
  sqrtPrimeCount_isBigO.trans_isLittleO sqrtLogRate_isLittleO_logRate

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem primeCounting_nat_isBigO :
    (fun n : ℕ => (Nat.primeCounting n : ℝ)) =O[atTop]
      (fun n : ℕ => logRate (n : ℝ)) := by
  simpa [Function.comp_def, realPrimeCount] using
    realPrimeCount_isBigO.comp_tendsto
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem primeCounting_sqrt_nat_isBigO :
    (fun n : ℕ => (Nat.primeCounting (Nat.sqrt n) : ℝ)) =O[atTop]
      (fun n : ℕ => sqrtLogRate (n : ℝ)) := by
  simpa [Function.comp_def, sqrtPrimeCount, realPrimeCount] using
    sqrtPrimeCount_isBigO.comp_tendsto
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem primeCounting_sqrt_nat_isLittleO_logRate :
    (fun n : ℕ => (Nat.primeCounting (Nat.sqrt n) : ℝ)) =o[atTop]
      (fun n : ℕ => logRate (n : ℝ)) := by
  simpa [Function.comp_def, sqrtPrimeCount, realPrimeCount] using
    sqrtPrimeCount_isLittleO_logRate.comp_tendsto
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem holes_majorant_isLittleO_logRate :
    (fun x => sqrtPrimeCount x * (13 * sqrtPrimeCount x + 725))
      =o[atTop] logRate :=
  holes_majorant_isBigO.trans_isLittleO logSqRate_isLittleO_logRate

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem holes_majorant_nat_isBigO :
    (fun n : ℕ => ((Nat.primeCounting (Nat.sqrt n) *
      (13 * Nat.primeCounting (Nat.sqrt n) + 725) : ℕ) : ℝ)) =O[atTop]
      (fun n : ℕ => logSqRate (n : ℝ)) := by
  simpa [Function.comp_def, sqrtPrimeCount, realPrimeCount] using
    holes_majorant_isBigO.comp_tendsto
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem logRate_le_of_comparable {e t : ℝ} (ht : 0 < t)
    (he : t / 2 ≤ e) (he' : e ≤ 2 * t)
    (hl : 2 * Real.log 2 ≤ Real.log t) : logRate e ≤ 4 * logRate t := by
  have he0 : 0 < e := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlt : 0 < Real.log t := by linarith
  have hle : Real.log t / 2 ≤ Real.log e := by
    have h := Real.log_le_log (show 0 < t / 2 by positivity) he
    rw [Real.log_div (ne_of_gt ht) (by norm_num)] at h
    linarith
  unfold logRate
  calc
    _ ≤ (2 * t) / Real.log e :=
      div_le_div_of_nonneg_right he' (by linarith)
    _ ≤ (2 * t) / (Real.log t / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hle
    _ = 4 * (t / Real.log t) := by ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem comparable_of_logRate_error {e t C : ℝ}
    (he : 0 < e) (hl : 0 < Real.log e)
    (hlarge : 2 * C ≤ Real.log e)
    (herr : |e - t| ≤ C * logRate e) : t / 2 ≤ e ∧ e ≤ 2 * t := by
  have hhalf : C * logRate e ≤ e / 2 := by
    unfold logRate
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hl).mpr
    nlinarith
  have ha := abs_le.mp (herr.trans hhalf)
  constructor <;> linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem logRate_comp_isBigO {ι : Type*} {l : Filter ι} {e t : ι → ℝ}
    (ht : Tendsto t l atTop)
    (he : ∀ᶠ i in l, t i / 2 ≤ e i ∧ e i ≤ 2 * t i) :
    (fun i => logRate (e i)) =O[l] (fun i => logRate (t i)) := by
  apply IsBigO.of_bound 4
  filter_upwards [he, ht.eventually (eventually_gt_atTop (0 : ℝ)),
    (Real.tendsto_log_atTop.comp ht).eventually
      (eventually_ge_atTop (2 * Real.log 2))] with i hi hit hil
  change 2 * Real.log 2 ≤ Real.log (t i) at hil
  have hib := logRate_le_of_comparable hit hi.1 hi.2 hil
  have het : 0 < e i := by linarith [hi.1]
  have hlogt : 0 < Real.log (t i) := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hloge : 0 < Real.log (e i) := by
    have h := Real.log_le_log (show 0 < t i / 2 by positivity) hi.1
    rw [Real.log_div (ne_of_gt hit) (by norm_num)] at h
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hp : 0 ≤ logRate (e i) := by unfold logRate; positivity
  have hq : 0 ≤ logRate (t i) := by unfold logRate; positivity
  simpa only [Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg hq] using hib

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem eventually_comparable_of_logRate_error {ι : Type*} {l : Filter ι}
    {e t : ι → ℝ} (he : Tendsto e l atTop)
    (herr : (fun i => e i - t i) =O[l] (fun i => logRate (e i))) :
    ∀ᶠ i in l, t i / 2 ≤ e i ∧ e i ≤ 2 * t i := by
  obtain ⟨C, _, hb⟩ := herr.exists_nonneg
  filter_upwards [hb.bound, he.eventually (eventually_gt_atTop (1 : ℝ)),
    (Real.tendsto_log_atTop.comp he).eventually
      (eventually_ge_atTop (2 * C))] with i hi hei hli
  have hi' : |e i - t i| ≤ C * logRate (e i) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (logRate_nonneg hei)] using hi
  exact comparable_of_logRate_error (by linarith) (Real.log_pos hei) hli hi'

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem logRate_error_transfer {ι : Type*} {l : Filter ι} {e t : ι → ℝ}
    (he : Tendsto e l atTop)
    (herr : (fun i => e i - t i) =O[l] (fun i => logRate (e i))) :
    Tendsto t l atTop ∧
      (fun i => e i - t i) =O[l] (fun i => logRate (t i)) := by
  have hc := eventually_comparable_of_logRate_error he herr
  have ht : Tendsto t l atTop := by
    apply tendsto_atTop_mono' l ?_ (he.atTop_div_const (show (0 : ℝ) < 2 by norm_num))
    filter_upwards [hc] with i hi
    linarith [hi.2]
  exact ⟨ht, herr.trans (logRate_comp_isBigO ht hc)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem sqrtPrimeCount_mul_sqrt_isBigO :
    (fun x => sqrtPrimeCount x * Real.sqrt x) =O[atTop] logRate := by
  have h := sqrtPrimeCount_isBigO.mul (isBigO_refl Real.sqrt atTop)
  apply h.congr' Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact sqrtLogRate_mul_sqrt hx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem sqrt_isBigO_logRate : Real.sqrt =O[atTop] logRate := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_one_le_sqrtLogRate, eventually_gt_atTop (1 : ℝ)]
    with x hr hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hls : Real.log x ≤ Real.sqrt x := by
    have h := (le_div_iff₀ hl).mp hr
    simpa only [one_mul] using h
  have hs := mul_le_mul_of_nonneg_right hls (Real.sqrt_nonneg x)
  have h : Real.sqrt x ≤ logRate x := by
    unfold logRate
    apply (le_div_iff₀ hl).mpr
    nlinarith [Real.sq_sqrt (show 0 ≤ x by linarith)]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x),
    abs_of_nonneg (logRate_nonneg hx), one_mul] using h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def positionHoleMajorant (x : ℝ) : ℝ :=
  2 * Real.sqrt x * (13 * sqrtPrimeCount x + 724)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem positionHoleMajorant_isBigO : positionHoleMajorant =O[atTop] logRate := by
  have h := (sqrtPrimeCount_mul_sqrt_isBigO.const_mul_left 26).add
    (sqrt_isBigO_logRate.const_mul_left 1448)
  apply h.congr_left
  intro x
  unfold positionHoleMajorant
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem eventually_positionHoleMajorant_le : ∀ᶠ x : ℝ in atTop,
    positionHoleMajorant x ≤ 1604 * logRate x := by
  filter_upwards [eventually_sqrtPrimeCount_le, eventually_one_le_sqrtLogRate,
    eventually_ge_atTop (0 : ℝ)] with x hp hr hx
  unfold positionHoleMajorant
  calc
    _ ≤ 2 * Real.sqrt x * (802 * sqrtLogRate x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1604 * logRate x := by
      rw [← sqrtLogRate_mul_sqrt hx]
      ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem positionHoleMajorant_nat_le (n : ℕ) :
    ((2 * Nat.sqrt n * (13 * Nat.primeCounting (Nat.sqrt n) + 724) : ℕ) : ℝ)
      ≤ positionHoleMajorant (n : ℝ) := by
  push_cast
  rw [primeCounting_sqrt_nat_eq]
  unfold positionHoleMajorant
  apply mul_le_mul_of_nonneg_right ?_ (by
    unfold sqrtPrimeCount realPrimeCount; positivity)
  exact mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem positionHoleMajorant_nat_bound : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ((2 * Nat.sqrt n * (13 * Nat.primeCounting (Nat.sqrt n) + 724) : ℕ) : ℝ)
      ≤ 1604 * (n : ℝ) / Real.log (n : ℝ) := by
  have h := (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      eventually_positionHoleMajorant_le
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨N, fun n hn => (positionHoleMajorant_nat_le n).trans ?_⟩
  simpa only [logRate, mul_div_assoc] using hN n hn

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem sqrtPrimeCount_mul_sqrt_nat_isBigO :
    (fun n : ℕ => (Nat.primeCounting (Nat.sqrt n) : ℝ) * Real.sqrt (n : ℝ))
      =O[atTop] (fun n : ℕ => logRate (n : ℝ)) := by
  simpa [Function.comp_def, sqrtPrimeCount, realPrimeCount] using
    sqrtPrimeCount_mul_sqrt_isBigO.comp_tendsto
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem positionHoleMajorant_nat_isBigO :
    (fun n : ℕ => ((2 * Nat.sqrt n *
      (13 * Nat.primeCounting (Nat.sqrt n) + 724) : ℕ) : ℝ))
      =O[atTop] (fun n : ℕ => logRate (n : ℝ)) := by
  apply IsBigO.of_bound 1604
  obtain ⟨N, hN⟩ := positionHoleMajorant_nat_bound
  filter_upwards [eventually_ge_atTop N,
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      (eventually_gt_atTop (1 : ℝ))] with n hn hn1
  have hnonneg : 0 ≤ ((2 * Nat.sqrt n *
      (13 * Nat.primeCounting (Nat.sqrt n) + 724) : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnonneg,
    abs_of_nonneg (logRate_nonneg hn1)]
  simpa only [logRate, mul_div_assoc] using hN n hn

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem sharedPrime_iff_gcd {x y : ℕ} (hx : 0 < x) :
    SharedPrime x y ↔ 1 < Nat.gcd x y := by
  unfold SharedPrime
  rw [← Nat.Prime.not_coprime_iff_dvd]
  change ¬ (Nat.gcd x y = 1) ↔ 1 < Nat.gcd x y
  have hpos := Nat.gcd_pos_of_pos_left y hx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def UsedBefore (a : ℕ → ℕ) (n m : ℕ) : Prop := ∃ i < n, a i = m

structure GreedySeq where
  a : ℕ → ℕ
  seed_zero : a 0 = 1
  seed_one : a 1 = 2
  positive : ∀ n, 0 < a n
  injective : Function.Injective a
  eligible : ∀ n, 2 ≤ n → SharedPrime (a (n-1)) (a n)
  minimal : ∀ n, 2 ≤ n → ∀ m, 0 < m →
    ¬ UsedBefore a n m → SharedPrime (a (n-1)) m → a n ≤ m

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem nextCandidate_exists {n b : ℕ} (f : Fin n → ℕ)
    (hb : ∃ r, r.Prime ∧ r ∣ b) : ∃ m, NextCandidate f b m := by
  classical
  obtain ⟨r, hr, hrb⟩ := hb
  let M := Finset.univ.sup f
  have hbound : ∀ i, f i ≤ M := fun i => Finset.le_sup (Finset.mem_univ i)
  have hrpos := hr.pos
  refine ⟨r*(M+1), Nat.mul_pos hrpos (by omega), ?_, ?_⟩
  · intro i he
    have := hbound i
    nlinarith
  · exact ⟨r, hr, hrb, Nat.dvd_mul_right r (M+1)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem chooseNext_spec {n b : ℕ} (f : Fin n → ℕ)
    (hb : ∃ r, r.Prime ∧ r ∣ b) : NextCandidate f b (chooseNext f b) := by
  exact Nat.sInf_mem (s := {m : ℕ | NextCandidate f b m}) (nextCandidate_exists f hb)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem chooseNext_le {n b m : ℕ} (f : Fin n → ℕ)
    (hm : NextCandidate f b m) : chooseNext f b ≤ m := by
  exact Nat.sInf_le (s := {k : ℕ | NextCandidate f b k}) hm

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
@[simp] theorem actualA_zero : actualA 0 = 1 := by rw [actualA]; simp
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
@[simp] theorem actualA_one : actualA 1 = 2 := by rw [actualA]; simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem actualA_step (n : ℕ) (hn : 2 ≤ n) :
    actualA n = chooseNext (fun i : Fin n => actualA i.val) (actualA (n-1)) := by
  rw [actualA]
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [h0, h1]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem actualA_properties (n : ℕ) :
    0 < actualA n ∧ (1 ≤ n → ∃ r, r.Prime ∧ r ∣ actualA n) ∧
    ∀ i < n, actualA i ≠ actualA n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · have hprev := ih (n-1) (by omega)
      have hspec := chooseNext_spec (fun i : Fin n => actualA i.val)
        (hprev.2.1 (by omega))
      rw [← actualA_step n hn] at hspec
      refine ⟨hspec.1, ?_, ?_⟩
      · intro _
        obtain ⟨r, hr, _, hrc⟩ := hspec.2.2
        exact ⟨r, hr, hrc⟩
      · intro i hi
        exact hspec.2.1 ⟨i, hi⟩
    · have hc : n = 0 ∨ n = 1 := by omega
      rcases hc with hc | hc
      · subst n
        refine ⟨by simp, ?_, ?_⟩ <;> intros <;> omega
      · subst n
        refine ⟨by simp, ?_, ?_⟩
        · intro _
          exact ⟨2, Nat.prime_two, by simp⟩
        · intro i hi
          have : i = 0 := by omega
          subst i
          simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem actualA_injective : Function.Injective actualA := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hc | hc
  · exact (actualA_properties j).2.2 i hc hij
  · exact (actualA_properties i).2.2 j hc hij.symm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem actualA_eligible (n : ℕ) (hn : 2 ≤ n) :
    SharedPrime (actualA (n-1)) (actualA n) := by
  have hspec := chooseNext_spec (fun i : Fin n => actualA i.val)
    ((actualA_properties (n-1)).2.1 (by omega))
  rw [← actualA_step n hn] at hspec
  exact hspec.2.2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem actualA_minimal (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : 0 < m)
    (hfree : ¬ UsedBefore actualA n m)
    (helig : SharedPrime (actualA (n-1)) m) : actualA n ≤ m := by
  rw [actualA_step n hn]
  apply chooseNext_le
  refine ⟨hm, ?_, helig⟩
  intro i he
  exact hfree ⟨i.val, i.isLt, he⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def canonical : GreedySeq where
  a := actualA
  seed_zero := actualA_zero
  seed_one := actualA_one
  positive := fun n => (actualA_properties n).1
  injective := actualA_injective
  eligible := actualA_eligible
  minimal := actualA_minimal

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem actualA_gcd_rule (n : ℕ) (hn : 2 ≤ n) :
    1 < Nat.gcd (actualA (n-1)) (actualA n) :=
  (sharedPrime_iff_gcd (actualA_properties (n-1)).1).mp (actualA_eligible n hn)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem actualA_gcd_minimal (n : ℕ) (hn : 2 ≤ n) (m : ℕ) (hm : 0 < m)
    (hfree : ¬ UsedBefore actualA n m)
    (helig : 1 < Nat.gcd (actualA (n-1)) m) : actualA n ≤ m :=
  actualA_minimal n hn m hm hfree
    ((sharedPrime_iff_gcd (actualA_properties (n-1)).1).mpr helig)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.unique (s t : GreedySeq) : s.a = t.a := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 ≤ n
    · have hprev : s.a (n-1) = t.a (n-1) := ih (n-1) (by omega)
      have hsfree : ¬ UsedBefore s.a n (t.a n) := by
        rintro ⟨i, hi, hei⟩
        rw [ih i hi] at hei
        have := t.injective hei
        omega
      have htfree : ¬ UsedBefore t.a n (s.a n) := by
        rintro ⟨i, hi, hei⟩
        rw [← ih i hi] at hei
        have := s.injective hei
        omega
      have hst : SharedPrime (s.a (n-1)) (t.a n) := by
        rw [hprev]
        exact t.eligible n hn
      have hts : SharedPrime (t.a (n-1)) (s.a n) := by
        rw [← hprev]
        exact s.eligible n hn
      exact le_antisymm
        (s.minimal n hn (t.a n) (t.positive n) hsfree hst)
        (t.minimal n hn (s.a n) (s.positive n) htfree hts)
    · have hc : n = 0 ∨ n = 1 := by omega
      rcases hc with hc | hc <;> subst n
      · simp only [s.seed_zero, t.seed_zero]
      · simp only [s.seed_one, t.seed_one]

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def above (a : ℕ → ℕ) (X n : ℕ) : ℕ := if X ≤ a n then 1 else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def upCount (a : ℕ → ℕ) (X : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => upCount a X n + if a n < X ∧ X ≤ a (n + 1) then 1 else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def downCount (a : ℕ → ℕ) (X : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => downCount a X n + if X ≤ a n ∧ a (n + 1) < X then 1 else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem crossing_balance (a : ℕ → ℕ) (X n : ℕ) :
    upCount a X n + above a X 0 = downCount a X n + above a X n := by
  induction n with
  | zero => simp [upCount, downCount]
  | succ n ih =>
    simp only [upCount, downCount]
    by_cases h : X ≤ a n <;> by_cases h' : X ≤ a (n + 1)
    all_goals simp [above, h, h', Nat.not_lt_of_ge, Nat.lt_of_not_ge] at *
    all_goals omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem downCount_le_upCount (a : ℕ → ℕ) (X n : ℕ) (hstart : a 0 < X) :
    downCount a X n ≤ upCount a X n := by
  have h := crossing_balance a X n
  have hzero : above a X 0 = 0 := by simp [above, Nat.not_le_of_lt hstart]
  rw [hzero] at h
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem smaller_multiple_used (s : GreedySeq) {n q m : ℕ}
    (hn : 2 ≤ n) (hq : q.Prime) (hqb : q ∣ s.a (n-1))
    (hm : 0 < m) (hqm : q ∣ m) (hlt : m < s.a n) : UsedBefore s.a n m := by
  by_contra hfree
  have := s.minimal n hn m hm hfree ⟨q, hq, hqb, hqm⟩
  omega

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem unused_even_exists (s : GreedySeq) (t : ℕ) :
    ∃ m, 0 < m ∧ 2 ∣ m ∧ ¬ UsedBefore s.a (t+1) m := by
  let M := (Finset.range (t+1)).sup s.a
  refine ⟨2*(M+1), by omega, Nat.dvd_mul_right 2 (M+1), ?_⟩
  rintro ⟨i, hi, he⟩
  have hb : s.a i ≤ M := Finset.le_sup (Finset.mem_range.mpr hi)
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def frontier (s : GreedySeq) (t : ℕ) : ℕ := by
  classical
  exact Nat.find (unused_even_exists s t)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_spec (s : GreedySeq) (t : ℕ) :
    0 < frontier s t ∧ 2 ∣ frontier s t ∧
      ¬ UsedBefore s.a (t+1) (frontier s t) := by
  classical
  exact Nat.find_spec (unused_even_exists s t)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_le (s : GreedySeq) (t m : ℕ) (hm : 0 < m)
    (heven : 2 ∣ m) (hfree : ¬ UsedBefore s.a (t+1) m) :
    frontier s t ≤ m := by
  classical
  exact Nat.find_min' (unused_even_exists s t) ⟨hm, heven, hfree⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_monotone (s : GreedySeq) : Monotone (frontier s) := by
  classical
  intro t u htu
  change Nat.find (unused_even_exists s t) ≤ frontier s u
  apply Nat.find_min'
  have hu := frontier_spec s u
  refine ⟨hu.1, hu.2.1, ?_⟩
  rintro ⟨i, hi, he⟩
  exact hu.2.2 ⟨i, by omega, he⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_prime_count_monotone (s : GreedySeq) :
    Monotone (fun t => Nat.primeCounting (Nat.sqrt (frontier s t))) := by
  intro t u htu
  exact Nat.monotone_primeCounting (Nat.sqrt_le_sqrt (frontier_monotone s htu))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def earlyEvenCount (s : GreedySeq) (t : ℕ) : ℕ := by
  classical
  exact (((Finset.range (t+1)).image s.a).filter
    (fun w => 2 ∣ w ∧ frontier s t < w)).card

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem smaller_even_used (s : GreedySeq) {t m : ℕ}
    (hm : 0 < m) (heven : 2 ∣ m) (hlt : m < frontier s t) :
    UsedBefore s.a (t+1) m := by
  classical
  by_contra hfree
  have := frontier_le s t m hm heven hfree
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_ne_used (s : GreedySeq) {i t : ℕ} (hi : i ≤ t) :
    s.a i ≠ frontier s t := by
  intro he
  exact (frontier_spec s t).2.2 ⟨i, by omega, he⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_ge_four (s : GreedySeq) {t : ℕ} (ht : 1 ≤ t) :
    4 ≤ frontier s t := by
  have hp := frontier_spec s t
  have hne : frontier s t ≠ 2 := by
    intro he
    exact hp.2.2 ⟨1, by omega, s.seed_one.trans he.symm⟩
  obtain ⟨k, hk⟩ := hp.2.1
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem next_after_even_le_frontier (s : GreedySeq) {i : ℕ}
    (heven : 2 ∣ s.a i) : s.a (i+1) ≤ frontier s i := by
  have hi : 1 ≤ i := by
    by_contra h
    have hz : i = 0 := by omega
    rw [hz, s.seed_zero] at heven
    norm_num at heven
  have hp := frontier_spec s i
  apply s.minimal (i+1) (by omega) (frontier s i) hp.1 hp.2.2
  simpa using (show SharedPrime (s.a i) (frontier s i) from
    ⟨2, Nat.prime_two, heven, hp.2.1⟩)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem next_after_even_lt_final_frontier (s : GreedySeq) {i t : ℕ}
    (hit : i < t) (heven : 2 ∣ s.a i) : s.a (i+1) < frontier s t := by
  have hle := (next_after_even_le_frontier s heven).trans
    (frontier_monotone s (by omega : i ≤ t))
  exact lt_of_le_of_ne hle (frontier_ne_used s (by omega))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem early_even_forces_down (s : GreedySeq) {i t : ℕ}
    (hit : i < t) (heven : 2 ∣ s.a i) (hearly : frontier s t < s.a i) :
    frontier s t ≤ s.a i ∧ s.a (i+1) < frontier s t :=
  ⟨hearly.le, next_after_even_lt_final_frontier s hit heven⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem unused_multiple_exists (s : GreedySeq) (q : ℕ) (hq : 0 < q) (t : ℕ) :
    ∃ m, 0 < m ∧ q ∣ m ∧ ¬ UsedBefore s.a (t+1) m := by
  let M := (Finset.range (t+1)).sup s.a
  have hqone : 1 ≤ q := hq
  refine ⟨q*(M+1), Nat.mul_pos hq (by omega), Nat.dvd_mul_right q (M+1), ?_⟩
  rintro ⟨i, hi, he⟩
  have hb : s.a i ≤ M := Finset.le_sup (Finset.mem_range.mpr hi)
  have hmul : M+1 ≤ q*(M+1) := by nlinarith
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def multipleFrontier (s : GreedySeq) (q : ℕ) (hqpos : 0 < q)
    (t : ℕ) : ℕ := by
  classical
  exact Nat.find (unused_multiple_exists s q hqpos t)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem multipleFrontier_spec (s : GreedySeq) (q : ℕ) (hqpos : 0 < q) (t : ℕ) :
    0 < multipleFrontier s q hqpos t ∧ q ∣ multipleFrontier s q hqpos t ∧
      ¬ UsedBefore s.a (t+1) (multipleFrontier s q hqpos t) := by
  classical
  exact Nat.find_spec (unused_multiple_exists s q hqpos t)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem multipleFrontier_le (s : GreedySeq) (q : ℕ) (hqpos : 0 < q)
    (t m : ℕ) (hm : 0 < m) (hqm : q ∣ m)
    (hfree : ¬ UsedBefore s.a (t+1) m) : multipleFrontier s q hqpos t ≤ m := by
  classical
  exact Nat.find_min' (unused_multiple_exists s q hqpos t) ⟨hm, hqm, hfree⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem smaller_multiple_used_before_frontier (s : GreedySeq) (q : ℕ)
    (hqpos : 0 < q) {t m : ℕ} (hm : 0 < m) (hqm : q ∣ m)
    (hlt : m < multipleFrontier s q hqpos t) : UsedBefore s.a (t+1) m := by
  classical
  by_contra hfree
  have := multipleFrontier_le s q hqpos t m hm hqm hfree
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem multipleFrontier_monotone (s : GreedySeq) (q : ℕ) (hqpos : 0 < q) :
    Monotone (multipleFrontier s q hqpos) := by
  intro t u htu
  have hu := multipleFrontier_spec s q hqpos u
  apply multipleFrontier_le s q hqpos t _ hu.1 hu.2.1
  rintro ⟨i, hi, he⟩
  exact hu.2.2 ⟨i, by omega, he⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem next_le_multipleFrontier (s : GreedySeq) {q i : ℕ} (hq : q.Prime)
    (hqi : q ∣ s.a i) : s.a (i+1) ≤ multipleFrontier s q hq.pos i := by
  have hi : 1 ≤ i := by
    by_contra h
    have hz : i = 0 := by omega
    rw [hz, s.seed_zero] at hqi
    have hqone : q = 1 := Nat.dvd_one.mp hqi
    have := hq.two_le
    omega
  have hp := multipleFrontier_spec s q hq.pos i
  apply s.minimal (i+1) (by omega) _ hp.1 hp.2.2
  simpa using (show SharedPrime (s.a i) (multipleFrontier s q hq.pos i) from
    ⟨q, hq, hqi, hp.2.1⟩)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem next_lt_final_multipleFrontier (s : GreedySeq) {q i t : ℕ}
    (hq : q.Prime) (hqi : q ∣ s.a i) (hit : i < t) :
    s.a (i+1) < multipleFrontier s q hq.pos t := by
  have hle := (next_le_multipleFrontier s hq hqi).trans
    (multipleFrontier_monotone s q hq.pos (by omega : i ≤ t))
  apply lt_of_le_of_ne hle
  intro he
  exact (multipleFrontier_spec s q hq.pos t).2.2 ⟨i+1, by omega, he⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def multiple3Frontier (s : GreedySeq) (t : ℕ) : ℕ :=
  multipleFrontier s 3 (by omega) t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem multiple3Frontier_spec (s : GreedySeq) (t : ℕ) :
    0 < multiple3Frontier s t ∧ 3 ∣ multiple3Frontier s t ∧
      ¬ UsedBefore s.a (t+1) (multiple3Frontier s t) := by
  exact multipleFrontier_spec s 3 (by omega) t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem smaller_multiple3_used (s : GreedySeq) {t m : ℕ}
    (hm : 0 < m) (hthree : 3 ∣ m) (hlt : m < multiple3Frontier s t) :
    UsedBefore s.a (t+1) m := by
  exact smaller_multiple_used_before_frontier s 3 (by omega) hm hthree hlt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem multiple3Frontier_monotone (s : GreedySeq) : Monotone (multiple3Frontier s) := by
  exact multipleFrontier_monotone s 3 (by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem multiple6_interval_card_le_earlyEvenCount (s : GreedySeq) (t : ℕ) :
    (Finset.Ico (frontier s t / 6 + 1) ((multiple3Frontier s t + 5) / 6)).card ≤
      earlyEvenCount s t := by
  classical
  unfold earlyEvenCount
  apply Finset.card_le_card_of_injOn (fun k : ℕ => 6*k)
  · intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have he : frontier s t < 6*k := by omega
    have hb : 6*k < multiple3Frontier s t := by omega
    have hu := smaller_multiple3_used s (by omega : 0 < 6*k)
      (⟨2*k, by omega⟩ : 3 ∣ 6*k) hb
    obtain ⟨i, hi, hval⟩ := hu
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, hval⟩, ?_⟩
    exact ⟨⟨3*k, by dsimp; omega⟩, he⟩
  · intro i _ j _ hij
    dsimp at hij
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem multiple3Frontier_le_frontier_add (s : GreedySeq) (t : ℕ) :
    multiple3Frontier s t ≤ frontier s t + 6 * earlyEvenCount s t + 6 := by
  have hc := multiple6_interval_card_le_earlyEvenCount s t
  rw [Nat.card_Ico] at hc
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_advance_of_only_new_even (s : GreedySeq) {u t : ℕ}
    (hut : u ≤ t)
    (hnew : ∀ i, u < i → i ≤ t → 2 ∣ s.a i → s.a i = frontier s u) :
    frontier s t ≤ frontier s u + 2 * earlyEvenCount s u + 2 := by
  classical
  have hc : (Finset.Ico (frontier s u / 2 + 1) (frontier s t / 2)).card ≤
      earlyEvenCount s u := by
    unfold earlyEvenCount
    apply Finset.card_le_card_of_injOn (fun k : ℕ => 2*k)
    · intro k hk
      have hk' := Finset.mem_Ico.mp hk
      have he : frontier s u < 2*k := by omega
      have hb : 2*k < frontier s t := by omega
      have hd : 2 ∣ 2*k := ⟨k, rfl⟩
      obtain ⟨i, hi, hval⟩ := smaller_even_used s (by omega : 0 < 2*k) hd hb
      have hiu : i ≤ u := by
        by_contra h
        have heq := hnew i (by omega) (by omega) (by rw [hval]; exact hd)
        omega
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), hval⟩,
        hd, he⟩
    · intro i _ j _ hij
      dsimp at hij
      omega
  rw [Nat.card_Ico] at hc
  have hmono := frontier_monotone s hut
  obtain ⟨ku, hu⟩ := (frontier_spec s u).2.1
  obtain ⟨kt, ht⟩ := (frontier_spec s t).2.1
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_advance_three (s : GreedySeq) (u : ℕ)
    (hfirst : s.a (u+1) = frontier s u)
    (hsecond : ¬ 2 ∣ s.a (u+2)) (hthird : ¬ 2 ∣ s.a (u+3)) :
    frontier s (u+3) ≤ frontier s u + 2 * earlyEvenCount s u + 2 := by
  apply frontier_advance_of_only_new_even s (by omega : u ≤ u+3)
  intro i hi hit heven
  have hc : i = u+1 ∨ i = u+2 ∨ i = u+3 := by omega
  rcases hc with rfl | rfl | rfl
  · exact hfirst
  · exact False.elim (hsecond heven)
  · exact False.elim (hthird heven)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_advance_prime_tick (s : GreedySeq) (u p : ℕ)
    (hp : p.Prime) (hpodd : p ≠ 2) (he : frontier s u = 2*p)
    (hfirst : s.a (u+1) = 2*p) (hsecond : s.a (u+2) = p)
    (hthird : s.a (u+3) = 3*p) :
    frontier s (u+3) ≤ 2*p + 2 * earlyEvenCount s u + 2 := by
  have hnp : ¬ 2 ∣ p := by
    intro hd
    exact hpodd ((hp.dvd_iff_eq (by omega : 2 ≠ 1)).mp hd)
  have hnp3 : ¬ 2 ∣ 3*p :=
    Nat.prime_two.not_dvd_mul (by decide : ¬ 2 ∣ 3) hnp
  have hb := frontier_advance_three s u (hfirst.trans he.symm)
    (by simpa only [hsecond] using hnp) (by simpa only [hthird] using hnp3)
  simpa only [he] using hb

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_advance_tick_block (s : GreedySeq) {k p : ℕ} (hk : 3 ≤ k)
    (hfirst : s.a (k-2) = 2*p) (hsecond : ¬ 2 ∣ s.a (k-1))
    (hthird : ¬ 2 ∣ s.a k) (he : frontier s (k-3) = 2*p) :
    frontier s k ≤ 2*p + 2 * earlyEvenCount s (k-3) + 2 := by
  have h1 : k-3+1 = k-2 := by omega
  have h2 : k-3+2 = k-1 := by omega
  have h3 : k-3+3 = k := by omega
  have hb := frontier_advance_three s (k-3)
    (by rw [h1]; exact hfirst.trans he.symm)
    (by rwa [h2]) (by rwa [h3])
  simpa only [h3, he] using hb

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def NewPrimeAt (s : GreedySeq) (n p : ℕ) : Prop :=
  p.Prime ∧ p ∣ s.a n ∧ ∀ i < n, ¬ p ∣ s.a i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem newPrime_two_seed (s : GreedySeq) : NewPrimeAt s 1 2 := by
  refine ⟨Nat.prime_two, by rw [s.seed_one], ?_⟩
  intro i hi
  have : i = 0 := by omega
  subst i
  rw [s.seed_zero]
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem newPrime_index (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) : 2 ≤ n := by
  have hp := h.1.two_le
  by_contra hn
  have hc : n = 0 ∨ n = 1 := by omega
  rcases hc with hc | hc <;> subst n
  · have hd := h.2.1
    rw [s.seed_zero] at hd
    have := Nat.le_of_dvd (by omega : 0 < 1) hd
    omega
  · have hd := h.2.1
    rw [s.seed_one] at hd
    have := Nat.le_of_dvd (by omega : 0 < 2) hd
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem newPrime_unused_multiple (s : GreedySeq) {n p k : ℕ}
    (h : NewPrimeAt s n p) : ¬ UsedBefore s.a n (k*p) := by
  rintro ⟨i, hi, he⟩
  apply h.2.2 i hi
  rw [he]
  exact Nat.dvd_mul_left p k

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem term_unused (s : GreedySeq) (n : ℕ) : ¬ UsedBefore s.a n (s.a n) := by
  rintro ⟨i, hi, he⟩
  have := s.injective he
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem firstMultiple_eq_mul (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ s.a (n-1) ∧ s.a n = q*p ∧ q ≠ p := by
  have hn := newPrime_index s h hp2
  obtain ⟨q, hq, hqb, hqm⟩ := s.eligible n hn
  have hqp : q ≠ p := by
    intro he
    subst q
    exact h.2.2 (n-1) (by omega) hqb
  have hprod : q*p ∣ s.a n := by
    obtain ⟨k, hk⟩ := h.2.1
    have hqk : q ∣ k := by
      rcases hq.dvd_mul.mp (hk ▸ hqm) with hqdiv | hqdiv
      · rcases (Nat.dvd_prime h.1).mp hqdiv with he | he
        · exact (hq.ne_one he).elim
        · exact (hqp he).elim
      · exact hqdiv
    obtain ⟨l, hl⟩ := hqk
    refine ⟨l, ?_⟩
    rw [hk, hl]
    ring
  have hlo : q*p ≤ s.a n := Nat.le_of_dvd (s.positive n) hprod
  have hhi : s.a n ≤ q*p := s.minimal n hn (q*p)
    (Nat.mul_pos hq.pos h.1.pos) (newPrime_unused_multiple s h)
    ⟨q, hq, hqb, Nat.dvd_mul_right q p⟩
  exact ⟨q, hq, hqb, le_antisymm hhi hlo, hqp⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem firstMultiple_composite (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) :
    1 < s.a n ∧ ¬ (s.a n).Prime := by
  obtain ⟨q, hq, _, heq, _⟩ := firstMultiple_eq_mul s h hp2
  have hq2 := hq.two_le
  have hp := h.1.two_le
  refine ⟨by rw [heq]; nlinarith, ?_⟩
  apply Nat.not_prime_of_dvd_of_lt h.2.1 hp
  rw [heq]
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem firstMultiple_next_prime (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) : s.a (n+1) = p := by
  have hn := newPrime_index s h hp2
  obtain ⟨q, hq, hqb, heq, hqp⟩ := firstMultiple_eq_mul s h hp2
  have hunused : ¬ UsedBefore s.a (n+1) p := by
    rintro ⟨i, hi, he⟩
    by_cases hin : i < n
    · apply h.2.2 i hin
      rw [he]
    · have hi' : i = n := by omega
      subst i
      rw [he] at heq
      have htwo := hq.two_le
      have hp := h.1.pos
      nlinarith
  have hprev : n+1-1 = n := by omega
  have hle : s.a (n+1) ≤ p := by
    apply s.minimal (n+1) (by omega) p h.1.pos hunused
    rw [hprev]
    exact ⟨p, h.1, h.2.1, dvd_refl p⟩
  obtain ⟨r, hr, hrc, hrnext⟩ := s.eligible (n+1) (by omega)
  rw [hprev, heq] at hrc
  rcases hr.dvd_mul.mp hrc with hrq | hrp
  · rcases (Nat.dvd_prime hq).mp hrq with he | he
    · exact (hr.ne_one he).elim
    · subst r
      have hfree : ¬ UsedBefore s.a n (s.a (n+1)) := by
        rintro ⟨i, hi, hei⟩
        have := s.injective hei
        omega
      have hbad := s.minimal n hn (s.a (n+1)) (s.positive (n+1)) hfree
        ⟨q, hq, hqb, hrnext⟩
      rw [heq] at hbad
      have htwo := hq.two_le
      have hp := h.1.pos
      nlinarith
  · rcases (Nat.dvd_prime h.1).mp hrp with he | he
    · exact (hr.ne_one he).elim
    · subst r
      exact le_antisymm hle (Nat.le_of_dvd (s.positive (n+1)) hrnext)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem smaller_divisor_seen (s : GreedySeq) {n p r : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hr : 0 < r) (hrp : r < p) :
    ∃ i < n, r ∣ s.a i := by
  have hn := newPrime_index s h hp2
  obtain ⟨q, hq, hqb, heq, _⟩ := firstMultiple_eq_mul s h hp2
  by_contra hnone
  have hfree : ¬ UsedBefore s.a n (q*r) := by
    rintro ⟨i, hi, hei⟩
    apply hnone
    refine ⟨i, hi, ?_⟩
    rw [hei]
    exact Nat.dvd_mul_left r q
  have hbad := s.minimal n hn (q*r) (Nat.mul_pos hq.pos hr) hfree
    ⟨q, hq, hqb, Nat.dvd_mul_right q r⟩
  rw [heq] at hbad
  have hqpos := hq.pos
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem prior_prime_lt (s : GreedySeq) {n p i r : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hi : i < n)
    (hr : r.Prime) (hrdiv : r ∣ s.a i) : r < p := by
  by_cases hr2 : r = 2
  · have hp := h.1.two_le
    omega
  by_contra hnot
  have hne : r ≠ p := by
    intro he
    subst r
    exact h.2.2 i hi hrdiv
  have hpr : p < r := by omega
  have hex : ∃ j, r ∣ s.a j := ⟨i, hrdiv⟩
  let j := Nat.find hex
  have hji : j ≤ i := Nat.find_min' hex hrdiv
  have hnewr : NewPrimeAt s j r := by
    refine ⟨hr, Nat.find_spec hex, ?_⟩
    intro k hk
    exact Nat.find_min hex hk
  obtain ⟨k, hkj, hkdiv⟩ := smaller_divisor_seen s hnewr hr2 h.1.pos hpr
  exact h.2.2 k (by omega) hkdiv

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem firstMultiple_factor_lt (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ q ∣ s.a (n-1) ∧ s.a n = q*p := by
  obtain ⟨q, hq, hqb, heq, _⟩ := firstMultiple_eq_mul s h hp2
  have hn := newPrime_index s h hp2
  exact ⟨q, hq, prior_prime_lt s h hp2 (by omega) hq hqb, hqb, heq⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem lower_multiple_used (s : GreedySeq) {n p q k : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hq : q.Prime)
    (hqb : q ∣ s.a (n-1)) (heq : s.a n = q*p)
    (hk : 0 < k) (hkp : k < p) : UsedBefore s.a n (q*k) := by
  by_contra hfree
  have hbad := s.minimal n (newPrime_index s h hp2) (q*k)
    (Nat.mul_pos hq.pos hk) hfree ⟨q, hq, hqb, Nat.dvd_mul_right q k⟩
  rw [heq] at hbad
  have hqpos := hq.pos
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem primeFactor_lt_absent (s : GreedySeq) {p i r : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (habs : ∀ n, ¬ p ∣ s.a n)
    (hr : r.Prime) (hrdiv : r ∣ s.a i) : r < p := by
  by_cases hr2 : r = 2
  · have hp' := hp.two_le
    omega
  by_contra hnot
  have hne : r ≠ p := by
    intro he
    subst r
    exact habs i hrdiv
  have hpr : p < r := by omega
  have hex : ∃ j, r ∣ s.a j := ⟨i, hrdiv⟩
  have hnew : NewPrimeAt s (Nat.find hex) r := by
    refine ⟨hr, Nat.find_spec hex, ?_⟩
    intro k hk
    exact Nat.find_min hex hk
  obtain ⟨k, _, hkdiv⟩ := smaller_divisor_seen s hnew hr2 hp.pos hpr
  exact habs k hkdiv

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem bounded_if_prime_absent (s : GreedySeq) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (habs : ∀ n, ¬ p ∣ s.a n) :
    ∀ n, s.a n < p*p+1 := by
  intro n
  by_cases hn : 2 ≤ n
  · obtain ⟨r, hr, hrprev, _⟩ := s.eligible n hn
    have hrp := primeFactor_lt_absent s hp hp2 habs hr hrprev
    have hfree : ¬ UsedBefore s.a n (r*p) := by
      rintro ⟨i, _, hei⟩
      apply habs i
      rw [hei]
      exact Nat.dvd_mul_left p r
    have hle := s.minimal n hn (r*p) (Nat.mul_pos hr.pos hp.pos) hfree
      ⟨r, hr, hrprev, Nat.dvd_mul_right r p⟩
    nlinarith
  · have hc : n = 0 ∨ n = 1 := by omega
    have hp' := hp.two_le
    rcases hc with hc | hc <;> subst n
    · rw [s.seed_zero]; nlinarith
    · rw [s.seed_one]; nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem every_prime_introduced (s : GreedySeq) {p : ℕ}
    (hp : p.Prime) : ∃ n, NewPrimeAt s n p := by
  by_cases hp2 : p = 2
  · subst p
    exact ⟨1, newPrime_two_seed s⟩
  have hex : ∃ n, p ∣ s.a n := by
    by_contra hnone
    have habs : ∀ n, ¬ p ∣ s.a n := by
      intro n hn
      exact hnone ⟨n, hn⟩
    have hbound := bounded_if_prime_absent s hp hp2 habs
    let f : ℕ → Fin (p*p+1) := fun n => ⟨s.a n, hbound n⟩
    have hf : Function.Injective f := by
      intro i j hij
      apply s.injective
      exact congrArg Fin.val hij
    haveI : Finite ℕ := Finite.of_injective f hf
    exact not_finite ℕ
  refine ⟨Nat.find hex, hp, Nat.find_spec hex, ?_⟩
  intro i hi
  exact Nat.find_min hex hi

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem every_prime_occurs (s : GreedySeq) {p : ℕ}
    (hp : p.Prime) : ∃ n, s.a n = p := by
  by_cases hp2 : p = 2
  · exact ⟨1, s.seed_one.trans hp2.symm⟩
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  exact ⟨n+1, firstMultiple_next_prime s hn hp2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem primeOccurrenceIntro (s : GreedySeq) {i p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (heq : s.a i = p) :
    3 ≤ i ∧ NewPrimeAt s (i-1) p := by
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  have hnext := firstMultiple_next_prime s hn hp2
  have hindex : n+1 = i := s.injective (hnext.trans heq.symm)
  have hn2 := newPrime_index s hn hp2
  refine ⟨by omega, ?_⟩
  have he : i-1 = n := by omega
  simpa [he] using hn

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem newPrime_order (s : GreedySeq) {n m p r : ℕ}
    (hp : NewPrimeAt s n p) (hr : NewPrimeAt s m r) (hpr : p < r) : n < m := by
  have hr2 : r ≠ 2 := by have := hp.1.two_le; omega
  obtain ⟨i, him, hdiv⟩ := smaller_divisor_seen s hr hr2 hp.1.pos hpr
  by_contra hnot
  exact hp.2.2 i (by omega) hdiv

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem every_positive_divisor_has_multiple (s : GreedySeq) {d : ℕ}
    (hd : 0 < d) : ∃ n, d ∣ s.a n := by
  obtain ⟨p, hpd, hp⟩ := Nat.exists_infinite_primes (d+3)
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  obtain ⟨i, _, hi⟩ := smaller_divisor_seen s hn (by omega) hd (by omega)
  exact ⟨i, hi⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem multiples_unbounded (s : GreedySeq) {d : ℕ} (hd : 0 < d) (M : ℕ) :
    ∃ n, d ∣ s.a n ∧ M < s.a n := by
  obtain ⟨n, hn⟩ := every_positive_divisor_has_multiple s
    (Nat.mul_pos hd (by omega : 0 < M+1))
  have hlo := Nat.le_of_dvd (s.positive n) hn
  refine ⟨n, dvd_trans (Nat.dvd_mul_right d (M+1)) hn, ?_⟩
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem every_positive_occurs (s : GreedySeq) {m : ℕ} (hm : 0 < m) :
    ∃ n, s.a n = m := by
  classical
  by_cases hm1 : m = 1
  · exact ⟨0, s.seed_zero.trans hm1.symm⟩
  by_contra hnone
  have hfree : ∀ n, ¬ UsedBefore s.a n m := by
    rintro n ⟨i, _, hi⟩
    exact hnone ⟨i, hi⟩
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  let D := {n : ℕ // m ∣ s.a n}
  have hnext : ∀ n : D, s.a (n.val+1) ≤ m := by
    intro n
    have hn : 1 ≤ n.val := by
      by_contra hn
      have hn0 : n.val = 0 := by omega
      have hd := n.property
      rw [hn0, s.seed_zero] at hd
      have := Nat.le_of_dvd (by omega : 0 < 1) hd
      omega
    apply s.minimal (n.val+1) (by omega) m hm (hfree _)
    have he : n.val+1-1 = n.val := by omega
    rw [he]
    exact ⟨p, hp, dvd_trans hpm n.property, hpm⟩
  let f : D → Fin (m+1) := fun n => ⟨s.a (n.val+1), by have := hnext n; omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    have he : s.a (i.val+1) = s.a (j.val+1) := congrArg Fin.val hij
    have he' := s.injective he
    apply Subtype.ext
    omega
  haveI : Finite D := Finite.of_injective f hf
  letI : Fintype D := Fintype.ofFinite D
  let M := Finset.univ.sup (fun n : D => s.a n.val)
  obtain ⟨n, hdiv, hlarge⟩ := multiples_unbounded s hm M
  have hbound : s.a n ≤ M :=
    Finset.le_sup (f := fun n : D => s.a n.val) (Finset.mem_univ (⟨n, hdiv⟩ : D))
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem positive_occurs_unique (s : GreedySeq) {m : ℕ} (hm : 0 < m) :
    ∃! n, s.a n = m := by
  obtain ⟨n, hn⟩ := every_positive_occurs s hm
  exact ⟨n, hn, fun i hi => s.injective (hi.trans hn.symm)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem actualA_positive_occurs_unique {m : ℕ} (hm : 0 < m) :
    ∃! n, actualA n = m := positive_occurs_unique canonical hm

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem finite_positive_interval_eventually_used (s : GreedySeq) (B : ℕ) :
    ∃ T, ∀ t, T ≤ t → ∀ m, 0 < m → m ≤ B → UsedBefore s.a (t+1) m := by
  classical
  let hit := fun j : ℕ => Nat.find (every_positive_occurs s (Nat.succ_pos j))
  let T := (Finset.range B).sup hit
  refine ⟨T, ?_⟩
  intro t ht m hm hB
  have hindex : m-1 ∈ Finset.range B := Finset.mem_range.mpr (by omega)
  have hbound : hit (m-1) ≤ T := Finset.le_sup hindex
  have hval : s.a (hit (m-1)) = m := by
    have h := Nat.find_spec (every_positive_occurs s (Nat.succ_pos (m-1)))
    have he : m-1+1 = m := by omega
    simpa only [hit, Nat.succ_eq_add_one, he] using h
  exact ⟨hit (m-1), by omega, hval⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_eventually_gt (s : GreedySeq) (B : ℕ) :
    ∃ T, ∀ t, T ≤ t → B < frontier s t := by
  obtain ⟨T, hT⟩ := finite_positive_interval_eventually_used s B
  refine ⟨T, ?_⟩
  intro t ht
  by_contra h
  have hp := frontier_spec s t
  exact hp.2.2 (hT t ht _ hp.1 (by omega))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_unbounded (s : GreedySeq) (B : ℕ) :
    ∃ t, B < frontier s t := by
  obtain ⟨T, hT⟩ := frontier_eventually_gt s B
  exact ⟨T, hT T le_rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_tendsto_atTop (s : GreedySeq) :
    Filter.Tendsto (frontier s) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨T, hT⟩ := frontier_eventually_gt s B
  exact ⟨T, fun t ht => (hT t ht).le⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem actual_frontier_tendsto_atTop :
    Filter.Tendsto (frontier canonical) Filter.atTop Filter.atTop :=
  frontier_tendsto_atTop canonical

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem multipleFrontier_eventually_gt (s : GreedySeq) (q : ℕ)
    (hqpos : 0 < q) (B : ℕ) :
    ∃ T, ∀ t, T ≤ t → B < multipleFrontier s q hqpos t := by
  obtain ⟨T, hT⟩ := finite_positive_interval_eventually_used s B
  refine ⟨T, ?_⟩
  intro t ht
  by_contra h
  have hp := multipleFrontier_spec s q hqpos t
  exact hp.2.2 (hT t ht _ hp.1 (by omega))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem multipleFrontier_tendsto_atTop (s : GreedySeq) (q : ℕ) (hqpos : 0 < q) :
    Filter.Tendsto (multipleFrontier s q hqpos) Filter.atTop Filter.atTop := by
  apply Filter.tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨T, hT⟩ := multipleFrontier_eventually_gt s q hqpos B
  exact ⟨T, fun t ht => (hT t ht).le⟩

namespace Clock

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def usedValues (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (t+1)).image s.a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem mem_usedValues (s : GreedySeq) (t m : ℕ) :
    m ∈ usedValues s t ↔ UsedBefore s.a (t+1) m := by
  classical
  simp only [usedValues, Finset.mem_image, Finset.mem_range, UsedBefore]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem usedValues_card (s : GreedySeq) (t : ℕ) :
    (usedValues s t).card = t+1 := by
  classical
  rw [usedValues, Finset.card_image_of_injective _ s.injective, Finset.card_range]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem usedValues_positive (s : GreedySeq) {t m : ℕ} (hm : m ∈ usedValues s t) :
    0 < m := by
  obtain ⟨i, _, hi⟩ := (mem_usedValues s t m).mp hm
  exact hi ▸ s.positive i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_not_mem_usedValues (s : GreedySeq) (t : ℕ) :
    frontier s t ∉ usedValues s t := by
  intro hm
  exact (frontier_spec s t).2.2 ((mem_usedValues s t _).mp hm)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def usedBelow (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (usedValues s t).filter (fun m => m < frontier s t)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def usedAbove (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (usedValues s t).filter (fun m => frontier s t < m)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def missingBelow (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact Finset.Ico 1 (frontier s t) \ usedValues s t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def oddAbove (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (usedValues s t).filter (fun m => ¬ 2 ∣ m ∧ frontier s t < m)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def missingPrimes (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (missingBelow s t).filter Nat.Prime

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def holes (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (missingBelow s t).filter (fun m => ¬ m.Prime)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def tickAbove (s : GreedySeq) (t : ℕ) (tick : ℕ → Prop) : Finset ℕ := by
  classical
  exact (oddAbove s t).filter tick

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def nonTickOddAbove (s : GreedySeq) (t : ℕ)
    (tick : ℕ → Prop) : Finset ℕ := by
  classical
  exact (oddAbove s t).filter (fun m => ¬ tick m)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem smaller_even_mem_usedValues (s : GreedySeq) {t m : ℕ}
    (hm : 0 < m) (heven : 2 ∣ m) (hlt : m < frontier s t) :
    m ∈ usedValues s t :=
  (mem_usedValues s t m).mpr (smaller_even_used s hm heven hlt)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_le_twice_time_add_two (s : GreedySeq) (t : ℕ) :
    frontier s t ≤ 2*(t+2) := by
  classical
  have hc : (Finset.Ico 1 (frontier s t / 2)).card ≤ (usedValues s t).card := by
    apply Finset.card_le_card_of_injOn (fun k : ℕ => 2*k)
    · intro k hk
      have hk' := Finset.mem_Ico.mp hk
      change 2*k ∈ usedValues s t
      exact smaller_even_mem_usedValues s (by omega) ⟨k, rfl⟩ (by omega)
    · intro i _ j _ hij
      dsimp at hij
      omega
  rw [Nat.card_Ico, usedValues_card] at hc
  obtain ⟨k, hk⟩ := (frontier_spec s t).2.1
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem missingBelow_spec (s : GreedySeq) {t m : ℕ} (hm : m ∈ missingBelow s t) :
    1 < m ∧ m < frontier s t ∧ ¬ 2 ∣ m ∧ ¬ UsedBefore s.a (t+1) m := by
  classical
  obtain ⟨hinterval, hfree⟩ := Finset.mem_sdiff.mp hm
  obtain ⟨hpos, hlt⟩ := Finset.mem_Ico.mp hinterval
  have hnot : ¬ UsedBefore s.a (t+1) m :=
    fun hu => hfree ((mem_usedValues s t m).mpr hu)
  have hne : m ≠ 1 := by
    intro he
    apply hnot
    exact ⟨0, by omega, s.seed_zero.trans he.symm⟩
  refine ⟨by omega, hlt, ?_, hnot⟩
  intro heven
  exact hnot (smaller_even_used s (by omega) heven hlt)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem holes_spec (s : GreedySeq) {t m : ℕ} (hm : m ∈ holes s t) :
    1 < m ∧ ¬ m.Prime ∧ ¬ 2 ∣ m ∧ m < frontier s t ∧
      ¬ UsedBefore s.a (t+1) m := by
  classical
  obtain ⟨hmissing, hnp⟩ := Finset.mem_filter.mp hm
  have hs := missingBelow_spec s hmissing
  exact ⟨hs.1, hnp, hs.2.2.1, hs.2.1, hs.2.2.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem used_below_above_card (s : GreedySeq) (t : ℕ) :
    (usedBelow s t).card + (usedAbove s t).card = t+1 := by
  classical
  have hfilter : (usedValues s t).filter (fun m => ¬ m < frontier s t) =
      usedAbove s t := by
    ext m
    simp only [usedAbove, Finset.mem_filter]
    constructor
    · rintro ⟨hm, hge⟩
      have hne : m ≠ frontier s t := by
        intro he
        exact frontier_not_mem_usedValues s t (he ▸ hm)
      exact ⟨hm, by omega⟩
    · rintro ⟨hm, hgt⟩
      exact ⟨hm, by omega⟩
  have hc := Finset.card_filter_add_card_filter_not (s := usedValues s t)
    (fun m => m < frontier s t)
  rw [hfilter, usedValues_card] at hc
  exact hc

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem used_below_missing_card (s : GreedySeq) (t : ℕ) :
    (usedBelow s t).card + (missingBelow s t).card = frontier s t - 1 := by
  classical
  have heq : usedBelow s t = Finset.Ico 1 (frontier s t) ∩ usedValues s t := by
    ext m
    simp only [usedBelow, Finset.mem_filter, Finset.mem_inter, Finset.mem_Ico]
    constructor
    · rintro ⟨hm, hlt⟩
      exact ⟨⟨usedValues_positive s hm, hlt⟩, hm⟩
    · rintro ⟨⟨_, hlt⟩, hm⟩
      exact ⟨hm, hlt⟩
  have hc := Finset.card_sdiff_add_card_inter (Finset.Ico 1 (frontier s t))
    (usedValues s t)
  rw [← heq, Nat.card_Ico] at hc
  change (missingBelow s t).card + (usedBelow s t).card = frontier s t - 1 at hc
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem even_odd_above_card (s : GreedySeq) (t : ℕ) :
    earlyEvenCount s t + (oddAbove s t).card = (usedAbove s t).card := by
  classical
  have heq : (usedAbove s t).filter (fun m => 2 ∣ m) =
      (usedValues s t).filter (fun m => 2 ∣ m ∧ frontier s t < m) := by
    ext m
    simp only [usedAbove, Finset.mem_filter]
    tauto
  have hoq : (usedAbove s t).filter (fun m => ¬ 2 ∣ m) = oddAbove s t := by
    ext m
    simp only [usedAbove, oddAbove, Finset.mem_filter]
    tauto
  have hc := Finset.card_filter_add_card_filter_not (s := usedAbove s t) (fun m => 2 ∣ m)
  rw [heq, hoq] at hc
  exact hc

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem missing_prime_holes_card (s : GreedySeq) (t : ℕ) :
    (missingPrimes s t).card + (holes s t).card = (missingBelow s t).card := by
  classical
  exact Finset.card_filter_add_card_filter_not (s := missingBelow s t) Nat.Prime

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem tick_nontick_odd_above_card (s : GreedySeq) (t : ℕ) (tick : ℕ → Prop) :
    (tickAbove s t tick).card + (nonTickOddAbove s t tick).card = (oddAbove s t).card := by
  classical
  exact Finset.card_filter_add_card_filter_not (s := oddAbove s t) tick

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem clock_balance (s : GreedySeq) (t : ℕ) :
    t+1 + (missingBelow s t).card + 1 =
      frontier s t + earlyEvenCount s t + (oddAbove s t).card := by
  have hused := used_below_above_card s t
  have hmissing := used_below_missing_card s t
  have habove := even_odd_above_card s t
  have hp := (frontier_spec s t).1
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem clock_identity (s : GreedySeq) (t : ℕ) :
    (frontier s t : ℤ) - ((t+1 : ℕ) : ℤ) =
      1 + ((missingBelow s t).card : ℤ) - (earlyEvenCount s t : ℤ) -
        ((oddAbove s t).card : ℤ) := by
  have h := clock_balance s t
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem clock_identity_prime_holes (s : GreedySeq) (t : ℕ) :
    (frontier s t : ℤ) - ((t+1 : ℕ) : ℤ) =
      1 + ((missingPrimes s t).card : ℤ) + ((holes s t).card : ℤ) -
        (earlyEvenCount s t : ℤ) - ((oddAbove s t).card : ℤ) := by
  have h := clock_identity s t
  have hp := missing_prime_holes_card s t
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem clock_identity_with_ticks (s : GreedySeq) (t : ℕ) (tick : ℕ → Prop) :
    (frontier s t : ℤ) - ((t+1 : ℕ) : ℤ) =
      1 + ((missingPrimes s t).card : ℤ) - ((tickAbove s t tick).card : ℤ) +
        ((holes s t).card : ℤ) - (earlyEvenCount s t : ℤ) -
        ((nonTickOddAbove s t tick).card : ℤ) := by
  have h := clock_identity_prime_holes s t
  have ht := tick_nontick_odd_above_card s t tick
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem clock_identity_from_interval_counts (s : GreedySeq) (t : ℕ)
    (tick : ℕ → Prop) (primeInterval tickInterval primeError tickError : ℕ)
    (hprime : (missingPrimes s t).card = primeInterval + primeError)
    (htick : (tickAbove s t tick).card + tickError = tickInterval) :
    (frontier s t : ℤ) - ((t+1 : ℕ) : ℤ) =
      1 + (primeInterval : ℤ) - (tickInterval : ℤ) + ((holes s t).card : ℤ) -
        (earlyEvenCount s t : ℤ) - ((nonTickOddAbove s t tick).card : ℤ) +
        ((primeError + tickError : ℕ) : ℤ) := by
  have h := clock_identity_with_ticks s t tick
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem missingPrimes_card_le_primeCounting (s : GreedySeq) (t : ℕ) :
    (missingPrimes s t).card ≤ Nat.primeCounting (frontier s t) := by
  classical
  calc
    (missingPrimes s t).card ≤ ((frontier s t + 1).primesBelow).card := by
      apply Finset.card_le_card
      intro m hm
      obtain ⟨hmissing, hp⟩ := Finset.mem_filter.mp hm
      have hs := missingBelow_spec s hmissing
      exact Nat.mem_primesBelow.mpr ⟨by omega, hp⟩
    _ = Nat.primeCounting (frontier s t) := by
      rw [Nat.primesBelow_card_eq_primeCounting']
      rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem nonTickOddAbove_card_le_span (s : GreedySeq) (t : ℕ)
    (tick : ℕ → Prop) (Top : ℕ)
    (hTop : ∀ m ∈ nonTickOddAbove s t tick, m ≤ Top) :
    (nonTickOddAbove s t tick).card ≤ Top - frontier s t := by
  classical
  calc
    (nonTickOddAbove s t tick).card ≤ (Finset.Ioc (frontier s t) Top).card := by
      apply Finset.card_le_card
      intro m hm
      have hodd := (Finset.mem_filter.mp hm).1
      have hhigh := (Finset.mem_filter.mp hodd).2.2
      exact Finset.mem_Ioc.mpr ⟨hhigh, hTop m hm⟩
    _ = Top - frontier s t := Nat.card_Ioc (frontier s t) Top

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem clock_abs_le_counts (s : GreedySeq) (t : ℕ) (tick : ℕ → Prop) :
    |(frontier s t : ℤ) - ((t+1 : ℕ) : ℤ)| ≤
      1 + ((missingPrimes s t).card : ℤ) + ((holes s t).card : ℤ) +
        (earlyEvenCount s t : ℤ) + ((tickAbove s t tick).card : ℤ) +
        ((nonTickOddAbove s t tick).card : ℤ) := by
  have h := clock_identity_with_ticks s t tick
  apply abs_le.mpr
  constructor <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem clock_abs_le_prime_and_span (s : GreedySeq) (t : ℕ)
    (tick : ℕ → Prop) (Top : ℕ)
    (hTick : (tickAbove s t tick).card ≤ Nat.primeCounting (frontier s t))
    (hTop : ∀ m ∈ nonTickOddAbove s t tick, m ≤ Top) :
    |(frontier s t : ℤ) - ((t+1 : ℕ) : ℤ)| ≤
      1 + 2 * (Nat.primeCounting (frontier s t) : ℤ) + ((holes s t).card : ℤ) +
        (earlyEvenCount s t : ℤ) + ((Top - frontier s t : ℕ) : ℤ) := by
  have h := clock_abs_le_counts s t tick
  have hp := missingPrimes_card_le_primeCounting s t
  have hspan := nonTickOddAbove_card_le_span s t tick Top hTop
  omega

end Clock
end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem unused_prime_multiple_exists (s : GreedySeq) (t p : ℕ) (hp : 0 < p) :
    ∃ m, 0 < m ∧ p ∣ m ∧ ¬ UsedBefore s.a (t+1) m := by
  let M := (Finset.range (t+1)).sup s.a
  refine ⟨p*(M+1), Nat.mul_pos hp (by omega), Nat.dvd_mul_right p (M+1), ?_⟩
  rintro ⟨i, hi, he⟩
  have hb : s.a i ≤ M := Finset.le_sup (Finset.mem_range.mpr hi)
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def leastUnusedMultiple (s : GreedySeq) (t p : ℕ) (hp : 0 < p) : ℕ := by
  classical
  exact Nat.find (unused_prime_multiple_exists s t p hp)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem leastUnusedMultiple_spec (s : GreedySeq) (t p : ℕ) (hp : 0 < p) :
    0 < leastUnusedMultiple s t p hp ∧ p ∣ leastUnusedMultiple s t p hp ∧
      ¬ UsedBefore s.a (t+1) (leastUnusedMultiple s t p hp) := by
  classical
  exact Nat.find_spec (unused_prime_multiple_exists s t p hp)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem leastUnusedMultiple_le (s : GreedySeq) {t p m : ℕ} (hp : 0 < p)
    (hm : 0 < m) (hdiv : p ∣ m) (hfree : ¬ UsedBefore s.a (t+1) m) :
    leastUnusedMultiple s t p hp ≤ m := by
  classical
  exact Nat.find_min' (unused_prime_multiple_exists s t p hp) ⟨hm, hdiv, hfree⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem next_le_leastUnusedMultiple (s : GreedySeq) {t p : ℕ}
    (ht : 1 ≤ t) (hp : p.Prime) (hdiv : p ∣ s.a t) :
    s.a (t+1) ≤ leastUnusedMultiple s t p hp.pos := by
  have hb := leastUnusedMultiple_spec s t p hp.pos
  apply s.minimal (t+1) (by omega) _ hb.1 hb.2.2
  have he : t+1-1 = t := by omega
  rw [he]
  exact ⟨p, hp, hdiv, hb.2.1⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem after_prime_eq_leastUnusedMultiple (s : GreedySeq) {t p : ℕ}
    (ht : 1 ≤ t) (hp : p.Prime) (heq : s.a t = p) :
    s.a (t+1) = leastUnusedMultiple s t p hp.pos := by
  apply le_antisymm (next_le_leastUnusedMultiple s ht hp (heq ▸ dvd_refl p))
  apply leastUnusedMultiple_le s hp.pos (s.positive _) _ (term_unused s _)
  obtain ⟨r, hr, hrprev, hrnext⟩ := s.eligible (t+1) (by omega)
  have he : t+1-1 = t := by omega
  rw [he, heq] at hrprev
  rcases (Nat.dvd_prime hp).mp hrprev with he | he
  · exact (hr.ne_one he).elim
  · simpa [he] using hrnext

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem after_prime_eq_multiple (s : GreedySeq) {t p k : ℕ}
    (ht : 1 ≤ t) (hp : p.Prime) (heq : s.a t = p) (hk : 0 < k)
    (hfree : ¬ UsedBefore s.a (t+1) (k*p))
    (hsmall : ∀ j, 0 < j → j < k → UsedBefore s.a (t+1) (j*p)) :
    s.a (t+1) = k*p := by
  have hprev : t+1-1 = t := by omega
  have hle : s.a (t+1) ≤ k*p := by
    apply s.minimal (t+1) (by omega) _ (Nat.mul_pos hk hp.pos) hfree
    rw [hprev, heq]
    exact ⟨p, hp, dvd_refl p, Nat.dvd_mul_left p k⟩
  obtain ⟨r, hr, hrprev, hrnext⟩ := s.eligible (t+1) (by omega)
  rw [hprev, heq] at hrprev
  have hrp : r = p := by
    rcases (Nat.dvd_prime hp).mp hrprev with he | he
    · exact (hr.ne_one he).elim
    · exact he
  subst r
  obtain ⟨j, hj⟩ := hrnext
  have hpos := s.positive (t+1)
  have hp0 := hp.pos
  have hj0 : 0 < j := by
    by_contra h
    have hjz : j = 0 := by omega
    rw [hjz, Nat.mul_zero] at hj
    omega
  have hjk : k ≤ j := by
    by_contra h
    have hu := hsmall j hj0 (by omega)
    apply term_unused s (t+1)
    simpa [hj, Nat.mul_comm] using hu
  apply le_antisymm hle
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem prime_multiples_after_prime (s : GreedySeq) {n p q x : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (heq : s.a n = q*p)
    (hx : p ∣ x) :
    UsedBefore s.a (n+2) x ↔ x = q*p ∨ x = p := by
  have hnext := firstMultiple_next_prime s h hp2
  constructor
  · rintro ⟨i, hi, hei⟩
    by_cases hin : i < n
    · exact (h.2.2 i hin (hei ▸ hx)).elim
    · have hc : i = n ∨ i = n+1 := by omega
      rcases hc with hc | hc <;> subst i
      · exact Or.inl (hei.symm.trans heq)
      · exact Or.inr (hei.symm.trans hnext)
  · rintro (hx | hx)
    · exact ⟨n, by omega, heq.trans hx.symm⟩
    · exact ⟨n+1, by omega, hnext.trans hx.symm⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem firstMultiple_next_three_of_twice (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (heq : s.a n = 2*p) :
    s.a (n+2) = 3*p := by
  have hp0 := h.1.pos
  have hnext := firstMultiple_next_prime s h hp2
  have hfree : ¬ UsedBefore s.a (n+2) (3*p) := by
    rw [prime_multiples_after_prime s h hp2 heq (Nat.dvd_mul_left p 3)]
    omega
  have hsmall : ∀ j, 0 < j → j < 3 → UsedBefore s.a (n+2) (j*p) := by
    intro j hj hj3
    have hc : j = 1 ∨ j = 2 := by omega
    rcases hc with hc | hc <;> subst j
    · exact ⟨n+1, by omega, by simpa using hnext⟩
    · exact ⟨n, by omega, heq⟩
  have hr := after_prime_eq_multiple s (t := n+1) (by omega) h.1 hnext
    (by omega : 0 < 3) hfree hsmall
  simpa [Nat.add_assoc] using hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem firstMultiple_next_twice_of_not_twice (s : GreedySeq) {n p q : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hq2 : q ≠ 2)
    (heq : s.a n = q*p) : s.a (n+2) = 2*p := by
  have hp0 := h.1.pos
  have hnext := firstMultiple_next_prime s h hp2
  have hfree : ¬ UsedBefore s.a (n+2) (2*p) := by
    rw [prime_multiples_after_prime s h hp2 heq (Nat.dvd_mul_left p 2)]
    rintro (he | he)
    · have : q = 2 := by nlinarith
      exact hq2 this
    · omega
  have hsmall : ∀ j, 0 < j → j < 2 → UsedBefore s.a (n+2) (j*p) := by
    intro j hj hj2
    have : j = 1 := by omega
    subst j
    exact ⟨n+1, by omega, by simpa using hnext⟩
  have hr := after_prime_eq_multiple s (t := n+1) (by omega) h.1 hnext
    (by omega : 0 < 2) hfree hsmall
  simpa [Nat.add_assoc] using hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem prime_multiples_after_tick (s : GreedySeq) {n p x : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (heq : s.a n = 2*p) (hx : p ∣ x) :
    UsedBefore s.a (n+3) x ↔ x = 2*p ∨ x = p ∨ x = 3*p := by
  have htick := firstMultiple_next_three_of_twice s h hp2 heq
  constructor
  · rintro ⟨i, hi, hei⟩
    by_cases hin : i < n+2
    · have hu := (prime_multiples_after_prime s h hp2 heq hx).mp ⟨i, hin, hei⟩
      rcases hu with hu | hu
      · exact Or.inl hu
      · exact Or.inr (Or.inl hu)
    · have : i = n+2 := by omega
      subst i
      exact Or.inr (Or.inr (hei.symm.trans htick))
  · rintro (hx | hx | hx)
    · exact ⟨n, by omega, heq.trans hx.symm⟩
    · exact ⟨n+1, by omega, (firstMultiple_next_prime s h hp2).trans hx.symm⟩
    · exact ⟨n+2, by omega, htick.trans hx.symm⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem leastUnusedMultiple_after_tick (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (heq : s.a n = 2*p) :
    leastUnusedMultiple s (n+2) p h.1.pos = 4*p := by
  have hp0 := h.1.pos
  have hfree : ¬ UsedBefore s.a (n+3) (4*p) := by
    rw [prime_multiples_after_tick s h hp2 heq (Nat.dvd_mul_left p 4)]
    omega
  have hle : leastUnusedMultiple s (n+2) p h.1.pos ≤ 4*p := by
    apply leastUnusedMultiple_le s h.1.pos (by omega) (Nat.dvd_mul_left p 4)
    simpa [Nat.add_assoc] using hfree
  have hb := leastUnusedMultiple_spec s (n+2) p h.1.pos
  obtain ⟨k, hk⟩ := hb.2.1
  have hk4 : 4 ≤ k := by
    by_contra hnot
    have hk0 : 0 < k := by
      by_contra h
      have hkz : k = 0 := by omega
      rw [hkz, Nat.mul_zero] at hk
      omega
    have hu : UsedBefore s.a (n+3) (p*k) := by
      apply (prime_multiples_after_tick s h hp2 heq (Nat.dvd_mul_right p k)).mpr
      have hc : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hc with hc | hc | hc <;> subst k <;> simp [Nat.mul_comm]
    apply hb.2.2
    simpa [hk, Nat.add_assoc] using hu
  apply le_antisymm hle
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem firstMultiple_eq_twice_iff_even_predecessor (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) :
    s.a n = 2*p ↔ 2 ∣ s.a (n-1) := by
  have hn := newPrime_index s h hp2
  constructor
  · intro heq
    obtain ⟨q, hq, hqb, hqnext⟩ := s.eligible n hn
    rw [heq] at hqnext
    rcases hq.dvd_mul.mp hqnext with hqdiv | hqdiv
    · rcases (Nat.dvd_prime Nat.prime_two).mp hqdiv with he | he
      · exact (hq.ne_one he).elim
      · simpa [he] using hqb
    · rcases (Nat.dvd_prime h.1).mp hqdiv with he | he
      · exact (hq.ne_one he).elim
      · subst q
        exact (h.2.2 (n-1) (by omega) hqb).elim
  · intro heven
    have hle := s.minimal n hn (2*p) (by have := h.1.pos; omega)
      (newPrime_unused_multiple s h) ⟨2, Nat.prime_two, heven, Nat.dvd_mul_right 2 p⟩
    obtain ⟨q, hq, _, heq, _⟩ := firstMultiple_eq_mul s h hp2
    have hq2 := hq.two_le
    have hp0 := h.1.pos
    nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem firstMultiple_frontier_of_twice (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (heq : s.a n = 2*p) :
    frontier s (n-1) = 2*p := by
  classical
  have hn := newPrime_index s h hp2
  have ht : n-1+1 = n := by omega
  have heven := (firstMultiple_eq_twice_iff_even_predecessor s h hp2).mp heq
  have hf := frontier_spec s (n-1)
  have hle : frontier s (n-1) ≤ 2*p := by
    apply Nat.find_min' (unused_even_exists s (n-1))
    refine ⟨by have := h.1.pos; omega, Nat.dvd_mul_right 2 p, ?_⟩
    rw [ht]
    exact newPrime_unused_multiple s h
  have hge : s.a n ≤ frontier s (n-1) := by
    apply s.minimal n hn _ hf.1
    · simpa [ht] using hf.2.2
    · exact ⟨2, Nat.prime_two, heven, hf.2.1⟩
  rw [heq] at hge
  exact le_antisymm hle hge

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem firstMultiple_three_eq_six (s : GreedySeq) {n : ℕ}
    (h : NewPrimeAt s n 3) : s.a n = 6 := by
  obtain ⟨q, hq, hq3, _, heq⟩ := firstMultiple_factor_lt s h (by omega)
  have hq2 := hq.two_le
  have : q = 2 := by omega
  simpa [this] using heq

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def progressionIndices (e v d : ℕ) : Finset ℕ :=
  Finset.Ico (e / d + 1) ((v - 1) / d + 1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem progressionIndices_bounds {e v d j : ℕ} (hd : 0 < d)
    (hj : j ∈ progressionIndices e v d) : e < d*j ∧ d*j < v := by
  have hj' := Finset.mem_Ico.mp hj
  have hl := Nat.lt_mul_div_succ e hd
  have hlo : d * (e/d+1) ≤ d*j := Nat.mul_le_mul_left d hj'.1
  have hji : j ≤ (v-1)/d := by omega
  have hhi := (Nat.le_div_iff_mul_le hd).mp hji
  have hjpos : 0 < j := lt_of_lt_of_le (Nat.zero_lt_succ _) hj'.1
  have hprod : 0 < d*j := Nat.mul_pos hd hjpos
  have hhi' : d*j ≤ v-1 := by simpa only [Nat.mul_comm] using hhi
  have hvpos : 0 < v := lt_of_lt_of_le hprod (hhi'.trans (Nat.sub_le v 1))
  exact ⟨hl.trans_le hlo, hhi'.trans_lt (Nat.sub_lt hvpos (by omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem progression_span_le {e v d K : ℕ} (hd : 0 < d)
    (hc : (progressionIndices e v d).card ≤ K) : v ≤ e + d*(K+1) := by
  by_cases hve : v ≤ e
  · omega
  have hev : e ≤ v-1 := by omega
  have hdiv : e/d ≤ (v-1)/d := Nat.div_le_div_right hev
  rw [progressionIndices, Nat.card_Ico] at hc
  have hfloor : (v-1)/d ≤ e/d+K := by omega
  have hmul := Nat.mul_le_mul_left d (Nat.add_le_add_right hfloor 1)
  have hupper := Nat.lt_mul_div_succ (v-1) hd
  have hlower := Nat.div_mul_le_self e d
  rw [Nat.mul_comm (e/d) d] at hlower
  have hvle : v ≤ d*((v-1)/d+1) := by omega
  calc
    v ≤ d*((v-1)/d+1) := hvle
    _ ≤ d*(e/d+K+1) := hmul
    _ = d*(e/d) + d*(K+1) := by ring
    _ ≤ e + d*(K+1) := Nat.add_le_add_right hlower _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.even_multiple_interval_card_le (s : GreedySeq)
    {n t q : ℕ} (hn : 2 ≤ n) (hnt : n ≤ t+1)
    (hq : q.Prime) (hqb : q ∣ s.a (n-1)) :
    (progressionIndices (frontier s t) (s.a n) (2*q)).card ≤
      earlyEvenCount s t := by
  classical
  have hd : 0 < 2*q := Nat.mul_pos (by omega) hq.pos
  unfold earlyEvenCount
  apply Finset.card_le_card_of_injOn (fun j : ℕ => (2*q)*j)
  · intro j hj
    obtain ⟨he, hv⟩ := progressionIndices_bounds hd hj
    have hqdiv : q ∣ (2*q)*j := by
      exact dvd_mul_of_dvd_left (Nat.dvd_mul_left q 2) j
    obtain ⟨i, hi, hval⟩ := smaller_multiple_used s hn hq hqb
      (by omega : 0 < (2*q)*j) hqdiv hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), hval⟩, ?_⟩
    exact ⟨dvd_mul_of_dvd_left (Nat.dvd_mul_right 2 q) j, he⟩
  · intro i _ j _ hij
    dsimp at hij
    nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.term_le_frontier_add (s : GreedySeq)
    {n t q : ℕ} (hn : 2 ≤ n) (hnt : n ≤ t+1)
    (hq : q.Prime) (hqb : q ∣ s.a (n-1)) :
    s.a n ≤ frontier s t + 2*q*(earlyEvenCount s t+1) :=
  progression_span_le (Nat.mul_pos (by omega) hq.pos)
    (s.even_multiple_interval_card_le hn hnt hq hqb)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.term_span_le (s : GreedySeq)
    {n t q : ℕ} (hn : 2 ≤ n) (hnt : n ≤ t+1)
    (hq : q.Prime) (hqb : q ∣ s.a (n-1)) :
    s.a n - frontier s t ≤ 2*q*(earlyEvenCount s t+1) := by
  have := s.term_le_frontier_add hn hnt hq hqb
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem actualA_span_le {n t q : ℕ} (hn : 2 ≤ n) (hnt : n ≤ t+1)
    (hq : q.Prime) (hqb : q ∣ actualA (n-1)) :
    actualA n - frontier canonical t ≤ 2*q*(earlyEvenCount canonical t+1) :=
  canonical.term_span_le hn hnt hq hqb

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.term_span_le_six (s : GreedySeq)
    {n t : ℕ} (hn : 2 ≤ n) (hnt : n ≤ t+1) (hthree : 3 ∣ s.a (n-1)) :
    s.a n - frontier s t ≤ 6*(earlyEvenCount s t+1) := by
  simpa using s.term_span_le hn hnt Nat.prime_three hthree

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem quadratic_span_bound {e k v : ℝ} (he : 0 ≤ e) (hk : 0 ≤ k)
    (hv : 0 ≤ v) (hspan : v-e ≤ 2*k*Real.sqrt v) :
    v-e ≤ 2*k^2 + 2*k*Real.sqrt (k^2+e) := by
  have hsnon := Real.sqrt_nonneg v
  have hqnon := Real.sqrt_nonneg (k^2+e)
  have hsq := Real.sq_sqrt hv
  have hq := Real.sq_sqrt (show 0 ≤ k^2+e by nlinarith [sq_nonneg k])
  have hroot : Real.sqrt v ≤ k+Real.sqrt (k^2+e) := by
    by_contra h
    have hbig : k+Real.sqrt (k^2+e) < Real.sqrt v := lt_of_not_ge h
    have hdiff : 0 < Real.sqrt v-k-Real.sqrt (k^2+e) := by linarith
    have hsum : 0 < Real.sqrt v-k+Real.sqrt (k^2+e) := by linarith
    have hprod := mul_pos hdiff hsum
    nlinarith
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem six_mul_le_quadratic {e k : ℝ} (he : 9 ≤ e) (hk : 1 ≤ k) :
    6*k ≤ 2*k^2+2*k*Real.sqrt (k^2+e) := by
  have hs := Real.sqrt_nonneg (k^2+e)
  have hsq := Real.sq_sqrt (show 0 ≤ k^2+e by nlinarith [sq_nonneg k])
  have hthree : 3 ≤ Real.sqrt (k^2+e) := by nlinarith
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.quadratic_span_of_prime_square_bound (s : GreedySeq)
    {n t q : ℕ} (hn : 2 ≤ n) (hnt : n ≤ t+1)
    (hq : q.Prime) (hqb : q ∣ s.a (n-1)) (hqsq : q^2 ≤ s.a n) :
    (s.a n : ℝ) - (frontier s t : ℝ) ≤
      2 * (earlyEvenCount s t + 1 : ℕ)^2 +
      2 * (earlyEvenCount s t + 1 : ℕ) *
        Real.sqrt ((earlyEvenCount s t + 1 : ℕ)^2 + (frontier s t : ℝ)) := by
  have hspan := s.term_le_frontier_add hn hnt hq hqb
  have hrreal : (q : ℝ)^2 ≤ (s.a n : ℝ) := by exact_mod_cast hqsq
  have hv : (0 : ℝ) ≤ (s.a n : ℝ) := Nat.cast_nonneg _
  have hrbound : (q : ℝ) ≤ Real.sqrt (s.a n) := by
    have := Real.sqrt_nonneg (s.a n : ℝ)
    have := Real.sq_sqrt hv
    have := Nat.cast_nonneg (α := ℝ) q
    nlinarith
  have hspanreal : (s.a n : ℝ) ≤ (frontier s t : ℝ) +
      2 * (q : ℝ) * (earlyEvenCount s t + 1 : ℕ) := by
    exact_mod_cast hspan
  apply quadratic_span_bound (Nat.cast_nonneg _) (Nat.cast_nonneg _) hv
  have := mul_nonneg (sub_nonneg.mpr hrbound)
    (Nat.cast_nonneg (α := ℝ) (earlyEvenCount s t + 1))
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.composite_predecessor_quadratic_span (s : GreedySeq)
    {n t : ℕ} (hn : 2 ≤ n) (hnt : n ≤ t+1)
    (hcomp : 1 < s.a (n-1) ∧ ¬ (s.a (n-1)).Prime)
    (hpred : s.a (n-1) ≤ s.a n) :
    (s.a n : ℝ) - (frontier s t : ℝ) ≤
      2 * (earlyEvenCount s t + 1 : ℕ)^2 +
      2 * (earlyEvenCount s t + 1 : ℕ) *
        Real.sqrt ((earlyEvenCount s t + 1 : ℕ)^2 + (frontier s t : ℝ)) :=
  s.quadratic_span_of_prime_square_bound hn hnt
    (Nat.minFac_prime (by omega : s.a (n-1) ≠ 1)) (Nat.minFac_dvd _)
    ((Nat.minFac_sq_le_self (s.positive (n-1)) hcomp.2).trans hpred)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.quadratic_span_of_local_cases (s : GreedySeq)
    {n t : ℕ} (hn : 2 ≤ n) (hnt : n ≤ t+1) (he : 9 ≤ frontier s t)
    (hcases : 3 ∣ s.a (n-1) ∨
      (1 < s.a (n-1) ∧ ¬ (s.a (n-1)).Prime) ∧ s.a (n-1) ≤ s.a n) :
    (s.a n : ℝ) - (frontier s t : ℝ) ≤
      2 * (earlyEvenCount s t + 1 : ℕ)^2 +
      2 * (earlyEvenCount s t + 1 : ℕ) *
        Real.sqrt ((earlyEvenCount s t + 1 : ℕ)^2 + (frontier s t : ℝ)) := by
  rcases hcases with hthree | ⟨hcomp, hpred⟩
  · have hspan := s.term_le_frontier_add hn hnt Nat.prime_three hthree
    have hspanreal : (s.a n : ℝ) ≤ (frontier s t : ℝ) +
        6 * (earlyEvenCount s t + 1 : ℕ) := by exact_mod_cast hspan
    have he' : (9 : ℝ) ≤ (frontier s t : ℝ) := by exact_mod_cast he
    have hk : (1 : ℝ) ≤ (earlyEvenCount s t + 1 : ℕ) := by
      exact_mod_cast (show 1 ≤ earlyEvenCount s t+1 by omega)
    have hquad := six_mul_le_quadratic he' hk
    exact le_trans (by linarith : (s.a n : ℝ) - (frontier s t : ℝ) ≤
      6 * (earlyEvenCount s t + 1 : ℕ)) hquad
  · exact s.composite_predecessor_quadratic_span hn hnt hcomp hpred

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def spanTickValue (m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ m = 3*p

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def nonTickTop (s : GreedySeq) (t : ℕ) : ℕ := by
  classical
  exact ((Finset.range (t+1)).filter (fun i => ¬ spanTickValue (s.a i))).sup s.a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem nonTick_le_top (s : GreedySeq) {i t : ℕ} (hi : i ≤ t)
    (hnot : ¬ spanTickValue (s.a i)) : s.a i ≤ nonTickTop s t := by
  classical
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnot⟩)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem nonTickTop_attained (s : GreedySeq) (t : ℕ) :
    ∃ i, i ≤ t ∧ ¬ spanTickValue (s.a i) ∧ nonTickTop s t = s.a i := by
  classical
  let I := (Finset.range (t+1)).filter (fun i => ¬ spanTickValue (s.a i))
  have hzero : 0 ∈ I := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [s.seed_zero]
    rintro ⟨p, hp, _, heq⟩
    have := hp.two_le
    omega
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup I ⟨0, hzero⟩ s.a
  obtain ⟨hir, hnot⟩ := Finset.mem_filter.mp hi
  exact ⟨i, by have := Finset.mem_range.mp hir; omega, hnot, heq⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.odd_prime_successor_tick_of_pattern (s : GreedySeq)
    (hpattern : ∀ n p, NewPrimeAt s n p → p ≠ 2 → s.a n = 2*p)
    {i : ℕ} (hp : (s.a i).Prime) (hp2 : s.a i ≠ 2) :
    spanTickValue (s.a (i+1)) := by
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  have hi : n+1 = i := s.injective (firstMultiple_next_prime s hn hp2)
  have hfirst := hpattern n (s.a i) hn hp2
  have htick := firstMultiple_next_three_of_twice s hn hp2 hfirst
  have hnext : n+2 = i+1 := by omega
  exact ⟨s.a i, hp, hp2, by rwa [hnext] at htick⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.nonTickTop_quadratic_of_prime_successors (s : GreedySeq)
    (t : ℕ) (he : 9 ≤ frontier s t)
    (hnext : ∀ i, i < t → (s.a i).Prime → s.a i ≠ 2 →
      spanTickValue (s.a (i+1))) :
    (nonTickTop s t : ℝ) - (frontier s t : ℝ) ≤
      2 * (earlyEvenCount s t + 1 : ℕ)^2 +
      2 * (earlyEvenCount s t + 1 : ℕ) *
        Real.sqrt ((earlyEvenCount s t + 1 : ℕ)^2 + (frontier s t : ℝ)) := by
  by_cases htop : nonTickTop s t ≤ frontier s t
  · have htopreal : (nonTickTop s t : ℝ) ≤ (frontier s t : ℝ) := by
      exact_mod_cast htop
    have hnon := Real.sqrt_nonneg
      ((earlyEvenCount s t + 1 : ℕ)^2 + (frontier s t : ℝ))
    have hk := Nat.cast_nonneg (α := ℝ) (earlyEvenCount s t+1)
    nlinarith [sq_nonneg ((earlyEvenCount s t+1 : ℕ) : ℝ)]
  obtain ⟨n, hnt, hnot, hval⟩ := nonTickTop_attained s t
  have hlarge : frontier s t < s.a n := by omega
  have hn : 2 ≤ n := by
    by_contra h
    have hc : n = 0 ∨ n = 1 := by omega
    rcases hc with hc | hc
    · rw [hc, s.seed_zero] at hlarge
      omega
    · rw [hc, s.seed_one] at hlarge
      omega
  have hnprev : n-1+1 = n := by omega
  have hprevobs : n-1 ≤ t := by omega
  have hodd : ¬ 2 ∣ s.a (n-1) := by
    intro heven
    have hsmall := next_after_even_le_frontier s heven
    rw [hnprev] at hsmall
    have hmono := frontier_monotone s hprevobs
    omega
  have hneone : s.a (n-1) ≠ 1 := by
    intro hone
    have hindex : n-1 = 0 := s.injective (hone.trans s.seed_zero.symm)
    omega
  have hqsq : (s.a (n-1)).minFac^2 ≤ s.a n := by
    by_cases htick : spanTickValue (s.a (n-1))
    · obtain ⟨p, _, _, hmul⟩ := htick
      have hd : 3 ∣ s.a (n-1) := hmul ▸ Nat.dvd_mul_right 3 p
      have hqthree := Nat.minFac_le_of_dvd (by omega : 2 ≤ 3) hd
      nlinarith
    ·
      have hcomp : ¬ (s.a (n-1)).Prime := by
        intro hp
        have hp2 : s.a (n-1) ≠ 2 := by
          intro htwo
          apply hodd
          rw [htwo]
        have hcur := hnext (n-1) (by omega) hp hp2
        rw [hnprev] at hcur
        exact hnot hcur
      have hbound := nonTick_le_top s hprevobs htick
      rw [hval] at hbound
      exact (Nat.minFac_sq_le_self (s.positive (n-1)) hcomp).trans hbound
  rw [hval]
  exact s.quadratic_span_of_prime_square_bound hn (by omega)
    (Nat.minFac_prime hneone) (Nat.minFac_dvd _) hqsq

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.nonTickTop_quadratic_of_prime_pattern (s : GreedySeq)
    (t : ℕ) (he : 9 ≤ frontier s t)
    (hpattern : ∀ n p, NewPrimeAt s n p → p ≠ 2 → s.a n = 2*p) :
    (nonTickTop s t : ℝ) - (frontier s t : ℝ) ≤
      2 * (earlyEvenCount s t + 1 : ℕ)^2 +
      2 * (earlyEvenCount s t + 1 : ℕ) *
        Real.sqrt ((earlyEvenCount s t + 1 : ℕ)^2 + (frontier s t : ℝ)) := by
  apply s.nonTickTop_quadratic_of_prime_successors t he
  intro i _ hp hp2
  exact s.odd_prime_successor_tick_of_pattern hpattern hp hp2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem actualA_nonTickTop_quadratic_of_prime_pattern (t : ℕ)
    (he : 9 ≤ frontier canonical t)
    (hpattern : ∀ n p, NewPrimeAt canonical n p → p ≠ 2 → actualA n = 2*p) :
    (nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ) ≤
      2 * (earlyEvenCount canonical t + 1 : ℕ)^2 +
      2 * (earlyEvenCount canonical t + 1 : ℕ) *
        Real.sqrt ((earlyEvenCount canonical t + 1 : ℕ)^2 +
          (frontier canonical t : ℝ)) :=
  canonical.nonTickTop_quadratic_of_prime_pattern t he hpattern

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem upCount_eq_card (a : ℕ → ℕ) (X n : ℕ) :
    upCount a X n =
      ((Finset.range n).filter (fun i => a i < X ∧ X ≤ a (i+1))).card := by
  induction n with
  | zero => simp [upCount]
  | succ n ih =>
    by_cases h : a n < X ∧ X ≤ a (n+1)
    all_goals simp [upCount, Finset.range_add_one, Finset.filter_insert, h, ih]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem downCount_eq_card (a : ℕ → ℕ) (X n : ℕ) :
    downCount a X n =
      ((Finset.range n).filter (fun i => X ≤ a i ∧ a (i+1) < X)).card := by
  induction n with
  | zero => simp [downCount]
  | succ n ih =>
    by_cases h : X ≤ a n ∧ a (n+1) < X
    all_goals simp [downCount, Finset.range_add_one, Finset.filter_insert, h, ih]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem window_down_le_up_add_one (a : ℕ → ℕ) (X start len : ℕ) :
    downCount (fun n => a (start+n)) X len ≤
      upCount (fun n => a (start+n)) X len + 1 := by
  have h := crossing_balance (fun n => a (start+n)) X len
  have hstart : above (fun n => a (start+n)) X 0 ≤ 1 := by
    unfold above
    split <;> omega
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.upcrossing_card_bound (s : GreedySeq) (X : ℕ)
    (U P : Finset ℕ) (control : ℕ → ℕ)
    (hindex : ∀ i ∈ U, 1 ≤ i)
    (hcross : ∀ i ∈ U, s.a i < X ∧ X ≤ s.a (i+1))
    (hprime : ∀ i ∈ U, (control i).Prime)
    (hcontrol : ∀ i ∈ U, control i ∣ s.a i)
    (hlabels : ∀ i ∈ U, control i ∈ P) :
    U.card ≤ P.card := by
  apply Finset.card_le_card_of_injOn control hlabels
  intro i hi j hj heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hlt : s.a j < s.a (i+1) := lt_of_lt_of_le (hcross j hj).1 (hcross i hi).2
    obtain ⟨k, hk, he⟩ := smaller_multiple_used s (n := i+1)
      (by have := hindex i hi; omega) (hprime i hi)
      (by simpa using hcontrol i hi) (s.positive j)
      (by rw [heq]; exact hcontrol j hj) hlt
    have := s.injective he
    omega
  · have hlt : s.a i < s.a (j+1) := lt_of_lt_of_le (hcross i hi).1 (hcross j hj).2
    obtain ⟨k, hk, he⟩ := smaller_multiple_used s (n := j+1)
      (by have := hindex j hj; omega) (hprime j hj)
      (by simpa using hcontrol j hj) (s.positive i)
      (by rw [← heq]; exact hcontrol i hi) hlt
    have := s.injective he
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.composite_upcrossings_bound (s : GreedySeq) (X : ℕ)
    (U : Finset ℕ)
    (hcomposite : ∀ i ∈ U, 1 < s.a i ∧ ¬ (s.a i).Prime)
    (hcross : ∀ i ∈ U, s.a i < X ∧ X ≤ s.a (i+1)) :
    U.card ≤ Nat.primeCounting (Nat.sqrt X) := by
  classical
  let P := (Nat.sqrt X + 1).primesBelow
  have hcard : P.card = Nat.primeCounting (Nat.sqrt X) :=
    Nat.primesBelow_card_eq_primeCounting' _
  rw [← hcard]
  apply s.upcrossing_card_bound X U P (fun i => (s.a i).minFac)
  · intro i hi
    by_contra hn
    have hii : i = 0 := by omega
    have hbig := (hcomposite i hi).1
    simp [hii, s.seed_zero] at hbig
  · exact hcross
  · intro i hi
    exact Nat.minFac_prime (by have := (hcomposite i hi).1; omega)
  · intro i hi
    exact Nat.minFac_dvd _
  · intro i hi
    apply Nat.mem_primesBelow.mpr
    have hsq := Nat.minFac_sq_le_self (s.positive i) (hcomposite i hi).2
    have hle : (s.a i).minFac ≤ Nat.sqrt X := Nat.le_sqrt'.mpr (by
      exact le_trans hsq (Nat.le_of_lt (hcross i hi).1))
    exact ⟨by omega, Nat.minFac_prime (by have := (hcomposite i hi).1; omega)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.composite_upCount_bound (s : GreedySeq) (X t : ℕ) :
    ((Finset.range t).filter (fun i => 1 < s.a i ∧ ¬ (s.a i).Prime ∧
      s.a i < X ∧ X ≤ s.a (i+1))).card ≤ Nat.primeCounting (Nat.sqrt X) := by
  apply s.composite_upcrossings_bound
  · intro i hi
    exact ⟨(Finset.mem_filter.mp hi).2.1, (Finset.mem_filter.mp hi).2.2.1⟩
  · intro i hi
    exact (Finset.mem_filter.mp hi).2.2.2

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem totient_210 : Nat.totient 210 = 48 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem sieve_210_coprime_bound (start len : ℕ) :
    ((Finset.Ico start (start + len)).filter (fun x => Nat.Coprime 210 x)).card
      ≤ 48 * (len / 210 + 1) := by
  simpa only [totient_210] using
    (Nat.Ico_filter_coprime_le (a := 210) start len (by decide))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem small_prime_divisors_210 : ∀ p : Fin 211,
    p.val.Prime → p.val ∣ 210 → p.val ∈ ({2, 3, 5, 7} : Finset ℕ) := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem prime_interval_sieve (start len : ℕ) :
    ((Finset.Ico start (start + len)).filter Nat.Prime).card
      ≤ 48 * (len / 210 + 1) + 4 := by
  classical
  let C := (Finset.Ico start (start + len)).filter (fun x => Nat.Coprime 210 x)
  let D : Finset ℕ := {2, 3, 5, 7}
  have hsub : (Finset.Ico start (start + len)).filter Nat.Prime ⊆ C ∪ D := by
    intro p hp
    obtain ⟨hi, hprime⟩ := Finset.mem_filter.mp hp
    by_cases hcop : Nat.Coprime 210 p
    · exact Finset.mem_union_left D (Finset.mem_filter.mpr ⟨hi, hcop⟩)
    · have hdiv : p ∣ 210 := hprime.dvd_iff_not_coprime.mpr (by
        intro h; exact hcop h.symm)
      have hle : p ≤ 210 := Nat.le_of_dvd (by decide) hdiv
      exact Finset.mem_union_right C (small_prime_divisors_210 ⟨p, by omega⟩ hprime hdiv)
  have hC : C.card ≤ 48 * (len / 210 + 1) := sieve_210_coprime_bound start len
  have hD : D.card = 4 := by decide
  calc
    _ ≤ (C ∪ D).card := Finset.card_le_card hsub
    _ ≤ C.card + D.card := Finset.card_union_le C D
    _ ≤ 48 * (len / 210 + 1) + 4 := by omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def priorPeak (f : ℕ → ℕ) (t : ℕ) : ℕ := (Finset.range t).sup f

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem bootstrap_step (early primes peak : ℕ)
    (hpeak : peak ≤ 12 * primes + 720)
    (hcount : early ≤ primes + 6 + 48 * ((4 * peak + 3) / 210 + 1)) :
    early ≤ 12 * primes + 720 := by
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem bootstrap_from_counting_recurrence (early primes : ℕ → ℕ)
    (hmono : Monotone primes)
    (hbase : ∀ t, t ≤ 9 → early t ≤ 1)
    (hrec : ∀ t, 10 ≤ t →
      early t ≤ primes t + 6 + 48 * ((4 * priorPeak early t + 3) / 210 + 1)) :
    ∀ t, early t ≤ 12 * primes t + 720 := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t ≤ 9
    · have := hbase t ht
      omega
    · have hpeak : priorPeak early t ≤ 12 * primes t + 720 := by
        apply Finset.sup_le
        intro j hj
        have hjt := Finset.mem_range.mp hj
        have hprev := ih j hjt
        have hprimes := hmono (Nat.le_of_lt hjt)
        omega
      exact bootstrap_step (early t) (primes t) (priorPeak early t) hpeak
        (hrec t (by omega))

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem primeStructure_prime_Ioc_card (a b : ℕ) (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card =
      Nat.primeCounting b - Nat.primeCounting a := by
  classical
  let A := (Finset.range (a+1)).filter Nat.Prime
  let B := (Finset.Ioc a b).filter Nat.Prime
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    have ha := Finset.mem_range.mp (Finset.mem_filter.mp hxA).1
    have hb := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hxB).1).1
    omega
  have hun : A ∪ B = (Finset.range (b+1)).filter Nat.Prime := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      Finset.mem_Ioc]
    constructor
    · rintro (⟨hx, hprime⟩ | ⟨⟨ha, hb⟩, hprime⟩)
      · exact ⟨by omega, hprime⟩
      · exact ⟨by omega, hprime⟩
    · rintro ⟨hx, hprime⟩
      by_cases ha : x ≤ a
      · exact Or.inl ⟨by omega, hprime⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hprime⟩
  have hc := Finset.card_union_of_disjoint hdis
  rw [hun] at hc
  have hA : A.card = Nat.primeCounting a := by
    exact (Nat.count_eq_card_filter_range Nat.Prime (a+1)).symm
  have hB : ((Finset.range (b+1)).filter Nat.Prime).card = Nat.primeCounting b := by
    exact (Nat.count_eq_card_filter_range Nat.Prime (b+1)).symm
  rw [hA, hB] at hc
  change B.card = _
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem primeStructure_prime_Ioc_sieve (a b : ℕ) (hab : a ≤ b) :
    Nat.primeCounting b - Nat.primeCounting a ≤ 48*((b-a)/210+1)+4 := by
  rw [← primeStructure_prime_Ioc_card a b hab]
  have he : Finset.Ioc a b = Finset.Ico (a+1) (a+1+(b-a)) := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [he]
  exact prime_interval_sieve (a+1) (b-a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem primeStructure_sqrt_bound {p : ℕ} (hp : 4096 ≤ p) :
    32 * Nat.sqrt (2*p) ≤ p := by
  have hs := Nat.sqrt_le (2*p)
  by_contra hnot
  have hlt : p < 32 * Nat.sqrt (2*p) := by omega
  have hsq := Nat.mul_self_lt_mul_self hlt
  have hlarge : 4096*p ≤ p*p := Nat.mul_le_mul_right p hp
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem primeStructure_large_count {p : ℕ} (hp : 4096 ≤ p) :
    Nat.primeCounting (Nat.sqrt (2*p)) +
      (Nat.primeCounting (p-1) - Nat.primeCounting (2*p/3)) <
      (p-1)/2 - p/3 + 1 := by
  have hs := primeStructure_sqrt_bound hp
  have hcount : Nat.primeCounting (Nat.sqrt (2*p)) ≤ Nat.sqrt (2*p)+1 := by
    exact Nat.count_le Nat.Prime
  have hint := primeStructure_prime_Ioc_sieve (2*p/3) (p-1) (by omega)
  omega

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def PrimeIntroductionPattern (s : GreedySeq) : Prop :=
  ∀ n p, NewPrimeAt s n p → p ≠ 2 → s.a n = 2*p

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem primeStructure_term_two (s : GreedySeq) : s.a 2 = 4 := by
  have hfree : ¬ UsedBefore s.a 2 (2*2) := by
    rintro ⟨i, hi, he⟩
    have hc : i = 0 ∨ i = 1 := by omega
    rcases hc with hc | hc <;> subst i
    · rw [s.seed_zero] at he; omega
    · rw [s.seed_one] at he; omega
  have hsmall : ∀ j, 0 < j → j < 2 → UsedBefore s.a 2 (j*2) := by
    intro j hj hj2
    have : j = 1 := by omega
    subst j
    exact ⟨1, by omega, by simpa using s.seed_one⟩
  exact after_prime_eq_multiple s (t := 1) (by omega) Nat.prime_two
    s.seed_one (by omega : 0 < 2) hfree hsmall

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem prime_upcrossing_before_introduction (s : GreedySeq) {n p i : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2)
    (ih : ∀ m r, r < p → NewPrimeAt s m r → r ≠ 2 → s.a m = 2*r)
    (hi : i < n) (hprime : (s.a i).Prime)
    (hcross : s.a i < 2*p ∧ 2*p ≤ s.a (i+1)) :
    2*p/3 < s.a i ∧ s.a i < p := by
  have hp3 : 3 ≤ p := by have := h.1.two_le; omega
  have hrp : s.a i < p := prior_prime_lt s h hp2 hi hprime (dvd_refl _)
  have hr2 : s.a i ≠ 2 := by
    intro he
    have hii : i = 1 := s.injective (he.trans s.seed_one.symm)
    have hnext := primeStructure_term_two s
    rw [hii, hnext] at hcross
    omega
  obtain ⟨hi3, hnew⟩ := primeOccurrenceIntro s hprime hr2 rfl
  have heq := ih (i-1) (s.a i) hrp hnew hr2
  have htick := firstMultiple_next_three_of_twice s hnew hr2 heq
  have he : i-1+2 = i+1 := by omega
  rw [he] at htick
  have hlt : 2*p < 3*s.a i := by
    by_cases hii : i+1 < n
    · have hne : s.a (i+1) ≠ 2*p := by
        intro he'
        apply h.2.2 (i+1) hii
        rw [he']
        exact Nat.dvd_mul_left p 2
      rw [htick] at hcross hne
      omega
    · have hii : i+1 = n := by omega
      have hnewdiv := h.2.1
      rw [← hii, htick] at hnewdiv
      rcases h.1.dvd_mul.mp hnewdiv with hpdiv | hpdiv
      · have := Nat.le_of_dvd (by omega : 0 < 3) hpdiv
        have : p = 3 := by omega
        have := hprime.two_le
        omega
      · have := Nat.le_of_dvd (s.positive i) hpdiv
        omega
  exact ⟨by omega, hrp⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem bad_introduction_count_obstruction (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hbad : s.a n ≠ 2*p)
    (ih : ∀ m r, r < p → NewPrimeAt s m r → r ≠ 2 → s.a m = 2*r) :
    (p-1)/2 - p/3 + 1 ≤ Nat.primeCounting (Nat.sqrt (2*p)) +
      (Nat.primeCounting (p-1) - Nat.primeCounting (2*p/3)) := by
  classical
  obtain ⟨q, hq, hqb, heq, _⟩ := firstMultiple_eq_mul s h hp2
  have hn := newPrime_index s h hp2
  have hp0 := h.1.pos
  have hp3 : 3 ≤ p := by have := h.1.two_le; omega
  have hq3 : 3 ≤ q := by
    have hq2 := hq.two_le
    by_contra hnot
    have : q = 2 := by omega
    exact hbad (by simpa [this] using heq)
  have hbig : 2*p < s.a n := by rw [heq]; nlinarith
  let J := Finset.Ioc (p/3) ((p-1)/2)
  let D := (Finset.range n).filter (fun i => 2*p ≤ s.a i ∧ s.a (i+1) < 2*p)
  have hused : ∀ j ∈ J, ∃ i < n, s.a i = 2*q*j := by
    intro j hj
    obtain ⟨hjlo, hjhi⟩ := Finset.mem_Ioc.mp hj
    have hj0 : 0 < j := by omega
    have h2j : 2*j < p := by omega
    have hu := lower_multiple_used s h hp2 hq hqb heq (by omega : 0 < 2*j) h2j
    simpa [UsedBefore, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hu
  let pos : ℕ → ℕ := fun j => if hj : j ∈ J then Classical.choose (hused j hj) else 0
  have hpos : ∀ j (hj : j ∈ J), pos j < n ∧ s.a (pos j) = 2*q*j := by
    intro j hj
    simp only [pos, dif_pos hj]
    exact Classical.choose_spec (hused j hj)
  have hJle : J.card ≤ D.card := by
    apply Finset.card_le_card_of_injOn pos
    · intro j hj
      have hv := hpos j hj
      obtain ⟨hjlo, hjhi⟩ := Finset.mem_Ioc.mp hj
      have h3j : p < 3*j := by omega
      have hqj : 3*j ≤ q*j := Nat.mul_le_mul_right j hq3
      have habove : 2*p < s.a (pos j) := by rw [hv.2]; nlinarith
      have hi1 : 1 ≤ pos j := by
        by_contra hnot
        have hz : pos j = 0 := by omega
        rw [hz, s.seed_zero] at habove
        omega
      have hfree : ¬ UsedBefore s.a (pos j+1) (2*p) := by
        rintro ⟨i, hi, hei⟩
        apply h.2.2 i (by omega)
        rw [hei]
        exact Nat.dvd_mul_left p 2
      have hnext : s.a (pos j+1) ≤ 2*p := by
        apply s.minimal (pos j+1) (by omega) (2*p) (by omega) hfree
        have he : pos j+1-1 = pos j := by omega
        rw [he, hv.2]
        exact ⟨2, Nat.prime_two, ⟨q*j, by ring⟩, Nat.dvd_mul_right 2 p⟩
      have hne : s.a (pos j+1) ≠ 2*p := by
        intro he
        by_cases hil : pos j+1 < n
        · apply h.2.2 (pos j+1) hil
          rw [he]
          exact Nat.dvd_mul_left p 2
        · have hie : pos j+1 = n := by omega
          rw [hie] at he
          exact hbad he
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv.1, by omega⟩
    · intro j hj k hk he
      have hjv := (hpos j hj).2
      have hkv := (hpos k hk).2
      rw [he] at hjv
      nlinarith
  let U := (Finset.range n).filter (fun i => s.a i < 2*p ∧ 2*p ≤ s.a (i+1))
  let P := U.filter (fun i => (s.a i).Prime)
  let C := U.filter (fun i => ¬ (s.a i).Prime)
  let R := (Finset.Ioc (2*p/3) (p-1)).filter Nat.Prime
  have hCle : C.card ≤ Nat.primeCounting (Nat.sqrt (2*p)) := by
    apply s.composite_upcrossings_bound
    · intro i hi
      have hui := (Finset.mem_filter.mp hi).1
      have hcross := (Finset.mem_filter.mp hui).2
      have hi0 : i ≠ 0 := by
        intro he
        rw [he, s.seed_one] at hcross
        omega
      have hne1 : s.a i ≠ 1 := by
        intro he
        exact hi0 (s.injective (he.trans s.seed_zero.symm))
      have hpos := s.positive i
      exact ⟨by omega, (Finset.mem_filter.mp hi).2⟩
    · intro i hi
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hPle : P.card ≤ R.card := by
    apply Finset.card_le_card_of_injOn s.a
    · intro i hi
      have hui := (Finset.mem_filter.mp hi).1
      have hil := Finset.mem_range.mp (Finset.mem_filter.mp hui).1
      have hprime := (Finset.mem_filter.mp hi).2
      have hcross := (Finset.mem_filter.mp hui).2
      have hrange := prime_upcrossing_before_introduction s h hp2 ih hil hprime hcross
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hrange.1, by omega⟩, hprime⟩
    · intro i _ j _ he
      exact s.injective he
  have hpartition : P.card + C.card = U.card := Finset.card_filter_add_card_filter_not _
  have hU : U.card = upCount s.a (2*p) n := (upCount_eq_card s.a (2*p) n).symm
  have hD : D.card = downCount s.a (2*p) n := (downCount_eq_card s.a (2*p) n).symm
  have hbal := crossing_balance s.a (2*p) n
  have hz : above s.a (2*p) 0 = 0 := by simp [above, s.seed_zero]; omega
  have hnabove : above s.a (2*p) n = 1 := by simp [above, Nat.le_of_lt hbig]
  rw [hz, hnabove] at hbal
  have hJ : J.card = (p-1)/2 - p/3 := by simp [J]
  have hR : R.card = Nat.primeCounting (p-1) - Nat.primeCounting (2*p/3) :=
    primeStructure_prime_Ioc_card _ _ (by omega)
  omega

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

namespace FiniteBase

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def GreedyRow (f : ℕ → ℕ) (n : ℕ) : Prop :=
  0 < f n ∧ (∀ i : Fin n, f i.val ≠ f n) ∧
  1 < Nat.gcd (f (n-1)) (f n) ∧
  ∀ m : Fin (f n), 0 < m.val → 1 < Nat.gcd (f (n-1)) m.val →
    ∃ i : Fin n, f i.val = m.val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
instance (f : ℕ → ℕ) (n : ℕ) : Decidable (GreedyRow f n) := by
  unfold GreedyRow
  infer_instance

structure CertifiedPrefix (f : ℕ → ℕ) (N : ℕ) : Prop where
  seed_zero : f 0 = 1
  seed_one : f 1 = 2
  rows : ∀ n, 2 ≤ n → n < N → GreedyRow f n

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem CertifiedPrefix.agrees {f : ℕ → ℕ} {N : ℕ}
    (cert : CertifiedPrefix f N) (s : GreedySeq) :
    ∀ n, n < N → s.a n = f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hN
    by_cases hn : 2 ≤ n
    · have hr := cert.rows n hn hN
      have hprev := ih (n-1) (by omega) (by omega)
      have hfree : ¬ UsedBefore s.a n (f n) := by
        rintro ⟨i, hi, he⟩
        rw [ih i hi (by omega)] at he
        exact hr.2.1 ⟨i, hi⟩ he
      have helig : SharedPrime (s.a (n-1)) (f n) := by
        apply (sharedPrime_iff_gcd (s.positive (n-1))).mpr
        rw [hprev]
        exact hr.2.2.1
      have hle := s.minimal n hn (f n) hr.1 hfree helig
      apply le_antisymm hle
      by_contra h
      have hlt : s.a n < f n := by omega
      have hgcd : 1 < Nat.gcd (f (n-1)) (s.a n) := by
        rw [← hprev]
        exact (sharedPrime_iff_gcd (s.positive (n-1))).mp (s.eligible n hn)
      obtain ⟨i, hi⟩ := hr.2.2.2 ⟨s.a n, hlt⟩ (s.positive n) hgcd
      have he : s.a i.val = s.a n := (ih i.val i.isLt (by omega)).trans hi
      have := s.injective he
      have := i.isLt
      omega
    · have hs : n = 0 ∨ n = 1 := by omega
      rcases hs with hs | hs <;> subst n
      · exact s.seed_zero.trans cert.seed_zero.symm
      · exact s.seed_one.trans cert.seed_one.symm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def value (n : ℕ) : ℕ :=
  ([1, 2, 4, 6, 3, 9, 12, 8, 10, 5, 15, 18, 14] : List ℕ)[n]?.getD 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem checked_rows : ∀ n : Fin 13, 2 ≤ n.val → GreedyRow value n.val := by
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem certified : CertifiedPrefix value 13 := by
  refine ⟨by decide, by decide, ?_⟩
  intro n hn hN
  exact checked_rows ⟨n, hN⟩ hn

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem first_thirteen (s : GreedySeq) {n : ℕ} (hn : n < 13) : s.a n = value n :=
  certified.agrees s n hn

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem actualA_first_thirteen {n : ℕ} (hn : n < 13) : actualA n = value n :=
  first_thirteen canonical hn

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def usedSet (t : ℕ) : Finset ℕ := (Finset.range (t+1)).image value

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def frontierValue (t : ℕ) : ℕ :=
  ([2, 4, 6, 8, 8, 8, 8, 10, 14, 14, 14, 14, 16] : List ℕ)[t]?.getD 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def FrontierRow (t : ℕ) : Prop :=
  0 < frontierValue t ∧ 2 ∣ frontierValue t ∧ frontierValue t ∉ usedSet t ∧
    ∀ m : Fin (frontierValue t), 0 < m.val → 2 ∣ m.val → m.val ∈ usedSet t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
instance (t : ℕ) : Decidable (FrontierRow t) := by
  unfold FrontierRow
  infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem checked_frontiers : ∀ t : Fin 13, FrontierRow t.val := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem usedSet_eq (s : GreedySeq) {t : ℕ} (ht : t < 13) :
    (Finset.range (t+1)).image s.a = usedSet t := by
  unfold usedSet
  apply Finset.image_congr
  intro i hi
  exact first_thirteen s (by have := Finset.mem_range.mp hi; omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem usedBefore_iff_mem (s : GreedySeq) {t m : ℕ} (ht : t < 13) :
    UsedBefore s.a (t+1) m ↔ m ∈ usedSet t := by
  rw [← usedSet_eq s ht]
  simp only [UsedBefore, Finset.mem_image, Finset.mem_range]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_eq (s : GreedySeq) {t : ℕ} (ht : t < 13) :
    frontier s t = frontierValue t := by
  have hr := checked_frontiers ⟨t, ht⟩
  have hle := frontier_le s t (frontierValue t) hr.1 hr.2.1
    (fun hu => hr.2.2.1 ((usedBefore_iff_mem s ht).mp hu))
  apply le_antisymm hle
  by_contra h
  have hlt : frontier s t < frontierValue t := by omega
  have hp := frontier_spec s t
  have hmem := hr.2.2.2 ⟨frontier s t, hlt⟩ hp.1 hp.2.1
  exact hp.2.2 ((usedBefore_iff_mem s ht).mpr hmem)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def earlyCountValue (t : ℕ) : ℕ :=
  ((usedSet t).filter (fun w => 2 ∣ w ∧ frontierValue t < w)).card

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem earlyEvenCount_eq (s : GreedySeq) {t : ℕ} (ht : t < 13) :
    earlyEvenCount s t = earlyCountValue t := by
  unfold earlyEvenCount earlyCountValue
  rw [usedSet_eq s ht, frontier_eq s ht]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem checked_early_base : ∀ t : Fin 10, earlyCountValue t.val ≤ 1 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem earlyEvenBase : ∀ t, t ≤ 9 → earlyEvenCount canonical t ≤ 1 := by
  intro t ht
  rw [earlyEvenCount_eq canonical (by omega : t < 13)]
  exact checked_early_base ⟨t, by omega⟩

end FiniteBase

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG
namespace PrimePatternBase

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def value (n : ℕ) : ℕ :=
  ([1, 2, 4, 6, 3, 9, 12, 8, 10, 5, 15, 18, 14, 7, 21, 24,
    16, 20, 22, 11, 33, 27, 30, 25, 35, 28, 26, 13, 39, 36, 32,
    34, 17, 51, 42, 38, 19, 57, 45, 40, 44, 46, 23, 69, 48, 50,
    52, 54, 56, 49, 63, 60, 55, 65, 70, 58, 29, 87, 66, 62, 31,
    93, 72, 64, 68, 74, 37, 111, 75, 78, 76, 80, 82, 41, 123,
    81, 84, 77, 88, 86, 43, 129] : List ℕ)[n]?.getD 0

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem checked_rows : ∀ n : Fin 82,
    2 ≤ n.val → FiniteBase.GreedyRow value n.val := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem certified : FiniteBase.CertifiedPrefix value 82 := by
  refine ⟨by decide, by decide, ?_⟩
  intro n hn hN
  exact checked_rows ⟨n, hN⟩ hn

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem first_eighty_two (s : GreedySeq) {n : ℕ} (hn : n < 82) :
    s.a n = value n := certified.agrees s n hn

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem checked_triples : ∀ p : Fin 44, p.val.Prime → p.val ≠ 2 →
    ∃ i : Fin 80, value i.val = 2*p.val ∧
      value (i.val+1) = p.val ∧ value (i.val+2) = 3*p.val := by
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem small_prime_triple (s : GreedySeq) {p : ℕ}
    (hp : p.Prime) (hp43 : p ≤ 43) (hp2 : p ≠ 2) :
    ∃ i : ℕ, i < 80 ∧ s.a i = 2*p ∧ s.a (i+1) = p ∧ s.a (i+2) = 3*p := by
  obtain ⟨i, hfirst, hsecond, hthird⟩ :=
    checked_triples ⟨p, by omega⟩ hp hp2
  refine ⟨i.val, i.isLt, ?_, ?_, ?_⟩
  · exact (first_eighty_two s (by have := i.isLt; omega)).trans hfirst
  · exact (first_eighty_two s (by have := i.isLt; omega)).trans hsecond
  · exact (first_eighty_two s (by have := i.isLt; omega)).trans hthird

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem firstMultiple_eq_twice (s : GreedySeq) {n p : ℕ}
    (hnew : NewPrimeAt s n p) (hp43 : p ≤ 43) (hp2 : p ≠ 2) :
    s.a n = 2*p := by
  obtain ⟨i, _, hfirst, hsecond, _⟩ := small_prime_triple s hnew.1 hp43 hp2
  have he := s.injective ((firstMultiple_next_prime s hnew hp2).trans hsecond.symm)
  have hni : n = i := by omega
  simpa [hni] using hfirst

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem small_prime_introduction (s : GreedySeq) {p : ℕ}
    (hp : p.Prime) (hp43 : p ≤ 43) (hp2 : p ≠ 2) :
    ∃ i : ℕ, i < 80 ∧ NewPrimeAt s i p ∧
      s.a i = 2*p ∧ s.a (i+1) = p ∧ s.a (i+2) = 3*p := by
  obtain ⟨i, hi, hfirst, hsecond, hthird⟩ := small_prime_triple s hp hp43 hp2
  have hnew := (primeOccurrenceIntro s hp hp2 hsecond).2
  refine ⟨i, hi, ?_, hfirst, hsecond, hthird⟩
  simpa using hnew

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem introduction_triple (s : GreedySeq) {n p : ℕ}
    (hnew : NewPrimeAt s n p) (hp43 : p ≤ 43) (hp2 : p ≠ 2) :
    s.a n = 2*p ∧ s.a (n+1) = p ∧ s.a (n+2) = 3*p := by
  obtain ⟨i, _, hfirst, hsecond, hthird⟩ := small_prime_triple s hnew.1 hp43 hp2
  have he := s.injective ((firstMultiple_next_prime s hnew hp2).trans hsecond.symm)
  have hni : n = i := by omega
  simpa [hni] using And.intro hfirst (And.intro hsecond hthird)

end PrimePatternBase
end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG
namespace PatternCount

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def D (p : ℕ) : ℕ := (p-1)/2 - p/3

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
def U (p : ℕ) : ℕ :=
  Nat.primeCounting (Nat.sqrt (2*p)) +
    (Nat.primeCounting (p-1) - Nat.primeCounting (2*p/3))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem U_eq_sum_sub {p : ℕ} (hp : 3 ≤ p) :
    U p = Nat.primeCounting (Nat.sqrt (2*p)) + Nat.primeCounting (p-1) -
      Nat.primeCounting (2*p/3) := by
  have hle : 2*p/3 ≤ p-1 := by omega
  unfold U
  exact (Nat.add_sub_assoc (Nat.monotone_primeCounting hle) _).symm

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem prime_iff_sqrt_fin (n : ℕ) :
    n.Prime ↔ 2 ≤ n ∧
      ∀ d : Fin (Nat.sqrt n + 1), 2 ≤ d.val → ¬ d.val ∣ n := by
  rw [Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h2, hdiv⟩
    refine ⟨h2, ?_⟩
    intro d hd
    exact hdiv d.val hd (Nat.lt_succ_iff.mp d.isLt)
  · rintro ⟨h2, hdiv⟩
    refine ⟨h2, ?_⟩
    intro d hd hds
    exact hdiv ⟨d, Nat.lt_succ_iff.mpr hds⟩ hd

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private def sqrtDecidablePrime (n : ℕ) : Decidable n.Prime :=
  decidable_of_iff' _ (prime_iff_sqrt_fin n)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem primeCounting_eq_fast (n : ℕ) :
    Nat.primeCounting n = @Nat.count Nat.Prime sqrtDecidablePrime (n+1) := by
  have heq : Nat.decidablePrime = sqrtDecidablePrime := by
    funext n
    exact Subsingleton.elim _ _
  change @Nat.count Nat.Prime Nat.decidablePrime (n+1) = _
  rw [heq]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private def fastPrimeFlag (n : ℕ) : ℕ :=
  @ite ℕ n.Prime (sqrtDecidablePrime n) 1 0

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem fastPrimeFlag_eq (n : ℕ) :
    fastPrimeFlag n = if n.Prime then 1 else 0 := by
  have heq : sqrtDecidablePrime n = Nat.decidablePrime n :=
    Subsingleton.elim _ _
  unfold fastPrimeFlag
  rw [heq]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private def pc (n : ℕ) : ℕ :=
  if n < 1831 then if n < 811 then if n < 349 then if n < 149 then if n < 59 then if n < 19 then
  if n < 7 then if n < 3 then if n < 2 then 0 else 1 else if n < 5 then 2 else 3 else if n < 13 then
  if n < 11 then 4 else 5 else if n < 17 then 6 else 7 else if n < 37 then if n < 29 then
  if n < 23 then 8 else 9 else if n < 31 then 10 else 11 else if n < 43 then if n < 41 then 12 else
  13 else if n < 47 then 14 else if n < 53 then 15 else 16 else if n < 101 then if n < 73 then
  if n < 67 then if n < 61 then 17 else 18 else if n < 71 then 19 else 20 else if n < 83 then
  if n < 79 then 21 else 22 else if n < 89 then 23 else if n < 97 then 24 else 25 else
  if n < 113 then if n < 107 then if n < 103 then 26 else 27 else if n < 109 then 28 else 29 else
  if n < 131 then if n < 127 then 30 else 31 else if n < 137 then 32 else if n < 139 then 33 else 34
  else if n < 239 then if n < 191 then if n < 167 then if n < 157 then if n < 151 then 35 else 36
  else if n < 163 then 37 else 38 else if n < 179 then if n < 173 then 39 else 40 else
  if n < 181 then 41 else 42 else if n < 211 then if n < 197 then if n < 193 then 43 else 44 else
  if n < 199 then 45 else 46 else if n < 227 then if n < 223 then 47 else 48 else if n < 229 then 49
  else if n < 233 then 50 else 51 else if n < 283 then if n < 263 then if n < 251 then
  if n < 241 then 52 else 53 else if n < 257 then 54 else 55 else if n < 271 then if n < 269 then 56
  else 57 else if n < 277 then 58 else if n < 281 then 59 else 60 else if n < 313 then
  if n < 307 then if n < 293 then 61 else 62 else if n < 311 then 63 else 64 else if n < 331 then
  if n < 317 then 65 else 66 else if n < 337 then 67 else if n < 347 then 68 else 69 else
  if n < 571 then if n < 449 then if n < 397 then if n < 373 then if n < 359 then if n < 353 then 70
  else 71 else if n < 367 then 72 else 73 else if n < 383 then if n < 379 then 74 else 75 else
  if n < 389 then 76 else 77 else if n < 421 then if n < 409 then if n < 401 then 78 else 79 else
  if n < 419 then 80 else 81 else if n < 433 then if n < 431 then 82 else 83 else if n < 439 then 84
  else if n < 443 then 85 else 86 else if n < 503 then if n < 467 then if n < 461 then
  if n < 457 then 87 else 88 else if n < 463 then 89 else 90 else if n < 487 then if n < 479 then 91
  else 92 else if n < 491 then 93 else if n < 499 then 94 else 95 else if n < 541 then
  if n < 521 then if n < 509 then 96 else 97 else if n < 523 then 98 else 99 else if n < 557 then
  if n < 547 then 100 else 101 else if n < 563 then 102 else if n < 569 then 103 else 104 else
  if n < 677 then if n < 619 then if n < 599 then if n < 587 then if n < 577 then 105 else 106 else
  if n < 593 then 107 else 108 else if n < 607 then if n < 601 then 109 else 110 else
  if n < 613 then 111 else if n < 617 then 112 else 113 else if n < 647 then if n < 641 then
  if n < 631 then 114 else 115 else if n < 643 then 116 else 117 else if n < 659 then
  if n < 653 then 118 else 119 else if n < 661 then 120 else if n < 673 then 121 else 122 else
  if n < 743 then if n < 709 then if n < 691 then if n < 683 then 123 else 124 else if n < 701 then
  125 else 126 else if n < 727 then if n < 719 then 127 else 128 else if n < 733 then 129 else
  if n < 739 then 130 else 131 else if n < 769 then if n < 757 then if n < 751 then 132 else 133
  else if n < 761 then 134 else 135 else if n < 787 then if n < 773 then 136 else 137 else
  if n < 797 then 138 else if n < 809 then 139 else 140 else if n < 1297 then if n < 1049 then
  if n < 929 then if n < 859 then if n < 829 then if n < 823 then if n < 821 then 141 else 142 else
  if n < 827 then 143 else 144 else if n < 853 then if n < 839 then 145 else 146 else
  if n < 857 then 147 else 148 else if n < 883 then if n < 877 then if n < 863 then 149 else 150
  else if n < 881 then 151 else 152 else if n < 907 then if n < 887 then 153 else 154 else
  if n < 911 then 155 else if n < 919 then 156 else 157 else if n < 991 then if n < 953 then
  if n < 941 then if n < 937 then 158 else 159 else if n < 947 then 160 else 161 else
  if n < 971 then if n < 967 then 162 else 163 else if n < 977 then 164 else if n < 983 then 165
  else 166 else if n < 1019 then if n < 1009 then if n < 997 then 167 else 168 else if n < 1013 then
  169 else 170 else if n < 1031 then if n < 1021 then 171 else 172 else if n < 1033 then 173 else
  if n < 1039 then 174 else 175 else if n < 1171 then if n < 1097 then if n < 1069 then
  if n < 1061 then if n < 1051 then 176 else 177 else if n < 1063 then 178 else 179 else
  if n < 1091 then if n < 1087 then 180 else 181 else if n < 1093 then 182 else 183 else
  if n < 1123 then if n < 1109 then if n < 1103 then 184 else 185 else if n < 1117 then 186 else 187
  else if n < 1151 then if n < 1129 then 188 else 189 else if n < 1153 then 190 else
  if n < 1163 then 191 else 192 else if n < 1231 then if n < 1201 then if n < 1187 then
  if n < 1181 then 193 else 194 else if n < 1193 then 195 else 196 else if n < 1217 then
  if n < 1213 then 197 else 198 else if n < 1223 then 199 else if n < 1229 then 200 else 201 else
  if n < 1277 then if n < 1249 then if n < 1237 then 202 else 203 else if n < 1259 then 204 else 205
  else if n < 1283 then if n < 1279 then 206 else 207 else if n < 1289 then 208 else
  if n < 1291 then 209 else 210 else if n < 1559 then if n < 1439 then if n < 1367 then
  if n < 1319 then if n < 1303 then if n < 1301 then 211 else 212 else if n < 1307 then 213 else 214
  else if n < 1327 then if n < 1321 then 215 else 216 else if n < 1361 then 217 else 218 else
  if n < 1409 then if n < 1381 then if n < 1373 then 219 else 220 else if n < 1399 then 221 else 222
  else if n < 1427 then if n < 1423 then 223 else 224 else if n < 1429 then 225 else
  if n < 1433 then 226 else 227 else if n < 1489 then if n < 1459 then if n < 1451 then
  if n < 1447 then 228 else 229 else if n < 1453 then 230 else 231 else if n < 1481 then
  if n < 1471 then 232 else 233 else if n < 1483 then 234 else if n < 1487 then 235 else 236 else
  if n < 1523 then if n < 1499 then if n < 1493 then 237 else 238 else if n < 1511 then 239 else 240
  else if n < 1543 then if n < 1531 then 241 else 242 else if n < 1549 then 243 else
  if n < 1553 then 244 else 245 else if n < 1693 then if n < 1613 then if n < 1583 then
  if n < 1571 then if n < 1567 then 246 else 247 else if n < 1579 then 248 else 249 else
  if n < 1601 then if n < 1597 then 250 else 251 else if n < 1607 then 252 else if n < 1609 then 253
  else 254 else if n < 1637 then if n < 1621 then if n < 1619 then 255 else 256 else
  if n < 1627 then 257 else 258 else if n < 1663 then if n < 1657 then 259 else 260 else
  if n < 1667 then 261 else if n < 1669 then 262 else 263 else if n < 1753 then if n < 1721 then
  if n < 1699 then if n < 1697 then 264 else 265 else if n < 1709 then 266 else 267 else
  if n < 1733 then if n < 1723 then 268 else 269 else if n < 1741 then 270 else if n < 1747 then 271
  else 272 else if n < 1787 then if n < 1777 then if n < 1759 then 273 else 274 else
  if n < 1783 then 275 else 276 else if n < 1801 then if n < 1789 then 277 else 278 else
  if n < 1811 then 279 else if n < 1823 then 280 else 281 else if n < 2927 then if n < 2377 then
  if n < 2099 then if n < 1979 then if n < 1889 then if n < 1871 then if n < 1861 then
  if n < 1847 then 282 else 283 else if n < 1867 then 284 else 285 else if n < 1877 then
  if n < 1873 then 286 else 287 else if n < 1879 then 288 else 289 else if n < 1931 then
  if n < 1907 then if n < 1901 then 290 else 291 else if n < 1913 then 292 else 293 else
  if n < 1949 then if n < 1933 then 294 else 295 else if n < 1951 then 296 else if n < 1973 then 297
  else 298 else if n < 2029 then if n < 1999 then if n < 1993 then if n < 1987 then 299 else 300
  else if n < 1997 then 301 else 302 else if n < 2011 then if n < 2003 then 303 else 304 else
  if n < 2017 then 305 else if n < 2027 then 306 else 307 else if n < 2069 then if n < 2053 then
  if n < 2039 then 308 else 309 else if n < 2063 then 310 else 311 else if n < 2083 then
  if n < 2081 then 312 else 313 else if n < 2087 then 314 else if n < 2089 then 315 else 316 else
  if n < 2243 then if n < 2153 then if n < 2131 then if n < 2113 then if n < 2111 then 317 else 318
  else if n < 2129 then 319 else 320 else if n < 2141 then if n < 2137 then 321 else 322 else
  if n < 2143 then 323 else 324 else if n < 2207 then if n < 2179 then if n < 2161 then 325 else 326
  else if n < 2203 then 327 else 328 else if n < 2221 then if n < 2213 then 329 else 330 else
  if n < 2237 then 331 else if n < 2239 then 332 else 333 else if n < 2309 then if n < 2273 then
  if n < 2267 then if n < 2251 then 334 else 335 else if n < 2269 then 336 else 337 else
  if n < 2287 then if n < 2281 then 338 else 339 else if n < 2293 then 340 else if n < 2297 then 341
  else 342 else if n < 2341 then if n < 2333 then if n < 2311 then 343 else 344 else
  if n < 2339 then 345 else 346 else if n < 2351 then if n < 2347 then 347 else 348 else
  if n < 2357 then 349 else if n < 2371 then 350 else 351 else if n < 2671 then if n < 2521 then
  if n < 2423 then if n < 2393 then if n < 2383 then if n < 2381 then 352 else 353 else
  if n < 2389 then 354 else 355 else if n < 2411 then if n < 2399 then 356 else 357 else
  if n < 2417 then 358 else 359 else if n < 2459 then if n < 2441 then if n < 2437 then 360 else 361
  else if n < 2447 then 362 else 363 else if n < 2473 then if n < 2467 then 364 else 365 else
  if n < 2477 then 366 else if n < 2503 then 367 else 368 else if n < 2593 then if n < 2549 then
  if n < 2539 then if n < 2531 then 369 else 370 else if n < 2543 then 371 else 372 else
  if n < 2557 then if n < 2551 then 373 else 374 else if n < 2579 then 375 else if n < 2591 then 376
  else 377 else if n < 2633 then if n < 2617 then if n < 2609 then 378 else 379 else
  if n < 2621 then 380 else 381 else if n < 2657 then if n < 2647 then 382 else 383 else
  if n < 2659 then 384 else if n < 2663 then 385 else 386 else if n < 2789 then if n < 2713 then
  if n < 2689 then if n < 2683 then if n < 2677 then 387 else 388 else if n < 2687 then 389 else 390
  else if n < 2699 then if n < 2693 then 391 else 392 else if n < 2707 then 393 else
  if n < 2711 then 394 else 395 else if n < 2741 then if n < 2729 then if n < 2719 then 396 else 397
  else if n < 2731 then 398 else 399 else if n < 2753 then if n < 2749 then 400 else 401 else
  if n < 2767 then 402 else if n < 2777 then 403 else 404 else if n < 2851 then if n < 2803 then
  if n < 2797 then if n < 2791 then 405 else 406 else if n < 2801 then 407 else 408 else
  if n < 2833 then if n < 2819 then 409 else 410 else if n < 2837 then 411 else if n < 2843 then 412
  else 413 else if n < 2887 then if n < 2861 then if n < 2857 then 414 else 415 else
  if n < 2879 then 416 else 417 else if n < 2903 then if n < 2897 then 418 else 419 else
  if n < 2909 then 420 else if n < 2917 then 421 else 422 else if n < 3533 then if n < 3251 then
  if n < 3079 then if n < 3001 then if n < 2963 then if n < 2953 then if n < 2939 then 423 else 424
  else if n < 2957 then 425 else 426 else if n < 2971 then if n < 2969 then 427 else 428 else
  if n < 2999 then 429 else 430 else if n < 3037 then if n < 3019 then if n < 3011 then 431 else 432
  else if n < 3023 then 433 else 434 else if n < 3049 then if n < 3041 then 435 else 436 else
  if n < 3061 then 437 else if n < 3067 then 438 else 439 else if n < 3169 then if n < 3119 then
  if n < 3089 then if n < 3083 then 440 else 441 else if n < 3109 then 442 else 443 else
  if n < 3137 then if n < 3121 then 444 else 445 else if n < 3163 then 446 else if n < 3167 then 447
  else 448 else if n < 3203 then if n < 3187 then if n < 3181 then 449 else 450 else
  if n < 3191 then 451 else 452 else if n < 3217 then if n < 3209 then 453 else 454 else
  if n < 3221 then 455 else if n < 3229 then 456 else 457 else if n < 3373 then if n < 3319 then
  if n < 3271 then if n < 3257 then if n < 3253 then 458 else 459 else if n < 3259 then 460 else 461
  else if n < 3301 then if n < 3299 then 462 else 463 else if n < 3307 then 464 else
  if n < 3313 then 465 else 466 else if n < 3343 then if n < 3329 then if n < 3323 then 467 else 468
  else if n < 3331 then 469 else 470 else if n < 3359 then if n < 3347 then 471 else 472 else
  if n < 3361 then 473 else if n < 3371 then 474 else 475 else if n < 3463 then if n < 3413 then
  if n < 3391 then if n < 3389 then 476 else 477 else if n < 3407 then 478 else 479 else
  if n < 3449 then if n < 3433 then 480 else 481 else if n < 3457 then 482 else if n < 3461 then 483
  else 484 else if n < 3499 then if n < 3469 then if n < 3467 then 485 else 486 else
  if n < 3491 then 487 else 488 else if n < 3517 then if n < 3511 then 489 else 490 else
  if n < 3527 then 491 else if n < 3529 then 492 else 493 else if n < 3803 then if n < 3659 then
  if n < 3583 then if n < 3557 then if n < 3541 then if n < 3539 then 494 else 495 else
  if n < 3547 then 496 else 497 else if n < 3571 then if n < 3559 then 498 else 499 else
  if n < 3581 then 500 else 501 else if n < 3617 then if n < 3607 then if n < 3593 then 502 else 503
  else if n < 3613 then 504 else 505 else if n < 3631 then if n < 3623 then 506 else 507 else
  if n < 3637 then 508 else if n < 3643 then 509 else 510 else if n < 3727 then if n < 3691 then
  if n < 3673 then if n < 3671 then 511 else 512 else if n < 3677 then 513 else 514 else
  if n < 3701 then if n < 3697 then 515 else 516 else if n < 3709 then 517 else if n < 3719 then 518
  else 519 else if n < 3767 then if n < 3739 then if n < 3733 then 520 else 521 else
  if n < 3761 then 522 else 523 else if n < 3779 then if n < 3769 then 524 else 525 else
  if n < 3793 then 526 else if n < 3797 then 527 else 528 else if n < 3943 then if n < 3881 then
  if n < 3847 then if n < 3823 then if n < 3821 then 529 else 530 else if n < 3833 then 531 else 532
  else if n < 3853 then if n < 3851 then 533 else 534 else if n < 3863 then 535 else
  if n < 3877 then 536 else 537 else if n < 3917 then if n < 3907 then if n < 3889 then 538 else 539
  else if n < 3911 then 540 else 541 else if n < 3923 then if n < 3919 then 542 else 543 else
  if n < 3929 then 544 else if n < 3931 then 545 else 546 else if n < 4021 then if n < 4001 then
  if n < 3967 then if n < 3947 then 547 else 548 else if n < 3989 then 549 else 550 else
  if n < 4007 then if n < 4003 then 551 else 552 else if n < 4013 then 553 else if n < 4019 then 554
  else 555 else if n < 4057 then if n < 4049 then if n < 4027 then 556 else 557 else
  if n < 4051 then 558 else 559 else if n < 4079 then if n < 4073 then 560 else 561 else
  if n < 4091 then 562 else if n < 4093 then 563 else 564
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem pc_zero : pc 0 = 0 := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private def RecurrenceBlock (b : ℕ) : Prop :=
  ∀ i : Fin 64,
    pc (64*b + i.val + 1) =
      pc (64*b + i.val) + fastPrimeFlag (64*b + i.val + 1)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_0 : RecurrenceBlock 0 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_1 : RecurrenceBlock 1 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_2 : RecurrenceBlock 2 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_3 : RecurrenceBlock 3 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_4 : RecurrenceBlock 4 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_5 : RecurrenceBlock 5 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_6 : RecurrenceBlock 6 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_7 : RecurrenceBlock 7 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_8 : RecurrenceBlock 8 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_9 : RecurrenceBlock 9 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_10 : RecurrenceBlock 10 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_11 : RecurrenceBlock 11 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_12 : RecurrenceBlock 12 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_13 : RecurrenceBlock 13 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_14 : RecurrenceBlock 14 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_15 : RecurrenceBlock 15 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_16 : RecurrenceBlock 16 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_17 : RecurrenceBlock 17 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_18 : RecurrenceBlock 18 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_19 : RecurrenceBlock 19 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_20 : RecurrenceBlock 20 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_21 : RecurrenceBlock 21 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_22 : RecurrenceBlock 22 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_23 : RecurrenceBlock 23 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_24 : RecurrenceBlock 24 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_25 : RecurrenceBlock 25 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_26 : RecurrenceBlock 26 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_27 : RecurrenceBlock 27 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_28 : RecurrenceBlock 28 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_29 : RecurrenceBlock 29 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_30 : RecurrenceBlock 30 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_31 : RecurrenceBlock 31 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_32 : RecurrenceBlock 32 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_33 : RecurrenceBlock 33 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_34 : RecurrenceBlock 34 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_35 : RecurrenceBlock 35 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_36 : RecurrenceBlock 36 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_37 : RecurrenceBlock 37 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_38 : RecurrenceBlock 38 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_39 : RecurrenceBlock 39 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_40 : RecurrenceBlock 40 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_41 : RecurrenceBlock 41 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_42 : RecurrenceBlock 42 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_43 : RecurrenceBlock 43 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_44 : RecurrenceBlock 44 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_45 : RecurrenceBlock 45 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_46 : RecurrenceBlock 46 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_47 : RecurrenceBlock 47 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_48 : RecurrenceBlock 48 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_49 : RecurrenceBlock 49 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_50 : RecurrenceBlock 50 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_51 : RecurrenceBlock 51 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_52 : RecurrenceBlock 52 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_53 : RecurrenceBlock 53 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_54 : RecurrenceBlock 54 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_55 : RecurrenceBlock 55 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_56 : RecurrenceBlock 56 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_57 : RecurrenceBlock 57 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_58 : RecurrenceBlock 58 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_59 : RecurrenceBlock 59 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_60 : RecurrenceBlock 60 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_61 : RecurrenceBlock 61 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_62 : RecurrenceBlock 62 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_block_63 : RecurrenceBlock 63 := by
  unfold RecurrenceBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem recurrence_blocks (b : ℕ) (hb : b < 64) : RecurrenceBlock b := by
  interval_cases b
  · exact recurrence_block_0
  · exact recurrence_block_1
  · exact recurrence_block_2
  · exact recurrence_block_3
  · exact recurrence_block_4
  · exact recurrence_block_5
  · exact recurrence_block_6
  · exact recurrence_block_7
  · exact recurrence_block_8
  · exact recurrence_block_9
  · exact recurrence_block_10
  · exact recurrence_block_11
  · exact recurrence_block_12
  · exact recurrence_block_13
  · exact recurrence_block_14
  · exact recurrence_block_15
  · exact recurrence_block_16
  · exact recurrence_block_17
  · exact recurrence_block_18
  · exact recurrence_block_19
  · exact recurrence_block_20
  · exact recurrence_block_21
  · exact recurrence_block_22
  · exact recurrence_block_23
  · exact recurrence_block_24
  · exact recurrence_block_25
  · exact recurrence_block_26
  · exact recurrence_block_27
  · exact recurrence_block_28
  · exact recurrence_block_29
  · exact recurrence_block_30
  · exact recurrence_block_31
  · exact recurrence_block_32
  · exact recurrence_block_33
  · exact recurrence_block_34
  · exact recurrence_block_35
  · exact recurrence_block_36
  · exact recurrence_block_37
  · exact recurrence_block_38
  · exact recurrence_block_39
  · exact recurrence_block_40
  · exact recurrence_block_41
  · exact recurrence_block_42
  · exact recurrence_block_43
  · exact recurrence_block_44
  · exact recurrence_block_45
  · exact recurrence_block_46
  · exact recurrence_block_47
  · exact recurrence_block_48
  · exact recurrence_block_49
  · exact recurrence_block_50
  · exact recurrence_block_51
  · exact recurrence_block_52
  · exact recurrence_block_53
  · exact recurrence_block_54
  · exact recurrence_block_55
  · exact recurrence_block_56
  · exact recurrence_block_57
  · exact recurrence_block_58
  · exact recurrence_block_59
  · exact recurrence_block_60
  · exact recurrence_block_61
  · exact recurrence_block_62
  · exact recurrence_block_63
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem pc_recurrence (n : ℕ) (hn : n < 4096) :
    pc (n+1) = pc n + fastPrimeFlag (n+1) := by
  have hb : n / 64 < 64 := by omega
  have hi : n % 64 < 64 := Nat.mod_lt n (by decide)
  have h := recurrence_blocks (n / 64) hb ⟨n % 64, hi⟩
  change pc (64 * (n / 64) + n % 64 + 1) =
    pc (64 * (n / 64) + n % 64) +
      fastPrimeFlag (64 * (n / 64) + n % 64 + 1) at h
  have heq : 64 * (n / 64) + n % 64 = n := by omega
  simpa only [heq] using h

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem pc_correct : ∀ n : ℕ, n ≤ 4096 → pc n = Nat.primeCounting n := by
  intro n
  induction n with
  | zero =>
      intro _
      simpa only [Nat.primeCounting_zero] using pc_zero
  | succ n ih =>
      intro hn
      rw [pc_recurrence n (by omega), ih (by omega), fastPrimeFlag_eq]
      have hcount : Nat.primeCounting (n+1) = Nat.primeCounting n +
          (if (n+1).Prime then 1 else 0) := by
        simpa only [Nat.primeCounting, Nat.primeCounting'] using
          (Nat.count_succ Nat.Prime (n+1))
      exact hcount.symm

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private def TableInequalityBlock (b : ℕ) : Prop :=
  ∀ i : Fin 64, fastPrimeFlag (64*b + i.val) = 1 → 43 < 64*b + i.val →
    pc (Nat.sqrt (2*(64*b + i.val))) +
      (pc (64*b + i.val - 1) - pc (2*(64*b + i.val)/3)) <
        D (64*b + i.val) + 1

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_0 : TableInequalityBlock 0 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_1 : TableInequalityBlock 1 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_2 : TableInequalityBlock 2 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_3 : TableInequalityBlock 3 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_4 : TableInequalityBlock 4 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_5 : TableInequalityBlock 5 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_6 : TableInequalityBlock 6 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_7 : TableInequalityBlock 7 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_8 : TableInequalityBlock 8 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_9 : TableInequalityBlock 9 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_10 : TableInequalityBlock 10 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_11 : TableInequalityBlock 11 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_12 : TableInequalityBlock 12 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_13 : TableInequalityBlock 13 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_14 : TableInequalityBlock 14 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_15 : TableInequalityBlock 15 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_16 : TableInequalityBlock 16 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_17 : TableInequalityBlock 17 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_18 : TableInequalityBlock 18 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_19 : TableInequalityBlock 19 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_20 : TableInequalityBlock 20 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_21 : TableInequalityBlock 21 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_22 : TableInequalityBlock 22 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_23 : TableInequalityBlock 23 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_24 : TableInequalityBlock 24 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_25 : TableInequalityBlock 25 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_26 : TableInequalityBlock 26 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_27 : TableInequalityBlock 27 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_28 : TableInequalityBlock 28 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_29 : TableInequalityBlock 29 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_30 : TableInequalityBlock 30 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_31 : TableInequalityBlock 31 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_32 : TableInequalityBlock 32 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_33 : TableInequalityBlock 33 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_34 : TableInequalityBlock 34 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_35 : TableInequalityBlock 35 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_36 : TableInequalityBlock 36 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_37 : TableInequalityBlock 37 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_38 : TableInequalityBlock 38 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_39 : TableInequalityBlock 39 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_40 : TableInequalityBlock 40 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_41 : TableInequalityBlock 41 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_42 : TableInequalityBlock 42 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_43 : TableInequalityBlock 43 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_44 : TableInequalityBlock 44 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_45 : TableInequalityBlock 45 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_46 : TableInequalityBlock 46 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_47 : TableInequalityBlock 47 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_48 : TableInequalityBlock 48 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_49 : TableInequalityBlock 49 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_50 : TableInequalityBlock 50 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_51 : TableInequalityBlock 51 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_52 : TableInequalityBlock 52 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_53 : TableInequalityBlock 53 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_54 : TableInequalityBlock 54 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_55 : TableInequalityBlock 55 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_56 : TableInequalityBlock 56 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_57 : TableInequalityBlock 57 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_58 : TableInequalityBlock 58 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_59 : TableInequalityBlock 59 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_60 : TableInequalityBlock 60 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_61 : TableInequalityBlock 61 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_62 : TableInequalityBlock 62 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_block_63 : TableInequalityBlock 63 := by
  unfold TableInequalityBlock
  decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
private theorem inequality_blocks (b : ℕ) (hb : b < 64) : TableInequalityBlock b := by
  interval_cases b
  · exact inequality_block_0
  · exact inequality_block_1
  · exact inequality_block_2
  · exact inequality_block_3
  · exact inequality_block_4
  · exact inequality_block_5
  · exact inequality_block_6
  · exact inequality_block_7
  · exact inequality_block_8
  · exact inequality_block_9
  · exact inequality_block_10
  · exact inequality_block_11
  · exact inequality_block_12
  · exact inequality_block_13
  · exact inequality_block_14
  · exact inequality_block_15
  · exact inequality_block_16
  · exact inequality_block_17
  · exact inequality_block_18
  · exact inequality_block_19
  · exact inequality_block_20
  · exact inequality_block_21
  · exact inequality_block_22
  · exact inequality_block_23
  · exact inequality_block_24
  · exact inequality_block_25
  · exact inequality_block_26
  · exact inequality_block_27
  · exact inequality_block_28
  · exact inequality_block_29
  · exact inequality_block_30
  · exact inequality_block_31
  · exact inequality_block_32
  · exact inequality_block_33
  · exact inequality_block_34
  · exact inequality_block_35
  · exact inequality_block_36
  · exact inequality_block_37
  · exact inequality_block_38
  · exact inequality_block_39
  · exact inequality_block_40
  · exact inequality_block_41
  · exact inequality_block_42
  · exact inequality_block_43
  · exact inequality_block_44
  · exact inequality_block_45
  · exact inequality_block_46
  · exact inequality_block_47
  · exact inequality_block_48
  · exact inequality_block_49
  · exact inequality_block_50
  · exact inequality_block_51
  · exact inequality_block_52
  · exact inequality_block_53
  · exact inequality_block_54
  · exact inequality_block_55
  · exact inequality_block_56
  · exact inequality_block_57
  · exact inequality_block_58
  · exact inequality_block_59
  · exact inequality_block_60
  · exact inequality_block_61
  · exact inequality_block_62
  · exact inequality_block_63
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem checked_finite : ∀ p : Fin 4096,
    p.val.Prime → 43 < p.val → U p.val < D p.val + 1 := by
  intro p hp hlo
  have hb : p.val / 64 < 64 := by have := p.isLt; omega
  have hi : p.val % 64 < 64 := Nat.mod_lt p.val (by decide)
  have h := inequality_blocks (p.val / 64) hb ⟨p.val % 64, hi⟩
  change fastPrimeFlag (64 * (p.val / 64) + p.val % 64) = 1 →
    43 < 64 * (p.val / 64) + p.val % 64 →
    pc (Nat.sqrt (2 * (64 * (p.val / 64) + p.val % 64))) +
      (pc (64 * (p.val / 64) + p.val % 64 - 1) -
        pc (2 * (64 * (p.val / 64) + p.val % 64) / 3)) <
      D (64 * (p.val / 64) + p.val % 64) + 1 at h
  have heq : 64 * (p.val / 64) + p.val % 64 = p.val := by omega
  rw [heq] at h
  have hsqrt : Nat.sqrt (2*p.val) ≤ 4096 := by
    apply Nat.le_of_lt_succ
    apply Nat.sqrt_lt.mpr
    have := p.isLt
    omega
  have hsub : p.val - 1 ≤ 4096 := by have := p.isLt; omega
  have hdiv : 2*p.val/3 ≤ 4096 := by have := p.isLt; omega
  unfold U
  rw [← pc_correct (Nat.sqrt (2*p.val)) hsqrt,
    ← pc_correct (p.val-1) hsub, ← pc_correct (2*p.val/3) hdiv]
  have hflag : fastPrimeFlag p.val = 1 := by
    rw [fastPrimeFlag_eq, if_pos hp]
  exact h hflag hlo

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem finite_inequality {p : ℕ} (hp : p.Prime) (hlo : 43 < p)
    (hhi : p < 4096) : U p < D p + 1 :=
  checked_finite ⟨p, hhi⟩ hp hlo

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
theorem finite_crossing_inequality {p : ℕ} (hp : p.Prime) (hlo : 43 < p)
    (hhi : p < 4096) :
    Nat.primeCounting (Nat.sqrt (2*p)) + Nat.primeCounting (p-1) -
      Nat.primeCounting (2*p/3) < ((p-1)/2 - p/3) + 1 := by
  have h := finite_inequality hp hlo hhi
  rw [U_eq_sum_sub (by omega : 3 ≤ p)] at h
  exact h

end PatternCount
end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem primeIntroductionPattern (s : GreedySeq) : PrimeIntroductionPattern s := by
  have hall : ∀ p n, NewPrimeAt s n p → p ≠ 2 → s.a n = 2*p := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro n hnew hp2
      by_cases hp43 : p ≤ 43
      · exact PrimePatternBase.firstMultiple_eq_twice s hnew hp43 hp2
      by_contra hbad
      have hobs := bad_introduction_count_obstruction s hnew hp2 hbad
        (fun m r hr hnewr hr2 => ih r hr m hnewr hr2)
      have hcount : Nat.primeCounting (Nat.sqrt (2*p)) +
          (Nat.primeCounting (p-1) - Nat.primeCounting (2*p/3)) <
          (p-1)/2 - p/3 + 1 := by
        by_cases hp4096 : 4096 ≤ p
        · exact primeStructure_large_count hp4096
        · exact PatternCount.finite_inequality hnew.1 (by omega) (by omega)
      omega
  exact fun n p hnew hp2 => hall p n hnew hp2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem firstMultiple_eq_twice (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) : s.a n = 2*p :=
  primeIntroductionPattern s n p h hp2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem firstMultiple_predecessor_even (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) : 2 ∣ s.a (n-1) :=
  (firstMultiple_eq_twice_iff_even_predecessor s h hp2).mp
    (firstMultiple_eq_twice s h hp2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem firstMultiple_triple (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) :
    s.a n = 2*p ∧ s.a (n+1) = p ∧ s.a (n+2) = 3*p := by
  have he := firstMultiple_eq_twice s h hp2
  exact ⟨he, firstMultiple_next_prime s h hp2,
    firstMultiple_next_three_of_twice s h hp2 he⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem firstMultiple_frontier (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) : frontier s (n-1) = 2*p :=
  firstMultiple_frontier_of_twice s h hp2 (firstMultiple_eq_twice s h hp2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem odd_prime_triple_exists (s : GreedySeq) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ n, NewPrimeAt s n p ∧ s.a n = 2*p ∧
      s.a (n+1) = p ∧ s.a (n+2) = 3*p := by
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  exact ⟨n, hn, firstMultiple_triple s hn hp2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem prime_occurrence_block (s : GreedySeq) {i p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (heq : s.a i = p) :
    3 ≤ i ∧ s.a (i-1) = 2*p ∧ s.a (i+1) = 3*p ∧
      frontier s (i-2) = 2*p := by
  obtain ⟨hi, hnew⟩ := primeOccurrenceIntro s hp hp2 heq
  have htriple := firstMultiple_triple s hnew hp2
  have he : i-1+2 = i+1 := by omega
  have hf : i-1-1 = i-2 := by omega
  exact ⟨hi, htriple.1, by simpa [he] using htriple.2.2,
    by simpa [hf] using firstMultiple_frontier s hnew hp2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem odd_prime_tick_unique (s : GreedySeq) {i p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (heq : s.a i = 3*p) :
    ∃ n, NewPrimeAt s n p ∧ i = n+2 ∧ s.a (i-1) = p := by
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  have htriple := firstMultiple_triple s hn hp2
  have hi : i = n+2 := s.injective (heq.trans htriple.2.2.symm)
  exact ⟨n, hn, hi, by simpa [hi] using htriple.2.1⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem primeStructure_odd_not_two_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ 2 ∣ p := by
  intro hd
  rcases (Nat.dvd_prime hp).mp hd with he | he
  · omega
  · exact hp2 he.symm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem primeStructure_tick_not_two_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ 2 ∣ 3*p := by
  intro hd
  rcases Nat.prime_two.dvd_mul.mp hd with h3 | hpdiv
  · exact (by decide : ¬ 2 ∣ 3) h3
  · exact primeStructure_odd_not_two_dvd hp hp2 hpdiv

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem prime_introductions_separated (s : GreedySeq) {n m p r : ℕ}
    (hp : NewPrimeAt s n p) (hp2 : p ≠ 2)
    (hr : NewPrimeAt s m r) (hr2 : r ≠ 2) (hnm : n < m) : n+4 ≤ m := by
  have htriple := firstMultiple_triple s hp hp2
  have hmeven : 2 ∣ s.a m := by
    rw [firstMultiple_eq_twice s hr hr2]
    exact Nat.dvd_mul_right 2 r
  have hmprev := firstMultiple_predecessor_even s hr hr2
  by_contra hnot
  have hc : m = n+1 ∨ m = n+2 ∨ m = n+3 := by omega
  rcases hc with hc | hc | hc
  · rw [hc, htriple.2.1] at hmeven
    exact primeStructure_odd_not_two_dvd hp.1 hp2 hmeven
  · rw [hc, htriple.2.2] at hmeven
    exact primeStructure_tick_not_two_dvd hp.1 hp2 hmeven
  · have he : m-1 = n+2 := by omega
    rw [he, htriple.2.2] at hmprev
    exact primeStructure_tick_not_two_dvd hp.1 hp2 hmprev

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem prime_introduction_before_frontier (s : GreedySeq) {n p t : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) (hnt : n ≤ t) : 2*p < frontier s t := by
  have hle := frontier_monotone s (show n-1 ≤ t by omega)
  rw [firstMultiple_frontier s h hp2] at hle
  have hne := frontier_ne_used s hnt
  rw [firstMultiple_eq_twice s h hp2] at hne
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem used_tick_prime_below_frontier (s : GreedySeq) {i p t : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (heq : s.a i = 3*p) (hit : i ≤ t) :
    2*p < frontier s t := by
  obtain ⟨n, hn, hi, _⟩ := odd_prime_tick_unique s hp hp2 heq
  exact prime_introduction_before_frontier s hn hp2 (by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem multipleFrontier_after_tick (s : GreedySeq) {n p : ℕ}
    (h : NewPrimeAt s n p) (hp2 : p ≠ 2) :
    multipleFrontier s p h.1.pos (n+2) = 4*p := by
  change leastUnusedMultiple s (n+2) p h.1.pos = 4*p
  exact leastUnusedMultiple_after_tick s h hp2 (firstMultiple_eq_twice s h hp2)

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def primeUps (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range t).filter (fun i => (s.a i).Prime ∧
    s.a i < frontier s t ∧ frontier s t ≤ s.a (i+1))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def pairedPrimeUps (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (primeUps s t).filter (fun i =>
    i+1 < t ∧ ¬ 2 ∣ s.a (i+1) ∧ s.a (i+2) < frontier s t)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def unpairedPrimeUps (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact primeUps s t \ pairedPrimeUps s t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem earlyEvenCount_eq_index_card (s : GreedySeq) (t : ℕ) :
    earlyEvenCount s t = ((Finset.range (t+1)).filter
      (fun i => 2 ∣ s.a i ∧ frontier s t < s.a i)).card := by
  classical
  unfold earlyEvenCount
  rw [Finset.filter_image]
  exact Finset.card_image_of_injective _ s.injective

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem earlyEvenCount_le_unpaired (s : GreedySeq) (t : ℕ) (ht : 1 ≤ t) :
    earlyEvenCount s t ≤ Nat.primeCounting (Nat.sqrt (frontier s t)) +
      (unpairedPrimeUps s t).card + 1 := by
  classical
  let e := frontier s t
  let U := (Finset.range t).filter (fun i => s.a i < e ∧ e ≤ s.a (i+1))
  let D := (Finset.range t).filter (fun i => e ≤ s.a i ∧ s.a (i+1) < e)
  let F := (Finset.range t).filter (fun i => 2 ∣ s.a i ∧ e < s.a i)
  let C := U.filter (fun i => ¬ (s.a i).Prime)
  let P := pairedPrimeUps s t
  let Q := unpairedPrimeUps s t
  let J := P.image (fun i => i+1)
  have he : 4 ≤ e := frontier_ge_four s ht
  have hFD : F ⊆ D := by
    intro i hi
    obtain ⟨hit, heven, hhigh⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hit,
      early_even_forces_down s (Finset.mem_range.mp hit) heven hhigh⟩
  have hJD : J ⊆ D := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hu, hit, _, hlow⟩ := Finset.mem_filter.mp hi
    have hhigh := (Finset.mem_filter.mp hu).2.2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hit, hhigh, by simpa using hlow⟩
  have hdis : Disjoint F J := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'
    have hodd := (Finset.mem_filter.mp hi).2.2.1
    exact hodd (Finset.mem_filter.mp hj).2.1
  have hJcard : J.card = P.card :=
    Finset.card_image_of_injective _ (fun i j h => by omega)
  have hdown : F.card + P.card ≤ D.card := by
    rw [← hJcard, ← Finset.card_union_of_disjoint hdis]
    exact Finset.card_le_card (Finset.union_subset hFD hJD)
  have hbalance : D.card ≤ U.card := by
    rw [← downCount_eq_card, ← upCount_eq_card]
    apply downCount_le_upCount
    rw [s.seed_zero]
    omega
  have hC : C.card ≤ Nat.primeCounting (Nat.sqrt e) := by
    apply s.composite_upcrossings_bound
    · intro i hi
      obtain ⟨hui, hnp⟩ := Finset.mem_filter.mp hi
      have hbig : 1 < s.a i := by
        have hp := s.positive i
        by_contra h
        have hi1 : s.a i = 1 := by omega
        have hi0 : i = 0 := s.injective (hi1.trans s.seed_zero.symm)
        have hc := (Finset.mem_filter.mp hui).2.2
        rw [hi0, s.seed_one] at hc
        omega
      exact ⟨hbig, hnp⟩
    · intro i hi
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hUcard : U.card = C.card + (primeUps s t).card := by
    have hp : U.filter (fun i => (s.a i).Prime) = primeUps s t := by
      ext i
      simp only [U, primeUps, Finset.mem_filter]
      tauto
    rw [← hp]
    have hc := Finset.card_filter_add_card_filter_not (s := U) (p := fun i => (s.a i).Prime)
    dsimp [C]
    omega
  have hPsub : P ⊆ primeUps s t := Finset.filter_subset _ _
  have hPcard : (primeUps s t).card = P.card + Q.card := by
    have hc := Finset.card_sdiff_add_card_eq_card hPsub
    dsimp [P, Q, unpairedPrimeUps] at *
    omega
  have hFcard : earlyEvenCount s t ≤ F.card + 1 := by
    rw [earlyEvenCount_eq_index_card]
    change ((Finset.range (t+1)).filter
      (fun i => 2 ∣ s.a i ∧ e < s.a i)).card ≤ F.card + 1
    have hsubset : ((Finset.range (t+1)).filter
        (fun i => 2 ∣ s.a i ∧ e < s.a i)) ⊆ insert t F := by
      intro i hi
      obtain ⟨hir, hp⟩ := Finset.mem_filter.mp hi
      by_cases hit : i = t
      · exact Finset.mem_insert.mpr (Or.inl hit)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hir; omega), hp⟩))
    have hc := Finset.card_le_card hsubset
    have hd := Finset.card_insert_le t F
    omega
  dsimp [e, Q] at *
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem tick_self_paired (s : GreedySeq) {t i p : ℕ}
    (hu : i ∈ primeUps s t) (hit : i+1 < t)
    (htick : s.a (i+1) = 3*p) (hodd : ¬ 2 ∣ 3*p)
    (hB : multiple3Frontier s (i+1) ≤ frontier s t) :
    i ∈ pairedPrimeUps s t := by
  classical
  have hb := multiple3Frontier_spec s (i+1)
  have hle : s.a (i+2) ≤ multiple3Frontier s (i+1) := by
    apply s.minimal (i+2) (by omega) _ hb.1 hb.2.2
    have hi : i+2-1 = i+1 := by omega
    rw [hi, htick]
    exact ⟨3, Nat.prime_three, Nat.dvd_mul_right 3 p, hb.2.1⟩
  have hne : s.a (i+2) ≠ frontier s t := frontier_ne_used s (by omega)
  apply Finset.mem_filter.mpr
  exact ⟨hu, hit, by rwa [htick], lt_of_le_of_ne (hle.trans hB) hne⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem unpaired_tick_near_frontier (s : GreedySeq) {t i p : ℕ}
    (hu : i ∈ unpairedPrimeUps s t) (hit : i+1 < t) (hi : 3 ≤ i)
    (hp : s.a i = p) (htwo : s.a (i-1) = 2*p)
    (htick : s.a (i+1) = 3*p) (hodd : ¬ 2 ∣ 3*p)
    (hbefore : frontier s (i-2) = 2*p) :
    2*p < frontier s t ∧ frontier s t <
      2*p + 8*priorPeak (earlyEvenCount s) t + 8 := by
  classical
  obtain ⟨hup, hnot⟩ := Finset.mem_sdiff.mp hu
  have hpodd : ¬ 2 ∣ s.a i := by
    rw [hp]
    intro hd
    exact hodd (dvd_mul_of_dvd_right hd 3)
  have hadvance : frontier s (i+1) ≤
      2*p + 2*earlyEvenCount s (i-2) + 2 := by
    have h1 : i+1-2 = i-1 := by omega
    have h2 : i+1-1 = i := by omega
    have h3 : i+1-3 = i-2 := by omega
    exact frontier_advance_tick_block s (k := i+1) (by omega)
      (by rwa [h1]) (by rwa [h2]) (by rwa [htick]) (by rwa [h3])
  have hB : frontier s t < multiple3Frontier s (i+1) := by
    by_contra h
    exact hnot (tick_self_paired s hup hit htick hodd (by omega))
  have hthree := multiple3Frontier_le_frontier_add s (i+1)
  have hk : earlyEvenCount s (i+1) ≤ priorPeak (earlyEvenCount s) t :=
    Finset.le_sup (Finset.mem_range.mpr hit)
  have hk' : earlyEvenCount s (i-2) ≤ priorPeak (earlyEvenCount s) t :=
    Finset.le_sup (Finset.mem_range.mpr (by omega))
  have hle : 2*p ≤ frontier s t := by
    rw [← hbefore]
    exact frontier_monotone s (by omega)
  have hne : 2*p ≠ frontier s t := by
    intro he
    exact frontier_ne_used s (i := i-1) (by omega) (htwo.trans he)
  exact ⟨lt_of_le_of_ne hle hne, by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem nearby_prime_family_bound (s : GreedySeq) (e K : ℕ)
    (Q : Finset ℕ) (he : 2 ∣ e)
    (hprime : ∀ i ∈ Q, (s.a i).Prime)
    (hnear : ∀ i ∈ Q, 2*s.a i < e ∧ e < 2*s.a i + 8*K + 8) :
    Q.card ≤ 48 * ((4*K+3)/210+1) + 4 := by
  classical
  let start := e/2 - (4*K+3)
  let R := (Finset.Ico start (start+(4*K+3))).filter Nat.Prime
  have hcard : Q.card ≤ R.card := by
    apply Finset.card_le_card_of_injOn s.a
    · intro i hi
      have hp := hprime i hi
      have hn := hnear i hi
      obtain ⟨r, hr⟩ := he
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ico.mpr ?_, hp⟩
      dsimp [start]
      omega
    · exact fun i _ j _ hij => s.injective hij
  have hs := prime_interval_sieve start (4*K+3)
  exact hcard.trans hs

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_ge_fourteen (s : GreedySeq) {t : ℕ} (ht : 8 ≤ t) :
    14 ≤ frontier s t := by
  have h := frontier_monotone s ht
  rw [FiniteBase.frontier_eq s (t := 8) (by omega)] at h
  exact h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem prime_up_at_least_five (s : GreedySeq) {t i : ℕ} (ht : 8 ≤ t)
    (hi : i ∈ primeUps s t) : 5 ≤ s.a i := by
  classical
  obtain ⟨_, hp, _, hu⟩ := Finset.mem_filter.mp hi
  have he := frontier_ge_fourteen s ht
  have hp2 := hp.two_le
  by_contra h
  have hc : s.a i = 2 ∨ s.a i = 3 ∨ s.a i = 4 := by omega
  rcases hc with hc | hc | hc
  · have hi1 : i = 1 := s.injective (hc.trans s.seed_one.symm)
    have hv : s.a 2 = 4 := FiniteBase.first_thirteen s (by omega)
    rw [hi1] at hu
    change frontier s t ≤ s.a 2 at hu
    omega
  · have hv : s.a 4 = 3 := FiniteBase.first_thirteen s (by omega)
    have hi4 : i = 4 := s.injective (hc.trans hv.symm)
    have hv' : s.a 5 = 9 := FiniteBase.first_thirteen s (by omega)
    rw [hi4] at hu
    change frontier s t ≤ s.a 5 at hu
    omega
  · rw [hc] at hp
    exact (by decide : ¬ Nat.Prime 4) hp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem prime_occurrence_backlink (s : GreedySeq) {i p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (heq : s.a i = p) :
    3 ≤ i ∧ NewPrimeAt s (i-1) p := by
  obtain ⟨n, hn⟩ := every_prime_introduced s hp
  have hi : n+1 = i := s.injective ((firstMultiple_next_prime s hn hp2).trans heq.symm)
  have hni := newPrime_index s hn hp2
  have hback : i-1 = n := by omega
  exact ⟨by omega, by rwa [hback]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def PrimePatternForCounts (s : GreedySeq) : Prop :=
  ∀ n p, NewPrimeAt s n p → p ≠ 2 → s.a n = 2*p

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem early_even_recurrence_of_prime_pattern (s : GreedySeq)
    (hpattern : PrimePatternForCounts s) {t : ℕ} (ht : 10 ≤ t) :
    earlyEvenCount s t ≤ Nat.primeCounting (Nat.sqrt (frontier s t)) +
      6 + 48 * ((4 * priorPeak (earlyEvenCount s) t + 3) / 210 + 1) := by
  classical
  let Q := unpairedPrimeUps s t
  let R := Q.filter (fun i => i+1 < t)
  let K := priorPeak (earlyEvenCount s) t
  have hprime : ∀ i ∈ R, (s.a i).Prime := by
    intro i hi
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).1).2.1
  have hnear : ∀ i ∈ R, 2*s.a i < frontier s t ∧
      frontier s t < 2*s.a i + 8*K + 8 := by
    intro i hi
    obtain ⟨hQ, hit⟩ := Finset.mem_filter.mp hi
    have hup := (Finset.mem_sdiff.mp hQ).1
    have hp := (Finset.mem_filter.mp hup).2.1
    have hp5 := prime_up_at_least_five s (by omega) hup
    have hp2 : s.a i ≠ 2 := by omega
    obtain ⟨hii, hnew⟩ := prime_occurrence_backlink s hp hp2 rfl
    have hfirst := hpattern (i-1) (s.a i) hnew hp2
    have htick := firstMultiple_next_three_of_twice s hnew hp2 hfirst
    have hbefore := firstMultiple_frontier_of_twice s hnew hp2 hfirst
    have h1 : i-1+2 = i+1 := by omega
    have h2 : i-1-1 = i-2 := by omega
    have hodd : ¬ 2 ∣ 3*s.a i := by
      apply Nat.prime_two.not_dvd_mul (by decide : ¬ 2 ∣ 3)
      intro hd
      exact hp2 ((hp.dvd_iff_eq (by omega : 2 ≠ 1)).mp hd)
    apply unpaired_tick_near_frontier s hQ hit hii rfl hfirst
      (by rwa [h1] at htick) hodd (by rwa [h2] at hbefore)
  have hRcard := nearby_prime_family_bound s (frontier s t) K R
    (frontier_spec s t).2.1 hprime hnear
  have hQcard : Q.card ≤ R.card+1 := by
    have hsub : Q ⊆ insert (t-1) R := by
      intro i hi
      by_cases hit : i+1 < t
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi, hit⟩))
      · have hir := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).1
        have hi' : i = t-1 := by have := Finset.mem_range.mp hir; omega
        exact Finset.mem_insert.mpr (Or.inl hi')
    have hc := Finset.card_le_card hsub
    have hd := Finset.card_insert_le (t-1) R
    omega
  have hcancel := earlyEvenCount_le_unpaired s t (by omega)
  dsimp [Q, K] at *
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem early_even_bound_of_prime_pattern
    (hpattern : PrimePatternForCounts canonical) : ∀ t,
    earlyEvenCount canonical t ≤
      12 * Nat.primeCounting (Nat.sqrt (frontier canonical t)) + 720 := by
  apply bootstrap_from_counting_recurrence
  · exact frontier_prime_count_monotone canonical
  · exact FiniteBase.earlyEvenBase
  · intro t ht
    exact early_even_recurrence_of_prime_pattern canonical hpattern ht

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def smoothValue (m : ℕ) : ℕ :=
  if m.Prime then 2*m else
  if (m/3).Prime ∧ m = 3*(m/3) then 2*(m/3) else m

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def MainRateTarget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |(smoothValue (actualA n) : ℝ) - (n+1 : ℕ)| ≤
      C * ((n+1 : ℕ) : ℝ) / Real.log ((n+1 : ℕ) : ℝ)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def EarlyEvenTarget : Prop := ∀ t,
  earlyEvenCount canonical t ≤ 12 * Nat.primeCounting (Nat.sqrt (frontier canonical t)) + 720

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def EarlyEvenBase : Prop := ∀ t, t ≤ 9 → earlyEvenCount canonical t ≤ 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def EarlyEvenRecurrence : Prop := ∀ t, 10 ≤ t →
  earlyEvenCount canonical t ≤ Nat.primeCounting (Nat.sqrt (frontier canonical t)) +
    6 + 48 * ((4 * priorPeak (earlyEvenCount canonical) t + 3) / 210 + 1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem earlyEvenTarget_of_base_and_recurrence
    (hbase : EarlyEvenBase) (hrec : EarlyEvenRecurrence) : EarlyEvenTarget :=
  bootstrap_from_counting_recurrence (earlyEvenCount canonical)
    (fun t => Nat.primeCounting (Nat.sqrt (frontier canonical t)))
    (frontier_prime_count_monotone canonical) hbase hrec

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem earlyEvenBase_verified : EarlyEvenBase := FiniteBase.earlyEvenBase

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem earlyEvenRecurrence_verified : EarlyEvenRecurrence := by
  intro t ht
  exact early_even_recurrence_of_prime_pattern canonical
    (primeIntroductionPattern canonical) ht

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem earlyEvenTarget_verified : EarlyEvenTarget :=
  earlyEvenTarget_of_base_and_recurrence earlyEvenBase_verified earlyEvenRecurrence_verified

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem earlyEvenBase_any (s : GreedySeq) :
    ∀ t, t ≤ 9 → earlyEvenCount s t ≤ 1 := by
  intro t ht
  rw [FiniteBase.earlyEvenCount_eq s (by omega : t < 13)]
  exact FiniteBase.checked_early_base ⟨t, by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem early_even_bound (s : GreedySeq) (t : ℕ) :
    earlyEvenCount s t ≤
      12 * Nat.primeCounting (Nat.sqrt (frontier s t)) + 720 := by
  apply bootstrap_from_counting_recurrence (earlyEvenCount s)
    (fun u => Nat.primeCounting (Nat.sqrt (frontier s u)))
    (frontier_prime_count_monotone s) (earlyEvenBase_any s)
  intro u hu
  exact early_even_recurrence_of_prime_pattern s (primeIntroductionPattern s) hu

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem even_not_tick {m : ℕ} (hm : 2 ∣ m) : ¬ spanTickValue m := by
  rintro ⟨p, hp, hp2, he⟩
  rw [he] at hm
  rcases Nat.prime_two.dvd_mul.mp hm with hthree | hpdiv
  · norm_num at hthree
  · exact hp2 ((hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp hpdiv)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_le_nonTickTop_add_two (s : GreedySeq) {t : ℕ} (ht : 1 ≤ t) :
    frontier s t ≤ nonTickTop s t + 2 := by
  have he := frontier_ge_four s ht
  have hpos : 0 < frontier s t-2 := by omega
  have heven : 2 ∣ frontier s t-2 := by
    obtain ⟨k, hk⟩ := (frontier_spec s t).2.1
    omega
  obtain ⟨i, hi, hv⟩ := smaller_even_used s (t := t) hpos heven (by omega)
  have hnt : ¬ spanTickValue (s.a i) := by rw [hv]; exact even_not_tick heven
  have hbound := nonTick_le_top s (by omega : i ≤ t) hnt
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem nonTickTop_quadratic (s : GreedySeq) {t : ℕ} (ht : 8 ≤ t) :
    (nonTickTop s t : ℝ) - (frontier s t : ℝ) ≤
      2 * (earlyEvenCount s t + 1 : ℕ)^2 +
      2 * (earlyEvenCount s t + 1 : ℕ) *
        Real.sqrt ((earlyEvenCount s t + 1 : ℕ)^2 + (frontier s t : ℝ)) :=
  s.nonTickTop_quadratic_of_prime_pattern t
    (by have := frontier_ge_fourteen s ht; omega) (primeIntroductionPattern s)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem eventually_early_count_bound (s : GreedySeq) :
    ∀ᶠ t : ℕ in Filter.atTop,
      ((earlyEvenCount s t+1 : ℕ) : ℝ) ≤ 793 * sqrtLogRate (frontier s t) := by
  have hf : Filter.Tendsto (fun t => (frontier s t : ℝ))
      Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop s)
  filter_upwards [hf.eventually eventually_bootstrap_count_bound] with t ht
  have hc := early_even_bound s t
  have hc' : ((earlyEvenCount s t+1 : ℕ) : ℝ) ≤
      12 * sqrtPrimeCount (frontier s t) + 721 := by
    have hn : ((earlyEvenCount s t+1 : ℕ) : ℝ) ≤
        12 * (Nat.primeCounting (Nat.sqrt (frontier s t)) : ℝ) + 721 := by
      exact_mod_cast (show earlyEvenCount s t+1 ≤
        12*Nat.primeCounting (Nat.sqrt (frontier s t))+721 by omega)
    simpa only [primeCounting_sqrt_nat_eq] using hn
  exact hc'.trans ht

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem eventually_nonTickTop_log_span (s : GreedySeq) :
    ∀ᶠ t : ℕ in Filter.atTop,
      (nonTickTop s t : ℝ) - (frontier s t : ℝ) ≤
        (4 * 793^2 + 2 * 793 : ℝ) * logRate (frontier s t) := by
  have hf : Filter.Tendsto (fun t => (frontier s t : ℝ))
      Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop s)
  filter_upwards [eventually_early_count_bound s,
    Filter.eventually_ge_atTop (8 : ℕ),
    (Real.tendsto_log_atTop.comp hf).eventually
      (Filter.eventually_ge_atTop (1 : ℝ))] with t hc ht hl
  have hquad := nonTickTop_quadratic s ht
  exact hquad.trans (span_bound_of_count_bound (by positivity)
    (by positivity) (by norm_num) hl hc)

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem observed_tick_prime_lt_frontier (s : GreedySeq) {t p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2)
    (hused : UsedBefore s.a (t+1) (3*p)) : p < frontier s t := by
  obtain ⟨i, hi, hv⟩ := hused
  obtain ⟨n, hn, hin, _⟩ := odd_prime_tick_unique s hp hp2 hv
  have hnidx := newPrime_index s hn hp2
  have hle : 2*p ≤ frontier s t := by
    rw [← firstMultiple_frontier s hn hp2]
    exact frontier_monotone s (by omega)
  have hp0 := hp.pos
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem tickAbove_card_le_primeCounting (s : GreedySeq) (t : ℕ) :
    (Clock.tickAbove s t spanTickValue).card ≤ Nat.primeCounting (frontier s t) := by
  classical
  let R := (frontier s t+1).primesBelow
  have hcard : R.card = Nat.primeCounting (frontier s t) :=
    Nat.primesBelow_card_eq_primeCounting' _
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun m : ℕ => m/3)
  · intro m hm
    obtain ⟨hodd, p, hp, hp2, hv⟩ := Finset.mem_filter.mp hm
    have hvalues := (Finset.mem_filter.mp hodd).1
    have hused := (Clock.mem_usedValues s t m).mp hvalues
    have hsmall := observed_tick_prime_lt_frontier s hp hp2 (by rwa [hv] at hused)
    apply Nat.mem_primesBelow.mpr
    simpa only [hv, Nat.mul_div_right p (by decide : 0 < 3)] using
      (show p < frontier s t+1 ∧ p.Prime from
      ⟨by omega, hp⟩)
  · intro m hm n hn heq
    obtain ⟨_, p, _, _, hp⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, q, _, _, hq⟩ := Finset.mem_filter.mp hn
    simp [hp, hq] at heq
    omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem clock_abs_le_proved_counts (s : GreedySeq) (t : ℕ) :
    |(frontier s t : ℤ) - ((t+1 : ℕ) : ℤ)| ≤
      1 + 2 * (Nat.primeCounting (frontier s t) : ℤ) +
      ((Clock.holes s t).card : ℤ) + (earlyEvenCount s t : ℤ) +
      ((nonTickTop s t - frontier s t : ℕ) : ℤ) := by
  classical
  apply Clock.clock_abs_le_prime_and_span s t spanTickValue (nonTickTop s t)
    (tickAbove_card_le_primeCounting s t)
  intro m hm
  obtain ⟨hodd, hnt⟩ := Finset.mem_filter.mp hm
  have hvalues := (Finset.mem_filter.mp hodd).1
  obtain ⟨i, hi, hv⟩ := (Clock.mem_usedValues s t m).mp hvalues
  rw [← hv]
  exact nonTick_le_top s (by omega) (by rwa [hv])

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG
namespace MissingComposites

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def windowUps (s : GreedySeq) (h start stop : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico start stop).filter (fun i => s.a i < h ∧ h ≤ s.a (i+1))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def windowDowns (s : GreedySeq) (h start stop : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico start stop).filter (fun i => h ≤ s.a i ∧ s.a (i+1) < h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem window_balance (s : GreedySeq) (h start stop : ℕ) (hst : start ≤ stop) :
    (windowDowns s h start stop).card ≤ (windowUps s h start stop).card + 1 := by
  classical
  have hU : (windowUps s h start stop).card =
      upCount (fun n => s.a (start+n)) h (stop-start) := by
    rw [upCount_eq_card]
    symm
    apply Finset.card_bij (fun i _ => start+i)
    · intro i hi
      obtain ⟨hir, hlo, hhi⟩ := Finset.mem_filter.mp hi
      have hil := Finset.mem_range.mp hir
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        hlo, by simpa [Nat.add_assoc] using hhi⟩
    · intro i _ j _ hij
      omega
    · intro j hj
      obtain ⟨hjr, hlo, hhi⟩ := Finset.mem_filter.mp hj
      obtain ⟨hjl, hju⟩ := Finset.mem_Ico.mp hjr
      refine ⟨j-start, ?_, by omega⟩
      have he : start+(j-start) = j := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by simpa [he] using hlo, by simpa [← Nat.add_assoc, he] using hhi⟩
  have hD : (windowDowns s h start stop).card =
      downCount (fun n => s.a (start+n)) h (stop-start) := by
    rw [downCount_eq_card]
    symm
    apply Finset.card_bij (fun i _ => start+i)
    · intro i hi
      obtain ⟨hir, hlo, hhi⟩ := Finset.mem_filter.mp hi
      have hil := Finset.mem_range.mp hir
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        hlo, by simpa [Nat.add_assoc] using hhi⟩
    · intro i _ j _ hij
      omega
    · intro j hj
      obtain ⟨hjr, hlo, hhi⟩ := Finset.mem_filter.mp hj
      obtain ⟨hjl, hju⟩ := Finset.mem_Ico.mp hjr
      refine ⟨j-start, ?_, by omega⟩
      have he : start+(j-start) = j := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        by simpa [he] using hlo, by simpa [← Nat.add_assoc, he] using hhi⟩
  rw [hU, hD]
  exact window_down_le_up_add_one s.a h start (stop-start)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem successor_lt_missing (s : GreedySeq) {i t h q : ℕ}
    (hit : i < t) (hh : 0 < h) (hfree : ¬ UsedBefore s.a (t+1) h)
    (hq : q.Prime) (hqa : q ∣ s.a i) (hqh : q ∣ h) : s.a (i+1) < h := by
  have hi : 1 ≤ i := by
    by_contra hn
    have hz : i = 0 := by omega
    rw [hz, s.seed_zero] at hqa
    exact hq.ne_one (Nat.dvd_one.mp hqa)
  have hlocal : ¬ UsedBefore s.a (i+1) h := by
    rintro ⟨j, hj, he⟩
    exact hfree ⟨j, by omega, he⟩
  have hle := s.minimal (i+1) (by omega) h hh hlocal
    (by simpa using (show SharedPrime (s.a i) h from ⟨q, hq, hqa, hqh⟩))
  have hne : s.a (i+1) ≠ h := fun he => hfree ⟨i+1, by omega, he⟩
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def forcedDowns (s : GreedySeq) (h q b t : ℕ) : Finset ℕ := by
  classical
  exact (windowDowns s h (b+1) t).filter (fun i => 2*q ∣ s.a i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem progression_card_le_forced (s : GreedySeq) {h q b t : ℕ}
    (hh : 0 < h) (hq : q.Prime) (hqh : q ∣ h)
    (hfree : ¬ UsedBefore s.a (t+1) h) (hearlier : frontier s b ≤ h) :
    (progressionIndices h (frontier s t) (2*q)).card ≤
      earlyEvenCount s b + (forcedDowns s h q b t).card + 1 := by
  classical
  let A := (((Finset.range (b+1)).image s.a).filter
    (fun w => 2 ∣ w ∧ frontier s b < w))
  let D := (forcedDowns s h q b t).image s.a
  have hc : (progressionIndices h (frontier s t) (2*q)).card ≤
      ((A ∪ D) ∪ {s.a t}).card := by
    apply Finset.card_le_card_of_injOn (fun j : ℕ => (2*q)*j)
    · intro j hj
      obtain ⟨hl, hu⟩ := progressionIndices_bounds (by have := hq.pos; omega) hj
      have hdiv : 2*q ∣ (2*q)*j := Nat.dvd_mul_right _ _
      have heven : 2 ∣ (2*q)*j := dvd_mul_of_dvd_left (Nat.dvd_mul_right 2 q) j
      obtain ⟨i, hi, hval⟩ := smaller_even_used s (by omega) heven hu
      change s.a i = (2*q)*j at hval
      by_cases hib : i ≤ b
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
          (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
            ⟨i, Finset.mem_range.mpr (by omega), hval⟩, heven, by dsimp; omega⟩))))
      · by_cases hit : i < t
        · apply Finset.mem_union.mpr
          left
          apply Finset.mem_union.mpr
          right
          apply Finset.mem_image.mpr
          refine ⟨i, Finset.mem_filter.mpr ⟨?_, by rwa [hval]⟩, hval⟩
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_Ico.mpr ⟨by omega, hit⟩, by omega, ?_⟩
          apply successor_lt_missing s hit hh hfree hq _ hqh
          rw [hval]
          exact dvd_mul_of_dvd_left (Nat.dvd_mul_left q 2) j
        · have hieq : i = t := by omega
          subst i
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr hval.symm))
    · intro i _ j _ heq
      dsimp at heq
      have := hq.pos
      nlinarith
  have hfirst := Finset.card_union_le (A ∪ D) {s.a t}
  have hsecond := Finset.card_union_le A D
  have himage : D.card ≤ (forcedDowns s h q b t).card := Finset.card_image_le
  have hA : A.card = earlyEvenCount s b := rfl
  have hone : ({s.a t} : Finset ℕ).card = 1 := Finset.card_singleton _
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem minFac_ge_three_of_missing (s : GreedySeq) {h t : ℕ}
    (hh : 1 < h) (hbelow : h < frontier s t)
    (hfree : ¬ UsedBefore s.a (t+1) h) : 3 ≤ h.minFac := by
  have hp := Nat.minFac_prime (by omega : h ≠ 1)
  have hodd : ¬ 2 ∣ h := fun hd => hfree (smaller_even_used s (by omega) hd hbelow)
  have hne : h.minFac ≠ 2 := by
    intro he
    exact hodd (he ▸ Nat.minFac_dvd h)
  have := hp.two_le
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem prime_up_block (s : GreedySeq) (hpattern : PrimePatternForCounts s)
    {h i : ℕ} (hh : 15 ≤ h) (hp : (s.a i).Prime)
    (hcross : s.a i < h ∧ h ≤ s.a (i+1)) :
    3 ≤ i ∧ s.a (i-1) = 2*s.a i ∧ s.a (i+1) = 3*s.a i ∧
      frontier s (i-2) = 2*s.a i := by
  have hp2 : s.a i ≠ 2 := by
    intro he
    have hi1 : i = 1 := s.injective (he.trans s.seed_one.symm)
    have hv : s.a 2 = 4 := FiniteBase.first_thirteen s (by omega)
    rw [hi1, hv] at hcross
    omega
  obtain ⟨hi3, hnew⟩ := prime_occurrence_backlink s hp hp2 rfl
  have hfirst := hpattern (i-1) (s.a i) hnew hp2
  have htick := firstMultiple_next_three_of_twice s hnew hp2 hfirst
  have hbefore := firstMultiple_frontier_of_twice s hnew hp2 hfirst
  have he1 : i-1+2 = i+1 := by omega
  have he2 : i-1-1 = i-2 := by omega
  exact ⟨hi3, hfirst, by rwa [he1] at htick, by rwa [he2] at hbefore⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem forced_downs_card_le (s : GreedySeq) (hpattern : PrimePatternForCounts s)
    {h b t : ℕ} (hh : 15 ≤ h) (hnp : ¬ h.Prime)
    (hbelow : h < frontier s t) (hfree : ¬ UsedBefore s.a (t+1) h)
    (hbt : b+1 ≤ t) (hstart : h < frontier s (b+1)) :
    (forcedDowns s h h.minFac b t).card ≤ Nat.primeCounting (Nat.sqrt h) + 2 := by
  classical
  let U := windowUps s h (b+1) t
  let D := windowDowns s h (b+1) t
  let F := forcedDowns s h h.minFac b t
  let C := U.filter (fun i => ¬ (s.a i).Prime)
  let P := U.filter (fun i => (s.a i).Prime)
  let T := P.filter (fun i => b+3 ≤ i)
  let Q := P.filter (fun i => ¬ b+3 ≤ i)
  let J := T.image (fun i => i-1)
  have hq := Nat.minFac_prime (by omega : h ≠ 1)
  have hq3 := minFac_ge_three_of_missing s (by omega) hbelow hfree
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < h) hnp
  have hblock : ∀ i ∈ P, 3 ≤ i ∧ s.a (i-1) = 2*s.a i ∧
      s.a (i+1) = 3*s.a i ∧ frontier s (i-2) = 2*s.a i := by
    intro i hi
    obtain ⟨hui, hp⟩ := Finset.mem_filter.mp hi
    exact prime_up_block s hpattern hh hp (Finset.mem_filter.mp hui).2
  have hJD : J ⊆ D := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hip, hib⟩ := Finset.mem_filter.mp hi
    have hb := hblock i hip
    have hir := Finset.mem_Ico.mp (Finset.mem_filter.mp
      (Finset.mem_filter.mp hip).1).1
    have hhigh := hstart.trans_le (frontier_monotone s (show b+1 ≤ i-2 by omega))
    rw [hb.2.2.2] at hhigh
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
    · rw [hb.2.1]
      omega
    · have he : i-1+1 = i := by omega
      rw [he]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hip).1).2.1
  have hdis : Disjoint F J := by
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'
    have hip := (Finset.mem_filter.mp hi).1
    have hb := hblock i hip
    have hdiv := (Finset.mem_filter.mp hj).2
    rw [hb.2.1] at hdiv
    have hqp : h.minFac ∣ s.a i := Nat.dvd_of_mul_dvd_mul_left (by omega) hdiv
    have hprime := (Finset.mem_filter.mp hip).2
    have heq : h.minFac = s.a i := ((hprime.dvd_iff_eq hq.ne_one).mp hqp).symm
    have hu := (Finset.mem_filter.mp (Finset.mem_filter.mp hip).1).2.2
    rw [hb.2.2.1, ← heq] at hu
    have hne : h ≠ 3*h.minFac := by
      intro he
      apply hfree
      have hit := (Finset.mem_Ico.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hip).1).1).2
      exact ⟨i+1, by omega, hb.2.2.1.trans (by rw [← heq]; exact he.symm)⟩
    have hlt : h < 3*h.minFac := by omega
    nlinarith
  have hJcard : J.card = T.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj he
    dsimp at he
    have hi3 := (hblock i (Finset.mem_filter.mp hi).1).1
    have hj3 := (hblock j (Finset.mem_filter.mp hj).1).1
    omega
  have hdown : F.card + T.card ≤ D.card := by
    rw [← hJcard, ← Finset.card_union_of_disjoint hdis]
    apply Finset.card_le_card
    exact Finset.union_subset (Finset.filter_subset _ _) hJD
  have hQ : Q.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hip, hib⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjp, hjb⟩ := Finset.mem_filter.mp hj
    have hir := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hip).1).1
    have hjr := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hjp).1).1
    have hnotnext : ∀ k ∈ P, ¬ (s.a (k+1)).Prime := by
      intro k hk hpk
      have hb := hblock k hk
      rw [hb.2.2.1] at hpk
      have hd : 3 ∣ 3*s.a k := Nat.dvd_mul_right _ _
      have he := (hpk.dvd_iff_eq (by omega : 3 ≠ 1)).mp hd
      have hp0 := (Finset.mem_filter.mp hk).2.two_le
      omega
    by_contra hne
    have hcases : j = i+1 ∨ i = j+1 := by omega
    rcases hcases with he | he
    · exact hnotnext i hip (he ▸ (Finset.mem_filter.mp hjp).2)
    · exact hnotnext j hjp (he ▸ (Finset.mem_filter.mp hip).2)
  have hC : C.card ≤ Nat.primeCounting (Nat.sqrt h) := by
    apply s.composite_upcrossings_bound
    · intro i hi
      obtain ⟨hui, hnp'⟩ := Finset.mem_filter.mp hi
      have hi1 : 1 < s.a i := by
        have hp := s.positive i
        have hir := (Finset.mem_Ico.mp (Finset.mem_filter.mp hui).1).1
        have hne : s.a i ≠ 1 := by
          intro he
          have := s.injective (he.trans s.seed_zero.symm)
          omega
        omega
      exact ⟨hi1, hnp'⟩
    · intro i hi
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hUC : P.card + C.card = U.card := Finset.card_filter_add_card_filter_not _
  have hPT : T.card + Q.card = P.card := Finset.card_filter_add_card_filter_not _
  have hbalance := window_balance s h (b+1) t hbt
  change D.card ≤ U.card + 1 at hbalance
  change F.card ≤ Nat.primeCounting (Nat.sqrt h) + 2
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem hole_span (s : GreedySeq) (hpattern : PrimePatternForCounts s)
    {h b t K : ℕ} (hh : 15 ≤ h) (hnp : ¬ h.Prime)
    (hbelow : h < frontier s t) (hfree : ¬ UsedBefore s.a (t+1) h)
    (hbt : b+1 ≤ t) (hearlier : frontier s b ≤ h)
    (hstart : h < frontier s (b+1)) (hK : earlyEvenCount s b ≤ K) :
    frontier s t - h ≤ 2*h.minFac*(Nat.primeCounting (Nat.sqrt h)+K+4) := by
  have hf := forced_downs_card_le s hpattern hh hnp hbelow hfree hbt hstart
  have hp := Nat.minFac_prime (by omega : h ≠ 1)
  have hc := progression_card_le_forced s (by omega : 0 < h) hp
    (Nat.minFac_dvd h) hfree hearlier
  have hc' : (progressionIndices h (frontier s t) (2*h.minFac)).card ≤
      Nat.primeCounting (Nat.sqrt h)+K+3 := by omega
  have hs : frontier s t ≤ h + 2*h.minFac*(Nat.primeCounting (Nat.sqrt h)+K+4) := by
    simpa only [Nat.add_assoc] using
      (progression_span_le (by have := hp.pos; omega) hc')
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem first_passage (s : GreedySeq) {h t : ℕ} (hh : 15 ≤ h)
    (hbelow : h < frontier s t) :
    ∃ b, b+1 ≤ t ∧ frontier s b ≤ h ∧ h < frontier s (b+1) := by
  classical
  let hex : ∃ r, h < frontier s r := ⟨t, hbelow⟩
  let r := Nat.find hex
  have hr : h < frontier s r := Nat.find_spec hex
  have hrt : r ≤ t := Nat.find_min' hex hbelow
  have hr0 : 0 < r := by
    by_contra hn
    have he : r = 0 := by omega
    have hz : frontier s 0 = 2 := FiniteBase.frontier_eq s (by omega)
    rw [he, hz] at hr
    omega
  have hprev : frontier s (r-1) ≤ h := by
    have hn := Nat.find_min hex (show r-1 < r by omega)
    omega
  exact ⟨r-1, by omega, hprev, by simpa [show r-1+1 = r by omega] using hr⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem geometric_bound_of_pattern_and_bootstrap (s : GreedySeq)
    (hpattern : PrimePatternForCounts s)
    (hEE : ∀ u, earlyEvenCount s u ≤
      12*Nat.primeCounting (Nat.sqrt (frontier s u))+720)
    {h t : ℕ} (hh : 15 ≤ h) (hnp : ¬ h.Prime)
    (hbelow : h < frontier s t) (hfree : ¬ UsedBefore s.a (t+1) h) :
    frontier s t - h ≤ 2*h.minFac*(13*Nat.primeCounting (Nat.sqrt h)+724) := by
  obtain ⟨b, hbt, hearlier, hstart⟩ := first_passage s hh hbelow
  have hmono := Nat.monotone_primeCounting (Nat.sqrt_le_sqrt hearlier)
  have hK : earlyEvenCount s b ≤ 12*Nat.primeCounting (Nat.sqrt h)+720 := by
    have hb := hEE b
    omega
  have hs := hole_span s hpattern hh hnp hbelow hfree hbt hearlier hstart hK
  have he : Nat.primeCounting (Nat.sqrt h) +
      (12*Nat.primeCounting (Nat.sqrt h)+720) + 4 =
      13*Nat.primeCounting (Nat.sqrt h)+724 := by omega
  rw [he] at hs
  exact hs

end MissingComposites

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.missing_composite_bound (s : GreedySeq) {h t : ℕ}
    (hh : 15 ≤ h) (hnp : ¬ h.Prime) (hbelow : h < frontier s t)
    (hfree : ¬ UsedBefore s.a (t+1) h) :
    frontier s t - h ≤ 2*h.minFac*(13*Nat.primeCounting (Nat.sqrt h)+724) :=
  MissingComposites.geometric_bound_of_pattern_and_bootstrap s
    (primeIntroductionPattern s) (early_even_bound s) hh hnp hbelow hfree

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem actualA_missing_composite_bound {h t : ℕ}
    (hh : 15 ≤ h) (hnp : ¬ h.Prime) (hbelow : h < frontier canonical t)
    (hfree : ¬ UsedBefore actualA (t+1) h) :
    frontier canonical t - h ≤ 2*h.minFac*(13*Nat.primeCounting (Nat.sqrt h)+724) :=
  canonical.missing_composite_bound hh hnp hbelow hfree

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG
namespace HoleCounting

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem odd_multiple_rank_injective {s x y : ℕ} (hs : 0 < s)
    (hx : s ∣ x) (hy : s ∣ y) (hxo : ¬ 2 ∣ x) (hyo : ¬ 2 ∣ y)
    (heq : x/(2*s) = y/(2*s)) : x = y := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  have hko : ¬ 2 ∣ k := by
    intro hd
    apply hxo
    rw [hk]
    exact dvd_mul_of_dvd_right hd s
  have hlo : ¬ 2 ∣ l := by
    intro hd
    apply hyo
    rw [hl]
    exact dvd_mul_of_dvd_right hd s
  have hkm : k%2 = 1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hko
    omega
  have hlm : l%2 = 1 := by
    rw [Nat.dvd_iff_mod_eq_zero] at hlo
    omega
  have hkd : (s*k)/(2*s) = k/2 := by
    rw [Nat.mul_comm 2 s, Nat.mul_div_mul_left _ _ hs]
  have hld : (s*l)/(2*s) = l/2 := by
    rw [Nat.mul_comm 2 s, Nat.mul_div_mul_left _ _ hs]
  rw [hk, hl, hkd, hld] at heq
  have hkl : k = l := by omega
  rw [hk, hl, hkl]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem odd_multiple_window_card_le (S : Finset ℕ) {e s M : ℕ} (hs : 0 < s)
    (hS : ∀ x ∈ S, s ∣ x ∧ ¬ 2 ∣ x ∧ x < e ∧ e-x ≤ 2*s*M) :
    S.card ≤ M+1 := by
  classical
  let d := 2*s
  have hd : 0 < d := by dsimp [d]; omega
  let R := Finset.Icc (e/d-M) (e/d)
  have hc : S.card ≤ R.card := by
    apply Finset.card_le_card_of_injOn (fun x => x/d)
    · intro x hx
      obtain ⟨_, _, hxe, hspan⟩ := hS x hx
      have hupper : x/d ≤ e/d := Nat.div_le_div_right hxe.le
      have hspan' : e ≤ x+d*M := by dsimp [d]; omega
      have hlo : e/d ≤ x/d+M := by
        have hdiv : e/d ≤ (x+d*M)/d := Nat.div_le_div_right hspan'
        simpa [Nat.add_mul_div_left _ _ hd] using hdiv
      exact Finset.mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr hlo, hupper⟩
    · intro x hx y hy heq
      have hx' := hS x hx
      have hy' := hS y hy
      exact odd_multiple_rank_injective hs hx'.1 hy'.1 hx'.2.1 hy'.2.1 heq
  have hR : R.card ≤ M+1 := by
    simp only [R, Nat.card_Icc]
    omega
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem card_le_primeCounting_mul (S : Finset ℕ) {e M : ℕ}
    (hS : ∀ h ∈ S, 1 < h ∧ ¬ h.Prime ∧ ¬ 2 ∣ h ∧ h < e ∧
      e-h ≤ 2*h.minFac*M) :
    S.card ≤ Nat.primeCounting (Nat.sqrt e)*(M+1) := by
  classical
  let P := (Nat.sqrt e+1).primesBelow
  have hlabels : ∀ h ∈ S, h.minFac ∈ P := by
    intro h hh
    have hspec := hS h hh
    have hp := Nat.minFac_prime (by omega : h ≠ 1)
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < h) hspec.2.1
    have hroot : h.minFac ≤ Nat.sqrt e := Nat.le_sqrt'.mpr (by omega)
    exact Nat.mem_primesBelow.mpr ⟨by omega, hp⟩
  have hfiber : ∀ s ∈ P, (S.filter (fun h => h.minFac = s)).card ≤ M+1 := by
    intro s hs
    have hp := (Nat.mem_primesBelow.mp hs).2
    apply odd_multiple_window_card_le _ hp.pos
    intro h hh
    obtain ⟨hmem, hfac⟩ := Finset.mem_filter.mp hh
    have hspec := hS h hmem
    refine ⟨by rw [← hfac]; exact Nat.minFac_dvd h,
      hspec.2.2.1, hspec.2.2.2.1, ?_⟩
    simpa [hfac] using hspec.2.2.2.2
  have hcard : S.card = ∑ s ∈ P, (S.filter (fun h => h.minFac = s)).card :=
    Finset.card_eq_sum_card_fiberwise hlabels
  have hsum : (∑ s ∈ P, (S.filter (fun h => h.minFac = s)).card) ≤
      P.card*(M+1) := by
    calc
      _ ≤ ∑ _s ∈ P, (M+1) := Finset.sum_le_sum hfiber
      _ = _ := by simp
  have hP : P.card = Nat.primeCounting (Nat.sqrt e) :=
    Nat.primesBelow_card_eq_primeCounting' _
  rw [hcard, ← hP]
  exact hsum

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def holesBelow (s : GreedySeq) (t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 (frontier s t)).filter
    (fun h => ¬ h.Prime ∧ ¬ UsedBefore s.a (t+1) h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem holesBelow_spec (s : GreedySeq) {h t : ℕ} (hh : h ∈ holesBelow s t) :
    1 < h ∧ ¬ h.Prime ∧ ¬ 2 ∣ h ∧ h < frontier s t ∧
      ¬ UsedBefore s.a (t+1) h := by
  classical
  obtain ⟨hinterval, hnp, hfree⟩ := Finset.mem_filter.mp hh
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hinterval
  have hne1 : h ≠ 1 := by
    intro he
    exact hfree ⟨0, by omega, s.seed_zero.trans he.symm⟩
  exact ⟨by omega, hnp, fun hd => hfree (smaller_even_used s (by omega) hd hu), hu, hfree⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem missing_composite_ge_fifteen (s : GreedySeq) {h t : ℕ}
    (ht : 8 ≤ t) (hh : 1 < h) (hnp : ¬ h.Prime)
    (hbelow : h < frontier s t) (hfree : ¬ UsedBefore s.a (t+1) h) : 15 ≤ h := by
  have hodd : ¬ 2 ∣ h := fun hd => hfree (smaller_even_used s (by omega) hd hbelow)
  by_contra hn
  have hsmall : h ≤ 14 := by omega
  have hchecked : ∀ k : Fin 15, 1 < k.val → ¬ k.val.Prime → ¬ 2 ∣ k.val → k.val = 9 := by
    decide
  have h9 : h = 9 := hchecked ⟨h, by omega⟩ hh hnp hodd
  subst h
  exact hfree ⟨5, by omega, FiniteBase.first_thirteen s (n := 5) (by omega)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem holesBelow_card_of_geometric_bound (s : GreedySeq) {t : ℕ} (ht : 8 ≤ t)
    (hgeom : ∀ h, 15 ≤ h → ¬ h.Prime → h < frontier s t →
      ¬ UsedBefore s.a (t+1) h → frontier s t-h ≤
        2*h.minFac*(13*Nat.primeCounting (Nat.sqrt h)+724)) :
    (holesBelow s t).card ≤ Nat.primeCounting (Nat.sqrt (frontier s t))*
      (13*Nat.primeCounting (Nat.sqrt (frontier s t))+725) := by
  apply card_le_primeCounting_mul (M := 13*Nat.primeCounting (Nat.sqrt (frontier s t))+724)
  intro h hh
  have hspec := holesBelow_spec s hh
  refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, ?_⟩
  have h15 := missing_composite_ge_fifteen s ht hspec.1 hspec.2.1
    hspec.2.2.2.1 hspec.2.2.2.2
  have hs := hgeom h h15 hspec.2.1 hspec.2.2.2.1 hspec.2.2.2.2
  have hm := Nat.monotone_primeCounting (Nat.sqrt_le_sqrt hspec.2.2.2.1.le)
  exact hs.trans (Nat.mul_le_mul_left (2*h.minFac) (by omega))

end HoleCounting

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.missing_composites_card_bound (s : GreedySeq) {t : ℕ} (ht : 8 ≤ t) :
    (HoleCounting.holesBelow s t).card ≤ Nat.primeCounting (Nat.sqrt (frontier s t))*
      (13*Nat.primeCounting (Nat.sqrt (frontier s t))+725) :=
  HoleCounting.holesBelow_card_of_geometric_bound s ht
    (fun _ hh hnp hbelow hfree => s.missing_composite_bound hh hnp hbelow hfree)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem HoleCounting.holesBelow_eq_clock_holes (s : GreedySeq) (t : ℕ) :
    HoleCounting.holesBelow s t = Clock.holes s t := by
  classical
  ext h
  simp only [HoleCounting.holesBelow, Clock.holes, Clock.missingBelow,
    Finset.mem_filter, Finset.mem_sdiff, Clock.mem_usedValues]
  tauto

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem Clock.holes_card_bound (s : GreedySeq) {t : ℕ} (ht : 8 ≤ t) :
    (Clock.holes s t).card ≤ Nat.primeCounting (Nat.sqrt (frontier s t))*
      (13*Nat.primeCounting (Nat.sqrt (frontier s t))+725) := by
  rw [← HoleCounting.holesBelow_eq_clock_holes]
  exact s.missing_composites_card_bound ht

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem actualA_holes_card_bound {t : ℕ} (ht : 8 ≤ t) :
    (Clock.holes canonical t).card ≤ Nat.primeCounting (Nat.sqrt (frontier canonical t))*
      (13*Nat.primeCounting (Nat.sqrt (frontier canonical t))+725) :=
  Clock.holes_card_bound canonical ht

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

open Real Filter Asymptotics
open scoped Topology

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem sqrtLogRate_le_logRate {x : ℝ} (hx : 1 < x) :
    sqrtLogRate x ≤ logRate x := by
  unfold sqrtLogRate logRate
  apply div_le_div_of_nonneg_right ?_ (Real.log_pos hx).le
  apply Real.sqrt_le_left (by linarith) |>.mpr
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem nat_sub_cast_le_of_difference_bound {a b : ℕ} {D : ℝ}
    (hD : 0 ≤ D) (h : (a : ℝ) - (b : ℝ) ≤ D) :
    ((a-b : ℕ) : ℝ) ≤ D := by
  by_cases hab : b ≤ a
  · rwa [Nat.cast_sub hab]
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
    exact hD

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_error_isBigO_of_count_bounds (s : GreedySeq)
    (hClock : ∀ᶠ t : ℕ in atTop,
      |(frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)| ≤
        1 + 2 * (Nat.primeCounting (frontier s t) : ℝ) +
        ((Clock.holes s t).card : ℝ) + (earlyEvenCount s t : ℝ) +
        ((nonTickTop s t-frontier s t : ℕ) : ℝ))
    (hHole : ∀ᶠ t : ℕ in atTop,
      (Clock.holes s t).card ≤ Nat.primeCounting (Nat.sqrt (frontier s t)) *
        (13 * Nat.primeCounting (Nat.sqrt (frontier s t)) + 725))
    (hEarly : ∀ᶠ t : ℕ in atTop,
      ((earlyEvenCount s t+1 : ℕ) : ℝ) ≤ 793 * sqrtLogRate (frontier s t))
    (hTop : ∀ᶠ t : ℕ in atTop,
      (nonTickTop s t : ℝ) - (frontier s t : ℝ) ≤
        (4 * 793^2 + 2 * 793 : ℝ) * logRate (frontier s t)) :
    (fun t : ℕ => (frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)) =O[atTop]
      (fun t => logRate (frontier s t)) := by
  have hf : Tendsto (fun t => (frontier s t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop s)
  apply IsBigO.of_bound (2522600 : ℝ)
  filter_upwards [hClock, hHole, hEarly, hTop,
    hf.eventually eventually_realPrimeCount_le,
    hf.eventually eventually_holes_majorant_le,
    hf.eventually eventually_one_le_sqrtLogRate,
    hf.eventually (eventually_gt_atTop (1 : ℝ)),
    (Real.tendsto_log_atTop.comp hf).eventually (eventually_ge_atTop (1 : ℝ))]
    with t hclock hhole hearly htop hprime hholes hunit hx hlog
  change 1 ≤ Real.log (frontier s t : ℝ) at hlog
  have hr := logRate_nonneg hx
  have hs := sqrtLogRate_le_logRate hx
  have h1 : 1 ≤ logRate (frontier s t) := hunit.trans hs
  have hpi : (Nat.primeCounting (frontier s t) : ℝ) ≤
      3 * logRate (frontier s t) := by
    simpa only [realPrimeCount, Nat.floor_natCast] using hprime
  have hhole' : ((Clock.holes s t).card : ℝ) ≤
      4818 * logRate (frontier s t) := by
    have hc : ((Clock.holes s t).card : ℝ) ≤
        sqrtPrimeCount (frontier s t) * (13 * sqrtPrimeCount (frontier s t) + 725) := by
      have hcast := (Nat.cast_le (α := ℝ)).mpr hhole
      push_cast at hcast
      simpa only [primeCounting_sqrt_nat_eq] using hcast
    have hsmall := logSqRate_le_logRate (show 0 ≤ (frontier s t : ℝ) by positivity) hlog
    exact hc.trans (hholes.trans (mul_le_mul_of_nonneg_left hsmall (by norm_num)))
  have hearly' : (earlyEvenCount s t : ℝ) ≤ 793 * logRate (frontier s t) := by
    have hle : (earlyEvenCount s t : ℝ) ≤ ((earlyEvenCount s t+1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_add_right (earlyEvenCount s t) 1)
    exact (hle.trans hearly).trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  have hspan : ((nonTickTop s t-frontier s t : ℕ) : ℝ) ≤
      (4 * 793^2 + 2 * 793 : ℝ) * logRate (frontier s t) :=
    nat_sub_cast_le_of_difference_bound (mul_nonneg (by norm_num) hr) htop
  have hb : |(frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)| ≤
      2522600 * logRate (frontier s t) := by
    calc
      _ ≤ _ := hclock
      _ ≤ _ := by nlinarith
  simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hb

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_clock_rate_of_frontier_error (s : GreedySeq)
    (herr : (fun t : ℕ => (frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)) =O[atTop]
      (fun t => logRate (frontier s t))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop,
      |(frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)| ≤
        C * ((t+1 : ℕ) : ℝ) / Real.log ((t+1 : ℕ) : ℝ) := by
  have hf : Tendsto (fun t => (frontier s t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop s)
  have h := (logRate_error_transfer hf herr).2
  obtain ⟨C, hC, hb⟩ := h.exists_pos
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb.bound, eventually_ge_atTop (1 : ℕ)] with t ht ht1
  have htime : (1 : ℝ) < ((t+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < t+1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (logRate_nonneg htime)] at ht
  simpa only [logRate, mul_div_assoc] using ht

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_clock_finite_bound_of_frontier_error (s : GreedySeq)
    (herr : (fun t : ℕ => (frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)) =O[atTop]
      (fun t => logRate (frontier s t))) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      |(frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)| ≤ C * logRate ((t+1 : ℕ) : ℝ) := by
  obtain ⟨C, hC, hb⟩ := frontier_clock_rate_of_frontier_error s herr
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  refine ⟨C, hC, N, fun t ht => ?_⟩
  simpa only [logRate, mul_div_assoc] using hN t ht

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem eventually_frontier_comparable_of_frontier_error (s : GreedySeq)
    (herr : (fun t : ℕ => (frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)) =O[atTop]
      (fun t => logRate (frontier s t))) :
    ∀ᶠ t : ℕ in atTop, ((t+1 : ℕ) : ℝ) / 2 ≤ (frontier s t : ℝ) ∧
      (frontier s t : ℝ) ≤ 2 * ((t+1 : ℕ) : ℝ) :=
  eventually_comparable_of_logRate_error
    (tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop s)) herr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_error_isBigO_of_hole_bound (s : GreedySeq)
    (hHole : ∀ᶠ t : ℕ in atTop,
      (Clock.holes s t).card ≤ Nat.primeCounting (Nat.sqrt (frontier s t)) *
        (13 * Nat.primeCounting (Nat.sqrt (frontier s t)) + 725)) :
    (fun t : ℕ => (frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)) =O[atTop]
      (fun t => logRate (frontier s t)) := by
  apply frontier_error_isBigO_of_count_bounds s ?_ hHole
    (eventually_early_count_bound s) (eventually_nonTickTop_log_span s)
  exact Filter.Eventually.of_forall (fun t => by
    exact_mod_cast clock_abs_le_proved_counts s t)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_error_isBigO (s : GreedySeq) :
    (fun t : ℕ => (frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)) =O[atTop]
      (fun t => logRate (frontier s t)) := by
  apply frontier_error_isBigO_of_hole_bound s
  filter_upwards [eventually_ge_atTop (8 : ℕ)] with t ht
  exact Clock.holes_card_bound s ht

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_clock_rate (s : GreedySeq) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      |(frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)| ≤ C * logRate ((t+1 : ℕ) : ℝ) :=
  frontier_clock_finite_bound_of_frontier_error s (frontier_error_isBigO s)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem eventually_frontier_clock_rate (s : GreedySeq) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop,
      |(frontier s t : ℝ) - ((t+1 : ℕ) : ℝ)| ≤
        C * ((t+1 : ℕ) : ℝ) / Real.log ((t+1 : ℕ) : ℝ) :=
  frontier_clock_rate_of_frontier_error s (frontier_error_isBigO s)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem eventually_frontier_comparable (s : GreedySeq) :
    ∀ᶠ t : ℕ in atTop, ((t+1 : ℕ) : ℝ) / 2 ≤ (frontier s t : ℝ) ∧
      (frontier s t : ℝ) ≤ 2 * ((t+1 : ℕ) : ℝ) :=
  eventually_frontier_comparable_of_frontier_error s (frontier_error_isBigO s)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem actual_frontier_clock_rate :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      |(frontier canonical t : ℝ) - ((t+1 : ℕ) : ℝ)| ≤
        C * logRate ((t+1 : ℕ) : ℝ) := frontier_clock_rate canonical

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem smoothValue_of_prime {p : ℕ} (hp : p.Prime) : smoothValue p = 2*p := by
  simp only [smoothValue, if_pos hp]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem smoothValue_of_three_mul_prime {p : ℕ} (hp : p.Prime) :
    smoothValue (3*p) = 2*p := by
  have hp2 := hp.two_le
  have hnot : ¬ (3*p).Prime := Nat.not_prime_of_dvd_of_lt
    (Nat.dvd_mul_right 3 p) (by omega : 2 ≤ 3) (by omega : 3 < 3*p)
  have hdiv : 3*p/3 = p := Nat.mul_div_cancel_left p (by omega)
  simp only [smoothValue, if_neg hnot, hdiv, hp, and_self, if_true]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem smoothValue_of_ordinary {m : ℕ} (hprime : ¬ m.Prime)
    (htick : ¬ spanTickValue m) (hsix : m ≠ 6) : smoothValue m = m := by
  have htriple : ¬ ((m/3).Prime ∧ m = 3*(m/3)) := by
    rintro ⟨hp, he⟩
    have hp2 : m/3 ≠ 2 := by
      intro htwo
      rw [htwo] at he
      exact hsix he
    exact htick ⟨m/3, hp, hp2, he⟩
  simp only [smoothValue, if_neg hprime, if_neg htriple]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.smoothed_odd_prime_frontier (s : GreedySeq) {n p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hvalue : s.a n = p) :
    3 ≤ n ∧ smoothValue (s.a n) = 2*p ∧ frontier s (n-2) = 2*p := by
  have hb := prime_occurrence_block s hp hp2 hvalue
  exact ⟨hb.1, by rw [hvalue]; exact smoothValue_of_prime hp, hb.2.2.2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.smoothed_tick_frontier (s : GreedySeq) {n p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hvalue : s.a n = 3*p) :
    4 ≤ n ∧ smoothValue (s.a n) = 2*p ∧ frontier s (n-3) = 2*p := by
  obtain ⟨i, hnew, hn, _⟩ := odd_prime_tick_unique s hp hp2 hvalue
  have hi := newPrime_index s hnew hp2
  have hindex : n-3 = i-1 := by omega
  have hf := firstMultiple_frontier s hnew hp2
  rw [← hindex] at hf
  exact ⟨by omega, by rw [hvalue]; exact smoothValue_of_three_mul_prime hp, hf⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.smoothed_small_prefix (s : GreedySeq) {n : ℕ}
    (hn : 1 ≤ n) (hn3 : n ≤ 3) : smoothValue (s.a n) = frontier s 1 := by
  have hf : frontier s 1 = 4 := by
    simpa [FiniteBase.frontierValue] using
      (FiniteBase.frontier_eq s (t := 1) (by omega))
  rw [hf]
  have hvalue := FiniteBase.first_thirteen s (n := n) (by omega)
  have hc : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hc with hc | hc | hc <;> subst n
  all_goals rw [hvalue]
  all_goals change smoothValue _ = 4
  all_goals decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.smoothed_two_exception (s : GreedySeq) {n : ℕ}
    (hvalue : s.a n = 2) :
    n = 1 ∧ smoothValue (s.a n) = 4 ∧ smoothValue (s.a n) = frontier s n := by
  have hn : n = 1 := s.injective (hvalue.trans s.seed_one.symm)
  refine ⟨hn, by rw [hvalue]; exact smoothValue_of_prime Nat.prime_two, ?_⟩
  rw [hn]
  exact s.smoothed_small_prefix (by omega) (by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.smoothed_six_exception (s : GreedySeq) {n : ℕ}
    (hvalue : s.a n = 6) :
    n = 3 ∧ smoothValue (s.a n) = 4 ∧
      smoothValue (s.a n) = frontier s (n-2) := by
  have hsix : s.a 3 = 6 := by
    simpa [FiniteBase.value] using (FiniteBase.first_thirteen s (n := 3) (by omega))
  have hn : n = 3 := s.injective (hvalue.trans hsix.symm)
  refine ⟨hn, ?_, ?_⟩
  · rw [hvalue]
    exact smoothValue_of_three_mul_prime Nat.prime_two
  · rw [hn]
    exact s.smoothed_small_prefix (by omega) (by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.smoothed_position_cases (s : GreedySeq) {n : ℕ} (hn : 4 ≤ n) :
    (1 < s.a n ∧ ¬ (s.a n).Prime ∧ ¬ spanTickValue (s.a n) ∧
      smoothValue (s.a n) = s.a n) ∨
    (smoothValue (s.a n) = frontier s (n-2) ∨
      smoothValue (s.a n) = frontier s (n-3)) := by
  by_cases hp : (s.a n).Prime
  · have hp2 : s.a n ≠ 2 := by
      intro htwo
      have hindex := s.injective (htwo.trans s.seed_one.symm)
      omega
    have hb := s.smoothed_odd_prime_frontier hp hp2 rfl
    exact Or.inr (Or.inl (hb.2.1.trans hb.2.2.symm))
  · by_cases htick : spanTickValue (s.a n)
    · obtain ⟨p, hp, hp2, heq⟩ := htick
      have hb := s.smoothed_tick_frontier hp hp2 heq
      exact Or.inr (Or.inr (hb.2.1.trans hb.2.2.symm))
    · have hsix : s.a n ≠ 6 := by
        intro heq
        have hi := (s.smoothed_six_exception heq).1
        omega
      have hone : s.a n ≠ 1 := by
        intro heq
        have hi := s.injective (heq.trans s.seed_zero.symm)
        omega
      exact Or.inl ⟨by have := s.positive n; omega, hp, htick,
        smoothValue_of_ordinary hp htick hsix⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.smoothed_nearby_position (s : GreedySeq) {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ n-k ≤ 3 ∧
      ((k = n ∧ 1 < s.a n ∧ ¬ (s.a n).Prime ∧ ¬ spanTickValue (s.a n) ∧
        smoothValue (s.a n) = s.a n) ∨ smoothValue (s.a n) = frontier s k) := by
  by_cases hn4 : 4 ≤ n
  · rcases s.smoothed_position_cases hn4 with hordinary | hfrontier
    · exact ⟨n, le_rfl, by omega, Or.inl ⟨rfl, hordinary⟩⟩
    · rcases hfrontier with htwo | hthree
      · exact ⟨n-2, by omega, by omega, Or.inr htwo⟩
      · exact ⟨n-3, by omega, by omega, Or.inr hthree⟩
  · exact ⟨1, hn, by omega, Or.inr (s.smoothed_small_prefix hn (by omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem actualA_smoothed_position_cases {n : ℕ} (hn : 4 ≤ n) :
    (1 < actualA n ∧ ¬ (actualA n).Prime ∧ ¬ spanTickValue (actualA n) ∧
      smoothValue (actualA n) = actualA n) ∨
    (smoothValue (actualA n) = frontier canonical (n-2) ∨
      smoothValue (actualA n) = frontier canonical (n-3)) :=
  canonical.smoothed_position_cases hn

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem actualA_smoothed_nearby_position {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ n-k ≤ 3 ∧
      ((k = n ∧ 1 < actualA n ∧ ¬ (actualA n).Prime ∧ ¬ spanTickValue (actualA n) ∧
        smoothValue (actualA n) = actualA n) ∨
        smoothValue (actualA n) = frontier canonical k) :=
  canonical.smoothed_nearby_position hn

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem actualA_smoothed_zero : smoothValue (actualA 0) = 1 := by
  rw [actualA_zero]
  decide

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem smoothed_error_of_local_bounds (s : GreedySeq) {n : ℕ} (hn : 4 ≤ n)
    {R A B C : ℝ} (hR : 1 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hclock : ∀ k, k ≤ n → n-k ≤ 3 →
      |(frontier s k : ℝ) - ((k+1 : ℕ) : ℝ)| ≤ C*R)
    (hupper : (nonTickTop s n : ℝ) - (frontier s n : ℝ) ≤ A*R)
    (hlower : 1 < s.a n → ¬ (s.a n).Prime →
      (frontier s (n-1) : ℝ) - (s.a n : ℝ) ≤ B*R) :
    |(smoothValue (s.a n) : ℝ) - ((n+1 : ℕ) : ℝ)| ≤ (A+B+C+3)*R := by
  have hAR := mul_nonneg hA (show 0 ≤ R by linarith)
  have hBR := mul_nonneg hB (show 0 ≤ R by linarith)
  have hCR := mul_nonneg hC (show 0 ≤ R by linarith)
  rcases s.smoothed_position_cases hn with hordinary | hfrontier
  · obtain ⟨hbig, hcomp, hnt, hsmooth⟩ := hordinary
    rw [hsmooth]
    have hup := abs_le.mp (hclock n le_rfl (by omega))
    have hlo := abs_le.mp (hclock (n-1) (by omega) (by omega))
    have hr : n-1+1 = n := by omega
    rw [hr] at hlo
    have hlow := hlower hbig hcomp
    have htop : (s.a n : ℝ) ≤ (nonTickTop s n : ℝ) := by
      exact_mod_cast nonTick_le_top s (i := n) le_rfl hnt
    have hsucc : ((n+1 : ℕ) : ℝ) = (n : ℝ)+1 := by simp
    apply abs_le.mpr
    constructor <;> nlinarith
  · have hfront : ∃ k, k ≤ n ∧ n-k ≤ 3 ∧ smoothValue (s.a n) = frontier s k := by
      rcases hfrontier with htwo | hthree
      · exact ⟨n-2, by omega, by omega, htwo⟩
      · exact ⟨n-3, by omega, by omega, hthree⟩
    obtain ⟨k, hkn, hdist, heq⟩ := hfront
    have hc := abs_le.mp (hclock k hkn hdist)
    have hdistNat : n ≤ k+3 := by omega
    have hkn' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hdist' : (n : ℝ) ≤ (k : ℝ)+3 := by exact_mod_cast hdistNat
    rw [heq]
    have hn' : ((n+1 : ℕ) : ℝ) = (n : ℝ)+1 := by simp
    have hk' : ((k+1 : ℕ) : ℝ) = (k : ℝ)+1 := by simp
    rw [hk'] at hc
    apply abs_le.mpr
    constructor <;> nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem logRate_le_of_quarter_comparable {e t : ℝ} (ht : 0 < t)
    (he : t/4 ≤ e) (he' : e ≤ 2*t)
    (hl : 2*Real.log 4 ≤ Real.log t) : logRate e ≤ 4*logRate t := by
  have he0 : 0 < e := by linarith
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlt : 0 < Real.log t := by linarith
  have hle : Real.log t/2 ≤ Real.log e := by
    have h := Real.log_le_log (show 0 < t/4 by positivity) he
    rw [Real.log_div (ne_of_gt ht) (by norm_num)] at h
    linarith
  unfold logRate
  calc
    _ ≤ (2*t)/Real.log e := div_le_div_of_nonneg_right he' (by linarith)
    _ ≤ (2*t)/(Real.log t/2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hle
    _ = 4*(t/Real.log t) := by ring

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.CanonicalEndpoint

open Real Filter Asymptotics
open scoped Topology

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem endpoint_logRate_tendsto : Tendsto EKG.logRate atTop atTop := by
  obtain ⟨C, hC, hb⟩ := EKG.sqrt_isBigO_logRate.exists_pos
  apply tendsto_atTop_mono' atTop ?_
    (Real.tendsto_sqrt_atTop.atTop_div_const hC)
  filter_upwards [hb.bound, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hb' : Real.sqrt x ≤ C * EKG.logRate x := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg x),
      abs_of_nonneg (EKG.logRate_nonneg hx1)] using hx
  exact (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hb')

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem endpoint_shift_time_equivalent (j : ℕ) :
    (fun n : ℕ => ((n - j : ℕ) : ℝ) + 1) ~[atTop]
      (fun n : ℕ => (n : ℝ)) := by
  have h := (IsEquivalent.refl : (fun n : ℕ => (n : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ))).add_const_of_norm_tendsto_atTop
      (c := 1 - (j : ℝ))
      (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop)
  apply h.congr_left
  filter_upwards [eventually_ge_atTop j] with n hn
  simp only [Nat.cast_sub hn]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem endpoint_shift_logRate_equivalent (j : ℕ) :
    (fun n : ℕ => EKG.logRate (((n-j : ℕ) : ℝ) + 1)) ~[atTop]
      (fun n : ℕ => EKG.logRate (n : ℝ)) := by
  unfold EKG.logRate
  convert! (endpoint_shift_time_equivalent j).div
      ((endpoint_shift_time_equivalent j).log tendsto_natCast_atTop_atTop) using 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem endpoint_shift_expansion {F : ℕ → ℝ}
    (h : (fun t : ℕ => F t - ((t : ℝ)+1) - EKG.logRate ((t : ℝ)+1)/3)
      =o[atTop] (fun t => EKG.logRate ((t : ℝ)+1))) (j : ℕ) :
    (fun n : ℕ => F (n-j) - (n : ℝ) - EKG.logRate (n : ℝ)/3)
      =o[atTop] (fun n => EKG.logRate (n : ℝ)) := by
  have hc := (h.comp_tendsto (tendsto_sub_atTop_nat j)).trans_isBigO
    (endpoint_shift_logRate_equivalent j).isBigO
  have hconst : (fun _ : ℕ => (1 - (j : ℝ))) =o[atTop]
      (fun n : ℕ => EKG.logRate (n : ℝ)) :=
    isLittleO_const_left.mpr (Or.inr
      (tendsto_norm_atTop_atTop.comp
        (endpoint_logRate_tendsto.comp tendsto_natCast_atTop_atTop)))
  have htime : (fun n : ℕ => ((n-j : ℕ) : ℝ)+1-(n : ℝ)) =o[atTop]
      (fun n : ℕ => EKG.logRate (n : ℝ)) := by
    apply hconst.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop j] with n hn
    simp only [Nat.cast_sub hn]
    ring
  have hlog := (endpoint_shift_logRate_equivalent j).isLittleO.const_mul_left (1/3 : ℝ)
  have hs := (hc.add htime).add hlog
  apply hs.congr_left
  intro n
  simp only [Function.comp_def, Pi.add_apply, Pi.sub_apply]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem endpoint_shift_frontier_scale :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, 2 ≤ j → j ≤ 4 →
      EKG.logRate (frontier canonical (n-j) : ℝ) ≤
        4 * EKG.logRate (n : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_frontier_comparable canonical)
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (2 * Real.log 4))
  filter_upwards [eventually_ge_atTop (N+10), hlog] with n hn hln
  intro j hj2 hj4
  have hcomp := hN (n-j) (by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlo : (n : ℝ) ≤ 2 * (((n-j : ℕ) : ℝ)+1) := by
    exact_mod_cast (show n ≤ 2*((n-j)+1) by omega)
  have hhi : ((n-j : ℕ) : ℝ)+1 ≤ (n : ℝ) := by
    exact_mod_cast (show n-j+1 ≤ n by omega)
  have hc1 : (((n-j : ℕ) : ℝ)+1)/2 ≤ (frontier canonical (n-j) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hcomp.1
  have hc2 : (frontier canonical (n-j) : ℝ) ≤ 2*(((n-j : ℕ) : ℝ)+1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hcomp.2
  exact logRate_le_of_quarter_comparable hnpos (by linarith) (by linarith) hln

end EKG.CanonicalEndpoint
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.CanonicalCounting

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def e (u : ℕ) : ℕ := frontier canonical u

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def H (u : ℕ) : ℕ := (Clock.holes canonical u).card

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def K (u : ℕ) : ℕ := earlyEvenCount canonical u

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def O (u : ℕ) : ℕ :=
  (Clock.nonTickOddAbove canonical u spanTickValue).card

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def P1 (u : ℕ) : Finset ℕ := by
  classical
  exact ((e u).primesBelow).filter (fun p => e u ≤ 2 * p)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def P2 (u : ℕ) : Finset ℕ := by
  classical
  exact ((e u).primesBelow).filter (fun p => e u < 3 * p ∧ 2 * p < e u)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def theta1 (u : ℕ) : ℕ := by
  classical
  exact if ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 * p < e u ∧
    NewPrimeAt canonical u p then 1 else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def lateTickPrimes (u : ℕ) : Finset ℕ := by
  classical
  exact (P2 u).filter (fun p =>
    NewPrimeAt canonical (u - 1) p ∨ NewPrimeAt canonical u p)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def theta2 (u : ℕ) : ℕ := (lateTickPrimes u).card

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def theta (u : ℕ) : ℕ := theta1 u + theta2 u

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def halfPrimeIndicator (u : ℕ) : ℕ :=
  if (e u / 2).Prime then 1 else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def correction (u : ℕ) : ℕ :=
  1 + theta u + 2 * halfPrimeIndicator u

end EKG.CanonicalCounting
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.CanonicalCounting

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem introduction_unique {n m p : ℕ}
    (hn : NewPrimeAt canonical n p) (hm : NewPrimeAt canonical m p) : n = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hnm | hmn
  · exact hm.2.2 n hnm hn.2.1
  · exact hn.2.2 m hmn hm.2.1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem introduction_prime_unique {n p q : ℕ}
    (hp : NewPrimeAt canonical n p) (hp2 : p ≠ 2)
    (hq : NewPrimeAt canonical n q) (hq2 : q ≠ 2) : p = q := by
  have hpp := firstMultiple_eq_twice canonical hp hp2
  have hqq := firstMultiple_eq_twice canonical hq hq2
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem introduction_block {n p : ℕ}
    (hnew : NewPrimeAt canonical n p) (hp2 : p ≠ 2) :
    canonical.a n = 2 * p ∧ canonical.a (n + 1) = p ∧
      canonical.a (n + 2) = 3 * p :=
  firstMultiple_triple canonical hnew hp2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem odd_prime_introduction {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃! n : ℕ, NewPrimeAt canonical n p ∧ canonical.a n = 2 * p ∧
      canonical.a (n + 1) = p ∧ canonical.a (n + 2) = 3 * p := by
  obtain ⟨n, hn, hfirst, hprime, htick⟩ := odd_prime_triple_exists canonical hp hp2
  refine ⟨n, ⟨hn, hfirst, hprime, htick⟩, ?_⟩
  intro m hm
  exact introduction_unique hm.1 hn

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem used_iff_occurrence_le {u k m : ℕ} (hocc : canonical.a k = m) :
    UsedBefore canonical.a (u + 1) m ↔ k ≤ u := by
  constructor
  · rintro ⟨i, hi, hval⟩
    have hik : i = k := canonical.injective (hval.trans hocc.symm)
    omega
  · intro hk
    exact ⟨k, by omega, hocc⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem twice_used_iff {u n p : ℕ}
    (hnew : NewPrimeAt canonical n p) (hp2 : p ≠ 2) :
    UsedBefore canonical.a (u + 1) (2 * p) ↔ n ≤ u :=
  used_iff_occurrence_le (introduction_block hnew hp2).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem prime_used_iff {u n p : ℕ}
    (hnew : NewPrimeAt canonical n p) (hp2 : p ≠ 2) :
    UsedBefore canonical.a (u + 1) p ↔ n + 1 ≤ u :=
  used_iff_occurrence_le (introduction_block hnew hp2).2.1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem tick_used_iff {u n p : ℕ}
    (hnew : NewPrimeAt canonical n p) (hp2 : p ≠ 2) :
    UsedBefore canonical.a (u + 1) (3 * p) ↔ n + 2 ≤ u :=
  used_iff_occurrence_le (introduction_block hnew hp2).2.2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem introduction_before_frontier {u n p : ℕ}
    (hnew : NewPrimeAt canonical n p) (hp2 : p ≠ 2) (hnu : n ≤ u) :
    2 * p < frontier canonical u :=
  prime_introduction_before_frontier canonical hnew hp2 hnu

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem introduction_le_iff_twice_lt_frontier {u n p : ℕ}
    (hnew : NewPrimeAt canonical n p) (hp2 : p ≠ 2) :
    n ≤ u ↔ 2 * p < frontier canonical u := by
  constructor
  · exact introduction_before_frontier hnew hp2
  · intro hsmall
    apply (twice_used_iff hnew hp2).mp
    exact smaller_even_used canonical
      (Nat.mul_pos (by decide : 0 < 2) hnew.1.pos)
      (Nat.dvd_mul_right 2 p) hsmall

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem introduction_separated {n m p q : ℕ}
    (hp : NewPrimeAt canonical n p) (hp2 : p ≠ 2)
    (hq : NewPrimeAt canonical m q) (hq2 : q ≠ 2) (hnm : n < m) :
    n + 4 ≤ m :=
  prime_introductions_separated canonical hp hp2 hq hq2 hnm

end EKG.CanonicalCounting
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.CanonicalCounting

open Finset

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem counting_frontier_even (u : ℕ) : 2 ∣ e u :=
  (frontier_spec canonical u).2.1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem counting_frontier_half_twice (u : ℕ) : 2 * (e u / 2) = e u :=
  Nat.mul_div_cancel' (counting_frontier_even u)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem counting_frontier_ge_fourteen {u : ℕ} (hu : 8 ≤ u) : 14 ≤ e u :=
  frontier_ge_fourteen canonical hu

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem counting_frontier_not_prime {u : ℕ} (hu : 8 ≤ u) : ¬ (e u).Prime := by
  intro hp
  have heq : 2 = e u :=
    (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (counting_frontier_even u)
  have hge := counting_frontier_ge_fourteen hu
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem primesBelow_card_add_indicator (n : ℕ) :
    n.primesBelow.card + (if n.Prime then 1 else 0) = Nat.primeCounting n := by
  classical
  rw [Nat.primesBelow_card_eq_primeCounting']
  exact (Nat.count_succ Nat.Prime n).symm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem primesBelow_succ_card (n : ℕ) :
    (n + 1).primesBelow.card = Nat.primeCounting n :=
  Nat.primesBelow_card_eq_primeCounting' (n + 1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P1_card_primeCounting {u : ℕ} (hu : 8 ≤ u) :
    (P1 u).card + Nat.primeCounting (e u / 2) =
      Nat.primeCounting (e u) + halfPrimeIndicator u := by
  classical
  have he := counting_frontier_ge_fourteen hu
  have htwice := counting_frontier_half_twice u
  have hcomplement :
      ((e u).primesBelow.filter (fun p => ¬ e u ≤ 2 * p)) =
        (e u / 2).primesBelow := by
    ext p
    simp only [mem_filter, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨hpe, hp⟩, hcut⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨hph, hp⟩
      exact ⟨⟨by omega, hp⟩, by omega⟩
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := (e u).primesBelow) (fun p => e u ≤ 2 * p)
  rw [hcomplement] at hpartition
  change (P1 u).card + (e u / 2).primesBelow.card = (e u).primesBelow.card
    at hpartition
  have htotal : (e u).primesBelow.card = Nat.primeCounting (e u) := by
    have h := primesBelow_card_add_indicator (e u)
    simpa only [if_neg (counting_frontier_not_prime hu), Nat.add_zero] using h
  have hhalf := primesBelow_card_add_indicator (e u / 2)
  change (e u / 2).primesBelow.card + halfPrimeIndicator u =
    Nat.primeCounting (e u / 2) at hhalf
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_card_primeCounting {u : ℕ} (hu : 8 ≤ u) :
    (P2 u).card + Nat.primeCounting (e u / 3) + halfPrimeIndicator u =
      Nat.primeCounting (e u / 2) := by
  classical
  have he := counting_frontier_ge_fourteen hu
  have htwice := counting_frontier_half_twice u
  have hinterval :
      ((e u / 2).primesBelow.filter (fun p => e u < 3 * p)) = P2 u := by
    ext p
    simp only [P2, mem_filter, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨hph, hp⟩, hthird⟩
      exact ⟨⟨by omega, hp⟩, hthird, by omega⟩
    · rintro ⟨⟨hpe, hp⟩, hthird, hhalf⟩
      exact ⟨⟨by omega, hp⟩, hthird⟩
  have hcomplement :
      ((e u / 2).primesBelow.filter (fun p => ¬ e u < 3 * p)) =
        (e u / 3 + 1).primesBelow := by
    ext p
    simp only [mem_filter, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨hph, hp⟩, hthird⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨hpthird, hp⟩
      exact ⟨⟨by omega, hp⟩, by omega⟩
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := (e u / 2).primesBelow) (fun p => e u < 3 * p)
  rw [hinterval, hcomplement, primesBelow_succ_card] at hpartition
  have hhalf := primesBelow_card_add_indicator (e u / 2)
  change (e u / 2).primesBelow.card + halfPrimeIndicator u =
    Nat.primeCounting (e u / 2) at hhalf
  omega

end EKG.CanonicalCounting
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.CanonicalCounting

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def finalIntroductionPrimes (u : ℕ) : Finset ℕ := by
  classical
  exact ((e u).primesBelow).filter (fun p =>
    p ≠ 2 ∧ 2*p < e u ∧ NewPrimeAt canonical u p)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem missingPrimes_mem_iff {u p : ℕ} :
    p ∈ Clock.missingPrimes canonical u ↔
      p.Prime ∧ p < e u ∧ ¬ UsedBefore canonical.a (u+1) p := by
  classical
  simp only [Clock.missingPrimes, Clock.missingBelow, Finset.mem_filter,
    Finset.mem_sdiff, Finset.mem_Ico, Clock.mem_usedValues]
  constructor
  · rintro ⟨⟨⟨_, hlt⟩, hfree⟩, hp⟩
    exact ⟨hp, hlt, hfree⟩
  · rintro ⟨hp, hlt, hfree⟩
    exact ⟨⟨⟨by have := hp.two_le; omega, hlt⟩, hfree⟩, hp⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem missingPrimes_eq_union (u : ℕ) (hu : 8 ≤ u) :
    Clock.missingPrimes canonical u = P1 u ∪ finalIntroductionPrimes u := by
  classical
  ext p
  rw [missingPrimes_mem_iff, Finset.mem_union]
  constructor
  · rintro ⟨hp, hbelow, hfree⟩
    have hp2 : p ≠ 2 := by
      intro h
      apply hfree
      exact ⟨1, by omega, canonical.seed_one.trans h.symm⟩
    by_cases hhalf : e u ≤ 2*p
    · exact Or.inl (Finset.mem_filter.mpr
        ⟨Nat.mem_primesBelow.mpr ⟨hbelow, hp⟩, hhalf⟩)
    · obtain ⟨n, hn⟩ := every_prime_introduced canonical hp
      have hnu : n ≤ u :=
        (introduction_le_iff_twice_lt_frontier hn hp2).mpr
          (show 2*p < e u by omega)
      have hnfinal : n = u := by
        have hnot : ¬ n+1 ≤ u := by
          intro h
          exact hfree ((prime_used_iff hn hp2).mpr h)
        omega
      exact Or.inr (Finset.mem_filter.mpr
        ⟨Nat.mem_primesBelow.mpr ⟨hbelow, hp⟩,
          hp2, by omega, hnfinal ▸ hn⟩)
  · intro h
    rcases h with hp1 | hfinal
    · obtain ⟨hmem, hhalf⟩ := Finset.mem_filter.mp hp1
      obtain ⟨hbelow, hp⟩ := Nat.mem_primesBelow.mp hmem
      have he := counting_frontier_ge_fourteen hu
      have hp2 : p ≠ 2 := by intro h; subst p; omega
      refine ⟨hp, hbelow, ?_⟩
      intro hused
      obtain ⟨n, hn⟩ := every_prime_introduced canonical hp
      have hnused := (prime_used_iff hn hp2).mp hused
      have hsmall : 2*p < e u :=
        introduction_before_frontier hn hp2 (show n ≤ u by omega)
      omega
    · obtain ⟨hmem, hp2, hhalf, hnew⟩ := Finset.mem_filter.mp hfinal
      obtain ⟨hbelow, hp⟩ := Nat.mem_primesBelow.mp hmem
      refine ⟨hp, hbelow, ?_⟩
      rw [prime_used_iff hnew hp2]
      omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem finalIntroductionPrimes_card (u : ℕ) :
    (finalIntroductionPrimes u).card = theta1 u := by
  classical
  unfold theta1
  split_ifs with hex
  · obtain ⟨p, hp, hp2, hhalf, hnew⟩ := hex
    have hmem : p ∈ finalIntroductionPrimes u := Finset.mem_filter.mpr
      ⟨Nat.mem_primesBelow.mpr ⟨by have := hp.pos; omega, hp⟩, hp2, hhalf, hnew⟩
    apply Finset.card_eq_one.mpr
    refine ⟨p, Finset.ext fun q => ?_⟩
    constructor
    · intro hq
      obtain ⟨_, hq2, _, hqnew⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_singleton.mpr (introduction_prime_unique hqnew hq2 hnew hp2)
    · intro hq
      simpa only [Finset.mem_singleton.mp hq] using hmem
  · have hempty : finalIntroductionPrimes u = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hmem
      obtain ⟨hp, hp2, hhalf, hnew⟩ := Finset.mem_filter.mp hmem
      exact hex ⟨p, (Nat.mem_primesBelow.mp hp).2, hp2, hhalf, hnew⟩
    rw [hempty, Finset.card_empty]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem missingPrimes_card (u : ℕ) (hu : 8 ≤ u) :
    (Clock.missingPrimes canonical u).card = (P1 u).card + theta1 u := by
  classical
  rw [missingPrimes_eq_union u hu, Finset.card_union_of_disjoint,
    finalIntroductionPrimes_card]
  apply Finset.disjoint_left.mpr
  intro p hp hq
  have hge := (Finset.mem_filter.mp hp).2
  have hlt := (Finset.mem_filter.mp hq).2.2.1
  omega

end EKG.CanonicalCounting
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.CanonicalCounting

open Classical

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def completedTickPrimes (u : ℕ) : Finset ℕ := by
  classical
  exact (P2 u).filter (fun p => UsedBefore canonical.a (u+1) (3*p))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem mem_P2_odd {u p : ℕ} (hu : 8 ≤ u) (hp : p ∈ P2 u) :
    p.Prime ∧ p ≠ 2 := by
  classical
  obtain ⟨hbelow, hlo, hhi⟩ := Finset.mem_filter.mp hp
  have hprime := (Nat.mem_primesBelow.mp hbelow).2
  have he : 14 ≤ e u := frontier_ge_fourteen canonical hu
  exact ⟨hprime, by intro h; subst p; omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem tickAbove_eq_image_completed (u : ℕ) (hu : 8 ≤ u) :
    Clock.tickAbove canonical u spanTickValue =
      (completedTickPrimes u).image (fun p => 3*p) := by
  classical
  ext w
  constructor
  · intro hw
    obtain ⟨hoddAbove, htick⟩ := Finset.mem_filter.mp hw
    obtain ⟨hused, hodd, habove⟩ := Finset.mem_filter.mp hoddAbove
    obtain ⟨p, hp, hp2, rfl⟩ := htick
    have hused' := (Clock.mem_usedValues canonical u (3*p)).mp hused
    obtain ⟨i, hi, hval⟩ := hused'
    have hhalf : 2*p < e u :=
      used_tick_prime_below_frontier canonical hp hp2 hval (by omega)
    have hpP2 : p ∈ P2 u := by
      apply Finset.mem_filter.mpr
      exact ⟨Nat.mem_primesBelow.mpr ⟨by omega, hp⟩, habove, hhalf⟩
    apply Finset.mem_image.mpr
    exact ⟨p, Finset.mem_filter.mpr ⟨hpP2, ⟨i, hi, hval⟩⟩, rfl⟩
  · intro hw
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hpP2, hused⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprime, hp2⟩ := mem_P2_odd hu hpP2
    have habove := (Finset.mem_filter.mp hpP2).2.1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨?_, ?_, habove⟩, ?_⟩
    · exact (Clock.mem_usedValues canonical u (3*p)).mpr hused
    · exact primeStructure_tick_not_two_dvd hprime hp2
    · exact ⟨p, hprime, hp2, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem tickAbove_card_eq_completed (u : ℕ) (hu : 8 ≤ u) :
    (Clock.tickAbove canonical u spanTickValue).card =
      (completedTickPrimes u).card := by
  classical
  rw [tickAbove_eq_image_completed u hu]
  apply Finset.card_image_of_injective
  intro p q hpq
  dsimp at hpq
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P2_tick_missing_iff_late {u p : ℕ} (hu : 8 ≤ u)
    (hpP2 : p ∈ P2 u) :
    (¬ UsedBefore canonical.a (u+1) (3*p)) ↔
      NewPrimeAt canonical (u-1) p ∨ NewPrimeAt canonical u p := by
  classical
  obtain ⟨hp, hp2⟩ := mem_P2_odd hu hpP2
  obtain ⟨n, hn⟩ := every_prime_introduced canonical hp
  have hhalf : 2*p < frontier canonical u :=
    (Finset.mem_filter.mp hpP2).2.2
  have hnu : n ≤ u := (introduction_le_iff_twice_lt_frontier hn hp2).mpr hhalf
  rw [tick_used_iff hn hp2]
  constructor
  · intro hlate
    have hcases : n = u-1 ∨ n = u := by omega
    rcases hcases with h | h
    · exact Or.inl (h ▸ hn)
    · exact Or.inr (h ▸ hn)
  · intro hlate
    rcases hlate with h | h
    · have hindex : n = u-1 := introduction_unique hn h
      omega
    · have hindex : n = u := introduction_unique hn h
      omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem lateTickPrimes_eq_missing (u : ℕ) (hu : 8 ≤ u) :
    lateTickPrimes u =
      (P2 u).filter (fun p => ¬ UsedBefore canonical.a (u+1) (3*p)) := by
  classical
  ext p
  simp only [lateTickPrimes, Finset.mem_filter]
  constructor
  · rintro ⟨hp, hlate⟩
    exact ⟨hp, (P2_tick_missing_iff_late hu hp).mpr hlate⟩
  · rintro ⟨hp, hmissing⟩
    exact ⟨hp, (P2_tick_missing_iff_late hu hp).mp hmissing⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem tickAbove_card_add_theta2 (u : ℕ) (hu : 8 ≤ u) :
    (Clock.tickAbove canonical u spanTickValue).card + theta2 u =
      (P2 u).card := by
  classical
  rw [tickAbove_card_eq_completed u hu, theta2,
    lateTickPrimes_eq_missing u hu, completedTickPrimes]
  exact Finset.card_filter_add_card_filter_not (fun p => UsedBefore canonical.a (u+1) (3*p))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem theta2_le_one (u : ℕ) (hu : 8 ≤ u) : theta2 u ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨hpP2, hplate⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqP2, hqlate⟩ := Finset.mem_filter.mp hq
  obtain ⟨hpprime, hp2⟩ := mem_P2_odd hu hpP2
  obtain ⟨hqprime, hq2⟩ := mem_P2_odd hu hqP2
  have hsame : ∀ n m : ℕ, (n = u-1 ∨ n = u) →
      (m = u-1 ∨ m = u) → NewPrimeAt canonical n p →
      NewPrimeAt canonical m q → p = q := by
    intro n m hn hm hnp hmq
    have hnm : n = m := by
      rcases lt_trichotomy n m with hlt | heq | hgt
      · have hsep := prime_introductions_separated canonical hnp hp2 hmq hq2 hlt
        rcases hn with hn | hn <;> rcases hm with hm | hm <;> omega
      · exact heq
      · have hsep := prime_introductions_separated canonical hmq hq2 hnp hp2 hgt
        rcases hn with hn | hn <;> rcases hm with hm | hm <;> omega
    have hpval := firstMultiple_eq_twice canonical hnp hp2
    have hqval := firstMultiple_eq_twice canonical hmq hq2
    rw [hnm] at hpval
    omega
  rcases hplate with hpnew | hpnew <;> rcases hqlate with hqnew | hqnew
  · exact hsame (u-1) (u-1) (Or.inl rfl) (Or.inl rfl) hpnew hqnew
  · exact hsame (u-1) u (Or.inl rfl) (Or.inr rfl) hpnew hqnew
  · exact hsame u (u-1) (Or.inr rfl) (Or.inl rfl) hpnew hqnew
  · exact hsame u u (Or.inr rfl) (Or.inr rfl) hpnew hqnew

end EKG.CanonicalCounting
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.CanonicalCounting

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem theta1_le_one (u : ℕ) : theta1 u ≤ 1 := by
  classical
  unfold theta1
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem halfPrimeIndicator_le_one (u : ℕ) : halfPrimeIndicator u ≤ 1 := by
  classical
  unfold halfPrimeIndicator
  split_ifs <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem theta_le_two (u : ℕ) (hu : 8 ≤ u) : theta u ≤ 2 := by
  have h1 := theta1_le_one u
  have h2 := theta2_le_one u hu
  unfold theta
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem correction_bounds (u : ℕ) (hu : 8 ≤ u) :
    1 ≤ correction u ∧ correction u ≤ 5 := by
  have ht := theta_le_two u hu
  have hi := halfPrimeIndicator_le_one u
  unfold correction
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem exact_integer_clock (u : ℕ) (hu : 8 ≤ u) :
    (e u : ℤ) - ((u + 1 : ℕ) : ℤ) =
      (Nat.primeCounting (e u) : ℤ) -
        2 * (Nat.primeCounting (e u / 2) : ℤ) +
        (Nat.primeCounting (e u / 3) : ℤ) +
        (H u : ℤ) - (K u : ℤ) - (O u : ℤ) + (correction u : ℤ) := by
  have hclock := Clock.clock_identity_from_interval_counts canonical u spanTickValue
    (P1 u).card (P2 u).card (theta1 u) (theta2 u)
    (missingPrimes_card u hu) (tickAbove_card_add_theta2 u hu)
  have h1 := P1_card_primeCounting hu
  have h2 := P2_card_primeCounting hu
  have h1z : ((P1 u).card : ℤ) + (Nat.primeCounting (e u / 2) : ℤ) =
      (Nat.primeCounting (e u) : ℤ) + (halfPrimeIndicator u : ℤ) := by
    exact_mod_cast h1
  have h2z : ((P2 u).card : ℤ) + (Nat.primeCounting (e u / 3) : ℤ) +
      (halfPrimeIndicator u : ℤ) = (Nat.primeCounting (e u / 2) : ℤ) := by
    exact_mod_cast h2
  change (e u : ℤ) - ((u+1 : ℕ) : ℤ) =
    1 + ((P1 u).card : ℤ) - ((P2 u).card : ℤ) +
      (H u : ℤ) - (K u : ℤ) - (O u : ℤ) +
      ((theta1 u + theta2 u : ℕ) : ℤ) at hclock
  simp only [correction, theta, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at *
  omega

end EKG.CanonicalCounting
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem partA_factor_forcing {d r M j : ℕ} {B : ℝ}
    (hr : r.Prime) (hshared : SharedPrime d (2 * r * M * j))
    (hlarge : ∀ p : ℕ, p.Prime → p ∣ d → B < (p : ℝ))
    (hB : 3 < B) (hM : 2 ≤ M) (hj : 0 < j)
    (hMB : (M : ℝ) < B) (hjB : (j : ℝ) < B) : r ∣ d := by
  obtain ⟨p, hp, hpd, hpy⟩ := hshared
  have hpB : B < (p : ℝ) := hlarge p hp hpd
  rcases hp.dvd_mul.mp hpy with hp2rM | hpj
  · rcases hp.dvd_mul.mp hp2rM with hp2r | hpM
    · rcases hp.dvd_mul.mp hp2r with hp2 | hpr
      · have hp_le_two : p ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hp2
        have hp_le_two_real : (p : ℝ) ≤ 2 := by exact_mod_cast hp_le_two
        linarith
      · have hpr_eq : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp hpr
        exact hpr_eq ▸ hpd
    · have hMpos : 0 < M := by omega
      have hp_le_M : p ≤ M := Nat.le_of_dvd hMpos hpM
      have hp_le_M_real : (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast hp_le_M
      linarith
  · have hp_le_j : p ≤ j := Nat.le_of_dvd hj hpj
    have hp_le_j_real : (p : ℝ) ≤ (j : ℝ) := by exact_mod_cast hp_le_j
    linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem partA_prime_cofactor {d r : ℕ} {B : ℝ}
    (hdpos : 0 < d) (hdnotprime : ¬ d.Prime)
    (hr : r.Prime) (hrd : r ∣ d)
    (hlarge : ∀ p : ℕ, p.Prime → p ∣ d → B < (p : ℝ))
    (hB : 0 < B) (hdcube : (d : ℝ) < B ^ 3) : (d / r).Prime := by
  obtain ⟨q, hdq⟩ := hrd
  have hquot : d / r = q := by
    rw [hdq]
    exact Nat.mul_div_cancel_left q hr.pos
  rw [hquot]
  have hqpos : 0 < q := by
    by_contra h
    have hqzero : q = 0 := by omega
    rw [hqzero, Nat.mul_zero] at hdq
    omega
  have hqone : q ≠ 1 := by
    intro h
    apply hdnotprime
    rw [hdq, h, Nat.mul_one]
    exact hr
  by_contra hqnotprime
  let p := q.minFac
  have hp : p.Prime := Nat.minFac_prime hqone
  have hqd : q ∣ d := by
    rw [hdq]
    exact Nat.dvd_mul_left q r
  have hpd : p ∣ d := (Nat.minFac_dvd q).trans hqd
  have hrB : B < (r : ℝ) := hlarge r hr ⟨q, hdq⟩
  have hpB : B < (p : ℝ) := hlarge p hp hpd
  have hsq : (p : ℝ) ^ 2 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.minFac_sq_le_self hqpos hqnotprime)
  have hpsq : B ^ 2 < (p : ℝ) ^ 2 :=
    (sq_lt_sq₀ hB.le (hB.le.trans hpB.le)).mpr hpB
  have hqBsq : B ^ 2 < (q : ℝ) := hpsq.trans_le hsq
  have hdreal : (d : ℝ) = (r : ℝ) * (q : ℝ) := by
    exact_mod_cast hdq
  have hcube : B ^ 3 < (d : ℝ) := by
    calc
      B ^ 3 = B * B ^ 2 := by ring
      _ < (r : ℝ) * B ^ 2 := mul_lt_mul_of_pos_right hrB (sq_pos_of_pos hB)
      _ < (r : ℝ) * (q : ℝ) := mul_lt_mul_of_pos_left hqBsq (hB.trans hrB)
      _ = (d : ℝ) := hdreal.symm
  exact lt_asymm hdcube hcube

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG
namespace PartA

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem controlling_prime {t : ℕ}
    (he : 9 ≤ frontier canonical t)
    (hgap : 6 * (earlyEvenCount canonical t + 1) <
      nonTickTop canonical t - frontier canonical t) :
    ∃ i r : ℕ, i ≤ t ∧ 2 ≤ i ∧
      nonTickTop canonical t = canonical.a i ∧ r.Prime ∧
      r ∣ canonical.a (i-1) ∧ r^2 ≤ nonTickTop canonical t ∧
      nonTickTop canonical t ≤ frontier canonical t +
        2*r*(earlyEvenCount canonical t+1) := by
  obtain ⟨i, hit, hnot, hval⟩ := nonTickTop_attained canonical t
  have hlarge : frontier canonical t < canonical.a i := by omega
  have hi : 2 ≤ i := by
    by_contra h
    have hc : i = 0 ∨ i = 1 := by omega
    rcases hc with hc | hc
    · rw [hc, canonical.seed_zero] at hlarge
      omega
    · rw [hc, canonical.seed_one] at hlarge
      omega
  have hprev : i-1+1 = i := by omega
  have hprevobs : i-1 ≤ t := by omega
  have hodd : ¬ 2 ∣ canonical.a (i-1) := by
    intro htwo
    have hsmall := next_after_even_le_frontier canonical htwo
    rw [hprev] at hsmall
    have hmono := frontier_monotone canonical hprevobs
    omega
  have hneone : canonical.a (i-1) ≠ 1 := by
    intro hone
    have hindex : i-1 = 0 := canonical.injective
      (hone.trans canonical.seed_zero.symm)
    omega
  have hcomp : ¬ (canonical.a (i-1)).Prime := by
    intro hp
    have hp2 : canonical.a (i-1) ≠ 2 := by
      intro htwo
      apply hodd
      rw [htwo]
    have hb := prime_occurrence_block canonical hp hp2 rfl
    have htick : spanTickValue (canonical.a i) := by
      refine ⟨canonical.a (i-1), hp, hp2, ?_⟩
      simpa only [hprev] using hb.2.2.1
    exact hnot htick
  have hprevnot : ¬ spanTickValue (canonical.a (i-1)) := by
    rintro ⟨p, _, _, heq⟩
    have hthree : 3 ∣ canonical.a (i-1) := by
      rw [heq]
      exact Nat.dvd_mul_right 3 p
    have hb := canonical.term_span_le_six hi (by omega : i ≤ t+1) hthree
    omega
  have hbound := nonTick_le_top canonical hprevobs hprevnot
  have hrsq := (Nat.minFac_sq_le_self (canonical.positive (i-1)) hcomp).trans hbound
  have hspan := canonical.term_le_frontier_add hi (by omega : i ≤ t+1)
    (Nat.minFac_prime hneone) (Nat.minFac_dvd _)
  refine ⟨i, (canonical.a (i-1)).minFac, hit, hi, hval,
    Nat.minFac_prime hneone, Nat.minFac_dvd _, hrsq, ?_⟩
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem predecessor_rough {n t : ℕ} {B : ℝ}
    (hn : 2 ≤ n) (hnt : n ≤ t+1)
    (hgap : 2 * B * (earlyEvenCount canonical t+1 : ℕ) <
      (canonical.a n : ℝ) - (frontier canonical t : ℝ)) :
    ∀ p : ℕ, p.Prime → p ∣ canonical.a (n-1) → B < (p : ℝ) := by
  intro p hp hpd
  have hbound := canonical.term_le_frontier_add hn hnt hp hpd
  have hreal : (canonical.a n : ℝ) ≤ (frontier canonical t : ℝ) +
      2 * (p : ℝ) * (earlyEvenCount canonical t+1 : ℕ) := by
    exact_mod_cast hbound
  have hk : (0 : ℝ) ≤ (earlyEvenCount canonical t+1 : ℕ) := by positivity
  by_contra h
  have hpB : (p : ℝ) ≤ B := le_of_not_gt h
  have hmul := mul_le_mul_of_nonneg_right hpB hk
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem even_witness_predecessor {n t : ℕ} {B : ℝ}
    (hn : 2 ≤ n) (hnt : n ≤ t) (hy : 2 ∣ canonical.a n)
    (hB : 3 < B)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ canonical.a (n-1) → B < (p : ℝ)) :
    ¬ (canonical.a (n-1)).Prime ∧
      ¬ spanTickValue (canonical.a (n-1)) ∧
      canonical.a (n-1) ≤ nonTickTop canonical t ∧
      smoothValue (canonical.a (n-1)) = canonical.a (n-1) := by
  have htwo : ¬ 2 ∣ canonical.a (n-1) := by
    intro hd
    have := hrough 2 Nat.prime_two hd
    norm_num at this
    linarith
  have hthree : ¬ 3 ∣ canonical.a (n-1) := by
    intro hd
    have := hrough 3 Nat.prime_three hd
    norm_num at this
    linarith
  have hnot : ¬ spanTickValue (canonical.a (n-1)) := by
    rintro ⟨p, _, _, heq⟩
    apply hthree
    rw [heq]
    exact Nat.dvd_mul_right 3 p
  have hcomp : ¬ (canonical.a (n-1)).Prime := by
    intro hp
    have hp2 : canonical.a (n-1) ≠ 2 := by
      intro heq
      apply htwo
      rw [heq]
    have hb := prime_occurrence_block canonical hp hp2 rfl
    have hprev : n-1+1 = n := by omega
    apply even_not_tick hy
    refine ⟨canonical.a (n-1), hp, hp2, ?_⟩
    simpa only [hprev] using hb.2.2.1
  have hsix : canonical.a (n-1) ≠ 6 := by
    intro heq
    apply htwo
    rw [heq]
    norm_num
  exact ⟨hcomp, hnot, nonTick_le_top canonical (by omega) hnot,
    smoothValue_of_ordinary hcomp hnot hsix⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def rungs (t r M : ℕ) : Finset ℕ :=
  progressionIndices ((frontier canonical t + nonTickTop canonical t)/2)
    (nonTickTop canonical t) (2*r*M)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem rungs_card_exact (t r M : ℕ) :
    (rungs t r M).card =
      ((nonTickTop canonical t-1)/(2*r*M)+1) -
        (((frontier canonical t+nonTickTop canonical t)/2)/(2*r*M)+1) := by
  simp only [rungs, progressionIndices, Nat.card_Ico]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem rungs_count {t r M : ℕ} (hr : 0 < r) (hM : 0 < M)
    :
    ((nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ)) ≤
      4 * (r : ℝ) * M * ((rungs t r M).card + 1 : ℕ) := by
  have hd : 0 < 2*r*M := by positivity
  have hc := progression_span_le (e := (frontier canonical t + nonTickTop canonical t)/2)
    (v := nonTickTop canonical t) hd (le_refl (rungs t r M).card)
  have hmid : 2 * ((frontier canonical t + nonTickTop canonical t)/2) ≤
      frontier canonical t + nonTickTop canonical t := by omega
  have hreal : (nonTickTop canonical t : ℝ) ≤
      (((frontier canonical t + nonTickTop canonical t)/2 : ℕ) : ℝ) +
        (2 : ℝ)*r*M*((rungs t r M).card+1 : ℕ) := by exact_mod_cast hc
  have hmidreal : 2 * (((frontier canonical t + nonTickTop canonical t)/2 : ℕ) : ℝ) ≤
      (frontier canonical t : ℝ) + nonTickTop canonical t := by exact_mod_cast hmid
  linarith

structure RungWitness (t i r M : ℕ) (B : ℝ) (j n q : ℕ) : Prop where
  index_ge : 2 ≤ n
  index_lt : n < i
  value_eq : canonical.a n = 2*r*M*j
  predecessor_eq : canonical.a (n-1) = r*q
  cofactor_prime : q.Prime
  cofactor_large : B < (q : ℝ)
  predecessor_notprime : ¬ (canonical.a (n-1)).Prime
  predecessor_nottick : ¬ spanTickValue (canonical.a (n-1))
  predecessor_le : canonical.a (n-1) ≤ nonTickTop canonical t
  smooth_value : smoothValue (canonical.a n) = canonical.a n
  smooth_predecessor : smoothValue (canonical.a (n-1)) = canonical.a (n-1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem many_predecessor_injection {t i r M : ℕ} {B : ℝ}
    (he : 9 ≤ frontier canonical t)
    (hlarge : frontier canonical t < nonTickTop canonical t)
    (hi : 2 ≤ i) (hit : i ≤ t)
    (hval : nonTickTop canonical t = canonical.a i)
    (hr : r.Prime) (hri : r ∣ canonical.a (i-1))
    (hM : 2 ≤ M) (hB : 3 < B) (hMB : (M : ℝ) < B)
    (hscale : 4*B*(earlyEvenCount canonical t+1 : ℕ) ≤
      (nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ))
    (hstride : (nonTickTop canonical t : ℝ) ≤ (2*r*M : ℕ)*B)
    (hcube : (nonTickTop canonical t : ℝ) < B^3) :
    ∃ index cofactor : ℕ → ℕ,
      (∀ j ∈ rungs t r M, RungWitness t i r M B j (index j) (cofactor j)) ∧
      Set.InjOn cofactor (rungs t r M : Set ℕ) := by
  classical
  have hd : 0 < 2*r*M := by have := hr.pos; positivity
  have hocc : ∀ j : ℕ, ∃ n : ℕ, j ∈ rungs t r M →
      2 ≤ n ∧ n < i ∧ canonical.a n = 2*r*M*j := by
    intro j
    by_cases hj : j ∈ rungs t r M
    · obtain ⟨hylo, hyhi⟩ := progressionIndices_bounds hd hj
      have hymid : frontier canonical t + nonTickTop canonical t < 2*(2*r*M*j) := by
        omega
      have hyp : 0 < 2*r*M*j := by omega
      have hrdiv : r ∣ 2*r*M*j :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_left r 2) M) j
      have hyi : 2*r*M*j < canonical.a i := by omega
      obtain ⟨n, hni, hnval⟩ := smaller_multiple_used canonical hi hr hri hyp hrdiv hyi
      have hn : 2 ≤ n := by
        by_contra h
        have hcases : n = 0 ∨ n = 1 := by omega
        rcases hcases with hz | ho
        · rw [hz, canonical.seed_zero] at hnval
          omega
        · rw [ho, canonical.seed_one] at hnval
          omega
      exact ⟨n, fun _ => ⟨hn, hni, hnval⟩⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  let index : ℕ → ℕ := fun j => Classical.choose (hocc j)
  have hindex : ∀ j, j ∈ rungs t r M →
      2 ≤ index j ∧ index j < i ∧ canonical.a (index j) = 2*r*M*j :=
    fun j => Classical.choose_spec (hocc j)
  let cofactor : ℕ → ℕ := fun j => canonical.a (index j-1)/r
  have hw : ∀ j ∈ rungs t r M,
      RungWitness t i r M B j (index j) (cofactor j) := by
    intro j hj
    obtain ⟨hn, hni, hyn⟩ := hindex j hj
    obtain ⟨hylo, hyhi⟩ := progressionIndices_bounds hd hj
    have hjpos : 0 < j := by
      by_contra h
      have hz : j = 0 := by omega
      rw [hz, Nat.mul_zero] at hylo
      omega
    have hymid : frontier canonical t + nonTickTop canonical t < 2*(2*r*M*j) := by
      omega
    have hymidreal : (frontier canonical t : ℝ) + nonTickTop canonical t <
        2 * ((2*r*M*j : ℕ) : ℝ) := by exact_mod_cast hymid
    have hrough : ∀ p : ℕ, p.Prime → p ∣ canonical.a (index j-1) → B < (p : ℝ) := by
      apply predecessor_rough hn (by omega : index j ≤ t+1)
      rw [hyn]
      linarith
    have heven : 2 ∣ canonical.a (index j) := by
      rw [hyn]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_right 2 r) M) j
    obtain ⟨hcomp, hnot, hbound, hsmooth⟩ :=
      even_witness_predecessor hn (by omega : index j ≤ t) heven hB hrough
    have hjreal : (2*r*M : ℕ)*(j : ℝ) < (nonTickTop canonical t : ℝ) := by
      exact_mod_cast hyhi
    have hdreal : (0 : ℝ) < (2*r*M : ℕ) := by exact_mod_cast hd
    have hjB : (j : ℝ) < B := by nlinarith
    have hshared := canonical.eligible (index j) hn
    rw [hyn] at hshared
    have hrd : r ∣ canonical.a (index j-1) :=
      partA_factor_forcing hr hshared hrough hB hM hjpos hMB hjB
    have hprime : (cofactor j).Prime := by
      apply partA_prime_cofactor (canonical.positive (index j-1)) hcomp hr hrd hrough
        (by linarith : 0 < B)
      have hb : (canonical.a (index j-1) : ℝ) ≤ nonTickTop canonical t := by
        exact_mod_cast hbound
      exact hb.trans_lt hcube
    have hpred : canonical.a (index j-1) = r*cofactor j :=
      (Nat.mul_div_cancel' hrd).symm
    have hqd : cofactor j ∣ canonical.a (index j-1) := by
      rw [hpred]
      exact Nat.dvd_mul_left (cofactor j) r
    have hybig : 6 < canonical.a (index j) := by omega
    have hynotprime : ¬ (canonical.a (index j)).Prime :=
      Nat.not_prime_of_dvd_of_lt heven (by omega : 2 ≤ 2) (by omega : 2 < canonical.a (index j))
    exact ⟨hn, hni, hyn, hpred, hprime, hrough _ hprime hqd,
      hcomp, hnot, hbound,
      smoothValue_of_ordinary hynotprime (even_not_tick heven) (by omega), hsmooth⟩
  refine ⟨index, cofactor, hw, ?_⟩
  intro j hj k hk heq
  have wj := hw j hj
  have wk := hw k hk
  have hpred : canonical.a (index j-1) = canonical.a (index k-1) := by
    rw [wj.predecessor_eq, wk.predecessor_eq, heq]
  have hidx : index j = index k := by
    have := canonical.injective hpred
    have := wj.index_ge
    have := wk.index_ge
    omega
  have hvalues : 2*r*M*j = 2*r*M*k := by
    rw [← wj.value_eq, ← wk.value_eq, hidx]
  exact Nat.eq_of_mul_eq_mul_left hd hvalues

end PartA
end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.PartA

open Real Filter

structure ExcursionParameters (t M : ℕ) (B : ℝ) : Prop where
  frontier_large : 9 ≤ frontier canonical t
  gap_large : 6 * (earlyEvenCount canonical t + 1) <
    nonTickTop canonical t - frontier canonical t
  scale_large : 3 < B
  multiplier_lt : (M : ℝ) < B
  gap_scale : 4 * B * (earlyEvenCount canonical t + 1 : ℕ) ≤
    (nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ)
  cube : (nonTickTop canonical t : ℝ) < B ^ 3
  comparable : (nonTickTop canonical t : ℝ) < 2 * (frontier canonical t : ℝ)
  stride : ∀ r : ℕ, r ^ 2 ≤ nonTickTop canonical t →
    nonTickTop canonical t ≤ frontier canonical t +
      2 * r * (earlyEvenCount canonical t + 1) →
    (nonTickTop canonical t : ℝ) ≤ (2 * r * M : ℕ) * B

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem eventually_excursion_parameters (delta : ℝ) (hdelta : 0 < delta) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ᶠ t : ℕ in atTop,
      delta * logRate (frontier canonical t) ≤
        (nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ) →
      ExcursionParameters t M
        (delta / (4 * 793) * Real.sqrt (frontier canonical t)) := by
  let beta : ℝ := delta / (4 * 793)
  have hb : 0 < beta := by dsimp [beta]; positivity
  have hb2 : 0 < beta ^ 2 := sq_pos_of_pos hb
  have hb3 : 0 < beta ^ 3 := pow_pos hb 3
  have hbeta : 4 * beta * 793 = delta := by dsimp [beta]; ring
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / beta ^ 2)
  let M := N + 2
  have hM : 2 ≤ M := by dsimp [M]; omega
  have hMN : (N : ℝ) ≤ M := by dsimp [M]; push_cast; linarith
  have hN' : 1 < (N : ℝ) * beta ^ 2 := (div_lt_iff₀ hb2).mp hN
  have hbM : 1 ≤ beta ^ 2 * M := by
    have h := mul_le_mul_of_nonneg_left hMN hb2.le
    nlinarith only [h, hN']
  let D : ℝ := 4 * 793 ^ 2 + 2 * 793
  have hD : 0 < D := by dsimp [D]; norm_num
  have hf : Tendsto (fun t => (frontier canonical t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)
  have hs : Tendsto (fun t => Real.sqrt (frontier canonical t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hf
  have hl : Tendsto (fun t => Real.log (frontier canonical t)) atTop atTop :=
    Real.tendsto_log_atTop.comp hf
  refine ⟨M, hM, ?_⟩
  filter_upwards [eventually_early_count_bound canonical,
    eventually_nonTickTop_log_span canonical,
    hf.eventually (eventually_gt_atTop (9 : ℝ)),
    hl.eventually (eventually_gt_atTop D),
    hs.eventually (eventually_gt_atTop ((M : ℝ) / beta)),
    hs.eventually (eventually_gt_atTop (3 / beta)),
    hs.eventually (eventually_gt_atTop (6 * 793 / delta)),
    hs.eventually (eventually_gt_atTop (2 / beta ^ 3))]
    with t hcount hspan he9 hlog hrootM hroot3 hrootgap hrootcube
  intro hgap
  let e : ℝ := frontier canonical t
  let v : ℝ := nonTickTop canonical t
  let k : ℝ := (earlyEvenCount canonical t + 1 : ℕ)
  let s : ℝ := Real.sqrt e
  let B : ℝ := beta * s
  have he : 0 < e := by dsimp [e]; linarith
  have hspos : 0 < s := Real.sqrt_pos.2 he
  have hsq : s ^ 2 = e := Real.sq_sqrt he.le
  have hlpos : 0 < Real.log e := by dsimp [e]; linarith
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hMreal : 0 ≤ (M : ℝ) := by positivity
  have hkc : k * Real.log e ≤ 793 * s := by
    change k ≤ 793 * (s / Real.log e) at hcount
    rw [← mul_div_assoc] at hcount
    exact (le_div_iff₀ hlpos).mp hcount
  have hgc : delta * e ≤ (v - e) * Real.log e := by
    change delta * (e / Real.log e) ≤ v - e at hgap
    rw [← mul_div_assoc] at hgap
    exact (div_le_iff₀ hlpos).mp hgap
  have hspan' : v - e ≤ D * (e / Real.log e) := hspan
  have hDscale : D * (e / Real.log e) < e := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hlpos).mpr
    have h := mul_lt_mul_of_pos_right hlog he
    dsimp [e] at *
    nlinarith only [h]
  have hv : v < 2 * e := by linarith
  have hMlt : (M : ℝ) < B := by
    have h := (div_lt_iff₀ hb).mp hrootM
    dsimp [B, s, e]
    nlinarith only [h]
  have hthree : 3 < B := by
    have h := (div_lt_iff₀ hb).mp hroot3
    dsimp [B, s, e]
    nlinarith only [h]
  have hrootgap' : 6 * 793 < delta * s := by
    have h := (div_lt_iff₀ hdelta).mp hrootgap
    dsimp [s, e]
    nlinarith only [h]
  have hbig : 6 * 793 * s < delta * e := by
    calc
      6 * 793 * s < (delta * s) * s :=
        mul_lt_mul_of_pos_right hrootgap' hspos
      _ = delta * e := by rw [← hsq]; ring
  have hgapreal : 6 * k < v - e := by
    apply (mul_lt_mul_iff_left₀ hlpos).mp
    nlinarith only [hkc, hgc, hbig]
  have hev : frontier canonical t ≤ nonTickTop canonical t := by
    have hreal : e ≤ v := by linarith
    dsimp [e, v] at hreal
    exact_mod_cast hreal
  have hgapnat : 6 * (earlyEvenCount canonical t + 1) <
      nonTickTop canonical t - frontier canonical t := by
    have hcast : ((6 * (earlyEvenCount canonical t + 1) : ℕ) : ℝ) <
        ((nonTickTop canonical t - frontier canonical t : ℕ) : ℝ) := by
      rw [Nat.cast_sub hev]
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hgapreal
    exact_mod_cast hcast
  have hscalemul : (4 * B * k) * Real.log e ≤ delta * e := by
    calc
      (4 * B * k) * Real.log e = (4 * beta * s) * (k * Real.log e) := by
        dsimp [B]; ring
      _ ≤ (4 * beta * s) * (793 * s) :=
        mul_le_mul_of_nonneg_left hkc (by positivity)
      _ = (4 * beta * 793) * s ^ 2 := by ring
      _ = delta * e := by rw [hbeta, hsq]
  have hscale : 4 * B * k ≤ v - e :=
    (mul_le_mul_iff_left₀ hlpos).mp (hscalemul.trans hgc)
  have hrootcube' : 2 < beta ^ 3 * s := by
    have h := (div_lt_iff₀ hb3).mp hrootcube
    dsimp [s, e]
    nlinarith only [h]
  have hcube : v < B ^ 3 := by
    have hce : 2 * e < (beta ^ 3 * s) * e :=
      mul_lt_mul_of_pos_right hrootcube' he
    have hident : (beta ^ 3 * s) * e = B ^ 3 := by
      dsimp [B]
      rw [← hsq]
      ring
    rw [hident] at hce
    exact hv.trans hce
  refine ⟨by exact_mod_cast he9.le, hgapnat, hthree, hMlt, hscale,
    hcube, hv, ?_⟩
  intro r hrsq hrspan
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hrspan' : v ≤ e + 2 * (r : ℝ) * k := by
    dsimp [v, e, k]
    exact_mod_cast hrspan
  have hgapr : (v - e) * Real.log e ≤ (2 * (r : ℝ) * k) * Real.log e :=
    mul_le_mul_of_nonneg_right (by linarith) hlpos.le
  have hkr := mul_le_mul_of_nonneg_left hkc (show (0 : ℝ) ≤ 2 * r by positivity)
  have hrscale : delta * e ≤ (r : ℝ) * (2 * 793 * s) := by
    nlinarith only [hgc, hgapr, hkr]
  have hcancel : (2 * beta * s) * (2 * 793 * s) ≤
      (r : ℝ) * (2 * 793 * s) := by
    calc
      (2 * beta * s) * (2 * 793 * s) = delta * e := by
        rw [← hbeta, ← hsq]; ring
      _ ≤ _ := hrscale
  have hrlower : 2 * beta * s ≤ (r : ℝ) :=
    (mul_le_mul_iff_left₀ (show (0 : ℝ) < 2 * 793 * s by positivity)).mp hcancel
  have hfour : 4 * e ≤ (4 * (beta ^ 2 * M)) * e := by
    have h := mul_le_mul_of_nonneg_right hbM he.le
    nlinarith only [h]
  have hstride := mul_le_mul_of_nonneg_right hrlower
    (show (0 : ℝ) ≤ 2 * (M : ℝ) * B by positivity)
  have hident : (4 * (beta ^ 2 * M)) * e =
      (2 * beta * s) * (2 * (M : ℝ) * B) := by
    dsimp [B]
    rw [← hsq]
    ring
  have hfinal : v ≤ (2 * (r : ℝ) * M) * B := by
    calc
      v ≤ 4 * e := by linarith
      _ ≤ (4 * (beta ^ 2 * M)) * e := hfour
      _ = (2 * beta * s) * (2 * (M : ℝ) * B) := hident
      _ ≤ (r : ℝ) * (2 * (M : ℝ) * B) := hstride
      _ = (2 * (r : ℝ) * M) * B := by ring
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hfinal

end EKG.PartA
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem composite_lower_of_geometric_hole_bound {h e : ℕ}
    (hh : 1 < h) (hnp : ¬ h.Prime) (hbelow : h < e)
    (hgap : e-h ≤ 2*h.minFac*(13*Nat.primeCounting (Nat.sqrt h)+724)) :
    e ≤ h + 2*Nat.sqrt e*(13*Nat.primeCounting (Nat.sqrt e)+724) := by
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < h) hnp
  have hfac : h.minFac ≤ Nat.sqrt e := Nat.le_sqrt'.mpr (hsq.trans hbelow.le)
  have hpi := Nat.monotone_primeCounting (Nat.sqrt_le_sqrt hbelow.le)
  have hcoefficient : 13*Nat.primeCounting (Nat.sqrt h)+724 ≤
      13*Nat.primeCounting (Nat.sqrt e)+724 := by omega
  have hproduct := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hfac) hcoefficient
  have hgap' := hgap.trans hproduct
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem real_lower_of_nat_position_bound {h e : ℕ}
    (hbound : e ≤ h + 2*Nat.sqrt e*(13*Nat.primeCounting (Nat.sqrt e)+724)) :
    (e : ℝ) - (h : ℝ) ≤ positionHoleMajorant (e : ℝ) := by
  have hcast : (e : ℝ) ≤ (h : ℝ) +
      ((2*Nat.sqrt e*(13*Nat.primeCounting (Nat.sqrt e)+724) : ℕ) : ℝ) := by
    exact_mod_cast hbound
  have hmajorant := positionHoleMajorant_nat_le e
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem truncated_lower_of_nat_position_bound {h e : ℕ}
    (hbound : e ≤ h + 2*Nat.sqrt e*(13*Nat.primeCounting (Nat.sqrt e)+724)) :
    ((e-h : ℕ) : ℝ) ≤ positionHoleMajorant (e : ℝ) := by
  have hgap : e-h ≤ 2*Nat.sqrt e*(13*Nat.primeCounting (Nat.sqrt e)+724) := by omega
  have hcast : ((e-h : ℕ) : ℝ) ≤
      ((2*Nat.sqrt e*(13*Nat.primeCounting (Nat.sqrt e)+724) : ℕ) : ℝ) := by
    exact_mod_cast hgap
  exact hcast.trans (positionHoleMajorant_nat_le e)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.composite_position_lower (s : GreedySeq) {n : ℕ}
    (hn : 9 ≤ n) (hcomp : 1 < s.a n ∧ ¬ (s.a n).Prime) :
    frontier s (n-1) ≤ s.a n +
      2*Nat.sqrt (frontier s (n-1))*
        (13*Nat.primeCounting (Nat.sqrt (frontier s (n-1)))+724) := by
  by_cases hlarge : frontier s (n-1) ≤ s.a n
  · omega
  have hbelow : s.a n < frontier s (n-1) := lt_of_not_ge hlarge
  have hfree : ¬ UsedBefore s.a (n-1+1) (s.a n) := by
    rw [show n-1+1 = n by omega]
    exact term_unused s n
  have h15 := HoleCounting.missing_composite_ge_fifteen s
    (t := n-1) (by omega) hcomp.1 hcomp.2 hbelow hfree
  have hgap := s.missing_composite_bound h15 hcomp.2 hbelow hfree
  exact composite_lower_of_geometric_hole_bound hcomp.1 hcomp.2 hbelow hgap

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.composite_position_lower_real (s : GreedySeq) {n : ℕ}
    (hn : 9 ≤ n) (hcomp : 1 < s.a n ∧ ¬ (s.a n).Prime) :
    (frontier s (n-1) : ℝ) - (s.a n : ℝ) ≤
      positionHoleMajorant (frontier s (n-1) : ℝ) :=
  real_lower_of_nat_position_bound (s.composite_position_lower hn hcomp)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.composite_position_lower_truncated (s : GreedySeq) {n : ℕ}
    (hn : 9 ≤ n) (hcomp : 1 < s.a n ∧ ¬ (s.a n).Prime) :
    ((frontier s (n-1) - s.a n : ℕ) : ℝ) ≤
      positionHoleMajorant (frontier s (n-1) : ℝ) :=
  truncated_lower_of_nat_position_bound (s.composite_position_lower hn hcomp)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem actualA_composite_position_lower {n : ℕ} (hn : 9 ≤ n)
    (hcomp : 1 < actualA n ∧ ¬ (actualA n).Prime) :
    frontier canonical (n-1) ≤ actualA n +
      2*Nat.sqrt (frontier canonical (n-1))*
        (13*Nat.primeCounting (Nat.sqrt (frontier canonical (n-1)))+724) :=
  canonical.composite_position_lower hn hcomp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem actualA_composite_position_lower_real {n : ℕ} (hn : 9 ≤ n)
    (hcomp : 1 < actualA n ∧ ¬ (actualA n).Prime) :
    (frontier canonical (n-1) : ℝ) - (actualA n : ℝ) ≤
      positionHoleMajorant (frontier canonical (n-1) : ℝ) :=
  canonical.composite_position_lower_real hn hcomp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.composite_position_lower_of_majorant_bound (s : GreedySeq)
    {n : ℕ} {B : ℝ} (hn : 9 ≤ n)
    (hcomp : 1 < s.a n ∧ ¬ (s.a n).Prime)
    (hmajorant : positionHoleMajorant (frontier s (n-1) : ℝ) ≤ B) :
    (frontier s (n-1) : ℝ) - (s.a n : ℝ) ≤ B :=
  (s.composite_position_lower_real hn hcomp).trans hmajorant

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.composite_position_time_lower_of_clock_error (s : GreedySeq)
    {n : ℕ} {C : ℝ} (hn : 9 ≤ n)
    (hcomp : 1 < s.a n ∧ ¬ (s.a n).Prime)
    (hclock : |(frontier s (n-1) : ℝ) - (n : ℝ)| ≤ C) :
    (n : ℝ) - (s.a n : ℝ) ≤
      C + positionHoleMajorant (frontier s (n-1) : ℝ) := by
  have hclocklower := neg_le_of_abs_le hclock
  have hlower := s.composite_position_lower_real hn hcomp
  linarith

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.selected_term_missing_from_previous_prefix (s : GreedySeq)
    {n : ℕ} (hn : 1 ≤ n) : ¬ UsedBefore s.a (n-1+1) (s.a n) := by
  rw [show n-1+1 = n by omega]
  exact term_unused s n

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.composite_positions_lower_nat (s : GreedySeq) {n : ℕ}
    (hn : 9 ≤ n) (hh : 1 < s.a n) (hnp : ¬ (s.a n).Prime) :
    frontier s (n-1) ≤ s.a n +
      2*Nat.sqrt (frontier s (n-1))*
        (13*Nat.primeCounting (Nat.sqrt (frontier s (n-1)))+724) := by
  by_cases hlarge : frontier s (n-1) ≤ s.a n
  · omega
  have hbelow : s.a n < frontier s (n-1) := lt_of_not_ge hlarge
  have hfree := s.selected_term_missing_from_previous_prefix (by omega : 1 ≤ n)
  have h15 := HoleCounting.missing_composite_ge_fifteen s
    (t := n-1) (by omega) hh hnp hbelow hfree
  have hhole := s.missing_composite_bound h15 hnp hbelow hfree
  exact composite_lower_of_geometric_hole_bound hh hnp hbelow hhole

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.composite_positions_lower_real (s : GreedySeq) {n : ℕ}
    (hn : 9 ≤ n) (hh : 1 < s.a n) (hnp : ¬ (s.a n).Prime) :
    (frontier s (n-1) : ℝ) - (s.a n : ℝ) ≤
      positionHoleMajorant (frontier s (n-1) : ℝ) :=
  real_lower_of_nat_position_bound (s.composite_positions_lower_nat hn hh hnp)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem actualA_composite_positions_lower_real {n : ℕ} (hn : 9 ≤ n)
    (hh : 1 < actualA n) (hnp : ¬ (actualA n).Prime) :
    (frontier canonical (n-1) : ℝ) - (actualA n : ℝ) ≤
      positionHoleMajorant (frontier canonical (n-1) : ℝ) :=
  canonical.composite_positions_lower_real hn hh hnp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem composite_position_lower (s : GreedySeq) {n : ℕ}
    (hn : 9 ≤ n) (hbig : 1 < s.a n) (hnp : ¬ (s.a n).Prime) :
    (frontier s (n-1) : ℝ) - (s.a n : ℝ) ≤
      positionHoleMajorant (frontier s (n-1) : ℝ) :=
  s.composite_positions_lower_real hn hbig hnp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem GreedySeq.composite_positions_time_lower (s : GreedySeq)
    {n : ℕ} {B : ℝ} (hn : 9 ≤ n) (hh : 1 < s.a n)
    (hnp : ¬ (s.a n).Prime)
    (hclock : |(frontier s (n-1) : ℝ) - (n : ℝ)| ≤ B) :
    (n : ℝ) - (s.a n : ℝ) ≤
      B + positionHoleMajorant (frontier s (n-1) : ℝ) := by
  have hclocklower := neg_le_of_abs_le hclock
  have hposition := s.composite_positions_lower_real hn hh hnp
  linarith

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

open Real Filter

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem smoothed_rate (s : GreedySeq) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(smoothValue (s.a n) : ℝ) - ((n+1 : ℕ) : ℝ)| ≤
        C * logRate ((n+1 : ℕ) : ℝ) := by
  obtain ⟨C, hC, Nc, hc⟩ := frontier_clock_rate s
  obtain ⟨Nm, hm⟩ := eventually_atTop.mp (eventually_frontier_comparable s)
  obtain ⟨Nu, hu⟩ := eventually_atTop.mp (eventually_nonTickTop_log_span s)
  have hf : Tendsto (fun t => (frontier s t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop s)
  obtain ⟨Nh, hh⟩ := eventually_atTop.mp
    (hf.eventually eventually_positionHoleMajorant_le)
  have htime : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  obtain ⟨Nl, hl⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp htime).eventually
      (eventually_ge_atTop (2*Real.log 4)))
  let D : ℝ := 4*793^2+2*793
  refine ⟨4*D+6416+4*C+3, by dsimp [D]; nlinarith,
    Nc+Nm+Nu+Nh+Nl+20, ?_⟩
  intro n hn
  let T : ℝ := ((n+1 : ℕ) : ℝ)
  let R : ℝ := logRate T
  have hn20 : 20 ≤ n := by omega
  have hT1 : 1 < T := by
    dsimp [T]
    exact_mod_cast (show 1 < n+1 by omega)
  have hT : 0 < T := by linarith
  have hlog : 2*Real.log 4 ≤ Real.log T := hl n (by omega)
  have hlog2 : 2*Real.log 2 ≤ Real.log T := by
    have h24 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have hR : 1 ≤ R := by
    dsimp [R, logRate]
    apply (le_div_iff₀ (Real.log_pos hT1)).mpr
    have h := Real.log_le_sub_one_of_pos hT
    linarith
  have hD : 0 ≤ D := by dsimp [D]; norm_num
  have hnearTime : ∀ k : ℕ, k ≤ n → n-k ≤ 3 →
      T/2 ≤ ((k+1 : ℕ) : ℝ) ∧ ((k+1 : ℕ) : ℝ) ≤ T := by
    intro k hkn hdist
    have hlo : n+1 ≤ 2*(k+1) := by omega
    have hhi : k+1 ≤ n+1 := by omega
    have hlo' : T ≤ 2*((k+1 : ℕ) : ℝ) := by
      dsimp [T]
      exact_mod_cast hlo
    have hhi' : ((k+1 : ℕ) : ℝ) ≤ T := by
      dsimp [T]
      exact_mod_cast hhi
    constructor <;> linarith
  have hnearFrontier : ∀ k : ℕ, k ≤ n → n-k ≤ 3 →
      logRate (frontier s k) ≤ 4*R := by
    intro k hkn hdist
    have hkt := hnearTime k hkn hdist
    have hcomp := hm k (by omega)
    exact logRate_le_of_quarter_comparable hT (by linarith [hcomp.1])
      (by linarith [hcomp.2]) hlog
  have hclock : ∀ k : ℕ, k ≤ n → n-k ≤ 3 →
      |(frontier s k : ℝ) - ((k+1 : ℕ) : ℝ)| ≤ (4*C)*R := by
    intro k hkn hdist
    have hkt := hnearTime k hkn hdist
    have hrate : logRate ((k+1 : ℕ) : ℝ) ≤ 4*R :=
      logRate_le_of_comparable hT hkt.1 (by linarith [hkt.2]) hlog2
    calc
      _ ≤ C*logRate ((k+1 : ℕ) : ℝ) := hc k (by omega)
      _ ≤ C*(4*R) := mul_le_mul_of_nonneg_left hrate hC.le
      _ = (4*C)*R := by ring
  have hupper : (nonTickTop s n : ℝ) - (frontier s n : ℝ) ≤ (4*D)*R := by
    have hup := hu n (by omega)
    have hfront := hnearFrontier n le_rfl (by omega)
    calc
      _ ≤ D*logRate (frontier s n) := hup
      _ ≤ D*(4*R) := mul_le_mul_of_nonneg_left hfront hD
      _ = (4*D)*R := by ring
  have hlower : 1 < s.a n → ¬ (s.a n).Prime →
      (frontier s (n-1) : ℝ) - (s.a n : ℝ) ≤ (6416 : ℝ)*R := by
    intro hbig hnp
    have hfront := hnearFrontier (n-1) (by omega) (by omega)
    calc
      _ ≤ positionHoleMajorant (frontier s (n-1)) :=
        composite_position_lower s (by omega) hbig hnp
      _ ≤ 1604*logRate (frontier s (n-1)) := hh (n-1) (by omega)
      _ ≤ 1604*(4*R) := mul_le_mul_of_nonneg_left hfront (by norm_num)
      _ = 6416*R := by ring
  exact smoothed_error_of_local_bounds s (by omega) hR
    (mul_nonneg (by norm_num) hD) (by norm_num) (mul_nonneg (by norm_num) hC.le)
    hclock hupper hlower

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem mainRate : MainRateTarget := by
  obtain ⟨C, hC, N, hN⟩ := smoothed_rate canonical
  refine ⟨C, hC, N, ?_⟩
  intro n hn
  simpa only [canonical, logRate, mul_div_assoc] using hN n hn

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG

open Real Filter

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem partA_adjacent_localization :
    ∃ A : ℝ, 0 < A ∧ ∃ X : ℝ, ∀ e : ℝ, X ≤ e → ∀ n : ℕ,
      e < (canonical.a n : ℝ) → (canonical.a n : ℝ) ≤ 2 * e →
      smoothValue (canonical.a n) = canonical.a n →
      smoothValue (canonical.a (n - 1)) = canonical.a (n - 1) →
      |(canonical.a (n - 1) : ℝ) - (canonical.a n : ℝ)| ≤
        A * logRate e := by
  classical
  obtain ⟨C, hC, N₀, hN₀⟩ := smoothed_rate canonical
  have htime : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  obtain ⟨Nlog, hNlog⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp htime).eventually
      (eventually_ge_atTop (2 * C)))
  let N : ℕ := N₀ + Nlog + 2
  let F : ℕ := (Finset.range N).sup canonical.a
  refine ⟨32 * C + 1, by positivity,
    max 6 (max (F : ℝ) (Real.exp (2 * Real.log 4))), ?_⟩
  intro e he n hey hyupper hysmooth hdsmooth
  have he6 : 6 ≤ e := (le_max_left _ _).trans he
  have heinner : max (F : ℝ) (Real.exp (2 * Real.log 4)) ≤ e :=
    (le_max_right _ _).trans he
  have heF : (F : ℝ) ≤ e := (le_max_left _ _).trans heinner
  have heexp : Real.exp (2 * Real.log 4) ≤ e :=
    (le_max_right _ _).trans heinner
  have hepos : 0 < e := by linarith
  have heone : 1 < e := by linarith
  have hnN : N ≤ n := by
    by_contra h
    have hnsmall : n < N := by omega
    have hbound : canonical.a n ≤ F :=
      Finset.le_sup (Finset.mem_range.mpr hnsmall)
    have hboundreal : (canonical.a n : ℝ) ≤ (F : ℝ) := by
      exact_mod_cast hbound
    linarith
  have hnbase : N₀ ≤ n := by dsimp [N] at hnN; omega
  have hnprevbase : N₀ ≤ n - 1 := by dsimp [N] at hnN; omega
  have hnlog : Nlog ≤ n := by dsimp [N] at hnN; omega
  have hntwo : 2 ≤ n := by dsimp [N] at hnN; omega
  let T : ℝ := ((n + 1 : ℕ) : ℝ)
  have hTreal : T = (n : ℝ) + 1 := by simp [T]
  have hTpos : 0 < T := by dsimp [T]; positivity
  have hlogTlarge : 2 * C ≤ Real.log T := hNlog n hnlog
  have hlogTpos : 0 < Real.log T := by linarith
  have hcurrent := hN₀ n hnbase
  rw [hysmooth] at hcurrent
  change |(canonical.a n : ℝ) - T| ≤ C * logRate T at hcurrent
  have hhalf : C * logRate T ≤ T / 2 := by
    unfold logRate
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hlogTpos).mpr
    have hmul := mul_le_mul_of_nonneg_left hlogTlarge hTpos.le
    nlinarith only [hmul]
  have hcurrenthalf := abs_le.mp (hcurrent.trans hhalf)
  have hTlower : e / 2 ≤ T := by linarith [hcurrenthalf.2]
  have hTupper : T ≤ 4 * e := by linarith [hcurrenthalf.1]
  have hnlower : e / 2 ≤ (n : ℝ) := by
    linarith [hcurrenthalf.2]
  have hnupper : (n : ℝ) ≤ 4 * e := by linarith
  have hlogE : 2 * Real.log 4 ≤ Real.log e := by
    have h := Real.log_le_log (Real.exp_pos (2 * Real.log 4)) heexp
    rwa [Real.log_exp] at h
  have hlog24 : Real.log 2 ≤ Real.log 4 :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hlogE2 : 2 * Real.log 2 ≤ Real.log e := by linarith
  have hlogDouble : 2 * Real.log 4 ≤ Real.log (2 * e) :=
    hlogE.trans (Real.log_le_log hepos (by linarith))
  have hdouble : logRate (2 * e) ≤ 4 * logRate e :=
    logRate_le_of_comparable hepos (by linarith) (by linarith) hlogE2
  have hrate : ∀ x : ℝ, e / 2 ≤ x → x ≤ 4 * e →
      logRate x ≤ 16 * logRate e := by
    intro x hxlower hxupper
    have hx := logRate_le_of_quarter_comparable
      (show 0 < 2 * e by linarith) (by linarith : (2 * e) / 4 ≤ x)
      (by linarith : x ≤ 2 * (2 * e)) hlogDouble
    calc
      logRate x ≤ 4 * logRate (2 * e) := hx
      _ ≤ 4 * (4 * logRate e) :=
        mul_le_mul_of_nonneg_left hdouble (by norm_num)
      _ = 16 * logRate e := by ring
  have hrateone : 1 ≤ logRate e := by
    unfold logRate
    apply (le_div_iff₀ (Real.log_pos heone)).mpr
    have h := Real.log_le_sub_one_of_pos hepos
    linarith
  have hprevious := hN₀ (n - 1) hnprevbase
  rw [hdsmooth, show n - 1 + 1 = n by omega] at hprevious
  have hcurrentbound : |(canonical.a n : ℝ) - T| ≤
      C * (16 * logRate e) :=
    hcurrent.trans (mul_le_mul_of_nonneg_left (hrate T hTlower hTupper) hC.le)
  have hpreviousbound : |(canonical.a (n - 1) : ℝ) - (n : ℝ)| ≤
      C * (16 * logRate e) :=
    hprevious.trans
      (mul_le_mul_of_nonneg_left (hrate (n : ℝ) hnlower hnupper) hC.le)
  have hunit : |(n : ℝ) - T| = 1 := by
    have h : (n : ℝ) - T = -1 := by linarith
    rw [h]
    norm_num
  have htriangle := abs_sub_le (canonical.a (n - 1) : ℝ) (n : ℝ)
    (canonical.a n : ℝ)
  have htriangle' := abs_sub_le (n : ℝ) T (canonical.a n : ℝ)
  rw [hunit, abs_sub_comm T (canonical.a n : ℝ)] at htriangle'
  nlinarith only [htriangle, htriangle', hcurrentbound, hpreviousbound, hrateone]

end EKG
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.PartA

open Finset

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private lemma prod_one_sub_mul_one_add_sum_le_one
    {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ 1) :
    (∏ i ∈ S, (1 - x i)) * (1 + ∑ i ∈ S, x i) ≤ 1 := by
  classical
  revert hx
  induction S using Finset.induction_on with
  | empty => intro hx; simp
  | @insert i S hi ih =>
    intro hx
    have hxi := hx i (mem_insert_self i S)
    have hxS : ∀ j ∈ S, 0 ≤ x j ∧ x j ≤ 1 :=
      fun j hj => hx j (mem_insert_of_mem hj)
    have hP : 0 ≤ ∏ j ∈ S, (1 - x j) :=
      prod_nonneg fun j hj => sub_nonneg.mpr (hxS j hj).2
    have hQ : 0 ≤ ∑ j ∈ S, x j :=
      sum_nonneg fun j hj => (hxS j hj).1
    have hPQ := ih hxS
    rw [prod_insert hi, sum_insert hi]
    have herror := mul_nonneg (mul_nonneg hP hxi.1) (add_nonneg hQ hxi.1)
    nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private lemma exists_prime_finset_large_reciprocal_sum (B : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧ B < ∑ p ∈ S, (1 : ℝ) / p := by
  classical
  by_contra h
  push_neg at h
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le (c := B)
  · intro n
    exact Set.indicator_nonneg (fun _ _ => by positivity) n
  · intro F
    simpa only [Finset.sum_filter, Set.indicator_apply, Set.mem_setOf_eq] using
      h (F.filter Nat.Prime) (fun p hp => (mem_filter.mp hp).2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem exists_modulus_totient_density (eta : ℝ) (heta : 0 < eta) :
    ∃ W : ℕ, W ≠ 0 ∧ (W.totient : ℝ) / W < eta := by
  classical
  obtain ⟨S, hS, hsum⟩ := exists_prime_finset_large_reciprocal_sum (1 / eta)
  let W : ℕ := ∏ p ∈ S, p
  have hW : W ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  have hWr : (W : ℝ) ≠ 0 := by exact_mod_cast hW
  have hfac : W.primeFactors = S := Nat.primeFactors_prod hS
  have hphi : (W.totient : ℝ) = (W : ℝ) * ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
    rw [← hfac]
    have h := congrArg (fun q : ℚ => (q : ℝ))
      (Nat.totient_eq_mul_prod_factors W)
    push_cast at h
    exact h
  have hrho : (W.totient : ℝ) / W = ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
    apply (div_eq_iff hWr).mpr
    simpa only [mul_comm] using hphi
  have hx : ∀ p ∈ S, 0 ≤ (1 : ℝ) / p ∧ (1 : ℝ) / p ≤ 1 := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_le
    exact ⟨by positivity, (div_le_one (by positivity)).mpr hp1⟩
  have hprod := prod_one_sub_mul_one_add_sum_le_one S (fun p => (1 : ℝ) / p) hx
  simp only [one_div] at hprod
  rw [← hrho] at hprod
  have hlarge : 1 < (∑ p ∈ S, (1 : ℝ) / p) * eta :=
    (div_lt_iff₀ heta).mp hsum
  have hs0 : 0 ≤ ∑ p ∈ S, (1 : ℝ) / p := sum_nonneg fun p hp => (hx p hp).1
  have hr0 : 0 ≤ (W.totient : ℝ) / W := by positivity
  refine ⟨W, hW, ?_⟩
  by_contra hbad
  have hbad' : eta ≤ (W.totient : ℝ) / W := le_of_not_gt hbad
  have hmul := mul_nonneg (sub_nonneg.mpr hbad') hs0
  simp only [one_div] at hlarge hs0 hmul
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem prime_finset_card_le_modulus_interval
    (W : ℕ) (hW : W ≠ 0) (F : Finset ℕ) (m L : ℕ)
    (hF : ∀ p ∈ F, p.Prime ∧ m ≤ p ∧ p < m + L) :
    F.card ≤ W.totient * (L / W + 1) + W.primeFactors.card := by
  classical
  let A := (Finset.Ico m (m + L)).filter (Nat.Coprime W)
  have hsub : F ⊆ A ∪ W.primeFactors := by
    intro p hp
    obtain ⟨hpp, hlo, hhi⟩ := hF p hp
    by_cases hc : W.Coprime p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo, hhi⟩, hc⟩)
    · apply mem_union_right
      apply hpp.mem_primeFactors _ hW
      apply hpp.dvd_iff_not_coprime.mpr
      simpa only [Nat.coprime_comm] using hc
  calc
    F.card ≤ (A ∪ W.primeFactors).card := card_le_card hsub
    _ ≤ A.card + W.primeFactors.card := card_union_le _ _
    _ ≤ W.totient * (L / W + 1) + W.primeFactors.card :=
      Nat.add_le_add_right (Nat.Ico_filter_coprime_le m L hW) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem prime_capacity_real_windows (eta : ℝ) (heta : 0 < eta) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Finset ℕ) (a z : ℝ), 0 ≤ z →
      (∀ p ∈ F, p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) ≤ a + z) →
      (F.card : ℝ) ≤ eta * z + C := by
  classical
  obtain ⟨W, hW, hdensity⟩ := exists_modulus_totient_density eta heta
  let C : ℝ := eta + (W.totient : ℝ) + (W.primeFactors.card : ℝ)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro F a z hz hF
  by_cases hne : F.Nonempty
  · let m := F.min' hne
    let n := F.max' hne
    have hm : m ∈ F := min'_mem F hne
    have hn : n ∈ F := max'_mem F hne
    have hmn : m ≤ n := min'_le_max' F hne
    let L := n - m + 1
    have hinterval : ∀ p ∈ F, p.Prime ∧ m ≤ p ∧ p < m + L := by
      intro p hp
      refine ⟨(hF p hp).1, min'_le F p hp, ?_⟩
      have hpmax : p ≤ n := le_max' F p hp
      dsimp [L]
      omega
    have hcount := prime_finset_card_le_modulus_interval W hW F m L hinterval
    have hcast : (F.card : ℝ) ≤
        (W.totient : ℝ) * (((L / W : ℕ) : ℝ) + 1) + W.primeFactors.card := by
      exact_mod_cast hcount
    have hdiv : ((L / W : ℕ) : ℝ) ≤ (L : ℝ) / W := Nat.cast_div_le
    have hmul := mul_le_mul_of_nonneg_left hdiv
      (show (0 : ℝ) ≤ W.totient by positivity)
    have hlen : (L : ℝ) ≤ z + 1 := by
      have hreal := (hF n hn).2.2
      have hreal' := (hF m hm).2.1
      dsimp [L]
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hmn]
      linarith
    have hL0 : (0 : ℝ) ≤ L := by positivity
    have hdL := mul_le_mul_of_nonneg_right (le_of_lt hdensity) hL0
    have hlen' := mul_le_mul_of_nonneg_left hlen (le_of_lt heta)
    have hidentity : (W.totient : ℝ) * ((L : ℝ) / W) =
        ((W.totient : ℝ) / W) * L := by ring
    dsimp [C]
    nlinarith
  · have hzero : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst F
    simp only [card_empty, Nat.cast_zero]
    exact add_nonneg (mul_nonneg (le_of_lt heta) hz) (by dsimp [C]; positivity)

end EKG.PartA
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.PartA

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem window_gap_bound :
    ∃ H : ℝ, 0 < H ∧ ∃ X : ℝ,
      ∀ eta : ℝ, 0 < eta → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t i r M : ℕ) (B : ℝ),
        X ≤ (frontier canonical t : ℝ) →
        9 ≤ frontier canonical t →
        frontier canonical t < nonTickTop canonical t →
        2 ≤ i → i ≤ t →
        nonTickTop canonical t = canonical.a i →
        r.Prime → r ∣ canonical.a (i - 1) →
        2 ≤ M → 3 < B → (M : ℝ) < B →
        4 * B * (earlyEvenCount canonical t + 1 : ℕ) ≤
          (nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ) →
        (nonTickTop canonical t : ℝ) ≤ (2 * r * M : ℕ) * B →
        (nonTickTop canonical t : ℝ) < B ^ 3 →
        (nonTickTop canonical t : ℝ) ≤ (frontier canonical t : ℝ) +
          (4 * 793 ^ 2 + 2 * 793 : ℝ) * logRate (frontier canonical t) →
        (nonTickTop canonical t : ℝ) < 2 * (frontier canonical t : ℝ) →
        (nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ) ≤
          8 * H * eta * (M : ℝ) * logRate (frontier canonical t) +
            4 * (r : ℝ) * (M : ℝ) * (C + 1) := by
  classical
  obtain ⟨A, hA, Xloc, hlocal⟩ := partA_adjacent_localization
  let H : ℝ := A + (4 * 793 ^ 2 + 2 * 793 : ℝ)
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨H, hH, max 3 Xloc, ?_⟩
  intro eta heta
  obtain ⟨C, hC, hcapacity⟩ := prime_capacity_real_windows eta heta
  refine ⟨C, hC, ?_⟩
  intro t i r M B heX he hlarge hi hit hval hr hri hM hB hMB
    hscale hstride hcube hspan hv2
  let e : ℝ := frontier canonical t
  let v : ℝ := nonTickTop canonical t
  have he3 : 3 ≤ e := (le_max_left _ _).trans heX
  have heloc : Xloc ≤ e := (le_max_right _ _).trans heX
  have hL : 0 ≤ logRate e := logRate_nonneg (by linarith)
  have hrreal : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hMpos : 0 < M := by omega
  have hd : 0 < 2 * r * M := by have := hr.pos; positivity
  obtain ⟨index, cofactor, hw, hinj⟩ :=
    many_predecessor_injection he hlarge hi hit hval hr hri hM hB hMB
      hscale hstride hcube
  let F : Finset ℕ := (rungs t r M).image cofactor
  have hcard : F.card = (rungs t r M).card :=
    Finset.card_image_of_injOn hinj
  have hmembers : ∀ q ∈ F,
      q.Prime ∧ (e - H * logRate e) / (r : ℝ) ≤ (q : ℝ) ∧
        (q : ℝ) ≤ (e - H * logRate e) / (r : ℝ) +
          2 * H * logRate e / (r : ℝ) := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    have w := hw j hj
    obtain ⟨hylo, hyhi⟩ := progressionIndices_bounds hd hj
    have hyE_nat : frontier canonical t < canonical.a (index j) := by
      rw [w.value_eq]
      have hymid : frontier canonical t + nonTickTop canonical t <
          2 * (2 * r * M * j) := by omega
      omega
    have hyv_nat : canonical.a (index j) < nonTickTop canonical t := by
      rw [w.value_eq]
      exact hyhi
    have hyE : e < (canonical.a (index j) : ℝ) := by
      dsimp [e]
      exact_mod_cast hyE_nat
    have hyv : (canonical.a (index j) : ℝ) < v := by
      dsimp [v]
      exact_mod_cast hyv_nat
    have hloc := hlocal e heloc (index j) hyE
      (by linarith : (canonical.a (index j) : ℝ) ≤ 2 * e)
      w.smooth_value w.smooth_predecessor
    have hlocbounds := abs_le.mp hloc
    have hC1L : 0 ≤ (4 * 793 ^ 2 + 2 * 793 : ℝ) * logRate e :=
      mul_nonneg (by norm_num) hL
    have hdlo : e - H * logRate e ≤ (canonical.a (index j - 1) : ℝ) := by
      dsimp [H]
      nlinarith only [hlocbounds.1, hyE.le, hC1L]
    have hyspan : (canonical.a (index j) : ℝ) ≤
        e + (4 * 793 ^ 2 + 2 * 793 : ℝ) * logRate e :=
      hyv.le.trans hspan
    have hdhi : (canonical.a (index j - 1) : ℝ) ≤ e + H * logRate e := by
      dsimp [H]
      nlinarith only [hlocbounds.2, hyspan]
    have hpred : (canonical.a (index j - 1) : ℝ) =
        (r : ℝ) * (cofactor j : ℝ) := by
      exact_mod_cast w.predecessor_eq
    refine ⟨w.cofactor_prime, ?_, ?_⟩
    · apply (div_le_iff₀ hrreal).mpr
      nlinarith only [hdlo, hpred]
    · have hright : (e - H * logRate e) / (r : ℝ) +
          2 * H * logRate e / (r : ℝ) =
            (e + H * logRate e) / (r : ℝ) := by ring
      rw [hright]
      apply (le_div_iff₀ hrreal).mpr
      nlinarith only [hdhi, hpred]
  have hz : 0 ≤ 2 * H * logRate e / (r : ℝ) := by positivity
  have hcap := hcapacity F ((e - H * logRate e) / (r : ℝ))
    (2 * H * logRate e / (r : ℝ)) hz hmembers
  rw [hcard] at hcap
  have hcount : v - e ≤ 4 * (r : ℝ) * (M : ℝ) *
      (((rungs t r M).card : ℝ) + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (rungs_count (t := t) hr.pos hMpos)
  have hmulpos : 0 ≤ 4 * (r : ℝ) * (M : ℝ) := by positivity
  change v - e ≤ 8 * H * eta * (M : ℝ) * logRate e +
    4 * (r : ℝ) * (M : ℝ) * (C + 1)
  calc
    v - e ≤ 4 * (r : ℝ) * (M : ℝ) * (((rungs t r M).card : ℝ) + 1) := hcount
    _ ≤ 4 * (r : ℝ) * (M : ℝ) *
        (eta * (2 * H * logRate e / (r : ℝ)) + C + 1) :=
      mul_le_mul_of_nonneg_left (by linarith :
        ((rungs t r M).card : ℝ) + 1 ≤
          eta * (2 * H * logRate e / (r : ℝ)) + C + 1) hmulpos
    _ = 8 * H * eta * (M : ℝ) * logRate e +
        4 * (r : ℝ) * (M : ℝ) * (C + 1) := by
      field_simp [ne_of_gt hrreal]
      <;> ring

end EKG.PartA
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.PartA

open Real Filter Asymptotics

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem canonical_upper_excursion :
    ∀ delta : ℝ, 0 < delta → ∃ u0 : ℕ, ∀ u : ℕ, u0 ≤ u →
      max ((nonTickTop canonical u : ℝ) - (frontier canonical u : ℝ)) 0 ≤
        delta * (frontier canonical u : ℝ) / Real.log (frontier canonical u) := by
  obtain ⟨H, hH, X, hwindow⟩ := window_gap_bound
  intro delta hdelta
  obtain ⟨M, hM, hparameters⟩ := eventually_excursion_parameters delta hdelta
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let eta : ℝ := delta / (32 * H * M)
  have heta : 0 < eta := by dsimp [eta]; positivity
  obtain ⟨C, hC, hcapacity⟩ := hwindow eta heta
  let R : ℝ := 8 * M * (C + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hf : Tendsto (fun t => (frontier canonical t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)
  have hsmall : ∀ᶠ e : ℝ in atTop,
      |Real.log e| ≤ (delta / (4 * R)) * Real.sqrt e := by
    have h := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound
      (by positivity : 0 < delta / (4 * R))
    filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with e he he0
    simpa only [Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg e)] using he
  have heventual : ∀ᶠ t : ℕ in atTop,
      max ((nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ)) 0 ≤
        delta * logRate (frontier canonical t) := by
    filter_upwards [hparameters, eventually_nonTickTop_log_span canonical,
      hf.eventually (eventually_ge_atTop X),
      hf.eventually (eventually_gt_atTop (3 : ℝ)), hf.eventually hsmall]
      with t hparams hspan hX he3 hlogsmall
    let e : ℝ := frontier canonical t
    let v : ℝ := nonTickTop canonical t
    let B : ℝ := delta / (4 * 793) * Real.sqrt e
    have he : 0 < e := by dsimp [e]; linarith
    have helog : 0 < Real.log e := Real.log_pos (by dsimp [e]; linarith)
    have hL : 0 < logRate e := div_pos he helog
    have hno : ¬ delta * logRate e ≤ v - e := by
      intro hgap
      have p := hparams hgap
      have hlarge : frontier canonical t < nonTickTop canonical t := by
        have := p.gap_large
        omega
      obtain ⟨i, r, hit, hi, hval, hr, hri, hrsq, hrspan⟩ :=
        controlling_prime p.frontier_large p.gap_large
      have hbound := hcapacity t i r M B hX p.frontier_large hlarge
        hi hit hval hr hri hM p.scale_large p.multiplier_lt p.gap_scale
        (p.stride r hrsq hrspan) p.cube (by linarith [hspan]) p.comparable
      have hrsqreal : (r : ℝ)^2 ≤ v := by dsimp [v]; exact_mod_cast hrsq
      have hs : 0 ≤ Real.sqrt e := Real.sqrt_nonneg e
      have hs2 : (Real.sqrt e)^2 = e := Real.sq_sqrt he.le
      have hr0 : (0 : ℝ) ≤ r := by positivity
      have hrbound : (r : ℝ) ≤ 2 * Real.sqrt e := by
        have hv := p.comparable
        change v < 2*e at hv
        nlinarith
      have herr : 4 * (r : ℝ) * M * (C+1) ≤ R * Real.sqrt e := by
        have hm := mul_le_mul_of_nonneg_right hrbound
          (show (0 : ℝ) ≤ 4 * M * (C+1) by positivity)
        dsimp [R]
        nlinarith only [hm]
      have hfirst : 8 * H * eta * (M : ℝ) * logRate e =
          delta / 4 * logRate e := by
        dsimp [eta]
        field_simp [ne_of_gt hH, ne_of_gt hMpos]
        <;> ring
      have hlog : Real.log e ≤ delta / (4*R) * Real.sqrt e :=
        (le_abs_self _).trans hlogsmall
      have hlog' : Real.log e * (4*R) ≤ delta * Real.sqrt e := by
        apply (le_div_iff₀ (show 0 < 4*R by positivity)).mp
        simpa only [div_mul_eq_mul_div] using hlog
      have hlogmul := mul_le_mul_of_nonneg_right hlog' hs
      have herror : R * Real.sqrt e ≤ delta / 4 * logRate e := by
        change R * Real.sqrt e ≤ delta / 4 * (e / Real.log e)
        rw [← mul_div_assoc]
        apply (le_div_iff₀ helog).mpr
        have hdsq : delta * (Real.sqrt e)^2 = delta * e := by rw [hs2]
        nlinarith only [hlogmul, hdsq]
      change v-e ≤ 8*H*eta*(M:ℝ)*logRate e + 4*(r:ℝ)*M*(C+1) at hbound
      rw [hfirst] at hbound
      have hpositive : 0 < delta * logRate e := mul_pos hdelta hL
      linarith
    exact max_le (le_of_lt (lt_of_not_ge hno)) (by positivity)
  obtain ⟨u0, hu0⟩ := eventually_atTop.mp heventual
  refine ⟨u0, ?_⟩
  intro u hu
  simpa only [logRate, ← mul_div_assoc] using hu0 u hu

end EKG.PartA
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.CanonicalEndpoint

open Filter Asymptotics
open EKG.CanonicalCounting

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem canonical_frontier_real_tendsto :
    Tendsto (fun t : ℕ => (frontier canonical t : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem canonical_H_littleO :
    (fun t : ℕ => (H t : ℝ)) =o[atTop]
      (fun t => logRate (frontier canonical t : ℝ)) := by
  have hbound : (fun t : ℕ => (H t : ℝ)) =O[atTop]
      (fun t => sqrtPrimeCount (frontier canonical t : ℝ) *
        (13 * sqrtPrimeCount (frontier canonical t : ℝ) + 725)) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (8 : ℕ)] with t ht
    have hc := (Nat.cast_le (α := ℝ)).mpr (Clock.holes_card_bound canonical ht)
    push_cast at hc
    have hc' : (H t : ℝ) ≤ sqrtPrimeCount (frontier canonical t : ℝ) *
        (13 * sqrtPrimeCount (frontier canonical t : ℝ) + 725) := by
      simpa only [H, primeCounting_sqrt_nat_eq] using hc
    have hnonneg : 0 ≤ sqrtPrimeCount (frontier canonical t : ℝ) *
        (13 * sqrtPrimeCount (frontier canonical t : ℝ) + 725) := by
      unfold sqrtPrimeCount realPrimeCount
      positivity
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (H t : ℝ) by positivity),
      abs_of_nonneg hnonneg, one_mul] using hc'
  exact hbound.trans_isLittleO
    (holes_majorant_isLittleO_logRate.comp_tendsto canonical_frontier_real_tendsto)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem canonical_K_littleO :
    (fun t : ℕ => (K t : ℝ)) =o[atTop]
      (fun t => logRate (frontier canonical t : ℝ)) := by
  have hbound : (fun t : ℕ => (K t : ℝ)) =O[atTop]
      (fun t => sqrtLogRate (frontier canonical t : ℝ)) := by
    apply IsBigO.of_bound 793
    filter_upwards [eventually_early_count_bound canonical,
      canonical_frontier_real_tendsto.eventually (eventually_gt_atTop (1 : ℝ))]
      with t ht he
    have hle : (K t : ℝ) ≤ ((earlyEvenCount canonical t + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show earlyEvenCount canonical t ≤ earlyEvenCount canonical t + 1
        from Nat.le_add_right _ _)
    have hc := hle.trans ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (K t : ℝ) by positivity),
      abs_of_nonneg (sqrtLogRate_nonneg he)] using hc
  exact hbound.trans_isLittleO
    (sqrtLogRate_isLittleO_logRate.comp_tendsto canonical_frontier_real_tendsto)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem canonical_O_le_upper_excursion (t : ℕ) :
    (O t : ℝ) ≤
      max ((nonTickTop canonical t : ℝ) - (frontier canonical t : ℝ)) 0 := by
  classical
  have hcard : O t ≤ nonTickTop canonical t - frontier canonical t := by
    apply Clock.nonTickOddAbove_card_le_span canonical t spanTickValue
      (nonTickTop canonical t)
    intro m hm
    obtain ⟨hodd, hnot⟩ := Finset.mem_filter.mp hm
    have hused := (Finset.mem_filter.mp hodd).1
    obtain ⟨i, hi, hv⟩ := (Clock.mem_usedValues canonical t m).mp hused
    have hnt : ¬ spanTickValue (canonical.a i) := by rwa [hv]
    have htop := nonTick_le_top canonical (by omega : i ≤ t) hnt
    rwa [hv] at htop
  have hcast := (Nat.cast_le (α := ℝ)).mpr hcard
  exact hcast.trans (nat_sub_cast_le_of_difference_bound
    (le_max_right _ _) (le_max_left _ _))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem canonical_O_littleO :
    (fun t : ℕ => (O t : ℝ)) =o[atTop]
      (fun t => logRate (frontier canonical t : ℝ)) := by
  apply IsLittleO.of_bound
  intro δ hδ
  obtain ⟨u0, hu0⟩ := PartA.canonical_upper_excursion δ hδ
  filter_upwards [eventually_ge_atTop u0,
    canonical_frontier_real_tendsto.eventually (eventually_gt_atTop (1 : ℝ))]
    with t ht he
  have hc : (O t : ℝ) ≤ δ * logRate (frontier canonical t : ℝ) := by
    apply (canonical_O_le_upper_excursion t).trans
    simpa only [logRate, mul_div_assoc] using hu0 t ht
  simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (O t : ℝ) by positivity),
    abs_of_nonneg (logRate_nonneg he)] using hc

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem canonical_correction_littleO :
    (fun t : ℕ => (correction t : ℝ)) =o[atTop]
      (fun t => logRate (frontier canonical t : ℝ)) := by
  have hbound : (fun t : ℕ => (correction t : ℝ)) =O[atTop]
      (fun t => sqrtLogRate (frontier canonical t : ℝ)) := by
    apply IsBigO.of_bound 5
    filter_upwards [eventually_ge_atTop (8 : ℕ),
      canonical_frontier_real_tendsto.eventually eventually_one_le_sqrtLogRate]
      with t ht hr
    have hc : (correction t : ℝ) ≤ 5 := by
      exact_mod_cast (correction_bounds t ht).2
    have hc' : (correction t : ℝ) ≤ 5 * sqrtLogRate (frontier canonical t : ℝ) := by
      linarith
    have hnonneg : 0 ≤ sqrtLogRate (frontier canonical t : ℝ) := by linarith
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (correction t : ℝ) by positivity),
      abs_of_nonneg hnonneg] using hc'
  exact hbound.trans_isLittleO
    (sqrtLogRate_isLittleO_logRate.comp_tendsto canonical_frontier_real_tendsto)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem canonical_counting_remainder_littleO :
    (fun t : ℕ => (H t : ℝ) - (K t : ℝ) - (O t : ℝ) + (correction t : ℝ))
      =o[atTop] (fun t => logRate (frontier canonical t : ℝ)) :=
  ((canonical_H_littleO.sub canonical_K_littleO).sub canonical_O_littleO).add
    canonical_correction_littleO

end EKG.CanonicalEndpoint
end

section
open EKG EKG.CanonicalCounting

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem ekg_exact_counting :
    ∀ u : ℕ, 8 ≤ u →
      (Clock.missingPrimes canonical u).card = (P1 u).card + theta1 u ∧
      (Clock.tickAbove canonical u spanTickValue).card + theta2 u = (P2 u).card ∧
      (P1 u).card + Nat.primeCounting (e u / 2) =
        Nat.primeCounting (e u) + halfPrimeIndicator u ∧
      (P2 u).card + Nat.primeCounting (e u / 3) + halfPrimeIndicator u =
        Nat.primeCounting (e u / 2) ∧
      theta u ≤ 2 ∧ 1 ≤ correction u ∧ correction u ≤ 5 ∧
      (e u : ℤ) - ((u + 1 : ℕ) : ℤ) =
        (Nat.primeCounting (e u) : ℤ) -
          2 * (Nat.primeCounting (e u / 2) : ℤ) +
          (Nat.primeCounting (e u / 3) : ℤ) +
          (H u : ℤ) - (K u : ℤ) - (O u : ℤ) + (correction u : ℤ) := by
  intro u hu
  exact ⟨missingPrimes_card u hu, tickAbove_card_add_theta2 u hu,
    P1_card_primeCounting hu, P2_card_primeCounting hu, theta_le_two u hu,
    (correction_bounds u hu).1, (correction_bounds u hu).2,
    exact_integer_clock u hu⟩
end

section
open Filter Real

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith
end

section
open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1

structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
abbrev W21 := W1 2 ℂ

section lemmas

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def funscale {E : Type*} (g : ℝ → E) (R x : ℝ) : E := g (R⁻¹ • x)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma tendsto_funscale {f : ℝ → E} (hf : ContinuousAt f 0) (x : ℝ) :
    Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
  hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)

end lemmas

namespace CS

lemma eq_toFun {u v : CS n E} (h : u.toFun = v.toFun) : u = v := by
  cases u
  cases v
  simp_all

variable {f : CS n E} {R x v : ℝ}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
instance : Neg (CS n E) where neg := neg

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
@[simp] lemma neg_apply {x : ℝ} : (-f) x = - (f x) := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
@[simp] lemma smul_apply : (R • f) x = R • f x := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma continuous (f : CS n E) : Continuous f := f.h1.continuous

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := _root_.deriv f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma deriv_apply {f : CS (n + 1) E} {x : ℝ} : f.deriv x = _root_.deriv f x := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  apply eq_toFun; funext x ; exact (f.hasDerivAt x |>.const_smul R).deriv

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  apply eq_toFun; funext v ; by_cases hR : R = 0
  · simp [hR, scale, deriv]
  · simp only [scale, hR, ↓reduceDIte, smul_apply]
    exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
      (by simpa using! (hasDerivAt_id v).const_smul R⁻¹)).deriv

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma deriv_scale' {f : CS (n + 1) E} :
    (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
  rw [deriv_scale, smul_apply]
  by_cases hR : R = 0 <;> simp [hR, scale, funscale]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma hasDerivAt_scale (f : CS (n + 1) E) (R x : ℝ) :
    HasDerivAt (f.scale R) (R⁻¹ • _root_.deriv f (R⁻¹ • x)) x := by
  convert hasDerivAt (f.scale R) x ; rw [deriv_scale'] ; rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma tendsto_scale (f : CS n E) (x : ℝ) : Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
  apply (tendsto_funscale f.continuous.continuousAt x).congr'
  filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale, hR]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma bounded : ∃ C, ∀ v, ‖f v‖ ≤ C := by
  obtain ⟨x, hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_, hx⟩

end CS

namespace trunc

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma nonneg (g : trunc) (x : ℝ) : 0 ≤ g x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma le_one (g : trunc) (x : ℝ) : g x ≤ 1 :=
  (g.h4 x).trans <| Set.indicator_le_self' (by simp) x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma zero (g : trunc) : g =ᶠ[𝓝 0] 1 := by
  have : Set.Icc (-1) 1 ∈ 𝓝 (0 : ℝ) := by apply Icc_mem_nhds <;> linarith
  exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
@[simp] lemma zero_at {g : trunc} : g 0 = 1 := g.zero.eq_of_nhds

end trunc

namespace W1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
instance : Sub (W1 n E) where sub := sub

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih => simpa [iteratedDeriv_succ'] using! ih (f := SchwartzMap.derivCLM ℝ ℂ f)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz

end W1

namespace W21

variable {f : W21}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
  add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
instance : Coe (CS 2 ℂ) W21 where coe := ofCS2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma hf (f : W21) : Integrable f := f.integrable zero_le_two

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma hf' (f : W21) : Integrable (deriv f) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma hf'' (f : W21) : Integrable (deriv (deriv f))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl

end W21

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem W21_approximation (f : W21) (g : trunc) :
    Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by

  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g : CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1 - g.scale R v
  let h' R := - (g.scale R).deriv
  let h'' R := - (g.scale R).deriv.deriv

  have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
    continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
  have ch' {R} : Continuous (fun v => (h' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have ch'' {R} : Continuous (fun v => (h'' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have dh R v : HasDerivAt (h R) (h' R v) v := by
    convert! CS.hasDerivAt_scale (g : CS 2 ℝ) R v |>.const_sub 1 using 1
    simp [h', CS.deriv_scale', show g.deriv.toFun = deriv g.toFun from rfl]
  have dh' R v : HasDerivAt (h' R) (h'' R v) v := ((g.scale R).deriv.hasDerivAt v).neg
  have hh1 R v : |h R v| ≤ 1 := by
    by_cases hR : R = 0 <;>
      simp only [CS.scale, funscale, smul_eq_mul, hR, ↓reduceDIte, Pi.zero_apply, sub_zero,
        abs_one, le_refl, h]
    rw [abs_le] ; constructor <;>
    linarith [g.le_one (R⁻¹ * v), g.nonneg (R⁻¹ * v)]
  have vR v : Tendsto (fun R : ℝ => v * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul v

  convert_to Tendsto (fun R => W21.norm (fun v => h R v * f v)) atTop (𝓝 0)
  · ext R ; change W21.norm _ = _ ; congr ; ext v ; simp [h, sub_mul] ; rfl
  rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)

  · let F R v := ‖h R v * f v‖
    have eh v : ∀ᶠ R in atTop, h R v = 0 := by
      filter_upwards [(vR v).eventually g.zero, eventually_ne_atTop 0] with R hR hR'
      simp [h, hR, CS.scale, hR', funscale, mul_comm R⁻¹]
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F, hR]
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4

  · let F R v := ‖h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v‖
    convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
    · have this R v :
        deriv (deriv (fun v => h R v * f v)) v =
          h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v := by
        have df v : HasDerivAt f (f' v) v := f.hasDerivAt v
        have df' v : HasDerivAt f' (f'' v) v := f'.hasDerivAt v
        have l3 v : HasDerivAt (fun v => h R v * f v) (h' R v * f v + h R v * f' v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5 : HasDerivAt (fun v => h' R v * f v) (h'' R v * f v + h' R v * f' v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7 : HasDerivAt (fun v => h R v * f' v) (h' R v * f' v + h R v * f'' v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1 : deriv (fun v => h R v * f v) = fun v => h' R v * f v + h R v * f' v :=
          funext (fun v => (l3 v).deriv)
        rw [d1] ; convert! (l5.add l7).deriv using 1 ; ring
      simp_rw [this, F]

    obtain ⟨c1, mg'⟩ := g'.bounded
    obtain ⟨c2, mg''⟩ := g''.bounded
    let bound v := c2 * ‖f v‖ + 2 * c1 * ‖f' v‖ + ‖f'' v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
      have hc1 : ∀ᶠ R in atTop, ∀ v, |h' R v| ≤ c1 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have hR' : R ≠ 0 := by linarith
        have : 0 ≤ R := by linarith
        simp only [CS.deriv_scale, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg, abs_mul,
          abs_inv, abs_eq_self.mpr this, ge_iff_le, h']
        simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul]
        convert_to _ ≤ c1 * 1
        · simp
        · rw [mul_comm]
          apply mul_le_mul (mg' _)
            (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
          exact (abs_nonneg _).trans (mg' 0)
      have hc2 : ∀ᶠ R in atTop, ∀ v, |h'' R v| ≤ c2 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have e1 : 0 ≤ R := by linarith
        have e2 : R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
        have e3 : R ≠ 0 := by linarith
        simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg,
          abs_mul, abs_inv, abs_eq_self.mpr e1, ge_iff_le, h'']
        convert_to _ ≤ 1 * (1 * c2)
        · simp
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        simp only [CS.scale, e3, ↓reduceDIte, funscale, smul_eq_mul] ; apply mg''
      filter_upwards [hc1, hc2] with R hc1 hc2
      apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
      simp only [F, bound, norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Complex.norm_mul,
        Complex.norm_ofNat, norm_real, norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3 : Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have evg' : g' =ᶠ[𝓝 0] 0 := by convert! ← g.zero.deriv ; exact deriv_const' _
      have evg'' : g'' =ᶠ[𝓝 0] 0 := by convert! ← evg'.deriv ; exact deriv_const' _
      refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
      · have eh'' v : ∀ᶠ R in atTop, h'' R v = 0 := by
          filter_upwards [(vR v).eventually evg'', eventually_ne_atTop 0] with R hR hR'
          simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul,
            neg_eq_zero, mul_eq_zero, inv_eq_zero, hR', false_or, h'']
          simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul, mul_comm R⁻¹]
          exact hR
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh'' v] with R hR ; simp [hR]
      · have eh' v : ∀ᶠ R in atTop, h' R v = 0 := by
          filter_upwards [(vR v).eventually evg'] with R hR
          simp [g'] at hR
          simp [h', CS.deriv_scale', mul_comm R⁻¹, hR]
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh' v] with R hR ; simp [hR]
      · simpa [h] using! ((g.tendsto_scale v).const_sub 1).ofReal.mul tendsto_const_nhds
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4
end

section
open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

section lemmas

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
@[simp] theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 :=
  NNReal.coe_eq_one.mp (by exact Circle.norm_coe z)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
@[simp] theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def e (u : ℝ) : ℝ →ᵇ ℂ where
  toFun v := 𝐞 (-v * u)
  map_bounded' :=
    ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by simp [Circle.norm_coe, one_add_one_eq_two])⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
@[simp] lemma e_apply (u : ℝ) (v : ℝ) : e u v = 𝐞 (-v * u) := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem hasDerivAt_e {u x : ℝ} : HasDerivAt (e u) (-2 * π * u * I * e u x) x := by
  have l2 : HasDerivAt (fun v => -v * u) (-u) x := by
    simpa only [neg_mul_comm] using hasDerivAt_mul_const (-u)
  convert! (hasDerivAt_fourierChar (-x * u)).scomp x l2 using 1
  change _ = ((-u : ℝ) : ℂ) * _
  simp ; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma fourierIntegral_deriv_aux2 (e : ℝ →ᵇ ℂ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (⇑e * f) :=
  hf.bdd_mul e.continuous.aestronglyMeasurable (ae_of_all _ e.norm_coe_le_norm)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
@[simp] lemma F_neg {f : ℝ → ℂ} {u : ℝ} : 𝓕 (fun x => -f x) u = - 𝓕 f u := by
  simp [fourier_eq, integral_neg]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
@[simp] lemma F_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x := by
  have : Continuous fun p : ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
  have := fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
@[simp] lemma F_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x := by
  simpa [sub_eq_add_neg, Pi.neg_def] using F_add hf hg.neg x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
@[simp] lemma F_mul {f : ℝ → ℂ} {c : ℂ} {u : ℝ} :
    𝓕 (fun x => c * f x) u = c * 𝓕 f u := by
  exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u

end lemmas

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem fourierIntegral_self_add_deriv_deriv (f : W21) (u : ℝ) :
    (1 + u ^ 2) * 𝓕 (f : ℝ → ℂ) u =
      𝓕 (fun u : ℝ => (f u - (1 / (4 * π ^ 2)) * deriv^[2] f u : ℂ)) u := by
  have l1 : Integrable (fun x => (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f) x) := by
    apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
  have l4 : Differentiable ℝ f := f.differentiable
  have l5 : Differentiable ℝ (deriv f) := f.deriv.differentiable
  simp [f.hf, l1, add_mul, Real.fourier_deriv f.hf' l5 f.hf'', Real.fourier_deriv f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
@[simp] lemma deriv_ofReal : deriv ofReal = fun _ => 1 := by
  ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma tendsto_intervalIntegral_zero_of_uniform_norm_bound
    {f : ℝ → ℝ → ℂ} {lo hi : ℝ} {B : ℝ → ℝ}
    (hB : Filter.Tendsto (fun T : ℝ => B T * |hi - lo|) Filter.atTop (nhds 0))
    (hf : ∀ᶠ T in Filter.atTop, ∀ x ∈ Set.uIoc lo hi, ‖f T x‖ ≤ B T) :
    Filter.Tendsto (fun T : ℝ => ∫ x in lo..hi, f T x) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ hB
  filter_upwards [hf] with T hT
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => hT x hx)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma tendsto_const_mul_log_add_two_div_add_two_atTop (K : ℝ) :
    Filter.Tendsto (fun T : ℝ => K * (Real.log (T + 2) / (T + 2)))
      Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num : (1 : ℝ) ≠ 0))
  have hshift : Filter.Tendsto (fun T : ℝ => Real.log (T + 2) / (T + 2))
      Filter.atTop (nhds 0) := by
    have := h0.comp (tendsto_atTop_add_const_right Filter.atTop 2 tendsto_id)
    simpa [Function.comp_def] using this
  simpa using hshift.const_mul K

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma norm_fourier_le_integral_deriv_div
    (g : ℝ → ℂ) (hg : Integrable g) (hdiff : Differentiable ℝ g)
    (hg' : Integrable (deriv g)) {w : ℝ} (hw : w ≠ 0) :
    ‖𝓕 g w‖ ≤ (∫ x, ‖deriv g x‖ ∂volume) / ((2 * Real.pi) * |w|) := by
  have hmul :
      𝓕 (deriv g) w = (2 * Real.pi * Complex.I * (w : ℂ)) * 𝓕 g w := by
    have h := congrFun (Real.fourier_deriv hg hdiff hg') w
    simpa [smul_eq_mul, mul_assoc] using h
  have h_fourier :
      ‖𝓕 (deriv g) w‖ ≤ ∫ x, ‖deriv g x‖ ∂volume := by
    exact VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume (innerₗ ℝ)
      (deriv g) w
  have hleft :
      ((2 * Real.pi) * |w|) * ‖𝓕 g w‖ =
        ‖(2 * Real.pi * Complex.I * (w : ℂ)) * 𝓕 g w‖ := by
    have htwopi : ‖(2 * ↑Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [norm_mul, Complex.norm_two, Complex.norm_of_nonneg Real.pi_pos.le]
    have hwc : ‖(w : ℂ)‖ = |w| := by rw [norm_real, Real.norm_eq_abs]
    rw [norm_mul, norm_mul, norm_mul, htwopi, norm_I, hwc]
    ring
  have hmain : ((2 * Real.pi) * |w|) * ‖𝓕 g w‖ ≤ ∫ x, ‖deriv g x‖ ∂volume := by
    rw [hleft, ← hmul]
    exact h_fourier
  have hpos : 0 < (2 * Real.pi) * |w| := by
    positivity
  exact (le_div_iff₀ hpos).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmain)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma norm_oscillatory_integral_le_integral_deriv_div
    (g : ℝ → ℂ) (hg : Integrable g) (hdiff : Differentiable ℝ g)
    (hg' : Integrable (deriv g)) {T : ℝ} (hT : 0 < T) :
    ‖∫ y, g y * exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume‖ ≤
      (∫ x, ‖deriv g x‖ ∂volume) / T := by
  have hw : -T / (2 * Real.pi) ≠ 0 := by
    exact div_ne_zero (neg_ne_zero.mpr hT.ne') (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hfourier := norm_fourier_le_integral_deriv_div g hg hdiff hg' hw
  have heq :
      (∫ y, g y * exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume) =
        𝓕 g (-T / (2 * Real.pi)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with y
    rw [smul_eq_mul]
    rw [mul_comm (g y)]
    congr 1
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [heq]
  refine hfourier.trans_eq ?_
  congr 1
  have hden : (2 * Real.pi) * |-T / (2 * Real.pi)| = T := by
    have htwopi_pos : 0 < 2 * Real.pi := by positivity
    have hneg : -T / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hT) htwopi_pos
    rw [abs_of_neg hneg]
    field_simp [Real.pi_ne_zero]
  rw [hden]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma norm_oscillatory_integral_le_integral_deriv_div_abs
    (g : ℝ → ℂ) (hg : Integrable g) (hdiff : Differentiable ℝ g)
    (hg' : Integrable (deriv g)) {T : ℝ} (hT : T ≠ 0) :
    ‖∫ y, g y * exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume‖ ≤
      (∫ x, ‖deriv g x‖ ∂volume) / |T| := by
  have hw : -T / (2 * Real.pi) ≠ 0 := by
    exact div_ne_zero (neg_ne_zero.mpr hT) (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hfourier := norm_fourier_le_integral_deriv_div g hg hdiff hg' hw
  have heq :
      (∫ y, g y * exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume) =
        𝓕 g (-T / (2 * Real.pi)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with y
    rw [smul_eq_mul]
    rw [mul_comm (g y)]
    congr 1
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [heq]
  refine hfourier.trans_eq ?_
  congr 1
  have hden : (2 * Real.pi) * |-T / (2 * Real.pi)| = |T| := by
    have htwopi_pos : 0 < 2 * Real.pi := by positivity
    rw [abs_div, abs_neg, abs_of_pos htwopi_pos]
    field_simp [Real.pi_ne_zero]
  rw [hden]
end

section
open ArithmeticFunction hiding log
open Nat hiding log
open Finset Topology
open BigOperators Filter Real Classical Asymptotics
open MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.Omega Chebyshev

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable abbrev nth_prime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime n

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable abbrev nth_prime' (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n - 1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable abbrev Psi (x : ℝ) : ℝ := ψ x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def M (x : ℝ) : ℝ :=
  ∑ n ∈ Iic ⌊x⌋₊, (μ n : ℝ)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable abbrev nth_prime_gap (n : ℕ) : ℕ :=
  nth_prime (n + 1) - nth_prime n

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def prime_gap_record (p g : ℕ) : Prop :=
  ∃ n, nth_prime n = p ∧ nth_prime_gap n = g ∧
    ∀ k, nth_prime k < p → nth_prime_gap k < g

open Classical in

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def first_gap (g : ℕ) : ℕ :=
  if h : ∃ n, nth_prime_gap n = g then
    nth_prime (Nat.find h)
  else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def first_gap_record (g P : ℕ) : Prop :=
  first_gap g = P ∧
    ∀ g' ∈ Finset.Ico 1 g,
      Even g' ∨ g' = 1 → first_gap g' ∈ Set.Ico 1 P

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def HasPrimeInInterval (x h : ℝ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ x < p ∧ p ≤ x + h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def HasPrimeInInterval.log_thm (X₀ : ℝ) (k : ℝ) :=
  ∀ x ≥ X₀, HasPrimeInInterval x (x / (log x) ^ k)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def pi (x : ℝ) : ℝ :=
  Nat.primeCounting ⌊x⌋₊

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def pi_star (x : ℝ) : ℝ :=
  ∑' (k : ℕ), pi (x ^ (1 / (k + 1 : ℝ))) / (k + 1 : ℝ)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def li (x : ℝ) : ℝ :=
  lim ((𝓝[>] (0 : ℝ)).map (fun ε ↦
    ∫ t in Set.diff (Set.Ioc 0 x) (Set.Ioo (1 - ε) (1 + ε)),
      1 / log t))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def Li (x : ℝ) : ℝ := ∫ t in 2..x, 1 / log t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def Eψ (x : ℝ) : ℝ := |ψ x - x| / x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def admissible_bound (A B C R : ℝ) (x : ℝ) :=
  A * (log x / R) ^ B * exp (-C * (log x / R) ^ ((1 : ℝ) / (2 : ℝ)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def Eψ.classicalBound (A B C R x₀ : ℝ) : Prop :=
  ∀ x ≥ x₀, Eψ x ≤ admissible_bound A B C R x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def Eψ.bound (ε x₀ : ℝ) : Prop := ∀ x ≥ x₀, Eψ x ≤ ε

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def Eψ.numericalBound (x₀ : ℝ) (ε : ℝ → ℝ) : Prop :=
  Eψ.bound (ε x₀) x₀

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def Eπ (x : ℝ) : ℝ :=
  |pi x - Li x| / (x / log x)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def Eπ_star (x : ℝ) : ℝ :=
  |pi_star x - Li x| / (x / log x)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def Eθ (x : ℝ) : ℝ := |θ x - x| / x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def Eθ.classicalBound (A B C R x₀ : ℝ) : Prop :=
  ∀ x ≥ x₀, Eθ x ≤ admissible_bound A B C R x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def Eθ.numericalBound (x₀ : ℝ) (ε : ℝ → ℝ) : Prop :=
  ∀ x ≥ x₀, Eθ x ≤ ε x₀

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def Eπ.classicalBound (A B C R x₀ : ℝ) : Prop :=
  ∀ x ≥ x₀, Eπ x ≤ admissible_bound A B C R x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def Eπ.bound (ε x₀ : ℝ) : Prop := ∀ x ≥ x₀, Eπ x ≤ ε

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def Eπ.numericalBound (x₀ : ℝ) (ε : ℝ → ℝ) : Prop :=
  Eπ.bound (ε x₀) x₀

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def Eπ.vinogradovBound (A B C x₀ : ℝ) : Prop :=
  ∀ x ≥ x₀, Eπ x ≤
    A * (log x) ^ B * exp (-C * (log x) ^ ((3 : ℝ) / 5) / (log (log x)) ^ ((1 : ℝ) / 5))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def Eπ_star.classicalBound (A B C R x₀ : ℝ) : Prop :=
  ∀ x ≥ x₀, Eπ_star x ≤ admissible_bound A B C R x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def Eπ_star.bound (ε x₀ : ℝ) : Prop :=
  ∀ x ≥ x₀, Eπ_star x ≤ ε

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def Eπ_star.numericalBound (x₀ : ℝ) (ε : ℝ → ℝ) : Prop :=
  Eπ_star.bound (ε x₀) x₀

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def Eπ_star.vinogradovBound (A B C x₀ : ℝ) : Prop :=
  ∀ x ≥ x₀, Eπ_star x ≤
    A * (log x) ^ B * exp (-C * (log x) ^ ((3 : ℝ) / 5) / (log (log x)) ^ ((1 : ℝ) / 5))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma admissible_bound.mono
    (A B C R : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hR : 0 < R) :
    AntitoneOn (admissible_bound A B C R)
      (Set.Ici (exp (R * (2 * B / C) ^ 2))) := by
  intro a ha b _ hab
  simp only [admissible_bound, mul_assoc]
  have hua : (2 * B / C) ^ 2 ≤ log a / R := by
    rw [le_div_iff₀ hR, mul_comm ((2 * B / C) ^ 2), ← log_exp (R * (2 * B / C) ^ 2)]
    exact log_le_log (exp_pos _) (Set.mem_Ici.mp ha)
  have huab : log a / R ≤ log b / R :=
    div_le_div_of_nonneg_right
      (log_le_log ((exp_pos _).trans_le (Set.mem_Ici.mp ha)) hab) hR.le
  have hua₀ : 0 < log a / R :=
    lt_of_lt_of_le (by positivity) hua
  apply mul_le_mul_of_nonneg_left _ hA.le
  rw [rpow_def_of_pos (hua₀.trans_le huab), rpow_def_of_pos hua₀,
    ← exp_add, ← exp_add, exp_le_exp]
  let sa := (log a / R) ^ ((1 : ℝ) / 2)
  let sb := (log b / R) ^ ((1 : ℝ) / 2)
  rw [show log (log b / R) = 2 * log sb from by
      grind [log_rpow (hua₀.trans_le huab) ((1 : ℝ) / 2)],
    show log (log a / R) = 2 * log sa from by
      grind [log_rpow hua₀ ((1 : ℝ) / 2)]]
  have hsab : sa ≤ sb :=
    rpow_le_rpow (le_trans (by positivity) hua) huab (by positivity)
  have : 2 * B / C ≤ sa := by
    rw [show (2 * B / C : ℝ) = ((2 * B / C) ^ 2) ^ ((1 : ℝ) / 2) from by
      rw [← rpow_natCast _ 2, ← rpow_mul (by positivity)]
      norm_num [rpow_one]]
    exact rpow_le_rpow (by positivity) hua (by positivity)
  suffices h : AntitoneOn (fun t ↦ 2 * B * log t - C * t) (Set.Ici (2 * B / C)) by
    grind [h (Set.mem_Ici.mpr this) (Set.mem_Ici.mpr (this.trans hsab)) hsab]
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · exact ((continuousOn_const.mul (continuousOn_log.mono fun t ht ↦
        ne_of_gt ((div_pos (by positivity) hC).trans_le ht))).sub
      (continuousOn_const.mul continuousOn_id))
  · intro t ht
    rw [interior_Ici] at ht
    exact (((hasDerivAt_log ((div_pos (by positivity) hC).trans ht).ne').const_mul _).sub
      ((hasDerivAt_id t).const_mul C)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have hdt : HasDerivAt (fun t ↦ 2 * B * log t - C * t) (2 * B * t⁻¹ - C * 1) t :=
      ((hasDerivAt_log ((div_pos (by positivity) hC).trans ht).ne').const_mul _).sub
        ((hasDerivAt_id t).const_mul C)
    rw [hdt.deriv, mul_one, sub_nonpos, ← div_eq_mul_inv,
      div_le_iff₀ ((div_pos (by positivity) hC).trans ht)]
    linarith [(div_lt_iff₀ hC).mp ht, mul_comm C t]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma Eψ.classicalBound.to_numericalBound
    (A B C R x₀ x₁ : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hR : 0 < R)
    (hEψ : Eψ.classicalBound A B C R x₀)
    (hx₁ : x₁ ≥ max x₀ (Real.exp (R * (2 * B / C) ^ 2))) :
    Eψ.numericalBound x₁ (fun x ↦ admissible_bound A B C R x) :=
  fun x hx ↦
    le_trans (hEψ x (le_trans (le_max_left ..) (le_trans hx₁ hx)))
      (admissible_bound.mono A B C R hA hB hC hR
        (Set.mem_Ici.mpr (le_trans (le_max_right ..) hx₁))
        (Set.mem_Ici.mpr (le_trans (le_max_right ..) (le_trans hx₁ hx))) hx)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma Eθ.classicalBound.to_numericalBound
    (A B C R x₀ x₁ : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hR : 0 < R)
    (hEθ : Eθ.classicalBound A B C R x₀)
    (hx₁ : x₁ ≥ max x₀ (Real.exp (R * (2 * B / C) ^ 2))) :
    Eθ.numericalBound x₁ (fun x ↦ admissible_bound A B C R x) :=
  fun x hx ↦
    le_trans (hEθ x (le_trans (le_max_left ..) (le_trans hx₁ hx)))
      (admissible_bound.mono A B C R hA hB hC hR
        (Set.mem_Ici.mpr (le_trans (le_max_right ..) hx₁))
        (Set.mem_Ici.mpr (le_trans (le_max_right ..) (le_trans hx₁ hx))) hx)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma Eπ.classicalBound.to_numericalBound
    (A B C R x₀ x₁ : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hR : 0 < R)
    (hEπ : Eπ.classicalBound A B C R x₀)
    (hx₁ : x₁ ≥ max x₀ (Real.exp (R * (2 * B / C) ^ 2))) :
    Eπ.numericalBound x₁ (fun x ↦ admissible_bound A B C R x) :=
  fun x hx ↦
    le_trans (hEπ x (le_trans (le_max_left ..) (le_trans hx₁ hx)))
      (admissible_bound.mono A B C R hA hB hC hR
        (Set.mem_Ici.mpr (le_trans (le_max_right ..) hx₁))
        (Set.mem_Ici.mpr (le_trans (le_max_right ..) (le_trans hx₁ hx))) hx)
end

section
open Filter Topology

namespace Asymptotics

variable {α : Type*} {β : Type*} {E : Type*} {F : Type*} {G : Type*} {E' : Type*}
  {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {G'' : Type*} {R : Type*}
  {R' : Type*} {𝕜 : Type*} {𝕜' : Type*}

variable [Norm E] [Norm F] [Norm G]

variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G']
  [NormedAddCommGroup E''] [NormedAddCommGroup F''] [NormedAddCommGroup G''] [SeminormedRing R]
  [SeminormedRing R']

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem isLittleO_const_id_cocompact [ProperSpace F'']
    (c : E'') : (fun _x : F'' => c) =o[cocompact F''] id :=
  isLittleO_const_left.2 <| Or.inr tendsto_norm_cocompact_atTop

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem isLittleO_const_id_atTop2 [LinearOrder F''] [NoMaxOrder F''] [ClosedIciTopology F'']
    [ProperSpace F''] (c : E'') : (fun _x : F'' => c) =o[atTop] id :=
 (isLittleO_const_id_cocompact c).mono atTop_le_cocompact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem isLittleO_const_id_atBot2 [LinearOrder F''] [NoMinOrder F''] [ClosedIicTopology F'']
    [ProperSpace F''] (c : E'') : (fun _x : F'' => c) =o[atBot] id :=
  (isLittleO_const_id_cocompact c).mono atBot_le_cocompact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem _root_.Filter.Eventually.natCast {f : ℝ → Prop} (hf : ∀ᶠ x in atTop, f x) :
    ∀ᶠ n : ℕ in atTop, f n :=
  tendsto_natCast_atTop_atTop.eventually hf

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem IsBigO.natCast {f g : ℝ → E} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

end Asymptotics
end

section
namespace Function

variable {α : Type*} [Zero α]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function
end

section

open MeasureTheory Set Real
open scoped ContDiff

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma SmoothExistence :
    ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
    ν.support ⊆ Icc (1 / 2) 2 ∧ ∫ x in Ici 0, ν x / x = 1 := by
  suffices h : ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
      ν.support ⊆ Set.Icc (1 / 2) 2 ∧ 0 < ∫ x in Set.Ici 0, ν x / x by
    obtain ⟨ν, hν, hνnonneg, hνsupp, hνpos⟩ := h
    let c := (∫ x in Ici 0, ν x / x)
    use fun y ↦ ν y / c
    refine ⟨hν.div_const c, fun y ↦ div_nonneg (hνnonneg y) (le_of_lt hνpos), ?_, ?_⟩
    · rw [Function.support_div, Function.support_const (ne_of_lt hνpos).symm, inter_univ]
      convert hνsupp
    · simp only [div_right_comm _ c _, integral_div c, div_self <| ne_of_gt hνpos, c]
  have := smooth_urysohn_support_Ioo (a := 1 / 2) (b := 1) (c := 3 / 2) (d := 2)
    (by linarith) (by linarith)
  obtain ⟨ν, hνContDiff, _, hν0, hν1, hνSupport⟩ := this
  use ν, hνContDiff
  unfold indicator at hν0 hν1
  simp only [mem_Icc, Pi.one_apply, Pi.le_def, mem_Ioo] at hν0 hν1
  simp only [hνSupport, subset_def, mem_Ioo, mem_Icc, and_imp]
  split_ands
  · exact fun x ↦ le_trans (by simp [apply_ite]) (hν0 x)
  · exact fun y hy hy' ↦ ⟨by linarith, by linarith⟩
  · rw [integral_pos_iff_support_of_nonneg]
    · simp only [Function.support_div, measurableSet_Ici, Measure.restrict_apply',
        hνSupport, Function.support_id']
      have : (Ioo (1 / 2 : ℝ) 2 ∩ {0}ᶜ ∩ Ici 0) = Ioo (1 / 2) 2 := by
        ext x
        simp only [one_div, mem_inter_iff, mem_Ioo, mem_compl_iff, mem_singleton_iff, mem_Ici]
        bound
      simp only [this, volume_Ioo, ENNReal.ofReal_pos, sub_pos, gt_iff_lt]
      linarith
    · simp_rw [Pi.le_def, Pi.zero_apply]
      intro y
      by_cases h : y ∈ Function.support ν
      · apply div_nonneg <| le_trans (by simp [apply_ite]) (hν0 y)
        rw [hνSupport, mem_Ioo] at h
        linarith [h.left]
      · simp only [Function.mem_support, ne_eq, not_not] at h
        simp [h]
    · have : (fun x ↦ ν x / x).support ⊆ Icc (1 / 2) 2 := by
        rw [Function.support_div, hνSupport]
        exact (inter_subset_left).trans Ioo_subset_Icc_self
      apply (integrableOn_iff_integrable_of_support_subset this).mp
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply hνContDiff.continuous.continuousOn.div continuousOn_id ?_
      simp only [mem_Icc, ne_eq, and_imp, id_eq]
      intros; linarith
end

section

open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
  Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate

variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def nterm (f : ℕ → ℂ) (σ' : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else ‖f n‖ / n ^ σ'

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma nterm_eq_norm_term {f : ℕ → ℂ} : nterm f σ' n = ‖term f σ' n‖ := by
  by_cases h : n = 0 <;> simp [nterm, term, h]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem norm_term_eq_nterm_re (s : ℂ) :
    ‖term f s n‖ = nterm f (s.re) n := by
  simp only [nterm, term, apply_ite (‖·‖), norm_zero, norm_div]
  apply ite_congr rfl (fun _ ↦ rfl)
  intro h
  congr
  refine norm_natCast_cpow_of_pos (by omega) s

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma hf_coe1 (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hσ : 1 < σ') :
    ∑' i, (‖term f σ' i‖₊ : ENNReal) ≠ ⊤ := by
  simp_rw [ENNReal.tsum_coe_ne_top_iff_summable_coe, ← norm_toNNReal]
  norm_cast
  apply Summable.toNNReal
  convert hf σ' hσ with i
  simp [nterm_eq_norm_term]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
instance instMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype _
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
instance instBorelSpace : BorelSpace Circle :=
  inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0 : ℂ) 1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma first_fourier_aux1 (hψ : AEMeasurable ψ) {x : ℝ} (n : ℕ) : AEMeasurable fun (u : ℝ) ↦
    (‖fourierChar (-(u * ((1 : ℝ) / ((2 : ℝ) * π) * (n / x).log))) • ψ u‖ₑ : ENNReal) := by
  fun_prop

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma first_fourier_aux2a :
    (2 : ℂ) * π * -(y * (1 / (2 * π) * Real.log ((n) / x))) = -(y * ((n) / x).log) := by
  calc
    _ = -(y * (((2 : ℂ) * π) / (2 * π) * Real.log ((n) / x))) := by ring
    _ = _ := by rw [div_self (by norm_num), one_mul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma first_fourier_aux2 (hx : 0 < x) (n : ℕ) :
    term f σ' n * 𝐞 (-(y * (1 / (2 * π) * Real.log (n / x)))) • ψ y =
    term f (σ' + y * I) n • (ψ y * x ^ (y * I)) := by
  by_cases hn : n = 0
  · simp [term, hn]
  simp only [term, hn, ↓reduceIte]
  calc
    _ = (f n * (cexp ((2 * π * -(y * (1 / (2 * π) * Real.log (n / x)))) * I) /
        ↑((n : ℝ) ^ σ'))) • ψ y := by
      rw [Circle.smul_def, fourierChar_apply, ofReal_cpow (by norm_num)]
      simp only [one_div, mul_inv_rev, mul_neg, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_inv,
        neg_mul, smul_eq_mul, ofReal_natCast]
      ring
    _ = (f n * (x ^ (y * I) / n ^ (σ' + y * I))) • ψ y := by
      congr 2
      have l1 : 0 < (n : ℝ) := by simpa using Nat.pos_iff_ne_zero.mpr hn
      have l2 : (x : ℂ) ≠ 0 := by simp [hx.ne.symm]
      have l3 : (n : ℂ) ≠ 0 := by simp [hn]
      rw [Real.rpow_def_of_pos l1, Complex.cpow_def_of_ne_zero l2, Complex.cpow_def_of_ne_zero l3]
      push_cast
      simp_rw [← Complex.exp_sub]
      congr 1
      rw [first_fourier_aux2a, Real.log_div l1.ne.symm hx.ne.symm]
      push_cast
      rw [Complex.ofReal_log hx.le]
      ring
    _ = _ := by simp ; group

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma first_fourier (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hsupp : Integrable ψ) (hx : 0 < x) (hσ : 1 < σ') :
    ∑' n : ℕ, term f σ' n * (𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))) =
    ∫ t : ℝ, LSeries f (σ' + t * I) * ψ t * x ^ (t * I) := by

  calc
    _ = ∑' n, term f σ' n * ∫ (v : ℝ), 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp only [Real.fourier_eq]
      simp only [one_div, mul_inv_rev, RCLike.inner_apply', conj_trivial]
    _ = ∑' n, ∫ (v : ℝ), term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp [integral_const_mul]
    _ = ∫ (v : ℝ), ∑' n, term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      refine (integral_tsum ?_ ?_).symm
      · refine fun _ ↦ AEMeasurable.aestronglyMeasurable ?_
        have := hsupp.aemeasurable
        fun_prop
      · simp only [enorm_mul]
        simp_rw [lintegral_const_mul'' _ (first_fourier_aux1 hsupp.aemeasurable _)]
        calc
          _ = (∑' (i : ℕ), ‖term f σ' i‖ₑ) * ∫⁻ (a : ℝ), ‖ψ a‖ₑ ∂volume := by
            simp [ENNReal.tsum_mul_right, enorm_eq_nnnorm]
          _ ≠ ⊤ := ENNReal.mul_ne_top (hf_coe1 hf hσ)
            (ne_top_of_lt hsupp.2)
    _ = _ := by
      congr 1; ext y
      simp_rw [mul_assoc (LSeries _ _), ← smul_eq_mul (a := (LSeries _ _)), LSeries]
      rw [← Summable.tsum_smul_const]
      · simp_rw [first_fourier_aux2 hx]
      · apply Summable.of_norm
        convert hf σ' hσ with n
        rw [norm_term_eq_nterm_re]
        simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma continuous_multiplicative_ofAdd : Continuous (⇑Multiplicative.ofAdd : ℝ → ℝ) := ⟨fun _ ↦ id⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma second_fourier_integrable_aux1a (hσ : 1 < σ') :
    IntegrableOn (fun (x : ℝ) ↦ cexp (-((x : ℂ) * ((σ' : ℂ) - 1)))) (Ici (-Real.log x)) := by
  norm_cast
  suffices IntegrableOn (fun (x : ℝ) ↦ (rexp (-(x * (σ' - 1))))) (Ici (-x.log)) _ from this.ofReal
  simp_rw [fun (a x : ℝ) ↦ (by ring : -(x * a) = -a * x)]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply exp_neg_integrableOn_Ioi
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma second_fourier_integrable_aux1 (hcont : Measurable ψ) (hsupp : Integrable ψ) (hσ : 1 < σ') :
    let ν : Measure (ℝ × ℝ) := (volume.restrict (Ici (-Real.log x))).prod volume
    Integrable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
    (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a) ν := by
  intro ν
  constructor
  · apply Measurable.aestronglyMeasurable

    change Measurable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
      (𝐞 (-(a * (u / (2 * π)))) : ℂ) • ψ a)
    simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, smul_eq_mul]
    fun_prop
  · let f1 : ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1 * (↑σ' - 1)))‖ₑ
    let f2 : ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
    suffices ∫⁻ (a : ℝ × ℝ), f1 a.1 * f2 a.2 ∂ν < ⊤ by
      simpa [hasFiniteIntegral_iff_enorm, enorm_eq_nnnorm, Function.uncurry]
    refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
    exact ENNReal.mul_lt_top (second_fourier_integrable_aux1a hσ).2 hsupp.2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma second_fourier_integrable_aux2 (hσ : 1 < σ') :
    IntegrableOn (fun (u : ℝ) ↦ cexp ((1 - ↑σ' - ↑t * I) * ↑u)) (Ioi (-Real.log x)) := by
  refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
  suffices IntegrableOn (fun a ↦ rexp (-(σ' - 1) * a)) (Ioi (-x.log)) _ by simpa [Complex.norm_exp]
  apply exp_neg_integrableOn_Ioi
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma second_fourier_aux (hx : 0 < x) :
    -(cexp (-((1 - ↑σ' - ↑t * I) * ↑(Real.log x))) / (1 - ↑σ' - ↑t * I)) =
    ↑(x ^ (σ' - 1)) * (↑σ' + ↑t * I - 1)⁻¹ * ↑x ^ (↑t * I) := by
  calc
    _ = cexp (↑(Real.log x) * ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [← div_neg]; ring_nf
    _ = (x ^ ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hx)), Complex.ofReal_log hx.le]
    _ = (x ^ ((σ' : ℂ) - 1)) * (x ^ (↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma second_fourier (hcont : Measurable ψ) (hsupp : Integrable ψ)
    {x σ' : ℝ} (hx : 0 < x) (hσ : 1 < σ') :
    ∫ u in Ici (-log x), Real.exp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    (x^(σ' - 1) : ℝ) * ∫ t, (1 / (σ' + t * I - 1)) * ψ t * x^(t * I) ∂ volume := by

  conv in ↑(rexp _) * _ => { rw [Real.fourier_real_eq, ← smul_eq_mul, ← integral_smul] }
  rw [MeasureTheory.integral_integral_swap]
  swap
  · exact second_fourier_integrable_aux1 hcont hsupp hσ
  rw [← integral_const_mul]
  congr 1; ext t
  dsimp [Real.fourierChar, Circle.exp]

  simp_rw [mul_smul_comm, ← smul_mul_assoc, integral_mul_const]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  congr 1
  conv =>
    lhs
    enter [2]
    ext a
    change cexp (↑(2 * π * -(t * (a / (2 * π)))) * I) * ↑(rexp (-a * (σ' - 1)))
  push_cast
  simp_rw [← Complex.exp_add]
  have (u : ℝ) :
      2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I + -↑u * (↑σ' - 1) = (1 - σ' - t * I) * u := calc
    _ = -↑u * (↑σ' - 1) + (2 * ↑π) / (2 * ↑π) * -(↑t * ↑u) * I := by ring
    _ = -↑u * (↑σ' - 1) + 1 * -(↑t * ↑u) * I := by rw [div_self (by norm_num)]
    _ = _ := by ring
  simp_rw [this]
  let c : ℂ := (1 - ↑σ' - ↑t * I)
  have : c ≠ 0 := by simp [Complex.ext_iff, c, sub_ne_zero.mpr hσ.ne]
  let f' (u : ℝ) := cexp (c * u)
  let f := fun (u : ℝ) ↦ (f' u) / c
  have hderiv : ∀ u ∈ Ici (-Real.log x), HasDerivAt f (f' u) u := by
    intro u _
    rw [show f' u = cexp (c * u) * (c * 1) / c by simp only [f']; field_simp]
    exact (hasDerivAt_id' u).ofReal_comp.const_mul c |>.cexp.div_const c
  have hf : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    suffices Tendsto (fun (x : ℝ) ↦ ‖cexp (c * ↑x)‖ / ‖c‖) atTop (𝓝 (0 / ‖c‖)) by
      simpa [f, f'] using this
    apply Filter.Tendsto.div_const
    suffices Tendsto (· * (1 - σ')) atTop atBot by simpa [Complex.norm_exp, mul_comm (1 - σ'), c]
    exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
  simpa [f, f'] using second_fourier_aux hx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem prelim_decay (ψ : ℝ → ℂ) (u : ℝ) : ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ ∫ t, ‖ψ t‖ :=
  VectorFourier.norm_fourierIntegral_le_integral_norm ..

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma decay_bounds_key (f : W21) (u : ℝ) : ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ := by
  have l1 : 0 < 1 + u ^ 2 := one_add_sq_pos _
  have l2 : 1 + u ^ 2 = ‖(1 : ℂ) + u ^ 2‖ := by
    norm_cast ; simp only [Real.norm_eq_abs, abs_eq_self.2 l1.le]
  have l3 : ‖1 / ((4 : ℂ) * ↑π ^ 2)‖ ≤ (4 * π ^ 2)⁻¹ := by simp
  have key := fourierIntegral_self_add_deriv_deriv f u
  simp only [Function.iterate_succ _ 1, Function.iterate_one, Function.comp_apply] at key
  rw [F_sub f.hf (f.hf''.const_mul (1 / (4 * ↑π ^ 2)))] at key
  rw [← div_eq_mul_inv, le_div_iff₀ l1, mul_comm, l2, ← norm_mul, key, sub_eq_add_neg]
  apply norm_add_le _ _ |>.trans
  change _ ≤ W21.norm _
  rw [norm_neg, F_mul, norm_mul, W21.norm]
  gcongr <;> apply VectorFourier.norm_fourierIntegral_le_integral_norm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma decay_bounds_aux {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume)
    (h : ∀ t, ‖f t‖ ≤ A * (1 + t ^ 2)⁻¹) :
    ∫ t, ‖f t‖ ≤ π * A := by
  have l1 : Integrable (fun x ↦ A * (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul A
  simp_rw [← integral_univ_inv_one_add_sq, mul_comm, ← integral_const_mul]
  exact integral_mono (l1.mono' hf (Eventually.of_forall h)).norm l1 h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem decay_bounds_W21 (f : W21) (hA : ∀ t, ‖f t‖ ≤ A / (1 + t ^ 2))
    (hA' : ∀ t, ‖deriv (deriv f) t‖ ≤ A / (1 + t ^ 2)) (u) :
    ‖𝓕 (f : ℝ → ℂ) u‖ ≤ (π + 1 / (4 * π)) * A / (1 + u ^ 2) := by
  have l0 : 1 * (4 * π)⁻¹ * A = (4 * π ^ 2)⁻¹ * (π * A) := by field_simp
  have l1 : ∫ (v : ℝ), ‖f v‖ ≤ π * A := by
    apply decay_bounds_aux f.continuous.aestronglyMeasurable
    simp_rw [← div_eq_mul_inv] ; exact hA
  have l2 : ∫ (v : ℝ), ‖deriv (deriv f) v‖ ≤ π * A := by
    apply decay_bounds_aux f.deriv.deriv.continuous.aestronglyMeasurable
    simp_rw [← div_eq_mul_inv] ; exact hA'
  apply decay_bounds_key f u |>.trans
  change W21.norm _ * _ ≤ _
  simp_rw [W21.norm, div_eq_mul_inv, add_mul, l0] ; gcongr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma decay_bounds (ψ : CS 2 ℂ) (hA : ∀ t, ‖ψ t‖ ≤ A / (1 + t ^ 2))
    (hA' : ∀ t, ‖deriv^[2] ψ t‖ ≤ A / (1 + t ^ 2)) :
    ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ (π + 1 / (4 * π)) * A / (1 + u ^ 2) := by
  exact decay_bounds_W21 ψ hA hA' u

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma decay_bounds_cor_aux (ψ : CS 2 ℂ) : ∃ C : ℝ, ∀ u, ‖ψ u‖ ≤ C / (1 + u ^ 2) := by
  have l1 : HasCompactSupport (fun u : ℝ => ((1 + u ^ 2) : ℝ) * ψ u) := by exact ψ.h2.mul_left
  have := ψ.h1.continuous
  obtain ⟨C, hC⟩ := l1.exists_bound_of_continuous (by fun_prop)
  refine ⟨C, fun u => ?_⟩
  specialize hC u
  simp only [norm_mul, Complex.norm_real, norm_of_nonneg (one_add_sq_pos u).le] at hC
  rwa [le_div_iff₀' (one_add_sq_pos _)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma decay_bounds_cor (ψ : W21) :
    ∃ C : ℝ, ∀ u, ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ C / (1 + u ^ 2) := by
  simpa only [div_eq_mul_inv] using ⟨_, decay_bounds_key ψ⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma continuous_FourierIntegral (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma W21.integrable_fourier (ψ : W21) (hc : c ≠ 0) :
    Integrable fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c) := by
  have l1 (C) : Integrable (fun u ↦ C / (1 + (u / c) ^ 2)) volume := by
    simpa using! (integrable_inv_one_add_sq.comp_div hc).const_mul C
  have l2 : AEStronglyMeasurable (fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c)) volume := by
    exact ((continuous_FourierIntegral ψ).comp (continuous_id.div_const c)).aestronglyMeasurable
  obtain ⟨C, h⟩ := decay_bounds_cor ψ
  apply @Integrable.mono' ℝ ℂ _ volume _ _ (fun u => C / (1 + (u / c) ^ 2)) (l1 C) l2 ?_
  apply Eventually.of_forall (fun x => h _)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma continuous_LSeries_aux (hf : Summable (nterm f σ')) :
    Continuous fun x : ℝ => LSeries f (σ' + x * I) := by

  have l1 i : Continuous fun x : ℝ ↦ term f (σ' + x * I) i := by
    by_cases h : i = 0
    · simpa [h] using continuous_const
    · simpa [h] using! continuous_const.div (continuous_const.cpow (by fun_prop) (by simp [h]))
        (fun x => by simp [h])
  have l2 n (x : ℝ) : ‖term f (σ' + x * I) n‖ = nterm f σ' n := by
    by_cases h : n = 0
    · simp [h, nterm]
    · simp [h, nterm, cpow_add _ _ (Nat.cast_ne_zero.mpr h),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma limiting_fourier_aux (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) (σ' : ℝ)
    (hσ' : 1 < σ') :
    ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
    A * (x ^ (1 - σ') : ℝ) * ∫ u in Ici (- log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ)
      (u / (2 * π)) = ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I) := by
  have hint : Integrable ψ := ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2
  have l3 : 0 < x := zero_lt_one.trans_le hx
  have l1 (σ') (hσ' : 1 < σ') := first_fourier hf hint l3 hσ'
  have l2 (σ') (hσ' : 1 < σ') := second_fourier ψ.h1.continuous.measurable hint l3 hσ'
  have l8 : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [l3])
  have l6 : Continuous fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    apply ((continuous_LSeries_aux (hf _ hσ')).mul ψ.h1.continuous).mul l8
  have l4 : Integrable fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    exact l6.integrable_of_hasCompactSupport ψ.h2.mul_left.mul_right
  have e2 (u : ℝ) : σ' + u * I - 1 ≠ 0 := by
    intro h ; have := congr_arg Complex.re h ; simp at this ; linarith
  have l7 : Continuous fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    simp only [one_div, ← mul_assoc]
    refine ((continuous_const.mul <| Continuous.inv₀ ?_ e2).mul ψ.h1.continuous).mul l8
    fun_prop
  have l5 : Integrable fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    apply l7.integrable_of_hasCompactSupport
    exact ψ.h2.mul_left.mul_right.mul_left.mul_left

  simp_rw [l1 σ' hσ', l2 σ' hσ', ← integral_const_mul, ← integral_sub l4 l5]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have e1 : 1 < ((σ' : ℂ) + (u : ℂ) * I).re := by simp [hσ']
  simp_rw [hG' e1, sub_mul, ← mul_assoc]
  simp only [one_div, sub_right_inj, mul_eq_mul_right_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq,
    mul_eq_zero, I_ne_zero, or_false]
  left ; left
  field_simp [e2]
  norm_cast
  simp [mul_assoc, ← rpow_add l3]

section nabla

variable {α E : Type*} [OfNat α 1] [Add α] [Sub α] {u : α → ℂ}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def cumsum [AddCommMonoid E] (u : ℕ → E) (n : ℕ) : E := ∑ i ∈ Finset.range n, u i

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def nabla [Sub E] (u : α → E) (n : α) : E := u (n + 1) - u n

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def nnabla [Sub E] (u : α → E) (n : α) : E := u n - u (n + 1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def shift (u : α → E) (n : α) : E := u (n + 1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
@[simp] lemma cumsum_zero [AddCommMonoid E] {u : ℕ → E} : cumsum u 0 = 0 := by simp [cumsum]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma cumsum_succ [AddCommMonoid E] {u : ℕ → E} (n : ℕ) :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
@[simp] lemma nabla_cumsum [AddCommGroup E] {u : ℕ → E} : nabla (cumsum u) = u := by
  ext n ; simp [nabla, cumsum, Finset.range_add_one]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma neg_cumsum [AddCommGroup E] {u : ℕ → E} : -(cumsum u) = cumsum (-u) :=
  funext (fun n => by simp [cumsum])

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma cumsum_nonneg {u : ℕ → ℝ} (hu : 0 ≤ u) : 0 ≤ cumsum u :=
  fun _ => Finset.sum_nonneg (fun i _ => hu i)

omit [Sub α] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma neg_nabla [Ring E] {u : α → E} : -(nabla u) = nnabla u := by ext n ; simp [nabla, nnabla]

omit [Sub α] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
@[simp] lemma nabla_mul [Ring E] {u : α → E} {c : E} : nabla (fun n => c * u n) = c • nabla u := by
  ext n ; simp [nabla, mul_sub]

omit [Sub α] in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
@[simp] lemma nnabla_mul [Ring E] {u : α → E} {c : E} :
    nnabla (fun n => c * u n) = c • nnabla u := by
  ext n ; simp [nnabla, mul_sub]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma nnabla_cast (u : ℝ → E) [Sub E] : nnabla u ∘ ((↑) : ℕ → ℝ) = nnabla (u ∘ (↑)) := by
  ext n ; simp [nnabla]

end nabla

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, sum_range_add, sum_range_one, add_comm 1] ; rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma Finset.sum_shift_front' {E : Type*} [Ring E] {u : ℕ → E} :
    shift (cumsum u) = (fun _ => u 0) + cumsum (shift u) := by
  ext n ; apply Finset.sum_shift_front

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.range_add_one, add_comm]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma Finset.sum_shift_back' {E : Type*} [Ring E] {u : ℕ → E} :
    shift (cumsum u) = cumsum u + u := by
  ext n ; apply Finset.sum_shift_back

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma summation_by_parts {E : Type*} [Ring E] {a A b : ℕ → E} (ha : a = nabla A) {n : ℕ} :
    cumsum (a * b) (n + 1) = A (n + 1) * b n - A 0 * b 0 -
    cumsum (shift A * fun i => (b (i + 1) - b i)) n := by
  have l1 : ∑ x ∈ Finset.range (n + 1), A (x + 1) * b x = ∑ x ∈ Finset.range n,
      A (x + 1) * b x + A (n + 1) * b n :=
    Finset.sum_shift_back
  have l2 : ∑ x ∈ Finset.range (n + 1), A x * b x = A 0 * b 0 + ∑ x ∈ Finset.range n,
      A (x + 1) * b (x + 1) :=
    Finset.sum_shift_front
  simp only [cumsum, ha, Pi.mul_apply, nabla, sub_mul, Finset.sum_sub_distrib, l1, l2, shift,
    mul_sub]
  abel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma summation_by_parts' {E : Type*} [Ring E] {a b : ℕ → E} {n : ℕ} :
    cumsum (a * b) (n + 1) = cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * nabla b) n := by
  simpa using! summation_by_parts (a := a) (b := b) (A := cumsum a) (by simp)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma summation_by_parts'' {E : Type*} [Ring E] {a b : ℕ → E} :
    shift (cumsum (a * b)) = shift (cumsum a) * b - cumsum (shift (cumsum a) * nabla b) := by
  ext n ; apply summation_by_parts'

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma summable_iff_bounded {u : ℕ → ℝ} (hu : 0 ≤ u) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  have l1 : (cumsum u =O[atTop] 1) ↔ _ := isBigO_one_nat_atTop_iff
  have l2 n : ‖cumsum u n‖ = cumsum u n := by simpa using cumsum_nonneg hu n
  simp only [BoundedAtFilter, l1, l2]
  constructor <;> intro ⟨C, h1⟩
  · exact ⟨C, fun n => sum_le_hasSum _ (fun i _ => hu i) h1⟩
  · exact summable_of_sum_range_le hu h1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma Filter.EventuallyEq.summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  constructor <;> intro h <;> simp [huv.summable, huv.symm.summable, h]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma BoundedAtFilter.add_const {u : ℕ → ℝ} {c : ℝ} :
    BoundedAtFilter atTop (fun n => u n + c) ↔ BoundedAtFilter atTop u := by
  have : u = fun n => (u n + c) + (-c) := by ext n ; ring
  simp only [BoundedAtFilter]
  constructor <;> intro h
  on_goal 1 => rw [this]
  all_goals { exact h.add (const_boundedAtFilter _ _) }

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma BoundedAtFilter.comp_add {u : ℕ → ℝ} {N : ℕ} :
    BoundedAtFilter atTop (fun n => u (n + N)) ↔ BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, norm_eq_abs, Pi.one_apply,
    eventually_atTop]
  constructor <;> intro ⟨C, n₀, h⟩ <;> use C
  · refine ⟨n₀ + N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (m := N) (n := n) (by grind)
    exact h _ <| Nat.add_le_add_iff_right.mp hn
  · exact ⟨n₀, fun n hn => h _ (by grind)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma summable_iff_bounded' {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  obtain ⟨N, hu⟩ := eventually_atTop.mp hu
  have e2 : cumsum (fun i ↦ u (i + N)) = fun n => cumsum u (n + N) - cumsum u N := by
    ext n ; simp_rw [cumsum, add_comm _ N, Finset.sum_range_add] ; ring
  rw [← summable_nat_add_iff N, summable_iff_bounded (fun n => hu _ <| Nat.le_add_left N n), e2]
  simp_rw [sub_eq_add_neg, BoundedAtFilter.add_const, BoundedAtFilter.comp_add]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma bounded_of_shift {u : ℕ → ℝ} (h : BoundedAtFilter atTop (shift u)) :
    BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, eventually_atTop] at h ⊢
  obtain ⟨C, N, hC⟩ := h
  refine ⟨C, N + 1, fun n hn => ?_⟩
  simp only [shift] at hC
  have r1 : n - 1 ≥ N := Nat.le_sub_one_of_lt hn
  have r2 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  simpa [r2] using hC (n - 1) r1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma dirichlet_test' {a b : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : BoundedAtFilter atTop (shift (cumsum a) * b)) (hbb : ∀ᶠ n in atTop, b (n + 1) ≤ b n)
    (h : Summable (shift (cumsum a) * nnabla b)) : Summable (a * b) := by
  have l1 : ∀ᶠ n in atTop, 0 ≤ (shift (cumsum a) * nnabla b) n := by
    filter_upwards [hbb] with n hb
    exact mul_nonneg (by simpa [shift] using! Finset.sum_nonneg (fun n _ ↦ ha n)) (sub_nonneg.mpr hb)
  rw [summable_iff_bounded (mul_nonneg ha hb)]
  rw [summable_iff_bounded' l1] at h
  apply bounded_of_shift
  simpa only [summation_by_parts'', sub_eq_add_neg, neg_cumsum, ← mul_neg, neg_nabla]
    using hAb.add h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma exists_antitone_of_eventually {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, u (n + 1) ≤ u n) :
    ∃ v : ℕ → ℝ, range v ⊆ range u ∧ Antitone v ∧ v =ᶠ[atTop] u := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let v (n : ℕ) := u (if n < N then N else n)
  refine ⟨v, ?_, ?_, ?_⟩
  · exact fun x ⟨n, hn⟩ => ⟨if n < N then N else n, hn⟩
  · refine antitone_nat_of_succ_le (fun n => ?_)
    by_cases h : n < N
    · by_cases h' : n + 1 < N <;> simp [v, h, h']
      have : n + 1 = N := by linarith
      simp [this]
    · have : ¬(n + 1 < N) := by linarith
      simp only [this, ↓reduceIte, h, ge_iff_le, v] ; apply hN ; linarith
  · have : ∀ᶠ n in atTop, ¬(n < N) := by simpa using ⟨N, fun b hb => by linarith⟩
    filter_upwards [this] with n hn ; simp [v, hn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma summable_inv_mul_log_sq : Summable (fun n : ℕ => (n * (Real.log n) ^ 2)⁻¹) := by
  let u (n : ℕ) := (n * (Real.log n) ^ 2)⁻¹
  have l7 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    tendsto_atTop.mp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have l8 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have l9 : ∀ᶠ n in atTop, u (n + 1) ≤ u n := by
    filter_upwards [l7, l8] with n l2 l8; dsimp [u]; gcongr <;> simp
  obtain ⟨v, l1, l2, l3⟩ := exists_antitone_of_eventually l9
  rw [summable_congr_ae l3.symm]
  have l4 (n : ℕ) : 0 ≤ v n := by obtain ⟨k, hk⟩ := l1 ⟨n, rfl⟩ ; rw [← hk] ; positivity
  apply (summable_condensed_iff_of_nonneg l4 (fun _ _ _ a ↦ l2 a)).mp
  suffices this : ∀ᶠ k : ℕ in atTop, 2 ^ k * v (2 ^ k) = ((k : ℝ) ^ 2)⁻¹ * ((Real.log 2) ^ 2)⁻¹ by
    exact (summable_congr_ae this).mpr <| (Real.summable_nat_pow_inv.mpr one_lt_two).mul_right _
  have l5 : ∀ᶠ k in atTop, v (2 ^ k) = u (2 ^ k) :=
    l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
  filter_upwards [l5, l8] with k l5 l8
  simp only [l5, mul_inv_rev, Nat.cast_pow, Nat.cast_ofNat, log_pow, u]
  field_simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma tendsto_mul_add_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => a * x + b) atTop atTop :=
  tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma isLittleO_const_of_tendsto_atTop {α : Type*} [Preorder α] (a : ℝ) {f : α → ℝ}
    (hf : Tendsto f atTop atTop) : (fun _ => a) =o[atTop] f := by
  simp [tendsto_norm_atTop_atTop.comp hf]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma isBigO_pow_pow_of_le {m n : ℕ} (h : m ≤ n) :
    (fun x : ℝ => x ^ m) =O[atTop] (fun x : ℝ => x ^ n) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop 1] with x l1
  simpa [abs_eq_self.mpr (zero_le_one.trans l1)] using pow_le_pow_right₀ l1 h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma isLittleO_mul_add_sq (a b : ℝ) : (fun x => a * x + b) =o[atTop] (fun x => x ^ 2) := by
  apply IsLittleO.add
  · apply IsLittleO.const_mul_left ; simpa using isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two
  · apply isLittleO_const_of_tendsto_atTop _ <| tendsto_pow_atTop (by linarith)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma log_mul_add_isBigO_log {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x => Real.log (a * x + b)) =O[atTop] Real.log := by
  apply IsBigO.of_bound (2 : ℕ)
  have l2 : ∀ᶠ x : ℝ in atTop, 0 ≤ log x := tendsto_atTop.mp tendsto_log_atTop 0
  have l3 : ∀ᶠ x : ℝ in atTop, 0 ≤ log (a * x + b) :=
    tendsto_atTop.mp (tendsto_log_atTop.comp (tendsto_mul_add_atTop ha b)) 0
  have l5 : ∀ᶠ x : ℝ in atTop, 1 ≤ a * x + b := tendsto_atTop.mp (tendsto_mul_add_atTop ha b) 1
  have l1 : ∀ᶠ x : ℝ in atTop, a * x + b ≤ x ^ 2 := by
    filter_upwards [(isLittleO_mul_add_sq a b).eventuallyLE, l5] with x r2 l5
    simpa [abs_eq_self.mpr (zero_le_one.trans l5)] using r2
  filter_upwards [l1, l2, l3, l5] with x l1 l2 l3 l5
  simpa [abs_eq_self.mpr l2, abs_eq_self.mpr l3, Real.log_pow] using
    Real.log_le_log (by linarith) l1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma isBigO_log_mul_add {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Real.log =O[atTop] (fun x => Real.log (a * x + b)) := by
  convert! (log_mul_add_isBigO_log (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  ext x
  simp only [Function.comp_apply]
  congr
  field_simp
  simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma log_isbigo_log_div {d : ℝ} (hb : 0 < d) :
    (fun n ↦ Real.log n) =O[atTop] (fun n ↦ Real.log (n / d)) := by
  convert isBigO_log_mul_add (inv_pos.mpr hb) 0 using 1; simp only [add_zero]; field_simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma Asymptotics.IsBigO.add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
    f =O[atTop] (f + g) := by
  rw [isLittleO_iff] at h ; specialize h (c := 2⁻¹) (by norm_num)
  rw [isBigO_iff'']
  refine ⟨2⁻¹, by norm_num, ?_⟩
  filter_upwards [h] with x h
  simp only [norm_eq_abs, Pi.add_apply] at h ⊢
  calc _ = |f x| - 2⁻¹ * |f x| := by ring
       _ ≤ |f x| - |g x| := by linarith
       _ ≤ |(|f x| - |g x|)| := le_abs_self _
       _ ≤ _ := by rw [← sub_neg_eq_add, ← abs_neg (g x)] ; exact abs_abs_sub_abs_le (f x) (-g x)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma Asymptotics.IsBigO.sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
    (fun n ↦ f n ^ 2) =O[atTop] (fun n => g n ^ 2) := by
  simpa [pow_two] using h.mul h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma log_sq_isbigo_mul {a b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log x ^ 2) =O[atTop] (fun x ↦ a + Real.log (x / b) ^ 2) := by
  apply (log_isbigo_log_div hb).sq.trans ; simp_rw [add_comm a]
  refine IsBigO.add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
  exact (tendsto_pow_atTop two_ne_zero).comp <|
    tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem log_add_div_isBigO_log (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log ((x + a) / b)) =O[atTop] fun x ↦ Real.log x := by
  convert log_mul_add_isBigO_log (inv_pos.mpr hb) (a / b) using 3 ; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma log_add_one_sub_log_le {x : ℝ} (hx : 0 < x) : nabla Real.log x ≤ x⁻¹ := by
  have l1 : ContinuousOn Real.log (Icc x (x + 1)) := by
    apply continuousOn_log.mono ; intro t ⟨h1, _⟩ ; simp ; linarith
  have l2 t (ht : t ∈ Ioo x (x + 1)) : HasDerivAt Real.log t⁻¹ t :=
    Real.hasDerivAt_log (by linarith [ht.1])
  obtain ⟨t, ⟨ht1, _⟩, htx⟩ := exists_hasDerivAt_eq_slope Real.log (·⁻¹) (by linarith) l1 l2
  simp only [add_sub_cancel_left, div_one] at htx
  rw [nabla, ← htx, inv_le_inv₀ (by linarith) hx]
  exact ht1.le

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma nabla_log_main : nabla Real.log =O[atTop] fun x ↦ 1 / x := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop 0] with x l1
  have l2 : log x ≤ log (x + 1) := log_le_log l1 (by linarith)
  simpa [nabla, abs_eq_self.mpr l1.le, abs_eq_self.mpr (sub_nonneg.mpr l2)] using
    log_add_one_sub_log_le l1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma nabla_log {b : ℝ} (hb : 0 < b) :
    nabla (fun x => Real.log (x / b)) =O[atTop] (fun x => 1 / x) := by
  refine EventuallyEq.trans_isBigO ?_ nabla_log_main
  filter_upwards [eventually_gt_atTop 0] with x l2
  rw [nabla, log_div (by linarith) (by linarith), log_div l2.ne.symm (by linarith), nabla] ; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma nnabla_mul_log_sq (a : ℝ) {b : ℝ} (hb : 0 < b) :
    nabla (fun x => x * (a + Real.log (x / b) ^ 2)) =O[atTop] (fun x => Real.log x ^ 2) := by

  have l1 : nabla (fun n => n * (a + Real.log (n / b) ^ 2)) = fun n =>
      a + Real.log ((n + 1) / b) ^ 2 +
        (n * (Real.log ((n + 1) / b) ^ 2 - Real.log (n / b) ^ 2)) := by
    ext n ; simp [nabla] ; ring
  have l2 := (isLittleO_const_of_tendsto_atTop a
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop)).isBigO
  have l3 := (log_add_div_isBigO_log 1 hb).sq
  have l4 : (fun x => Real.log ((x + 1) / b) + Real.log (x / b)) =O[atTop] Real.log := by
    simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
  have e2 : (fun x : ℝ => x * (Real.log x * (1 / x))) =ᶠ[atTop] Real.log := by
    filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
  have l5 : (fun n ↦ n * (Real.log n * (1 / n))) =O[atTop] (fun n ↦ (Real.log n) ^ 2) :=
    e2.trans_isBigO
      (by simpa using! (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto Real.tendsto_log_atTop)

  simp_rw [l1, _root_.sq_sub_sq]
  exact ((l2.add l3).add (isBigO_refl (·) atTop |>.mul (l4.mul (nabla_log hb)) |>.trans l5))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma nnabla_bound_aux1 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x => x * (a + Real.log (x / b) ^ 2)) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_left _ _ <|
    (tendsto_pow_atTop two_ne_zero).comp <| tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma nnabla_bound_aux2 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in atTop, 0 < x * (a + Real.log (x / b) ^ 2) :=
  (nnabla_bound_aux1 a hb).eventually (eventually_gt_atTop 0)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma Real.log_eventually_gt_atTop (a : ℝ) :
    ∀ᶠ x in atTop, a < Real.log x :=
  Real.tendsto_log_atTop.eventually (eventually_gt_atTop a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem norm_lt_norm_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  simp_rw [Real.norm_eq_abs]
  apply abs_le_abs hxy
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma nnabla_bound_aux {x : ℝ} (hx : 0 < x) :
    nnabla (fun n ↦ 1 / (n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2))) =O[atTop]
    (fun n ↦ 1 / (Real.log n ^ 2 * n ^ 2)) := by

  let d n : ℝ := n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2)
  change (fun x_1 ↦ nnabla (fun n ↦ 1 / d n) x_1) =O[atTop] _

  have l2 : ∀ᶠ n in atTop, 0 < d n := (nnabla_bound_aux2 ((2 * π) ^ 2) hx)
  have l3 : ∀ᶠ n in atTop, 0 < d (n + 1) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually l2
  have l1 : ∀ᶠ n : ℝ in atTop,
      nnabla (fun n ↦ 1 / d n) n = (d (n + 1) - d n) * (d n)⁻¹ * (d (n + 1))⁻¹ := by
    filter_upwards [l2, l3] with n l2 l3
    rw [nnabla, one_div, one_div, inv_sub_inv l2.ne.symm l3.ne.symm, div_eq_mul_inv, mul_inv,
      mul_assoc]

  have l4 : (fun n => (d n)⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    apply IsBigO.inv_rev
    · refine (isBigO_refl _ _).mul <| (log_sq_isbigo_mul hx)
    · filter_upwards [Real.log_eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx hx'
      rw [← not_imp_not]
      intro _
      positivity
  have l5 : (fun n => (d (n + 1))⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    refine IsBigO.trans ?_ l4
    rw [isBigO_iff]; use 1
    have e3 : ∀ᶠ n in atTop, d n ≤ d (n + 1) := by
      filter_upwards [eventually_ge_atTop x] with n hn
      have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
      have : 0 ≤ n := hx.le.trans hn
      simp only [d]
      gcongr <;> simp [Real.log_nonneg, *]
    filter_upwards [l2, l3, e3] with n e1 e2 e3
    simp_rw [one_mul]
    exact norm_lt_norm_of_nonneg _ _ (inv_nonneg.mpr e2.le) (by simpa only [one_div] using one_div_le_one_div_of_le e1 e3)

  have l6 : (fun n => d (n + 1) - d n) =O[atTop] (fun n => (Real.log n) ^ 2) := by
    simpa [d, nabla] using! (nnabla_mul_log_sq ((2 * π) ^ 2) hx)

  apply EventuallyEq.trans_isBigO l1

  apply ((l6.mul l4).mul l5).trans_eventuallyEq
  filter_upwards [eventually_ge_atTop 2, Real.log_eventually_gt_atTop 0] with n hn hn'
  field_simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma nnabla_bound (C : ℝ) {x : ℝ} (hx : 0 < x) :
    nnabla (fun n => C / (1 + (Real.log (n / x) / (2 * π)) ^ 2) / n) =O[atTop]
    (fun n => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
  field_simp
  simp only [div_eq_mul_inv, mul_inv, nnabla_mul, one_mul]
  apply IsBigO.const_mul_left
  simpa [div_eq_mul_inv, mul_pow, mul_comm] using nnabla_bound_aux hx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def chebyWith (C : ℝ) (f : ℕ → ℂ) : Prop := ∀ n, cumsum (‖f ·‖) n ≤ C * n

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def cheby (f : ℕ → ℂ) : Prop := ∃ C, chebyWith C f

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma cheby.bigO (h : cheby f) : cumsum (‖f ·‖) =O[atTop] ((↑) : ℕ → ℝ) := by
  have l1 : 0 ≤ cumsum (‖f ·‖) := cumsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨C, hC⟩ := h
  apply isBigO_of_le' (c := C) atTop
  intro n
  rw [Real.norm_eq_abs, abs_eq_self.mpr (l1 n)]
  simpa using hC n

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma limiting_fourier_lim1_aux (hcheby : cheby f) (hx : 0 < x) (C : ℝ) (hC : 0 ≤ C) :
    Summable fun n ↦ ‖f n‖ / ↑n * (C / (1 + (1 / (2 * π) * Real.log (↑n / x)) ^ 2)) := by

  let a (n : ℕ) := (C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2) / ↑n)
  replace hcheby := hcheby.bigO

  have l1 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n : ℕ => (↑(n + 1) : ℝ)) :=
    hcheby.comp_tendsto <| tendsto_add_atTop_nat 1
  have l2 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n => (n : ℝ)) :=
    l1.trans
      (by simpa using (isBigO_refl _ _).add <| isBigO_iff.mpr ⟨1, by simpa using ⟨1, by tauto⟩⟩)
  have l5 : BoundedAtFilter atTop (fun n : ℕ => C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2)) := by
    simp only [BoundedAtFilter]
    field_simp
    apply isBigO_of_le' (c := C) ; intro n
    have : 0 ≤ 2 ^ 2 * π ^ 2 + Real.log (n / x) ^ 2 := by positivity
    simp only [norm_div, norm_mul, norm_eq_abs, abs_eq_self.mpr hC, norm_pow,
      abs_eq_self.mpr pi_nonneg, abs_eq_self.mpr this, Pi.one_apply, one_mem,
      CStarRing.norm_of_mem_unitary, mul_one, ge_iff_le, Nat.abs_ofNat]
    apply div_le_of_le_mul₀ this hC
    rw [mul_add, ← mul_assoc]
    apply le_add_of_le_of_nonneg le_rfl
    positivity
  have l3 : a =O[atTop] (fun n => 1 / (n : ℝ)) := by
    simpa [a] using! IsBigO.mul l5 (isBigO_refl (fun n : ℕ => 1 / (n : ℝ)) _)
  have l4 : nnabla a =O[atTop] (fun n : ℕ => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
    convert (nnabla_bound C hx).natCast ; simp [nnabla, a]

  simp_rw [div_mul_eq_mul_div, mul_div_assoc, one_mul]
  apply dirichlet_test'
  · intro n ; exact norm_nonneg _
  · intro n ; positivity
  · apply (l2.mul l3).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 1)
    intro x (hx : 1 ≤ x)
    have : x ≠ 0 := Nat.one_le_iff_ne_zero.mp hx
    simp [this]
  · have : ∀ᶠ n : ℕ in atTop, x ≤ n := by simpa using eventually_ge_atTop ⌈x⌉₊
    filter_upwards [this] with n hn
    have e1 : 0 < (n : ℝ) := by linarith
    have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
    have e3 := Nat.le_succ n
    gcongr
    refine div_nonneg (Real.log_nonneg e2) (by norm_num [pi_nonneg])
  · apply summable_of_isBigO_nat summable_inv_mul_log_sq
    apply (l2.mul l4).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 2)
    intro x (hx : 2 ≤ x)
    have : (x : ℝ) ≠ 0 := by simp ; linarith
    have : Real.log x ≠ 0 := by
      have ll : 2 ≤ (x : ℝ) := by simp [hx]
      simp
      grind
    field_simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem limiting_fourier_lim1 (hcheby : cheby f) (ψ : W21) (hx : 0 < x) :
    Tendsto (fun σ' : ℝ ↦
        ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x))) (𝓝[>] 1)
      (𝓝 (∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  have : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine tendsto_tsum_of_dominated_convergence
    (limiting_fourier_lim1_aux hcheby hx C this) (fun n => ?_) ?_
  · apply Tendsto.mul_const
    by_cases h : n = 0 <;> simp only [term, h, ↓reduceIte, CharP.cast_eq_zero, div_zero,
      tendsto_const_nhds_iff]
    refine tendsto_const_nhds.div ?_ (by simp [h])
    simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).const_cpow
  · rw [eventually_nhdsWithin_iff]
    apply Eventually.of_forall
    intro σ' (hσ' : 1 < σ') n
    rw [norm_mul, ← nterm_eq_norm_term]
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    by_cases h : n = 0 <;> simp only [nterm, h, ↓reduceIte, CharP.cast_eq_zero, div_zero, le_refl]
    have : 1 ≤ (n : ℝ) := by simpa using! Nat.pos_iff_ne_zero.mpr h
    refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [Nat.pos_iff_ne_zero]) ?_
    simpa using Real.rpow_le_rpow_of_exponent_le this hσ'.le

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem limiting_fourier_lim2_aux (x : ℝ) (C : ℝ) :
    Integrable (fun t ↦ max |x| 1 * (C / (1 + (t / (2 * π)) ^ 2)))
      (Measure.restrict volume (Ici (-Real.log x))) := by
  simp_rw [div_eq_mul_inv C]
  exact (((integrable_inv_one_add_sq.comp_div
    (by simp [pi_ne_zero])).const_mul _).const_mul _).restrict

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem limiting_fourier_lim2 (A : ℝ) (ψ : W21) (hx : 1 ≤ x) :
    Tendsto (fun σ' ↦ A * ↑(x ^ (1 - σ')) *
        ∫ u in Ici (-Real.log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))
      (𝓝[>] 1) (𝓝 (A * ∫ u in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  apply Tendsto.mul
  · suffices h : Tendsto (fun σ' : ℝ ↦ ofReal (x ^ (1 - σ'))) (𝓝[>] 1) (𝓝 1) by
      simpa using h.const_mul ↑A
    suffices h : Tendsto (fun σ' : ℝ ↦ x ^ (1 - σ')) (𝓝[>] 1) (𝓝 1) from
      (continuous_ofReal.tendsto 1).comp h
    have : Tendsto (fun σ' : ℝ ↦ σ') (𝓝 1) (𝓝 1) := fun _ a ↦ a
    have : Tendsto (fun σ' : ℝ ↦ 1 - σ') (𝓝[>] 1) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.const_sub 1)
    simpa using tendsto_const_nhds.rpow this (Or.inl (zero_lt_one.trans_le hx).ne.symm)
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (limiting_fourier_lim2_aux x C) ?_
    · apply Eventually.of_forall ; intro σ'
      apply Continuous.aestronglyMeasurable
      have := continuous_FourierIntegral ψ
      continuity
    · apply eventually_of_mem (U := Ioo 1 2)
      · apply Ioo_mem_nhdsGT_of_mem ; simp
      · intro σ' ⟨h1, h2⟩
        rw [ae_restrict_iff' measurableSet_Ici]
        apply Eventually.of_forall
        intro t (ht : - Real.log x ≤ t)
        rw [norm_mul]
        have hdom_nonneg : 0 ≤ max |x| 1 := by
          exact (abs_nonneg x).trans (le_max_left _ _)
        refine mul_le_mul ?_ (hC _) (norm_nonneg _) hdom_nonneg
        simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, norm_exp,
          neg_re, mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im, sub_self, mul_zero,
          sub_zero]
        have : -Real.log x * (σ' - 1) ≤ t * (σ' - 1) := mul_le_mul_of_nonneg_right ht (by linarith)
        have : -(t * (σ' - 1)) ≤ Real.log x * (σ' - 1) := by simpa using neg_le_neg this
        have := Real.exp_monotone this
        apply this.trans
        have l1 : σ' - 1 ≤ 1 := by linarith
        have : 0 ≤ Real.log x := Real.log_nonneg hx
        have := mul_le_mul_of_nonneg_left l1 this
        refine (Real.exp_monotone this).trans ?_
        have hxabs : |x| = x := abs_of_nonneg (zero_le_one.trans hx)
        calc
          Real.exp (Real.log x * 1) = |x| := by
            simpa [mul_one, hxabs] using (Real.exp_log (zero_lt_one.trans_le hx))
          _ ≤ max |x| 1 := le_max_left _ _
    · apply Eventually.of_forall
      intro x
      suffices h : Tendsto (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) (𝓝[>] 1) (𝓝 1) by
        simpa using h.mul_const _
      apply Tendsto.mono_left ?_ nhdsWithin_le_nhds
      suffices h : Continuous (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) by simpa using h.tendsto 1
      continuity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem limiting_fourier_lim3 (hG : ContinuousOn G {s | 1 ≤ s.re}) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    Tendsto (fun σ' : ℝ ↦ ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I))) := by

  by_cases hh : tsupport ψ = ∅
  · simp [tsupport_eq_empty_iff.mp hh]
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hh

  let S : Set ℂ := reProdIm (Icc 1 2) (tsupport ψ)
  have l1 : IsCompact S := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
    · exact isClosed_Icc.reProdIm (isClosed_tsupport ψ)
    · exact (Metric.isBounded_Icc 1 2).reProdIm ψ.h2.isBounded
  have l2 : S ⊆ {s : ℂ | 1 ≤ s.re} := fun z hz => (mem_reProdIm.mp hz).1.1
  have l3 : ContinuousOn (‖G ·‖) S := (hG.mono l2).norm
  have l4 : S.Nonempty := ⟨1 + a₀ * I, by simp [S, mem_reProdIm, ha₀]⟩
  obtain ⟨z, -, hmax⟩ := l1.exists_isMaxOn l4 l3
  let MG := ‖G z‖
  let bound (a : ℝ) : ℝ := MG * ‖ψ a‖

  apply tendsto_integral_filter_of_dominated_convergence (bound := bound)
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp)) ; intro u hu
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · exact (hG.comp_continuous (by fun_prop) (by simp [hu.1])).mul ψ.h1.continuous
    · apply Continuous.const_cpow (by fun_prop) ; simp ; linarith
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp))
    intro u hu
    apply Eventually.of_forall ; intro v
    by_cases h : v ∈ tsupport ψ
    · have r1 : u + v * I ∈ S := by simp [S, mem_reProdIm, hu.1, hu.2, h]
      have r2 := isMaxOn_iff.mp hmax _ r1
      have r4 : (x : ℂ) ≠ 0 := by simp ; linarith
      have r5 : arg x = 0 := by simp [arg_eq_zero_iff] ; linarith
      have r3 : ‖(x : ℂ) ^ (v * I)‖ = 1 := by simp [norm_cpow_of_ne_zero r4, r5]
      simp_rw [norm_mul, r3, mul_one]
      exact mul_le_mul_of_nonneg_right r2 (norm_nonneg _)
    · have : v ∉ Function.support ψ := fun a ↦ h (subset_tsupport ψ a)
      simp at this ; simp [this, bound]

  · suffices h : Continuous bound by exact h.integrable_of_hasCompactSupport ψ.h2.norm.mul_left
    have := ψ.h1.continuous ; fun_prop
  · apply Eventually.of_forall ; intro t
    apply Tendsto.mul_const
    apply Tendsto.mul_const
    refine (hG (1 + t * I) (by simp)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun x (hx : 1 < x) => by simp [hx.le])

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma limiting_fourier (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
      ∫ (t : ℝ), (G (1 + t * I)) * (ψ t) * x ^ (t * I) := by

  have l1 := limiting_fourier_lim1 hcheby ψ (by linarith)
  have l2 := limiting_fourier_lim2 A ψ hx
  have l3 := limiting_fourier_lim3 hG ψ hx
  apply tendsto_nhds_unique_of_eventuallyEq (l1.sub l2) l3
  simpa [eventuallyEq_nhdsWithin_iff] using! Eventually.of_forall (limiting_fourier_aux hG' hf ψ hx)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma limiting_cor_aux {f : ℝ → ℂ} : Tendsto (fun x : ℝ ↦ ∫ t, f t * x ^ (t * I)) atTop (𝓝 0) := by

  have l1 : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, x ^ (t * I) = exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx' t
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx'] ; ring_nf

  have l2 : ∀ᶠ x : ℝ in atTop, ∫ t, f t * x ^ (t * I) = ∫ t, f t * exp (log x * t * I) := by
    filter_upwards [l1] with x hx
    refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))

  simp_rw [tendsto_congr' l2]
  convert_to Tendsto (fun x => 𝓕 f (-Real.log x / (2 * π))) atTop (𝓝 0)
  · ext ; congr ; ext
    simp only [← ofReal_mul, mul_comm (f _), fourierChar, Circle.exp, ContinuousMap.coe_mk,
      innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, AddChar.coe_mk, mul_neg, ofReal_neg,
      neg_mul]
    congr 1
    rw [← neg_mul] ; congr 1 ; norm_cast ; field_simp <;> ring
  refine (Real.zero_at_infty_fourier f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
  exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma limiting_cor (ψ : CS 2 ℂ) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  apply limiting_cor_aux.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx using
    limiting_fourier hcheby hG hG' hf ψ hx |>.symm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma smooth_urysohn (a b c d : ℝ) (h1 : a < b) (h3 : c < d) : ∃ Ψ : ℝ → ℝ,
    (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
      Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 := by

  obtain ⟨ψ, l1, l2, l3, l4, -⟩ := smooth_urysohn_support_Ioo h1 h3
  refine ⟨ψ, l1, l2, l3, l4⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def exists_trunc : trunc := by
  choose ψ h1 h2 h3 h4 using smooth_urysohn (-2) (-1) (1) (2) (by linarith) (by linarith)
  exact ⟨⟨ψ, h1.of_le (by norm_cast), h2⟩, h3, h4⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma one_div_sub_one (n : ℕ) : 1 / (↑(n - 1) : ℝ) ≤ 2 / n := by
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 => { norm_cast ; rw [div_le_div_iff₀] <;> simp [mul_add] <;> linarith }

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma quadratic_pos (a b c x : ℝ) (ha : 0 < a) (hΔ : discrim a b c < 0) :
    0 < a * x ^ 2 + b * x + c := by
  have l1 : a * x ^ 2 + b * x + c = a * (x + b / (2 * a)) ^ 2 - discrim a b c / (4 * a) := by
    simp only [discrim]; field_simp; ring
  have l2 : 0 < - discrim a b c := by linarith
  rw [l1, sub_eq_add_neg, ← neg_div] ; positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def pp (a x : ℝ) : ℝ := a ^ 2 * (x + 1) ^ 2 + (1 - a) * (1 + a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def pp' (a x : ℝ) : ℝ := a ^ 2 * (2 * (x + 1))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma pp_pos {a : ℝ} (ha : a ∈ Ioo (-1) 1) (x : ℝ) : 0 < pp a x := by
  simp only [pp]
  have : 0 < 1 - a := by linarith [ha.2]
  have : 0 < 1 + a := by linarith [ha.1]
  positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma pp_deriv (a x : ℝ) : HasDerivAt (pp a) (pp' a x) x := by
  unfold pp pp'
  simpa using hasDerivAt_id x |>.add_const 1 |>.pow 2 |>.const_mul _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma pp_deriv_eq (a : ℝ) : deriv (pp a) = pp' a := by
  ext x ; exact pp_deriv a x |>.deriv

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma pp'_deriv (a x : ℝ) : HasDerivAt (pp' a) (a ^ 2 * 2) x := by
  simpa using! hasDerivAt_id x |>.add_const 1 |>.const_mul 2 |>.const_mul (a ^ 2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma pp'_deriv_eq (a : ℝ) : deriv (pp' a) = fun _ => a ^ 2 * 2 := by
  ext x ; exact pp'_deriv a x |>.deriv

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def hh (a t : ℝ) : ℝ := (t * (1 + (a * log t) ^ 2))⁻¹

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def hh' (a t : ℝ) : ℝ := - pp a (log t) * hh a t ^ 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma hh_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hh a t := by dsimp only [hh] ; positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma hh_le (a t : ℝ) (ht : 0 ≤ t) : |hh a t| ≤ t⁻¹ := by
  by_cases h0 : t = 0
  · simp [hh, h0]
  replace ht : 0 < t := lt_of_le_of_ne ht (by tauto)
  unfold hh
  rw [abs_inv, inv_le_inv₀ (by positivity) ht, abs_mul, abs_eq_self.mpr ht.le]
  convert_to! t * 1 ≤ _
  · simp
  apply mul_le_mul le_rfl ?_ zero_le_one ht.le
  rw [abs_eq_self.mpr (by positivity)]
  simp only [le_add_iff_nonneg_right]
  positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma hh_deriv (a : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (hh a) (hh' a t) t := by
  have e1 : t * (1 + (a * log t) ^ 2) ≠ 0 := mul_ne_zero ht (_root_.ne_of_lt (by positivity)).symm
  have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := Real.hasDerivAt_log ht
  have l4 : HasDerivAt (fun t : ℝ => a * log t) (a * t⁻¹) t := l5.const_mul _
  have l3 : HasDerivAt (fun t : ℝ => (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t := by
    convert! l4.pow 2 using 1 ; ring
  have l2 : HasDerivAt (fun t : ℝ => 1 + (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t :=
    l3.const_add _
  have l1 : HasDerivAt (fun t : ℝ => t * (1 + (a * log t) ^ 2))
      (1 + 2 * a ^ 2 * log t + a ^ 2 * log t ^ 2) t := by
    convert! (hasDerivAt_id' t).mul l2 using 1; field_simp; ring
  convert! l1.inv e1 using 1; simp only [hh', pp, hh]; field_simp; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma hh_continuous (a : ℝ) : ContinuousOn (hh a) (Ioi 0) :=
  fun t (ht : 0 < t) => (hh_deriv a ht.ne.symm).continuousAt.continuousWithinAt

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma hh'_nonpos {a x : ℝ} (ha : a ∈ Ioo (-1) 1) : hh' a x ≤ 0 := by
  have := pp_pos ha (log x)
  simp only [hh', neg_mul, Left.neg_nonpos_iff, ge_iff_le]
  positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma hh_antitone {a : ℝ} (ha : a ∈ Ioo (-1) 1) : AntitoneOn (hh a) (Ioi 0) := by
  have l1 x (hx : x ∈ interior (Ioi 0)) :
      HasDerivWithinAt (hh a) (hh' a x) (interior (Ioi 0)) x := by
    have : x ≠ 0 := by contrapose! hx ; simp [hx]
    exact (hh_deriv a this).hasDerivWithinAt
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (hh_continuous _) l1
    (fun x _ => hh'_nonpos ha)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def gg (x i : ℝ) : ℝ := 1 / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma gg_of_hh {x : ℝ} (hx : x ≠ 0) (i : ℝ) : gg x i = x⁻¹ * hh (1 / (2 * π)) (i / x) := by
  simp only [gg, hh]
  field_simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma gg_l1 {x : ℝ} (hx : 0 < x) (n : ℕ) : |gg x n| ≤ 1 / n := by
  simp only [gg_of_hh hx.ne.symm, one_div, mul_inv_rev, abs_mul]
  apply mul_le_mul le_rfl (hh_le _ _ (by positivity)) (by positivity) (by positivity) |>.trans
    (le_of_eq ?_)
  simp [abs_inv, abs_eq_self.mpr hx.le] ; field_simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma gg_le_one (i : ℕ) : gg x i ≤ 1 := by
  by_cases hi : i = 0 <;> simp only [gg, hi, CharP.cast_eq_zero, div_zero, one_div, mul_inv_rev,
    zero_div, Real.log_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, inv_one, mul_one, zero_le_one]
  have l1 : 1 ≤ (i : ℝ) := by simp ; omega
  have l2 : 1 ≤ 1 + (π⁻¹ * 2⁻¹ * Real.log (↑i / x)) ^ 2 := by
    simp only [le_add_iff_nonneg_right] ; positivity
  rw [← mul_inv] ; apply inv_le_one_of_one_le₀ ; simpa using mul_le_mul l1 l2 zero_le_one (by simp)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma one_div_two_pi_mem_Ioo : 1 / (2 * π) ∈ Ioo (-1) 1 := by
  constructor
  · trans 0
    · linarith
    · positivity
  · rw [div_lt_iff₀ (by positivity)]
    convert_to! 1 * 1 < 2 * π
    · simp
    · simp
    apply mul_lt_mul one_lt_two ?_ zero_lt_one zero_le_two
    trans 2
    · exact one_le_two
    · exact two_le_pi

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma sum_telescopic (a : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range n, (a (i + 1) - a i) = a n - a 0 := by
  apply Finset.sum_range_sub

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma cancel_aux {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤ g (n - 1) * (C * n) + (C * (↑(n - 1 - 1) + 1) * g 0
      - C * (↑(n - 1 - 1) + 1) * g (n - 1) -
    ((n - 1 - 1) • (C * g 0) - ∑ x ∈ Finset.range (n - 1 - 1), C * g (x + 1))) := by

  have l1 (n : ℕ) :
      (g n - g (n + 1)) * ∑ i ∈ Finset.range (n + 1), f i ≤ (g n - g (n + 1)) * (C * (n + 1)) := by
    apply mul_le_mul le_rfl (by simpa using! hf' (n + 1)) (Finset.sum_nonneg (fun n _ ↦ hf n)) ?_
    simp only [sub_nonneg] ; apply hg' ; simp
  have l2 (x : ℕ) : C * (↑(x + 1) + 1) - C * (↑x + 1) = C := by simp ; ring
  have l3 (n : ℕ) : 0 ≤ cumsum f n := Finset.sum_nonneg (fun n _ ↦ hf n)

  convert_to ∑ i ∈ Finset.range n, (g i) • (f i) ≤ _
  · simp [mul_comm]
  rw [Finset.sum_range_by_parts, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp_rw [← neg_smul, neg_sub, smul_eq_mul]
  apply _root_.add_le_add
  · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
  · apply Finset.sum_le_sum (fun n _ => l1 n) |>.trans
    convert_to! ∑ i ∈ Finset.range (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) ≤ _
    · congr ; ext i ; simp ; ring
    rw [Finset.sum_range_by_parts]
    simp_rw [Finset.sum_range_sub', l2, smul_sub, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range]
    apply le_of_eq ; ring_nf

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, a (i + 1) = (∑ i ∈ Finset.range (n + 1), a i) - a 0 := by
  have := Finset.sum_range_sub a n
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at this
  rw [Finset.sum_range_succ, this] ; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma cancel_aux' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤
        C * n * g (n - 1)
      + C * cumsum g (n - 1 - 1 + 1)
      - C * (↑(n - 1 - 1) + 1) * g (n - 1)
      := by
  have := cancel_aux hf hg hf' hg' n
  simp only [nsmul_eq_mul, ← Finset.mul_sum, sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma cancel_main {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) (hn : 2 ≤ n) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  convert! cancel_aux' hf hg hf' hg' n using 1
  match n with
  | n + 2 => simp only [cumsum_succ] ; push_cast ; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma cancel_main' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, Finset.range_one,
    Finset.sum_singleton, hf0, Nat.cast_one, mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n + 2 => convert! cancel_aux' hf hg hf' hg' (n + 2) using 1 ; simp [cumsum_succ] ; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem sum_le_integral {x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : AntitoneOn f (Ioc x₀ (x₀ + n)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + n))) :
    (∑ i ∈ Finset.range n, f (x₀ + ↑(i + 1))) ≤ ∫ x in x₀..x₀ + n, f x := by

  cases n with simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, add_zero,
      lt_self_iff_false, not_false_eq_true,
    Ioc_eq_empty, Finset.range_zero, Nat.cast_add, Nat.cast_one, Finset.sum_empty,
    intervalIntegral.integral_same, le_refl] at hf ⊢
  | succ n =>
  have : Finset.range (n + 1) = {0} ∪ Finset.Ico 1 (n + 1) := by
    ext i ; by_cases hi : i = 0 <;> simp [hi] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, and_true, not_false_eq_true,
    Finset.sum_insert, CharP.cast_eq_zero, zero_add, ge_iff_le]

  have l4 : IntervalIntegrable f volume x₀ (x₀ + 1) := by
    apply IntegrableOn.intervalIntegrable
    simp only [le_add_iff_nonneg_right, zero_le_one, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc le_rfl
    simp
  have l5 x (hx : x ∈ Ioc x₀ (x₀ + 1)) : (fun x ↦ f (x₀ + 1)) x ≤ f x := by
    rcases hx with ⟨hx1, hx2⟩
    refine hf ⟨hx1, by linarith⟩ ⟨by linarith, by linarith⟩ hx2
  have l6 : ∫ x in x₀..x₀ + 1, f (x₀ + 1) = f (x₀ + 1) := by simp

  have l1 : f (x₀ + 1) ≤ ∫ x in x₀..x₀ + 1, f x := by
    rw [← l6] ; apply intervalIntegral.integral_mono_ae_restrict (by linarith) (by simp) l4
    apply eventually_of_mem _ l5
    have : (Ioc x₀ (x₀ + 1))ᶜ ∩ Icc x₀ (x₀ + 1) = {x₀} := by simp [← sdiff_eq_compl_inter]
    rw [mem_ae_iff, Measure.restrict_apply measurableSet_Ioc.compl, this]
    simp

  have l2 : AntitoneOn (fun x ↦ f (x₀ + x)) (Icc 1 ↑(n + 1)) := by
    intro u ⟨hu1, _⟩ v ⟨_, hv2⟩ huv ; push_cast at hv2
    refine hf ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> linarith

  have l3 := @AntitoneOn.sum_le_integral_Ico 1 (n + 1) (fun x => f (x₀ + x)) (by simp)
    (by simpa using l2)

  simp only [Nat.cast_add, Nat.cast_one, intervalIntegral.integral_comp_add_left] at l3
  convert! _root_.add_le_add l1 l3

  have := @intervalIntegral.integral_comp_mul_add ℝ _ _ 1 (n + 1) 1 f one_ne_zero x₀
  rw [intervalIntegral.integral_add_adjacent_intervals]
  · exact l4
  · apply IntegrableOn.intervalIntegrable
    simp only [add_le_add_iff_left, le_add_iff_nonneg_left, Nat.cast_nonneg, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc
    · linarith
    · simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma hh_integrable_aux (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0)) ∧
    (∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π) := by

  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simp only [hh]

  let g (x : ℝ) := (a * c / b) * Real.arctan (b * log (x / c))
  let g₀ (x : ℝ) := if x = 0 then ((a * c / b) * (- (π / 2))) else g x
  let g' (x : ℝ) := a * (x / c * (1 + (b * Real.log (x / c)) ^ 2))⁻¹

  have l3 (x) (hx : 0 < x) : HasDerivAt Real.log x⁻¹ x := by apply Real.hasDerivAt_log (by linarith)
  have l4 (x) : HasDerivAt (fun t => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have l2 (x) (hx : 0 < x) : HasDerivAt (fun t => log (t / c)) x⁻¹ x := by
    have := @HasDerivAt.comp _ _ _ _ _ _ (fun t => t / c) _ _ _  (l3 (x / c) (by positivity)) (l4 x)
    convert! this using 1 ; field_simp
  have l5 (x) (hx : 0 < x) := (l2 x hx).const_mul b
  have l1 (x) (hx : 0 < x) := (l5 x hx).arctan
  have l6 (x) (hx : 0 < x) : HasDerivAt g (g' x) x := by
    convert! (l1 x hx).const_mul (a * c / b) using 1
    simp only [g']
    field_simp
  have key (x) (hx : 0 < x) : HasDerivAt g₀ (g' x) x := by
    apply (l6 x hx).congr_of_eventuallyEq
    apply eventually_of_mem <| Ioi_mem_nhds hx
    intro y (hy : 0 < y)
    simp [g₀, hy.ne.symm]

  have k1 : Tendsto g₀ atTop (𝓝 ((a * c / b) * (π / 2))) := by
    have : g =ᶠ[atTop] g₀ := by
      apply eventually_of_mem (Ioi_mem_atTop 0)
      intro y (hy : 0 < y)
      simp [g₀, hy.ne.symm]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atTop hb
    apply tendsto_log_atTop.comp
    apply Tendsto.atTop_div_const hc
    apply tendsto_id

  have k2 : Tendsto g₀ (𝓝[>] 0) (𝓝 (g₀ 0)) := by
    have : g =ᶠ[𝓝[>] 0] g₀ := by
      apply eventually_of_mem self_mem_nhdsWithin
      intro x (hx : 0 < x) ; simp [g₀, hx.ne.symm]
    simp only [g₀]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atBot hb
    apply tendsto_log_nhdsGT_zero.comp
    rw [Metric.tendsto_nhdsWithin_nhdsWithin]
    intro ε hε
    refine ⟨c * ε, by positivity, fun x hx1 hx2 => ⟨?_, ?_⟩⟩
    · simp only [mem_Ioi] at hx1 ⊢ ; positivity
    · simp only [dist_zero_right, norm_eq_abs, norm_div, abs_eq_self.mpr hc.le] at hx2 ⊢
      rwa [div_lt_iff₀ hc, mul_comm]

  have k3 : ContinuousWithinAt g₀ (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    rw [Metric.tendsto_nhdsWithin_nhds] at k2
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := k2 ε hε
    refine ⟨δ,hδ,?_⟩
    intro x
    intro (hx : 0 ≤ x)
    have := le_iff_lt_or_eq.mp hx
    cases this with
    | inl hx => exact h hx
    | inr hx => simp [g₀, hx.symm, hε]

  have k4 : ∀ x ∈ Ioi 0, 0 ≤ g' x := by
    intro x (hx : 0 < x) ; simp only [mul_inv_rev, inv_div, g'] ; positivity

  constructor
  · convert_to IntegrableOn g' _
    exact integrableOn_Ioi_deriv_of_nonneg k3 key k4 k1
  · have := integral_Ioi_of_hasDerivAt_of_nonneg k3 key k4 k1
    simp only [mul_inv_rev, inv_div, mul_neg, ↓reduceIte, sub_neg_eq_add, g', g₀] at this ⊢
    convert this using 1 ; field_simp ; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma hh_integrable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0) :=
  hh_integrable_aux ha hb hc |>.1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma hh_integral (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π :=
  hh_integrable_aux ha hb hc |>.2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma hh_integral' : ∫ t in Ioi 0, hh (1 / (2 * π)) t = 2 * π ^ 2 := by
  have := hh_integral (a := 1) (b := 1 / (2 * π)) (c := 1)
    (by positivity) (by positivity) (by positivity)
  convert this using 1 <;> simp ; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma bound_sum_log {C : ℝ} (hf0 : f 0 = 0) (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let ggg (i : ℕ) : ℝ := if i = 0 then 1 else gg x i

  have l0 : x ≠ 0 := by linarith
  have l1 i : 0 ≤ ggg i := by by_cases hi : i = 0 <;> simp only [gg, one_div, mul_inv_rev, hi,
    ↓reduceIte, zero_le_one, ggg] ; positivity
  have l2 : Antitone ggg := by
    intro i j hij ; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, hi,
      le_refl, ggg]
    · exact gg_le_one _
    · omega
    · simp only [gg_of_hh l0]
      gcongr
      apply hh_antitone one_div_two_pi_mem_Ioo
      · simp only [mem_Ioi] ; positivity
      · simp only [mem_Ioi] ; positivity
      · gcongr
  have l3 : 0 ≤ C := by simpa [cumsum, hf0] using hf 1

  have l4 : 0 ≤ ∫ (t : ℝ) in Ioi 0, hh (π⁻¹ * 2⁻¹) t :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx => hh_nonneg _ (LT.lt.le hx))

  have l5 {n : ℕ} : AntitoneOn (fun t ↦ x⁻¹ * hh (1 / (2 * π)) (t / x)) (Ioc 0 n) := by
    intro u ⟨hu1, _⟩ v ⟨hv1, _⟩ huv
    simp only
    apply mul_le_mul le_rfl ?_ (hh_nonneg _ (by positivity)) (by positivity)
    apply hh_antitone one_div_two_pi_mem_Ioo (by simp only [mem_Ioi] ; positivity)
      (by simp only [mem_Ioi] ; positivity)
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr huv

  have l6 {n : ℕ} : IntegrableOn (fun t ↦ x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (Icc 0 n) volume := by
    apply IntegrableOn.mono_set
      (hh_integrable (by positivity) (by positivity) (by positivity)) Icc_subset_Ici_self

  apply Real.tsum_le_of_sum_range_le (fun n => by positivity) ; intro n
  convert_to! ∑ i ∈ Finset.range n, ‖f i‖ * ggg i ≤ _
  · congr ; ext i
    by_cases hi : i = 0
    · simp [hi, hf0]
    · simp only [gg, hi, ↓reduceIte, ggg]
      field_simp

  apply cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n |>.trans
  gcongr ; simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]

  by_cases hn : n = 0
  · simp only [hn, Finset.range_zero, Finset.sum_empty] ; positivity
  replace hn : 0 < n := by omega
  have : Finset.range n = {0} ∪ Finset.Ico 1 n := by
    ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    false_and, not_false_eq_true, Finset.sum_insert, ↓reduceIte, add_le_add_iff_left, ge_iff_le]
  convert_to! ∑ x_1 ∈ Finset.Ico 1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) ≤ _
  · apply Finset.sum_congr rfl (fun i hi => ?_)
    simp at hi
    have : i ≠ 0 := by omega
    simp [this]
  simp_rw [Finset.sum_Ico_eq_sum_range, add_comm 1]
  have := @sum_le_integral 0 (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (n - 1)
    (by simpa using l5) (by simpa using l6)
  simp only [zero_add] at this
  apply this.trans
  rw [@intervalIntegral.integral_comp_div ℝ _ _ 0 ↑(n - 1) x (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t)) l0]
  simp only [zero_div, intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ l0, one_mul]
  have : (0 : ℝ) ≤ ↑(n - 1) / x := by positivity
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simp only [this, ↓reduceIte, uIoc_of_le, smul_eq_mul, one_mul, ge_iff_le]
  apply integral_mono_measure
  · apply Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  · apply eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
    intro x (hx : 0 < x)
    apply hh_nonneg _ hx.le
  · have := (@hh_integrable 1 (1 / (2 * π)) 1 (by positivity) (by positivity) (by positivity))
    simpa using! this.mono_set Ioi_subset_Ici_self

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma bound_sum_log0 {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let f0 i := if i = 0 then 0 else f i
  have l1 : chebyWith C f0 := by
    intro n ; refine Finset.sum_le_sum (fun i _ => ?_) |>.trans (hf n)
    by_cases hi : i = 0 <;> simp [hi, f0]
  have l2 i : ‖f i‖ / i = ‖f0 i‖ / i := by by_cases hi : i = 0 <;> simp [hi, f0]
  simp_rw [l2] ; apply bound_sum_log rfl l1 hx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma bound_sum_log' {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤ C * (1 + 2 * π ^ 2) := by
  simpa only [hh_integral'] using bound_sum_log0 hf hx

variable (f x) in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma summable_fourier_aux (ψ : W21) (i : ℕ) :
    ‖f i / i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖ ≤
      W21.norm ψ * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
  convert! mul_le_mul_of_nonneg_left (decay_bounds_key ψ (1 / (2 * π) * log (i / x)))
    (norm_nonneg (f i / i)) using 1
  · simp
  · change _ = _ * (W21.norm ψ * _)
    simp only [W21.norm, mul_inv_rev, one_div, Complex.norm_div, RCLike.norm_natCast]
    ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma summable_fourier (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) l6
    (by simpa using l5.const_smul (W21.norm ψ))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma bound_I1 (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
    W21.norm ψ • ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ := by

  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  have l1 : Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
    exact summable_fourier x hx ψ hcheby
  apply (norm_tsum_le_tsum_norm l1).trans
  simpa only [← Summable.tsum_const_smul _ l5] using!
    Summable.tsum_mono l1 (by simpa using l5.const_smul (W21.norm ψ)) l6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma bound_I1' {C : ℝ} (x : ℝ) (hx : 1 ≤ x) (ψ : W21) (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
      W21.norm ψ * C * (1 + 2 * π ^ 2) := by

  apply bound_I1 x (by linarith) ψ ⟨_, hcheby⟩ |>.trans
  rw [smul_eq_mul, mul_assoc]
  apply mul_le_mul le_rfl (bound_sum_log' hcheby hx) ?_ W21.norm_nonneg
  apply tsum_nonneg (fun i => by positivity)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma bound_I2 (x : ℝ) (ψ : W21) :
    ‖∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤ W21.norm ψ * (2 * π ^ 2) := by

  have key a : ‖𝓕 (ψ : ℝ → ℂ) (a / (2 * π))‖ ≤ W21.norm ψ * (1 + (a / (2 * π)) ^ 2)⁻¹ :=
    decay_bounds_key ψ _
  have twopi : 0 ≤ 2 * π := by simp [pi_nonneg]
  have l3 : Integrable (fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div (by norm_num [pi_ne_zero])
  have l2 : IntegrableOn (fun i ↦ W21.norm ψ * (1 + (i / (2 * π)) ^ 2)⁻¹) (Ici (-Real.log x)) := by
    exact (l3.const_mul _).integrableOn
  have l1 : IntegrableOn (fun i ↦ ‖𝓕 (ψ : ℝ → ℂ) (i / (2 * π))‖) (Ici (-Real.log x)) := by
    refine ((l3.const_mul (W21.norm ψ)).mono' ?_ ?_).integrableOn
    · exact ((continuous_FourierIntegral ψ).comp (continuous_id.div_const (2 * π))).norm.aestronglyMeasurable
    · simp only [norm_norm, key] ; simp
  have l5 : 0 ≤ᵐ[volume] fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹ := by
    apply Eventually.of_forall ; intro x ; positivity
  refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono l1 l2 key).trans ?_
  rw [integral_const_mul] ; gcongr
  · apply W21.norm_nonneg
  refine (setIntegral_le_integral l3 l5).trans ?_
  rw [Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) (2 * π)]
  simp [abs_eq_self.mpr twopi] ; ring_nf ; rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma bound_main {C : ℝ} (A : ℂ) (x : ℝ) (hx : 1 ≤ x) (ψ : W21)
    (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤
      W21.norm ψ * (C * (1 + 2 * π ^ 2) + ‖A‖ * (2 * π ^ 2)) := by

  have l1 := bound_I1' x hx ψ hcheby
  have l2 := mul_le_mul (le_refl ‖A‖) (bound_I2 x ψ) (by positivity) (by positivity)
  apply norm_sub_le _ _ |>.trans ; rw [norm_mul]
  convert _root_.add_le_add l1 l2 using 1 ; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma limiting_cor_W21 (ψ : W21) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  let S1 x (ψ : ℝ → ℂ) := ∑' (n : ℕ), f n / ↑n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑n / x))
  let S2 x (ψ : ℝ → ℂ) := ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))
  let S x ψ := S1 x ψ - S2 x ψ ; change Tendsto (fun x ↦ S x ψ) atTop (𝓝 0)

  obtain g := exists_trunc
  let Ψ R := g.scale R * ψ
  have key R : Tendsto (fun x ↦ S x (Ψ R)) atTop (𝓝 0) := limiting_cor (Ψ R) hf hcheby hG hG'

  obtain ⟨C, hcheby⟩ := hcheby
  have hC : 0 ≤ C := by
    have : ‖f 0‖ ≤ C := by simpa [cumsum] using hcheby 1
    have : 0 ≤ ‖f 0‖ := by positivity
    linarith
  have key2 : Tendsto (fun R ↦ W21.norm (ψ - Ψ R)) atTop (𝓝 0) := W21_approximation ψ g
  simp_rw [Metric.tendsto_nhds] at key key2 ⊢ ; intro ε hε
  let M := C * (1 + 2 * π ^ 2) + ‖(A : ℂ)‖ * (2 * π ^ 2)
  obtain ⟨R, hRψ⟩ := (key2 ((ε / 2) / (1 + M)) (by positivity)).exists
  simp only [dist_zero_right, Real.norm_eq_abs, abs_eq_self.mpr W21.norm_nonneg] at hRψ key

  filter_upwards [eventually_ge_atTop 1, key R (ε / 2) (by positivity)] with x hx key

  have key3 : ‖S x (ψ - Ψ R)‖ < ε / 2 := by
    have : ‖S x _‖ ≤ _ * M := @bound_main f C A x hx (ψ - Ψ R) hcheby
    apply this.trans_lt
    apply (mul_le_mul (d := 1 + M) le_rfl (by simp) (by positivity) W21.norm_nonneg).trans_lt
    have : 0 < 1 + M := by positivity
    convert! (mul_lt_mul_iff_left₀ this).mpr hRψ using 1 ; field_simp

  have S1_sub_1 x : 𝓕 (⇑ψ - ⇑(Ψ R)) x = 𝓕 (ψ : ℝ → ℂ) x - 𝓕 ⇑(Ψ R) x := by
    have l1 : AEStronglyMeasurable (fun x_1 : ℝ ↦ cexp (-(2 * ↑π * (↑x_1 * ↑x) * I))) volume := by
      refine (Continuous.mul ?_ continuous_const).neg.cexp.aestronglyMeasurable
      apply continuous_const.mul <| contDiff_ofReal.continuous.mul continuous_const
    simp only [Real.fourier_eq', neg_mul, RCLike.inner_apply', conj_trivial, ofReal_neg,
      ofReal_mul, ofReal_ofNat, Pi.sub_apply, smul_eq_mul, mul_sub]
    apply integral_sub
    · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [Complex.norm_exp]
    · apply (Ψ R : W21) |>.hf |>.bdd_mul (c := 1) l1
      simp [Complex.norm_exp]

  have S1_sub : S1 x (ψ - Ψ R) = S1 x ψ - S1 x (Ψ R) := by
    simp only [one_div, mul_inv_rev, S1_sub_1, mul_sub, S1] ; apply Summable.tsum_sub
    · have := summable_fourier x (by positivity) ψ ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this
    · have := summable_fourier x (by positivity) (Ψ R) ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using! this

  have S2_sub : S2 x (ψ - Ψ R) = S2 x ψ - S2 x (Ψ R) := by
    simp only [S1_sub_1, S2] ; rw [integral_sub]
    · ring
    · exact ψ.integrable_fourier (by positivity) |>.restrict
    · exact (Ψ R : W21).integrable_fourier (by positivity) |>.restrict

  have S_sub : S x (ψ - Ψ R) = S x ψ - S x (Ψ R) := by simp [S, S1_sub, S2_sub] ; ring
  simpa [S_sub, Ψ] using norm_add_le _ _ |>.trans_lt (_root_.add_lt_add key3 key)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma limiting_cor_schwartz (ψ : 𝓢(ℝ, ℂ)) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) :=
  limiting_cor_W21 ψ hf hcheby hG hG'

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma fourier_surjection_on_schwartz (f : 𝓢(ℝ, ℂ)) : ∃ g : 𝓢(ℝ, ℂ), 𝓕 g = f := by
  refine ⟨𝓕⁻ f, ?_⟩
  exact FourierTransform.fourier_fourierInv_eq f

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def toSchwartz (f : ℝ → ℂ) (h1 : ContDiff ℝ ∞ f)
    (h2 : HasCompactSupport f) : 𝓢(ℝ, ℂ) where
  toFun := f
  smooth' := h1
  decay' k n := by
    have l1 : Continuous (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by
      have : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h1.iteratedFDeriv_right (mod_cast le_top)
      exact Continuous.mul (by continuity) this.continuous.norm
    have l2 : HasCompactSupport (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
      (h2.iteratedFDeriv _).norm.mul_left
    simpa using l1.bounded_above_of_compact_support l2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
@[simp] lemma toSchwartz_apply (f : ℝ → ℂ) {h1 h2 x} : SchwartzMap.mk f h1 h2 x = f x := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma comp_exp_support0 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in 𝓝 0, Ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl 0 <| mem_Ioi.mp (hplus h))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma comp_exp_support1 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in atBot, Ψ (exp x) = 0 :=
  Real.tendsto_exp_atBot <| comp_exp_support0 hplus

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma comp_exp_support2 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ) :
    ∀ᶠ (x : ℝ) in atTop, (Ψ ∘ rexp) x = 0 := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp
  exact Real.tendsto_exp_atTop hsupp.2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem comp_exp_support {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) : HasCompactSupport (Ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop]
  exact ⟨comp_exp_support1 hplus, comp_exp_support2 hsupp⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma wiener_ikehara_smooth_aux (l0 : Continuous Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) (x : ℝ) (hx : 0 < x) :
    ∫ (u : ℝ) in Ioi (-Real.log x), ↑(rexp u) * Ψ (rexp u) = ∫ (y : ℝ) in Ioi (1 / x), Ψ y := by

  have l1 : ContinuousOn rexp (Ici (-Real.log x)) := by fun_prop
  have l2 : Tendsto rexp atTop atTop := Real.tendsto_exp_atTop
  have l3 t (_ : t ∈ Ioi (-log x)) : HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
    (Real.hasDerivAt_exp t).hasDerivWithinAt
  have l4 : ContinuousOn Ψ (rexp '' Ioi (-Real.log x)) := by fun_prop
  have l5 : IntegrableOn Ψ (rexp '' Ici (-Real.log x)) volume :=
    (l0.integrable_of_hasCompactSupport hsupp).integrableOn
  have l6 : IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-Real.log x)) volume := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
    change HasCompactSupport (rexp • (Ψ ∘ rexp))
    exact (comp_exp_support hsupp hplus).smul_left
  have := MeasureTheory.integral_deriv_smul_comp_Ioi l1 l2 l3 l4 l5 l6
  simpa [Real.exp_neg, Real.exp_log hx] using this

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem wiener_ikehara_smooth_sub (h1 : Integrable Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    Tendsto (fun x ↦ (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
  apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε

  have l1 : Integrable (indicator (Ioi x⁻¹) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  have l2 : Integrable (indicator (Ioi 0) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi

  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← mul_sub, ← integral_sub l1 l2]
  simp only [mul_eq_zero, ofReal_eq_zero]
  right
  apply MeasureTheory.integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro t
  simp only [Pi.zero_apply]

  have hε' : 0 < ε⁻¹ := by positivity
  have hx : 0 < x := by linarith
  have hx' : 0 < x⁻¹ := by positivity
  have hεx : x⁻¹ < ε := (inv_lt_comm₀ hε hx).mp hxε

  have l3 : Ioi 0 = Ioc 0 x⁻¹ ∪ Ioi x⁻¹ := by
    ext t ; simp only [mem_Ioi, mem_union, mem_Ioc] ; constructor <;> intro h
    · simp [h, le_or_gt]
    · cases h with
      | inl h => exact h.1
      | inr h => exact hx'.trans h
  have l4 : Disjoint (Ioc 0 x⁻¹) (Ioi x⁻¹) := by simp
  have l5 := Set.indicator_union_of_disjoint l4 Ψ
  rw [l3, l5]
  simp only
  rw [add_comm, sub_add_cancel_left]
  by_cases ht : t ∈ Ioc 0 x⁻¹
  · simp only [ht, indicator_of_mem, neg_eq_zero]
    apply hh ; simp only [mem_Ioc, dist_zero_right, norm_eq_abs] at ht ⊢
    apply hεx.trans_le'
    rw [abs_le] ; constructor <;> linarith
  simp [ht]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma wiener_ikehara_smooth (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x - A * ∫ y in Set.Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  let h (x : ℝ) : ℂ := rexp (2 * π * x) * Ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ (fun x : ℝ => (rexp (2 * π * x))) := (contDiff_const.mul contDiff_id).exp
    exact (contDiff_ofReal.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    have : 2 * π ≠ 0 := by simp [pi_ne_zero]
    simpa using! (comp_exp_support hsupp hplus).comp_smul this |>.mul_left
  obtain ⟨g, hg⟩ := fourier_surjection_on_schwartz (toSchwartz h h1 h2)

  have l1 {y} (hy : 0 < y) : y * Ψ y = 𝓕 g (1 / (2 * π) * Real.log y) := by
    simp only [one_div, mul_inv_rev, hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat,
      toSchwartz_apply, ofReal_inv, h]
    field_simp
    norm_cast
    rw [Real.exp_log hy]

  have key := limiting_cor_schwartz g hf hcheby hG hG'

  have l2 : ∀ᶠ x in atTop, ∑' (n : ℕ), f n / ↑n * 𝓕 g (1 / (2 * π) * Real.log (↑n / x)) =
      ∑' (n : ℕ), f n * Ψ (↑n / x) / x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr ; ext n
    by_cases hn : n = 0
    · simp [hn, (comp_exp_support0 hplus).self_of_nhds]
    rw [← l1 (by positivity)]
    have : (n : ℂ) ≠ 0 := by simpa using hn
    have : (x : ℂ) ≠ 0 := by simpa using hx.ne.symm
    simp only [ofReal_div, ofReal_natCast]
    field_simp

  have l3 : ∀ᶠ x in atTop, ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 g (u / (2 * π)) =
      ↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr 1
    simp only [hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat, toSchwartz_apply,
      ofReal_div, h]
    norm_cast ; field_simp; norm_cast
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx

  have l4 : Tendsto (fun x => (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by
    exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus

  simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma wiener_ikehara_smooth' (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) :=
  tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem set_integral_ofReal {f : ℝ → ℝ} {s : Set ℝ} : ∫ x in s, (f x : ℂ) = ∫ x in s, f x :=
  integral_ofReal

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma wiener_ikehara_smooth_real {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) := by

  let Ψ' := ofReal ∘ Ψ
  have l1 : ContDiff ℝ ∞ Ψ' := contDiff_ofReal.comp hsmooth
  have l2 : HasCompactSupport Ψ' := hsupp.comp_left rfl
  have l3 : closure (Function.support Ψ') ⊆ Ioi 0 := by rwa [Function.support_comp_eq] ; simp
  have key := (continuous_re.tendsto _).comp
    (@wiener_ikehara_smooth' A Ψ G f hf hcheby hG hG' l1 l2 l3)
  simp at key ; norm_cast at key

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma interval_approx_inf (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        ψ ≤ indicator (Ico a b) 1 ∧ b - a - ε ≤ ∫ y in Ioi 0, ψ y := by

  have l1 : Iio ((b - a) / 3) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds <| by
    rw [← sub_pos] at hab
    positivity
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < (b - a) / 3)
  have l2 : a < a + ε / 2 := by simp [hε]
  have l3 : b - ε / 2 < b := by simp [hε]
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · simp [h5, hab.ne, Icc_subset_Ioi_iff hab.le, ha]
  · exact h4.trans <| indicator_le_indicator_of_subset Ioo_subset_Ico_self (by simp)
  · have l4 : 0 ≤ b - a - ε := by linarith
    have l5 : Icc (a + ε / 2) (b - ε / 2) ⊆ Ioi 0 := by
      intro t ht
      simp only [mem_Icc, mem_Ioi] at ht ⊢
      exact ha.trans <| l2.trans_le <| ht.1
    have l6 : Icc (a + ε / 2) (b - ε / 2) ∩ Ioi 0 = Icc (a + ε / 2) (b - ε / 2) :=
      inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Icc (a + ε / 2) (b - ε / 2)) 1 y = b - a - ε := by
      simp only [measurableSet_Icc, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Icc]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7] ; apply setIntegral_mono ?_ l8 h3
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma interval_approx_sup (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        indicator (Ico a b) 1 ≤ ψ ∧ ∫ y in Ioi 0, ψ y ≤ b - a + ε := by

  have l1 : Iio (a / 2) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < a / 2)
  have l2 : a - ε / 2 < a := by linarith
  have l3 : b < b + ε / 2 := by linarith
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · have l4 : a - ε / 2 < b + ε / 2 := by linarith
    have l5 : ε / 2 < a := by linarith
    simp [h5, l4.ne, Icc_subset_Ioi_iff l4.le, l5]
  · apply le_trans ?_ h3
    apply indicator_le_indicator_of_subset Ico_subset_Icc_self (by simp)
  · have l4 : 0 ≤ b - a + ε := by linarith
    have l5 : Ioo (a - ε / 2) (b + ε / 2) ⊆ Ioi 0 := by intro t ht ; simp at ht ⊢ ; linarith
    have l6 : Ioo (a - ε / 2) (b + ε / 2) ∩ Ioi 0 = Ioo (a - ε / 2) (b + ε / 2) := inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Ioo (a - ε / 2) (b + ε / 2)) 1 y = b - a + ε := by
      simp only [measurableSet_Ioo, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Ioo]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume := (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7]
    refine setIntegral_mono l8 ?_ h4
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma WI_summable {f : ℕ → ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable (fun n => f n * g (n / x)) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  unfold Function.HasFiniteSupport
  simp only [Function.support_mul] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi => by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma WI_sum_le {f : ℕ → ℝ} {g₁ g₂ : ℝ → ℝ} (hf : 0 ≤ f) (hg : g₁ ≤ g₂) (hx : 0 < x)
    (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂) :
    (∑' n, f n * g₁ (n / x)) / x ≤ (∑' n, f n * g₂ (n / x)) / x := by
  apply div_le_div_of_nonneg_right ?_ hx.le
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hg _) (hf _))
    (WI_summable hg₁ hx) (WI_summable hg₂ hx)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma WI_sum_Iab_le {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) (hxb : 2 / b < x) :
    (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  have hb' : 0 < 2 / b := by positivity
  have hx : 0 < x := by linarith
  have hxb' : 2 < x * b := (div_lt_iff₀ hb).mp hxb
  have l1 (i : ℕ) (hi : i ∉ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) = 0 := by
    simp_all [le_div_iff₀ hx]
  have l2 (i : ℕ) (_ : i ∈ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) ≤ |f i| := by
    rw [abs_eq_self.mpr (hpos _)]
    convert_to _ ≤ f i * 1
    · ring
    apply mul_le_mul_of_nonneg_left ?_ (hpos _)
    by_cases hi : (i / x) ∈ (Ico a b) <;> simp [hi]
  rw [tsum_eq_sum l1, div_le_iff₀ hx, mul_assoc, mul_assoc]
  apply Finset.sum_le_sum l2 |>.trans
  have := hcheby ⌈b * x⌉₊ ; simp only [norm_real, norm_eq_abs] at this ; apply this.trans
  have : 0 ≤ C := by have := hcheby 1 ; simp only [cumsum, Finset.range_one, norm_real,
    Finset.sum_singleton, Nat.cast_one, mul_one] at this ; exact (abs_nonneg _).trans this
  refine mul_le_mul_of_nonneg_left ?_ this
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma WI_sum_Iab_le' {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  filter_upwards [eventually_gt_atTop (2 / b)] with x hx using WI_sum_Iab_le hpos hcheby hb hx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma le_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[>] b, a ≤ c) : a ≤ b := by
  apply le_of_forall_gt ; intro d hd
  have key : ∀ᶠ c in 𝓝[>] b, c < d := by
    apply eventually_of_mem (U := Iio d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Iio d, isOpen_Iio, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma ge_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[<] b, c ≤ a) : b ≤ a := by
  apply le_of_forall_lt ; intro d hd
  have key : ∀ᶠ c in 𝓝[<] b, c > d := by
    apply eventually_of_mem (U := Ioi d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Ioi d, isOpen_Ioi, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma WI_tendsto_aux (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => c / A - (b - a)) (𝓝[>] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [lt_div_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, Real.norm_eq_abs] at hx2 ⊢
    have : |x / A - (b - a)| = |x - A * (b - a)| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma WI_tendsto_aux' (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => (b - a) - c / A) (𝓝[<] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [div_lt_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, norm_eq_abs] at hx2 ⊢
    have : |(b - a) - x / A| = |A * (b - a) - x| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA, ← neg_sub, abs_neg]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem residue_nonneg {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n ↦ ↑(f n)) σ')) (hcheby : cheby fun n ↦ ↑(f n))
    (hG : ContinuousOn G {s | 1 ≤ s.re}) (hG' : EqOn G (fun s ↦ LSeries (fun n ↦ ↑(f n)) s - ↑A / (s - 1)) {s | 1 < s.re}) : 0 ≤ A := by
  let S (g : ℝ → ℝ) (x : ℝ) := (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_nonneg (tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))) hx
  obtain ⟨ε, ψ, h1, h2, h3, h4, -⟩ := (interval_approx_sup zero_lt_one one_lt_two).exists
  have key := @wiener_ikehara_smooth_real A G f ψ hf hcheby hG hG' h1 h2 h3
  have l2 : 0 ≤ ψ := by apply le_trans _ h4 ; apply indicator_nonneg ; simp
  have l1 : ∀ᶠ x in atTop, 0 ≤ S ψ x := hSnonneg l2
  have l3 : 0 ≤ A * ∫ (y : ℝ) in Ioi 0, ψ y := ge_of_tendsto key l1
  have l4 : 0 < ∫ (y : ℝ) in Ioi 0, ψ y := by
    have r1 : 0 ≤ᵐ[Measure.restrict volume (Ioi 0)] ψ := Eventually.of_forall l2
    have r2 : IntegrableOn (fun y ↦ ψ y) (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    have r3 : Ico 1 2 ⊆ Function.support ψ := by intro x hx ; have := h4 x ; simp [hx] at this ⊢ ; linarith
    have r4 : Ico 1 2 ⊆ Function.support ψ ∩ Ioi 0 := by
      simp only [subset_inter_iff, r3, true_and] ; apply Ico_subset_Icc_self.trans ; rw [Icc_subset_Ioi_iff] <;> linarith
    have r5 : 1 ≤ volume ((Function.support fun y ↦ ψ y) ∩ Ioi 0) := by convert! volume.mono r4 ; norm_num
    simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using! zero_lt_one.trans_le r5
  have := div_nonneg l3 l4.le ; field_simp at this ; exact this

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma WienerIkeharaInterval {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * (indicator (Ico a b) 1 (n / x))) / x) atTop (nhds (A * (b - a))) := by

  by_cases hab : a = b
  · simp [hab]
  replace hb : a < b := lt_of_le_of_ne hb hab ; clear hab

  let S (g : ℝ → ℝ) (x : ℝ) :=  (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    refine div_nonneg ?_ hx
    refine tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))
  have hA : 0 ≤ A := residue_nonneg hpos hf hcheby hG hG'

  let Iab : ℝ → ℝ := indicator (Ico a b) 1
  change Tendsto (S Iab) atTop (𝓝 (A * (b - a)))
  have hIab : HasCompactSupport Iab := by simpa [Iab, HasCompactSupport, tsupport, hb.ne] using isCompact_Icc
  have Iab_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ S Iab x := hSnonneg (indicator_nonneg (by simp))
  have Iab2 : IsBoundedUnder (· ≤ ·) atTop (S Iab) := by
    obtain ⟨C, hC⟩ := hcheby ; exact ⟨C * 2 * b, WI_sum_Iab_le' hpos hC (by linarith)⟩
  have Iab3 : IsBoundedUnder (· ≥ ·) atTop (S Iab) := ⟨0, Iab_nonneg⟩
  have Iab0 : IsCoboundedUnder (· ≥ ·) atTop (S Iab) := Iab2.isCoboundedUnder_ge
  have Iab1 : IsCoboundedUnder (· ≤ ·) atTop (S Iab) := Iab3.isCoboundedUnder_le

  have sup_le : limsup (S Iab) atTop ≤ A * (b - a) := by
    have l_sup : ∀ᶠ ε in 𝓝[>] 0, limsup (S Iab) atTop ≤ A * (b - a + ε) := by
      filter_upwards [interval_approx_sup ha hb] with ε ⟨ψ, h1, h2, h3, h4, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l6 : S Iab ≤ᶠ[atTop] S ψ := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h4 hx hIab h2
      have l5 : IsBoundedUnder (· ≤ ·) atTop (S ψ) := l1.isBoundedUnder_le
      have l3 : limsup (S Iab) atTop ≤ limsup (S ψ) atTop := limsup_le_limsup l6 Iab1 l5
      apply l3.trans ; rw [l1.limsup_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_sup
    apply le_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux a b key l_sup] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  have le_inf : A * (b - a) ≤ liminf (S Iab) atTop := by
    have l_inf : ∀ᶠ ε in 𝓝[>] 0, A * (b - a - ε) ≤ liminf (S Iab) atTop := by
      filter_upwards [interval_approx_inf ha hb] with ε ⟨ψ, h1, h2, h3, h5, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l2 : S ψ ≤ᶠ[atTop] S Iab := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h5 hx h2 hIab
      have l4 : IsBoundedUnder (· ≥ ·) atTop (S ψ) := l1.isBoundedUnder_ge
      have l3 : liminf (S ψ) atTop ≤ liminf (S Iab) atTop := liminf_le_liminf l2 l4 Iab0
      apply le_trans ?_ l3 ; rw [l1.liminf_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_inf
    apply ge_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux' a b key l_inf] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  have : liminf (S Iab) atTop ≤ limsup (S Iab) atTop := liminf_le_limsup Iab2 Iab3
  refine tendsto_of_liminf_eq_limsup ?_ ?_ Iab2 Iab3 <;> linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma le_floor_mul_iff (hb : 0 ≤ b) (hx : 0 < x) : n ≤ ⌊b * x⌋₊ ↔ n / x ≤ b := by
  rw [div_le_iff₀ hx, Nat.le_floor_iff] ; positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma lt_ceil_mul_iff (hx : 0 < x) : n < ⌈b * x⌉₊ ↔ n / x < b := by
  rw [div_lt_iff₀ hx, Nat.lt_ceil]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma ceil_mul_le_iff (hx : 0 < x) : ⌈a * x⌉₊ ≤ n ↔ a ≤ n / x := by
  rw [le_div_iff₀ hx, Nat.ceil_le]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma mem_Icc_iff_div (hb : 0 ≤ b) (hx : 0 < x) : n ∈ Finset.Icc ⌈a * x⌉₊ ⌊b * x⌋₊ ↔ n / x ∈ Icc a b := by
  rw [Finset.mem_Icc, mem_Icc, ceil_mul_le_iff hx, le_floor_mul_iff hb hx]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma mem_Ico_iff_div (hx : 0 < x) : n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊ ↔ n / x ∈ Ico a b := by
  rw [Finset.mem_Ico, mem_Ico, ceil_mul_le_iff hx, lt_ceil_mul_iff hx]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma tsum_indicator {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n, f n * (indicator (Ico a b) 1 (n / x)) = ∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
  have l1 : ∀ n ∉ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n * indicator (Ico a b) 1 (↑n / x) = 0 := by
    simp [mem_Ico_iff_div hx] ; tauto
  rw [tsum_eq_sum l1] ; apply Finset.sum_congr rfl ; simp only [mem_Ico_iff_div hx] ; intro n hn ; simp [hn]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma WienerIkeharaInterval_discrete {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n) / x) atTop (nhds (A * (b - a))) := by
  apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [tsum_indicator hx]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma WienerIkeharaInterval_discrete' {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ico ⌈a * N⌉₊ ⌈b * N⌉₊, f n) / N) atTop (nhds (A * (b - a))) :=
  WienerIkeharaInterval_discrete hpos hf hcheby hG hG' ha hb |>.comp tendsto_natCast_atTop_atTop

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma tendsto_mul_ceil_div :
    Tendsto (fun (p : ℝ × ℕ) => ⌈p.1 * p.2⌉₊ / (p.2 : ℝ)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds] ; intro δ hδ
  have l1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (δ / 2) := inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
  have l2 : ∀ᶠ N : ℕ in atTop, 1 ≤ δ / 2 * N := by
    apply Tendsto.eventually_ge_atTop
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [l1.prod_mk l2] with (ε, N) ⟨⟨hε, h1⟩, h2⟩ ; dsimp only at *
  have l3 : 0 < (N : ℝ) := by
    simp only [Nat.cast_pos, Nat.pos_iff_ne_zero] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
  have l5 : 0 ≤ ε * ↑N := by positivity
  have l6 : ε * N ≤ δ / 2 * N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
  simp only [dist_zero_right, norm_div, RCLike.norm_natCast, div_lt_iff₀ l3, gt_iff_lt]
  convert (Nat.ceil_lt_add_one l5).trans_le (add_le_add l6 h2) using 1 ; ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def S (f : ℕ → 𝕜) (ε : ℝ) (N : ℕ) : 𝕜 := (∑ n ∈ Finset.Ico ⌈ε * N⌉₊ N, f n) / N

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma S_sub_S {f : ℕ → 𝕜} {ε : ℝ} {N : ℕ} (hε : ε ≤ 1) : S f 0 N - S f ε N = cumsum f ⌈ε * N⌉₊ / N := by
  have hceilN : ⌈ε * N⌉₊ ≤ N := by
    simp only [Nat.ceil_le]
    exact mul_le_of_le_one_left N.cast_nonneg hε
  have r1 : Finset.range N = Finset.range ⌈ε * N⌉₊ ∪ Finset.Ico ⌈ε * N⌉₊ N := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have r2 : Disjoint (Finset.range ⌈ε * N⌉₊) (Finset.Ico ⌈ε * N⌉₊ N) := by
    rw [Finset.range_eq_Ico] ; apply Finset.Ico_disjoint_Ico_consecutive
  simp [S, r1, Finset.sum_union r2, cumsum, add_div]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma tendsto_S_S_zero {f : ℕ → ℝ} (hpos : 0 ≤ f) (hcheby : cheby f) :
    TendstoUniformlyOnFilter (S f) (S f 0) (𝓝[>] 0) atTop := by
  rw [Metric.tendstoUniformlyOnFilter_iff] ; intro δ hδ
  obtain ⟨C, hC⟩ := hcheby
  have l1 : ∀ᶠ (p : ℝ × ℕ) in 𝓝[>] 0 ×ˢ atTop, C * ⌈p.1 * p.2⌉₊ / p.2 < δ := by
    have r1 := tendsto_mul_ceil_div.const_mul C
    simp only [mul_div_assoc', mul_zero] at r1 ; exact r1 (Iio_mem_nhds hδ)
  have : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
  filter_upwards [l1, Eventually.prod_inl this _] with (ε, N) h1 h2
  have l2 : ‖cumsum f ⌈ε * ↑N⌉₊ / ↑N‖ ≤ C * ⌈ε * N⌉₊ / N := by
    have r1 := hC ⌈ε * N⌉₊
    have r2 : 0 ≤ cumsum f ⌈ε * N⌉₊ := by apply cumsum_nonneg hpos
    simp only [norm_real, norm_of_nonneg (hpos _), norm_div,
      norm_of_nonneg r2, Real.norm_natCast] at r1 ⊢
    apply div_le_div_of_nonneg_right r1 (by positivity)
  simpa [← S_sub_S h2.2] using! l2.trans_lt h1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) := by

  convert_to Tendsto (S f 0) atTop (𝓝 A) ; · ext N ; simp [S, cumsum]
  apply (tendsto_S_S_zero hpos hcheby).tendsto_of_eventually_tendsto
  · have L0 : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
    apply eventually_of_mem L0
    · intro ε hε
      simpa using! WienerIkeharaInterval_discrete' hpos hf hcheby hG hG' hε.1 hε.2
  · have : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (this.const_sub 1).const_mul A

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem vonMangoldt_cheby : cheby Λ := by
  use Real.log 4 + 4
  intro N
  by_cases! h : N = 0
  · simp [h, cumsum]
  simp only [cumsum, norm_real, norm_eq_abs]
  rw [Nat.range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊)]
  simp_rw [abs_of_nonneg vonMangoldt_nonneg]
  rw [← Chebyshev.psi_eq_sum_Icc]
  grw [Chebyshev.psi_le_const_mul_self <| sub_nonneg_of_le <| Nat.one_le_cast_iff_ne_zero.mpr h]
  gcongr
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem WeakPNT : Tendsto (fun N ↦ cumsum Λ N / N) atTop (𝓝 1) := by
  let F := vonMangoldt.LFunctionResidueClassAux (q := 1) 1
  have hnv := riemannZeta_ne_zero_of_one_le_re
  have l1 (n : ℕ) : 0 ≤ Λ n := vonMangoldt_nonneg
  have l2 s (hs : 1 < s.re) : F s = LSeries Λ s - 1 / (s - 1) := by
    have := vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hs
    simp only [F, this, vonMangoldt.residueClass, Nat.totient_one, Nat.cast_one, inv_one, one_div, sub_left_inj]
    apply LSeries_congr
    intro n _
    simp only [ofReal_inj, indicator_apply_eq_self, mem_ofPred_eq]
    exact fun hn ↦ absurd (Subsingleton.eq_one _) hn
  have l3 : ContinuousOn F {s | 1 ≤ s.re} := vonMangoldt.continuousOn_LFunctionResidueClassAux 1
  have l4 : cheby Λ := vonMangoldt_cheby
  have l5 (σ' : ℝ) (hσ' : 1 < σ') : Summable (nterm Λ σ') := by
    simpa only [← nterm_eq_norm_term] using (@ArithmeticFunction.LSeriesSummable_vonMangoldt σ' hσ').norm
  apply WienerIkeharaTheorem' l1 l5 l4 l3 l2

end

section

open ArithmeticFunction hiding log
open Nat hiding log
open Finset
open BigOperators Filter Real Classical Asymptotics MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega Chebyshev

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma Set.Ico_subset_Ico_of_Icc_subset_Icc {a b c d : ℝ} (h : Set.Icc a b ⊆ Set.Icc c d) :
    Set.Ico a b ⊆ Set.Ico c d := by
  intro z hz
  have hz' := Set.Ico_subset_Icc_self.trans h hz
  have hcd : c ≤ d := by
    contrapose! hz'
    rw [Icc_eq_empty_of_lt hz']
    exact notMem_empty _
  simp only [mem_Ico, mem_Icc] at *
  refine ⟨hz'.1, hz'.2.eq_or_lt.resolve_left ?_⟩
  rintro rfl
  apply hz.2.not_ge
  have := h <| right_mem_Icc.mpr (hz.1.trans hz.2.le)
  simp only [mem_Icc] at this
  exact this.2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma th43_b (x : ℝ) (hx : 2 ≤ x) :
    Nat.primeCounting ⌊x⌋₊ =
      θ x / log x + ∫ t in Set.Icc 2 x, θ t / (t * (Real.log t) ^ 2) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
  exact Chebyshev.primeCounting_eq_theta_div_log_add_integral hx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma finsum_range_eq_sum_range {R : Type*} [AddCommMonoid R] {f : ArithmeticFunction R} (x : ℝ) :
    ∑ᶠ (n : ℕ) (_: n < x), f n = ∑ n ∈ range ⌈x⌉₊, f n := by
  apply finsum_cond_eq_sum_of_cond_iff f
  intros
  simp only [mem_range]
  exact Iff.symm Nat.lt_ceil

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma finsum_range_eq_sum_range' {R : Type*} [AddCommMonoid R] {f : ArithmeticFunction R}
    (x : ℝ) : ∑ᶠ (n : ℕ) (_ : n ≤ x), f n = ∑ n ∈ Iic ⌊x⌋₊, f n := by
  apply finsum_cond_eq_sum_of_cond_iff f
  intro n h
  simp only [mem_Iic]
  exact Iff.symm <| Nat.le_floor_iff'
    fun (hc : n = 0) ↦ (h : f n ≠ 0) <| (congrArg f hc).trans ArithmeticFunction.map_zero

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma log2_pos : 0 < log 2 := by
  rw [Real.log_pos_iff zero_le_two]
  exact one_lt_two

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem Asymptotics.IsEquivalent.add_isLittleO' {α : Type*} {β : Type*} [NormedAddCommGroup β]
    {u : α → β} {v : α → β} {w : α → β} {l : Filter α}
    (huv : Asymptotics.IsEquivalent l u v) (hwu : (w - u) =o[l] v) :
    Asymptotics.IsEquivalent l w v := by
  rw [← add_sub_cancel u w]
  exact add_isLittleO huv hwu

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem Asymptotics.IsEquivalent.add_isLittleO'' {α : Type*} {β : Type*} [NormedAddCommGroup β]
    {u : α → β} {v : α → β} {w : α → β} {l : Filter α}
    (huv : Asymptotics.IsEquivalent l u v) (hwu : (u - w) =o[l] v) :
    Asymptotics.IsEquivalent l w v := by
  rw [← sub_sub_self u w]
  exact sub_isLittleO huv hwu

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem WeakPNT' : Tendsto (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) atTop (nhds 1) := by
  have : (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) =
      (fun N ↦ (∑ n ∈ range N, Λ n)/N + Λ N / N) := by
    ext N
    have : N ∈ Iic N := mem_Iic.mpr (le_refl _)
    rw [← Finset.sum_erase_add _ _ this, ← Nat.Iio_eq_range, Iic_erase]
    exact add_div _ _ _

  rw [this, ← add_zero 1]
  apply Tendsto.add WeakPNT
  convert squeeze_zero (f := fun N ↦ Λ N / N) (g := fun N ↦ log N / N) (t₀ := atTop) ?_ ?_ ?_
  · intro N
    exact div_nonneg vonMangoldt_nonneg (cast_nonneg N)
  · intro N
    exact div_le_div_of_nonneg_right vonMangoldt_le_log (cast_nonneg N)
  have := Real.tendsto_pow_log_div_pow_atTop 1 1 Real.zero_lt_one
  simp only [rpow_one] at this
  exact Tendsto.comp this tendsto_natCast_atTop_atTop

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem WeakPNT'' : ψ ~[atTop] (fun x ↦ x) := by
    rw [(by rfl : ψ = (fun x ↦ ψ x))]
    simp_rw [Chebyshev.psi_eq_sum_Icc]
    apply IsEquivalent.trans (v := fun x ↦ (⌊x⌋₊:ℝ))
    · rw [isEquivalent_iff_tendsto_one]
      · convert! Tendsto.comp WeakPNT' tendsto_nat_floor_atTop
        infer_instance
      rw [eventually_iff]
      simp only [ne_eq, cast_eq_zero, floor_eq_zero, not_lt, mem_atTop_sets,
        Set.mem_ofPred_eq]
      use 1
      simp only [imp_self, implies_true]
    apply IsLittleO.isEquivalent
    rw [← isLittleO_neg_left]
    apply IsLittleO.of_bound
    intro ε hε
    simp only [Pi.sub_apply, neg_sub, norm_eq_abs, eventually_atTop]
    use ε⁻¹
    intro b hb
    have hb' : 0 ≤ b := le_of_lt (lt_of_lt_of_le (inv_pos_of_pos hε) hb)
    rw [abs_of_nonneg, abs_of_nonneg hb']
    · apply LE.le.trans _ ((inv_le_iff_one_le_mul₀' hε).mp hb)
      linarith [Nat.lt_floor_add_one b]
    rw [sub_nonneg]
    exact floor_le hb'

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma isLittleO_sqrt_mul_log : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] _root_.id := by
  have : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] fun x ↦ x := by
    refine (isLittleO_mul_iff_isLittleO_div ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx; exact (sqrt_ne_zero hx.le).mpr hx.ne'
    · convert! isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 2 with x
      rw [div_sqrt, sqrt_eq_rpow]
  exact this

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma tendsto_floor_add_one_div_self : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ + 1 : ℝ) / x) atTop (nhds 1) := by
  have h := Asymptotics.isEquivalent_nat_floor (R := ℝ)
  have h' : IsEquivalent atTop (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) + 1) _root_.id :=
    h.add_isLittleO (isLittleO_const_id_atTop 1)
  rwa [isEquivalent_iff_tendsto_one
    (by filter_upwards [eventually_gt_atTop 0] with x hx a; simp only [_root_.id] at a; linarith)] at h'

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma isTheta_self_div_const {c : ℝ} (hc : c ≠ 0) : (fun x : ℝ ↦ x) =Θ[atTop] fun x ↦ x / c := by
  have : (fun x : ℝ ↦ x / c) = fun x ↦ c⁻¹ * x := by ext x; ring
  exact this ▸ (isTheta_const_mul_left (inv_ne_zero hc)).mpr (isTheta_refl ..) |>.symm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma filter_prime_Iic_eq_Icc (n : ℕ) : filter Prime (Iic n) = filter Prime (Icc 1 n) := by
  ext p; simp only [mem_filter, mem_Iic, mem_Icc, and_congr_left_iff]
  exact fun hp ↦ ⟨fun h ↦ ⟨hp.one_lt.le, h⟩, fun ⟨_, h⟩ ↦ h⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma Icc_zero_eq_insert (n : ℕ) : Icc 0 n = insert 0 (Icc 1 n) := by
  ext m; simp [mem_Icc]; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem chebyshev_asymptotic : θ ~[atTop] id := by
  refine WeakPNT''.add_isLittleO'' (IsBigO.trans_isLittleO (g := fun x ↦ 2 * x.sqrt * x.log) ?_ ?_)
  · rw [isBigO_iff']; refine ⟨1, one_pos, ?_⟩
    simp only [one_mul, eventually_atTop]
    exact ⟨2, fun x hx ↦ by
      rw [Pi.sub_apply, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by bound : 0 ≤ 2 * √x * log x)]
      exact (abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))).symm ▸
        Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)⟩
  · simpa only [mul_assoc] using! isLittleO_sqrt_mul_log.const_mul_left 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem chebyshev_asymptotic_finsum :
    (fun x ↦ ∑ᶠ (p : ℕ) (_ : p ≤ x) (_ : Nat.Prime p), log p) ~[atTop] fun x ↦ x := by
  have hReal :
      (fun x : ℝ ↦ ∑ᶠ (p : ℕ) (_ : (p : ℝ) ≤ x) (_ : p.Prime), log (p : ℝ)) ~[atTop]
        fun x ↦ x := by
    have h x : ∑ᶠ (p : ℕ) (_ : (p : ℝ) ≤ x) (_ : p.Prime), log (p : ℝ) = θ x := by
      rw [Chebyshev.theta_eq_sum_Icc]
      have hfin : {p : ℕ | (p : ℝ) ≤ x ∧ p.Prime}.Finite :=
        (Iic ⌊x⌋₊).finite_toSet.subset fun p ⟨hpx, _⟩ ↦ mem_Iic.mpr (Nat.le_floor hpx)
      calc ∑ᶠ (p : ℕ) (_ : (p : ℝ) ≤ x) (_ : p.Prime), log (p : ℝ)
          = ∑ᶠ (p : ℕ) (_ : (p : ℝ) ≤ x ∧ p.Prime), log (p : ℝ) :=
            finsum_congr fun p ↦ by by_cases hp : p.Prime <;> simp [hp]
        _ = ∑ p ∈ hfin.toFinset, log (p : ℝ) := finsum_mem_eq_finite_toFinset_sum _ hfin
        _ = _ := sum_congr (by ext p; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
            mem_filter, mem_Icc, and_congr_left_iff]; exact fun hp ↦
            ⟨fun hpx ↦ ⟨Nat.zero_le _, Nat.le_floor hpx⟩, fun ⟨_, hpn⟩ ↦
              (le_or_gt 0 x).elim
                (fun hx ↦ (Nat.floor_le hx).trans' (Nat.cast_le.mpr hpn)) fun hx ↦
                absurd (Nat.le_zero.mp (Nat.floor_eq_zero.mpr (hx.trans_le zero_le_one) ▸ hpn))
                  hp.ne_zero⟩) (fun _ _ ↦ rfl)
    have heq :
        (fun x : ℝ ↦ ∑ᶠ (p : ℕ) (_ : (p : ℝ) ≤ x) (_ : p.Prime), log (p : ℝ)) =ᶠ[atTop] θ :=
      Filter.Eventually.of_forall h
    exact chebyshev_asymptotic.congr_left heq.symm
  simp only [IsEquivalent,
    show (fun n : ℕ ↦ ∑ᶠ (p : ℕ) (_ : p ≤ n) (_ : p.Prime), log (p : ℝ)) =
      (fun x : ℝ ↦ ∑ᶠ (p : ℕ) (_ : (p : ℝ) ≤ x) (_ : p.Prime), log (p : ℝ)) ∘ Nat.cast
    from funext fun _ ↦ finsum_congr fun _ ↦ by simp]
  exact hReal.isLittleO.comp_tendsto tendsto_natCast_atTop_atTop

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem chebyshev_asymptotic' :
    ∃ (f : ℝ → ℝ),
      (∀ ε > (0 : ℝ), (f =o[atTop] fun t ↦ ε * t)) ∧
      (∀ (x : ℝ), 2 ≤ x → IntegrableOn f (Set.Icc 2 x)) ∧
      ∀ (x : ℝ), θ x = x + f x := by
  have H := chebyshev_asymptotic
  rw [IsEquivalent, isLittleO_iff] at H
  let f := (fun x ↦ θ x - x)
  have integrable (x : ℝ) (hx : 2 ≤ x) : IntegrableOn f (Set.Icc 2 x) := by
    rw [IntegrableOn]
    refine Integrable.sub ?_ (ContinuousOn.integrableOn_Icc (continuousOn_id' _))
    refine Chebyshev.integrableOn_theta_div_id_mul_log_sq x |>.mul_continuousOn (g' := fun t => t * log t ^ 2)
      (ContinuousOn.mul (continuousOn_id' _) (ContinuousOn.pow (continuousOn_log |>.mono <| by
        rintro t ⟨ht1, _⟩
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith) 2)) isCompact_Icc |>.congr_fun_ae ?_
    simp only [measurableSet_Icc, ae_restrict_eq, EventuallyEq, eventually_inf_principal]
    refine .of_forall fun t ⟨ht1, _⟩ => ?_
    rw [div_mul_cancel₀]
    simpa only [ne_eq, _root_.mul_eq_zero, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff,
      log_eq_zero, _root_.or_self_left, not_or] using ⟨by linarith, by linarith, by linarith⟩
  refine ⟨f, fun ε hε ↦ ?_, integrable, ?_⟩
  · rw [isLittleO_iff]
    intro c hc
    specialize @H (c * ε) (mul_pos hc hε)
    simp only [Pi.sub_apply, norm_eq_abs, mul_assoc, eventually_atTop, norm_mul,
      abs_of_pos hε, f] at H ⊢
    exact H
  refine fun r => by simp [f]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem chebyshev_asymptotic'' :
    ∃ (f : ℝ → ℝ),
      (∀ ε > (0 : ℝ), (f =o[atTop] fun _ ↦ ε)) ∧
      (∀ (x : ℝ), 2 ≤ x → IntegrableOn f (Set.Icc 2 x)) ∧
      ∀ x > (0 : ℝ), θ x = x + x * (f x) := by
  obtain ⟨f, hf1, inte, hf2⟩ := chebyshev_asymptotic'
  refine ⟨fun t => f t / t, fun ε hε ↦ ?_, ?_, ?_⟩
  · simp only [isLittleO_iff, norm_eq_abs, norm_mul, eventually_atTop,
      norm_div] at hf1 ⊢
    intro r hr
    replace hf1 := hf1 ε hε
    obtain ⟨N, hN⟩ := hf1 hr
    use |N| + 1
    intro x hx
    have hx' : |N| + 1 ≤ |x| := by rwa [abs_of_nonneg (a := x) (le_trans (by positivity) hx)]
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hx'), mul_assoc]
    exact hN x (le_trans (le_trans (le_abs_self N) (by linarith)) hx)

  · intro x hx
    refine inte x hx |>.mul_continuousOn (g' := fun t : ℝ => t⁻¹)
      (continuousOn_inv₀ |>.mono <| by
        rintro t ⟨ht1, _⟩
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith) isCompact_Icc |>.congr_fun_ae <| .of_forall <| by simp [div_eq_mul_inv]
  intro x hx
  rw [hf2, mul_div_cancel₀]
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem primorial_bounds :
    ∃ E : ℝ → ℝ, E =o[atTop] (fun x ↦ x) ∧
      ∀ x : ℝ, ∏ p ∈ (Iic ⌊x⌋₊).filter Nat.Prime, p = exp (x + E x) := by
  use (fun x ↦ ∑ p ∈ (filter Nat.Prime (Iic ⌊x⌋₊)), log p - x)
  constructor
  · exact Asymptotics.IsEquivalent.isLittleO chebyshev_asymptotic
  intro x
  simp only [cast_prod, add_sub_cancel, exp_sum]
  apply Finset.prod_congr rfl
  intros x hx
  rw[Real.exp_log]
  rw[Finset.mem_filter] at hx
  norm_cast
  exact Nat.Prime.pos hx.right

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem primorial_bounds_finprod :
    ∃ E : ℝ → ℝ, E =o[atTop] (fun x ↦ x) ∧
      ∀ x : ℝ, ∏ᶠ (p : ℕ) (_ : p ≤ x) (_ : Nat.Prime p), p = exp (x + E x) := by
  obtain ⟨E, hE, hprod⟩ := primorial_bounds
  refine ⟨E, hE, fun x ↦ ?_⟩
  have hfin : {p : ℕ | (p : ℝ) ≤ x ∧ p.Prime}.Finite :=
    (Iic ⌊x⌋₊).finite_toSet.subset fun p ⟨hpx, _⟩ ↦ mem_Iic.mpr <| le_floor hpx
  have heq : ∏ᶠ (p : ℕ) (_ : (p : ℝ) ≤ x) (_ : p.Prime), p =
      ∏ p ∈ (Iic ⌊x⌋₊).filter Prime, p := by
    calc ∏ᶠ (p : ℕ) (_ : (p : ℝ) ≤ x) (_ : p.Prime), p
        = ∏ᶠ (p : ℕ) (_ : (p : ℝ) ≤ x ∧ p.Prime), p :=
      finprod_congr fun p ↦ by by_cases hp : p.Prime <;> simp [hp]
      _ = ∏ p ∈ hfin.toFinset, p := finprod_mem_eq_finite_toFinset_prod _ hfin
      _ = _ := prod_congr (by ext p; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
          mem_filter, mem_Iic, and_congr_left_iff]; exact fun hp ↦
          ⟨le_floor, fun hpn ↦ (le_or_gt 0 x).elim
          (fun hx ↦ (Nat.floor_le hx).trans' (cast_le.mpr hpn)) fun hx ↦
          absurd (le_zero.mp (floor_eq_zero.mpr (hx.trans_le zero_le_one) ▸ hpn))
          hp.ne_zero⟩) (fun _ _ ↦ rfl)
  simp only [heq, hprod]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma continuousOn_log0 :
    ContinuousOn (fun x ↦ -1 / (x * log x ^ 2)) {0, 1, -1}ᶜ := by
  refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  fun_prop (disch := simp_all)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma continuousOn_log1 : ContinuousOn (fun x ↦ (log x ^ 2)⁻¹ * x⁻¹) {0, 1, -1}ᶜ := by
  refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  fun_prop (disch := simp_all)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma integral_log_inv (a b : ℝ) (ha : 2 ≤ a) (hb : a ≤ b) :
    ∫ t in a..b, (log t)⁻¹ =
    ((log b)⁻¹ * b) - ((log a)⁻¹ * a) +
      ∫ t in a..b, ((log t)^2)⁻¹ := by
  rw [le_iff_lt_or_eq] at hb
  rcases hb with hb | rfl; swap
  · simp only [intervalIntegral.integral_same, sub_self, add_zero]
  · have := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x => (log x)⁻¹)
      (u' := fun x => -1 / (x * (log x)^2))
      (v := fun x => x)
      (v' := fun _ => 1) (a := a) (b := b)
      (fun x hx => by
        rw [Set.uIcc_eq_union, Set.Icc_eq_empty (lt_iff_not_ge |>.1 hb), Set.union_empty] at hx
        obtain ⟨hx1, _⟩ := hx
        rw [show (-1 / (x * log x ^ 2)) = (-1 / log x ^ 2) * (x⁻¹) by
          rw [mul_comm x]; field_simp]
        apply HasDerivAt.comp
          (h := fun t => log t) (h₂ := fun t => t⁻¹) (x := x)
        · simpa using! HasDerivAt.inv (c := fun t : ℝ => t) (c' := 1) (x := log x)
            (hasDerivAt_id' (log x))
            (by simp only [ne_eq, log_eq_zero, not_or]; refine ⟨?_, ?_, ?_⟩ <;> linarith)
        · apply hasDerivAt_log; linarith)
      (fun x _ => hasDerivAt_id' x)
      (by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (le_of_lt hb)]
        apply ContinuousOn.integrableOn_Icc
        refine continuousOn_log0.mono fun x hx ↦ ?_
        simp only [Set.mem_Icc, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          not_or] at hx ⊢
        refine ⟨?_, ?_, ?_⟩ <;> linarith)
      (by
        constructor <;>
        apply MeasureTheory.integrable_const)
    simp only [mul_one] at this
    rw [this]
    simp_rw [neg_div, neg_mul]
    rw [sub_eq_add_neg]
    congr 1
    rw [intervalIntegral.integral_of_le (le_of_lt hb),
      intervalIntegral.integral_of_le (le_of_lt hb),
      ← MeasureTheory.integral_neg]
    simp_rw [neg_neg]
    refine integral_congr_ae ?_
    · rw [ae_restrict_eq, eventuallyEq_inf_principal_iff]
      · refine .of_forall fun x hx => ?_
        simp only [Set.mem_Ioc, one_div, mul_inv_rev, mul_assoc] at hx ⊢
        rw [inv_mul_cancel₀, mul_one]
        linarith
      exact measurableSet_Ioc

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma integral_log_inv' (a b : ℝ) (ha : 2 ≤ a) (hb : a ≤ b) :
    ∫ t in Set.Icc a b, (log t)⁻¹ =
    ((log b)⁻¹ * b) - ((log a)⁻¹ * a) +
      ∫ t in Set.Icc a b, ((log t)^2)⁻¹ := by
  have := integral_log_inv a b ha hb
  simp only [intervalIntegral.integral_of_le hb] at this
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
  rw [this]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma integral_log_inv'' (a b : ℝ) (ha : 2 ≤ a) (hb : a ≤ b) :
    (log a)⁻¹ * a + ∫ t in Set.Icc a b, (log t)⁻¹ =
    ((log b)⁻¹ * b) + ∫ t in Set.Icc a b, ((log t)^2)⁻¹ := by
  rw [integral_log_inv' a b ha hb]
  group

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma integral_log_inv_pos (x : ℝ) (hx : 2 < x) :
    0 < ∫ t in Set.Icc 2 x, (log t)⁻¹ := by
  classical
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae]
  · simp only [Function.support_inv, measurableSet_Icc, Measure.restrict_apply']
    rw [show Function.support log ∩ Set.Icc 2 x = Set.Icc 2 x by
      rw [Set.inter_eq_right]
      intro t ht
      simp only [Set.mem_Icc, Function.mem_support, ne_eq, log_eq_zero, not_or] at ht ⊢
      exact ⟨by linarith, by linarith, by linarith⟩]
    simpa
  · simp only [measurableSet_Icc, ae_restrict_eq, EventuallyLE, eventually_inf_principal]
    refine .of_forall fun t (ht : _ ∧ _) => ?_
    simpa only [Pi.zero_apply, inv_nonneg] using log_nonneg (by linarith)
  · apply ContinuousOn.integrableOn_Icc
    apply ContinuousOn.inv₀
    · exact (continuousOn_log).mono <| by aesop

    · rintro t ⟨ht, -⟩
      simp only [ne_eq, log_eq_zero, not_or]
      exact ⟨by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma integral_log_inv_ne_zero (x : ℝ) (hx : 2 < x) :
    ∫ t in Set.Icc 2 x, (log t)⁻¹ ≠ 0 := by
  have := integral_log_inv_pos x hx
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma pi_asymp_aux (x : ℝ) (hx : 2 ≤ x) : Nat.primeCounting ⌊x⌋₊ =
    (log x)⁻¹ * θ x + ∫ t in Set.Icc 2 x, θ t * (t * log t ^ 2)⁻¹ := by
  rw [th43_b _ hx]
  simp_rw [div_eq_mul_inv, Chebyshev.theta_eq_sum_Icc]
  ring_nf!

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pi_asymp'' :
    (fun x => ((Nat.primeCounting ⌊x⌋₊ : ℝ) / ∫ t in Set.Icc 2 x, 1 / log t) - (1 : ℝ)) =o[atTop]
      fun _ => (1 : ℝ) := by
  obtain ⟨f, hf, f_int, hf'⟩ := chebyshev_asymptotic''
  have eq1 : ∀ᶠ (x : ℝ) in atTop,
      ⌊x⌋₊.primeCounting =
      (log x)⁻¹ * (x + x * f x) +
      (∫ t in Set.Icc 2 x,
        (t + t * f t) * (t * log t ^ 2)⁻¹) := by
    filter_upwards [eventually_ge_atTop 2] with x hx
    rw [pi_asymp_aux x hx, hf' x (by linarith)]
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    rw [hf' t (by grind)]

  replace eq1 :
    ∀ᶠ (x : ℝ) in atTop,
      ⌊x⌋₊.primeCounting =
      (log x)⁻¹ * (x + x * f x) +
      ((∫ t in Set.Icc 2 x, (log t ^ 2)⁻¹) +
        (∫ t in Set.Icc 2 x, (f t) * (log t ^ 2)⁻¹)) := by
    filter_upwards [eq1, eventually_ge_atTop 2] with x eq1 hx
    rw [eq1]
    congr
    simp_rw [mul_inv_rev, add_mul]
    rw [MeasureTheory.integral_add]
    · congr 1
      all_goals
        apply setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
        field [show t ≠ 0 by grind]
    · apply IntegrableOn.mul_continuousOn
        (hg := ContinuousOn.integrableOn_Icc <| continuousOn_id' _)
        (hK := isCompact_Icc)
      apply continuousOn_log1.mono ?_
      intro y h
      simp only [Set.mem_Icc, Set.mem_compl_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at h ⊢
      exact ⟨by linarith, by linarith, by linarith⟩
    · rw [show (fun t ↦ t * f t * ((log t ^ 2)⁻¹ * t⁻¹)) =
        fun t ↦ f t * (t * (log t ^ 2)⁻¹ * t⁻¹) by ext; ring]
      apply IntegrableOn.mul_continuousOn (hK := isCompact_Icc)
      · apply f_int x (by linarith)
      · simp_rw [mul_assoc]
        refine ContinuousOn.mul (continuousOn_id' (Set.Icc 2 x)) ?_
        apply continuousOn_log1.mono ?_
        intro y h
        simp only [Set.mem_Icc, Set.mem_compl_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or] at h ⊢
        exact ⟨by linarith, by linarith, by linarith⟩

  simp_rw [mul_add] at eq1
  simp_rw [show ∀ (x : ℝ),
    (log x)⁻¹ * x + (log x)⁻¹ * (x * f x) +
    ((∫ (t : ℝ) in Set.Icc 2 x, (log t ^ 2)⁻¹) +
      ∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹) =
    ((log x)⁻¹ * x + (∫ (t : ℝ) in Set.Icc 2 x, (log t ^ 2)⁻¹)) +
    ((log x)⁻¹ * (x * f x) +
      ∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹)
    by intros; ring] at eq1

  replace eq1 :
    ∃ (C : ℝ), ∀ᶠ (x : ℝ) in atTop,
      ⌊x⌋₊.primeCounting =
      (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
      ((log x)⁻¹ * (x * f x) +
        ∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹) +
      C := by
    use ((log 2)⁻¹ * 2)
    filter_upwards [eq1, eventually_ge_atTop 2] with x eq1 hx
    rw [eq1, ← integral_log_inv'' _ _ (by rfl) hx]
    ring
  replace eq1 :
    ∃ (C : ℝ), ∀ᶠ (x : ℝ) in atTop,
      (⌊x⌋₊.primeCounting / ∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) - 1 =
      ((log x)⁻¹ * (x * f x) / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        (∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹) /
          (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹)) +
      C / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) := by
    obtain ⟨C, hC⟩ := eq1
    use C
    filter_upwards [hC, eventually_gt_atTop 2] with x hC hx
    rw [hC]
    field [integral_log_inv_ne_zero]
  simp_rw [isLittleO_iff] at hf
  choose C hC using eq1
  simp_rw [← one_div] at hC
  apply isLittleO_congr hC (by rfl) |>.mpr
  have ineq1 (ε : ℝ) (hε : 0 < ε) (c : ℝ) (hc : 0 < c) : ∀ᶠ(x : ℝ) in atTop,
    (log x)⁻¹ * x * |f x| ≤ c * ε * ((log x)⁻¹ * x) := by
    filter_upwards [eventually_ge_atTop 2, hf ε hε hc] with x hx hM
    simp only [norm_eq_abs] at hM
    rw [abs_of_pos hε] at hM
    rw [mul_comm (c * ε)]
    gcongr
    bound
  have int_flog {a b : ℝ} (ha: 2 ≤ a) (hb : 2 ≤ b) :
      IntegrableOn (fun t ↦ |f t| * (log t ^ 2)⁻¹) (Set.Icc a b) volume := by
    apply IntegrableOn.mul_continuousOn
    · apply Integrable.abs <| f_int b hb |>.mono (Set.Icc_subset_Icc_left ha) (by rfl)
    · refine ContinuousOn.inv₀ (ContinuousOn.pow (continuousOn_log |>.mono ?_) 2) ?_
      · simp
        grind
      · intro t ht
        simp only [Set.mem_Icc, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          pow_eq_zero_iff, log_eq_zero, not_or] at ht ⊢
        exact ⟨by linarith, by linarith, by linarith⟩
    · exact isCompact_Icc
  have int_inv_log_sq {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
      IntegrableOn (fun t ↦ (log t ^ 2)⁻¹) (Set.Icc a b) volume := by
    refine ContinuousOn.integrableOn_Icc <|
      ContinuousOn.inv₀ (ContinuousOn.pow (continuousOn_log |>.mono ?_) 2) ?_
    · grind
    · intro t ht
      simp only [Set.mem_Icc, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        pow_eq_zero_iff, log_eq_zero, not_or] at ht ⊢
      exact ⟨by linarith, by linarith, by linarith⟩
  simp_rw [eventually_atTop] at hf
  choose M hM using hf
  have ineq2 (ε : ℝ) (hε : 0 < ε) (c : ℝ) (hc : 0 < c)  :
    ∃ (D : ℝ),
      ∀ᶠ (x : ℝ) in atTop,
      |∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹| ≤
      c * ε * ((∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) - (log x)⁻¹ * x) + D := by
    use (((∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)), |f t| * (log t ^ 2)⁻¹) -
              c * ε * ∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)), (log t ^ 2)⁻¹) +
            c * ε * ((log 2)⁻¹ * 2))
    filter_upwards [eventually_gt_atTop (max 2 (M ε hε hc))] with x hx
    calc _
      _ ≤ ∫ (t : ℝ) in Set.Icc 2 x, |f t * (log t ^ 2)⁻¹| :=
        norm_integral_le_integral_norm fun a ↦ f a * (log a ^ 2)⁻¹
      _ = ∫ (t : ℝ) in Set.Icc 2 x, |f t| * (log t ^ 2)⁻¹ := by
        apply setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
        rw [abs_mul, abs_of_nonneg (a := (log t ^ 2)⁻¹)]
        norm_num
        apply pow_nonneg
        exact log_nonneg <| by grind
      _ = (∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)),
          |f t| * (log t ^ 2)⁻¹) +
          (∫ (t : ℝ) in Set.Icc (max 2 (M ε hε hc)) x,
          |f t| * (log t ^ 2)⁻¹) := by
        rw [← setIntegral_union₀, Set.Icc_union_Icc_eq_Icc (le_max_left ..) hx.le]
        · rw [AEDisjoint, Set.Icc_inter_Icc_eq_singleton (le_max_left ..) hx.le, volume_singleton]
        · simp only [measurableSet_Icc, MeasurableSet.nullMeasurableSet]
        · apply int_flog (by rfl) (le_max_left ..)
        · apply int_flog (le_max_left ..) (le_trans (le_max_left ..) hx.le)
      _ ≤ (∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)),
          |f t| * (log t ^ 2)⁻¹) +
          (∫ (t : ℝ) in Set.Icc (max 2 (M ε hε hc)) x,
          (c * ε) * (log t ^ 2)⁻¹) := by
          gcongr 1
          apply setIntegral_mono_on
          · apply int_flog (le_max_left ..) (le_trans (le_max_left ..) hx.le)
          · rw [IntegrableOn, integrable_const_mul_iff]
            · apply int_inv_log_sq (le_max_left ..) (le_trans (le_max_left ..) hx.le)
            · simp only [isUnit_iff_ne_zero, ne_eq, _root_.mul_eq_zero, not_or]
              exact ⟨by linarith, by linarith⟩
          · exact measurableSet_Icc
          · intro t ht
            simp only [Set.mem_Icc, sup_le_iff] at ht
            apply mul_le_mul_of_nonneg_right
            · refine hM ε hε hc t ht.1.2 |>.trans ?_
              simp only [norm_eq_abs, abs_of_pos hε, le_refl]
            · norm_num
              refine pow_nonneg (log_nonneg <| by linarith) 2
      _ = (∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)),
          |f t| * (log t ^ 2)⁻¹) +
          ((c * ε) * ∫ (t : ℝ) in Set.Icc (max 2 (M ε hε hc)) x, (log t ^ 2)⁻¹) := by
          congr 1
          exact integral_const_mul (c * ε) _
      _ = (∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)),
          |f t| * (log t ^ 2)⁻¹) +
          ((c * ε) *
            ((∫ (t : ℝ) in Set.Icc (max 2 (M ε hε hc)) x, (log t ^ 2)⁻¹) +
            ((∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)), (log t ^ 2)⁻¹)) -
            ((∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)), (log t ^ 2)⁻¹)))) := by
        ring
      _ = (∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)),
          |f t| * (log t ^ 2)⁻¹) +
          ((c * ε) *
            ((∫ (t : ℝ) in Set.Icc 2 x, (log t ^ 2)⁻¹) -
              ((∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)), (log t ^ 2)⁻¹)))) := by
          congr 3
          rw [add_comm, ← setIntegral_union₀, Set.Icc_union_Icc_eq_Icc (le_max_left ..) hx.le]
          · rw [AEDisjoint, Set.Icc_inter_Icc_eq_singleton (le_max_left ..) hx.le,
              volume_singleton]
          · simp only [measurableSet_Icc, MeasurableSet.nullMeasurableSet]
          · apply int_inv_log_sq (by rfl) (le_max_left ..)
          · apply int_inv_log_sq (le_max_left ..) (le_trans (le_max_left ..) hx.le)
      _ = ((c * ε) * (∫ (t : ℝ) in Set.Icc 2 x, (log t ^ 2)⁻¹)) +
        ((∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)),
        |f t| * (log t ^ 2)⁻¹) -
        (c * ε) * (∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)), (log t ^ 2)⁻¹)) := by
        ring
      _ = ((c * ε) * ((∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
            ((log 2)⁻¹ * 2) - ((log x)⁻¹ * x))) +
        ((∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)),
        |f t| * (log t ^ 2)⁻¹) -
        (c * ε) * (∫ (t : ℝ) in Set.Icc 2 (max 2 (M ε hε hc)), (log t ^ 2)⁻¹)) := by
        congr 2
        rw [integral_log_inv' _ _ (by rfl)]
        · ring
        · simp only [max_lt_iff] at hx
          linarith
      _ = _ := by ring
  choose D hD using ineq2

  have ineq4 (const : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in atTop, |const / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹)| ≤ 1/2 * ε := by
    obtain rfl|hconst := eq_or_ne const 0
    · filter_upwards with x
      simp[hε.le]
    have ineq (x : ℝ) (hx : 2 < x) :=
      calc (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹)
        _ ≥ (∫ (_ : ℝ) in Set.Icc 2 x, (log x)⁻¹) := by
          apply setIntegral_mono_on (integrable_const _)
          · refine ContinuousOn.integrableOn_Icc <|
              ContinuousOn.inv₀ (continuousOn_log |>.mono ?_) ?_
            · simp only [Set.subset_compl_singleton_iff, Set.mem_Icc, not_and, not_le,
              isEmpty_Prop, ofNat_pos, IsEmpty.forall_iff]
            · intro t ht
              simp only [Set.mem_Icc, ne_eq, log_eq_zero, not_or] at ht ⊢
              exact ⟨by linarith, by linarith, by linarith⟩
          · exact measurableSet_Icc
          · intro t ⟨ht1, ht2⟩
            gcongr
            bound
        _ = (x - 2) * (log x)⁻¹ := by
          rw [MeasureTheory.integral_const]
          simp only [MeasurableSet.univ, Measure.restrict_apply, Set.univ_inter, volume_Icc,
            smul_eq_mul, mul_eq_mul_right_iff, ENNReal.toReal_ofReal_eq_iff, sub_nonneg,
            inv_eq_zero, log_eq_zero, Measure.real]
          refine Or.inl (le_of_lt hx)

    simp_rw [abs_div]
    have ineq (x : ℝ) (hx : 2 < x) :
        |const| / |∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹| ≤
        |const| / ((x - 2) * (log x)⁻¹) := by
      apply div_le_div₀ (abs_nonneg _) (by rfl)
      · apply mul_pos
        · linarith
        · norm_num
          rw [Real.log_pos_iff]
          · linarith
          · linarith
      · rw [abs_of_pos (integral_log_inv_pos _ hx)]
        exact ineq x hx
    have ineq (x : ℝ) (hx : 2 < x) :
        |const| / |∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹| ≤
        |const| * (log x / ((x - 2))) := by
      refine ineq x hx |>.trans <| le_of_eq ?_
      field_simp
    have lim := Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 (by norm_num)
    simp only [pow_one, one_mul, ← sub_eq_add_neg] at lim
    rw [tendsto_atTop_nhds] at lim
    specialize lim (Metric.ball 0 ((1/2) * ε / |const| : ℝ)) (by
      simp only [Metric.mem_ball, _root_.dist_self]
      apply _root_.div_pos
      · linarith
      · simpa only [abs_pos, ne_eq]) Metric.isOpen_ball
    obtain ⟨M, hM⟩ := lim
    rw [eventually_atTop]
    refine ⟨max 3 M, ?_⟩
    intro x hx
    simp only [Metric.mem_ball, _root_.dist_zero_right, max_le_iff, norm_eq_abs] at hM hx
    refine ineq x (by linarith) |>.trans ?_
    specialize hM x hx.2
    rw [abs_of_nonneg (by
      apply div_nonneg
      · refine log_nonneg (by linarith)
      · linarith)] at hM
    have ineq' : |const| * (log x / (x - 2)) < |const| * ((1/2) * ε / |const|) := by
      rw [mul_lt_mul_iff_right₀]
      · exact hM
      · simpa only [abs_pos, ne_eq]
    rw [mul_div_cancel₀] at ineq'
    · refine le_of_lt ineq'
    · simpa only [ne_eq, abs_eq_zero]
  rw [isLittleO_iff]
  intro ε hε
  specialize ineq4 (|D ε hε (1/2) (by linarith)| + |C|) ε hε
  simp only [one_div, norm_eq_abs, norm_one, mul_one]
  filter_upwards [eventually_gt_atTop 2, ineq4, ineq1 ε hε (1 / 2) (by norm_num),
      hD ε hε (1 / 2) (by norm_num)] with x hx hB ineq1 hD
  have := integral_log_inv_pos x (by linarith) |>.le
  calc _
    _ ≤ |((log x)⁻¹ * (x * f x) / ∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹)| +
        |(∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹) /
          ∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹| +
        |C / ∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹| := by
      apply abs_add_three
    _ = |(log x)⁻¹ * (x * f x)| / |∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹| +
        |(∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹)| /
          |∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹| +
        |C| / |∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹| := by
      rw [abs_div, abs_div, abs_div]
    _ = |(log x)⁻¹ * (x * f x)| / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        |(∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹)| /
          (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        |C| / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) := by
        repeat rw [abs_of_pos <| integral_log_inv_pos _ (by linarith)]
    _ = ((log x)⁻¹ * x * |f x|) / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        |(∫ (t : ℝ) in Set.Icc 2 x, f t * (log t ^ 2)⁻¹)| /
          (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        |C| / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) := by
        congr
        rw [abs_mul, abs_mul, abs_of_nonneg (by bound), abs_of_nonneg (by linarith), mul_assoc]
    _ ≤ ((1/2) * ε * ((log x)⁻¹ * x)) / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        ((1/2) * ε * ((∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) - (log x)⁻¹ * x) +
          D ε hε (1/2) (by linarith)) / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        |C| / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) := by
        gcongr
    _ = ((1/2) * ε * (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹)) /
          (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) +
        (D ε hε (1/2) (by linarith) + |C|) / (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) := by
      ring
    _ = (1/2) * ε + (D ε hε (1/2) (by linarith) + |C|) /
        (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) := by
      congr 1
      rw [mul_div_assoc, div_self, mul_one]
      apply integral_log_inv_ne_zero
      linarith
    _ ≤ (1/2) * ε + (|D ε hε (1/2) (by linarith)| + |C|) /
        (∫ (t : ℝ) in Set.Icc 2 x, (log t)⁻¹) := by
      gcongr
      apply le_abs_self
    _ ≤ (1/2) * ε + (1/2) * ε := by
      rw [abs_div, abs_of_nonneg, abs_of_pos (a := ∫ _ in _, _)] at hB
      · gcongr
      · apply integral_log_inv_pos; linarith
      · positivity
    _ = ε := by
      field

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pi_asymp :
    ∃ c : ℝ → ℝ, c =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
      ∀ᶠ (x : ℝ) in atTop,
        Nat.primeCounting ⌊x⌋₊ = (1 + c x) * ∫ t in (2 : ℝ)..x, 1 / (log t) := by
  refine ⟨_, pi_asymp'', ?_⟩
  filter_upwards [eventually_ge_atTop 3] with x hx
  rw [intervalIntegral.integral_of_le (by linarith),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  field [(integral_log_inv_pos x (by linarith)).ne']

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma inv_div_log_asy : ∃ c, ∀ᶠ (x : ℝ) in atTop,
    ∫ (t : ℝ) in Set.Icc 2 x, 1 / log t ^ 2 ≤ c * (x / log x ^ 2) := by
  have := Chebyshev.integral_one_div_log_sq_isBigO
  rw [isBigO_iff] at this
  obtain ⟨c, hc⟩ := this
  use c
  filter_upwards [hc, eventually_ge_atTop 2] with x hc hx
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
  apply le_trans (by apply le_norm_self)
  nth_rewrite 2 [norm_of_nonneg (by positivity)] at hc
  exact hc

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma integral_log_inv_pialt (x : ℝ) (hx : 4 ≤ x) : ∫ (t : ℝ) in Set.Icc 2 x, 1 / log t =
    x / log x - 2 / log 2 + ∫ (t : ℝ) in Set.Icc 2 x, 1 / (log t) ^ 2 := by
  have := integral_log_inv 2 x (by norm_num) (by linarith)
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [hx]),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [hx]),
    ← mul_one_div, one_div, ← mul_one_div, one_div]
  simp only [one_div, this, mul_comm]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma integral_div_log_asymptotic : ∃ c : ℝ → ℝ, c =o[atTop] (fun _ ↦ (1:ℝ)) ∧
    ∀ᶠ (x : ℝ) in atTop, ∫ t in Set.Icc 2 x, 1 / (log t) = (1 + c x) * x / (log x) := by
  obtain ⟨c, hc⟩ := inv_div_log_asy
  use fun x => ((∫ (t : ℝ) in Set.Icc 2 x, 1 / log t ^ 2) - 2 / log 2) * log x / x
  constructor
  · simp_rw [mul_div_assoc, mul_comm]
    apply isLittleO_mul_iff_isLittleO_div _|>.mpr
    · simp_rw [one_div_div]
      apply IsLittleO.sub
      · apply IsBigO.trans_isLittleO (g := (fun x ↦ x / log x ^ 2))
        · rw [isBigO_iff]
          use c
          filter_upwards [eventually_ge_atTop 2, hc] with x hx hc
          simp only [norm_eq_abs]
          rwa [abs_of_nonneg, abs_of_nonneg]
          · bound
          · apply setIntegral_nonneg measurableSet_Icc fun t ht ↦ (by bound)
        apply isLittleO_of_tendsto
        · simp
        apply tendsto_log_atTop.inv_tendsto_atTop.congr'
        filter_upwards [eventually_ne_atTop 0] with x hx
        simp only [Pi.inv_apply]
        field
      apply isLittleO_mul_iff_isLittleO_div _|>.mp
      · conv => arg 2; ext; rw [mul_comm]
        apply IsLittleO.const_mul_left isLittleO_log_id_atTop
      · filter_upwards [eventually_ge_atTop 2] with x hx
        simp; grind
    filter_upwards [eventually_ge_atTop 2] with x hx
    simp
    grind
  · filter_upwards [eventually_ge_atTop 4] with x hx
    rw [integral_log_inv_pialt x hx]
    field [show log x ≠ 0 by simp; grind]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pi_alt : ∃ c : ℝ → ℝ, c =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
    ∀ x : ℝ, Nat.primeCounting ⌊x⌋₊ = (1 + c x) * x / log x := by
  obtain ⟨f, hf, h⟩ := pi_asymp
  obtain ⟨f', hf', h'⟩ := integral_div_log_asymptotic
  use (fun x => (log x / x) * ⌊x⌋₊.primeCounting - 1)
  constructor
  · apply IsLittleO.congr' (f₁ := (fun x ↦ f x + f x * f' x + f' x)) _ _ (by rfl)
    · apply IsLittleO.add _ hf'
      apply IsLittleO.add hf
      convert! hf.mul hf'
      ring
    · filter_upwards [eventually_ge_atTop 2, h, h'] with x hx h h'
      rw [h, intervalIntegral.integral_of_le hx, ← integral_Icc_eq_integral_Ioc, h']
      have : log x ≠ 0 := by simp; grind
      field
  · intro x
    obtain rfl|hx := eq_or_ne x 0
    · simp
    obtain rfl|hx := eq_or_ne x 1
    · simp
    obtain rfl|hx := eq_or_ne x (-1 : ℝ)
    · simp
      norm_num
    have : log x ≠ 0 := by simp_all
    field

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pi_alt' :
    (fun (x : ℝ) ↦ (primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] (fun x ↦ x / log x) := by
  obtain ⟨f, ⟨hf1, hf2⟩⟩ := pi_alt
  simp_rw [hf2, IsEquivalent]
  have : ((fun x ↦ (1 + f x) * x / log x) - fun x ↦ x / log x) =
      (fun x ↦ f x * x / log x) := by
    ext
    simp
    ring
  rw [this]
  have hmul := hf1.mul_isBigO (f₂ := (fun x ↦ x / log x)) (g₂ := (fun x ↦ x /log x))
      (isBigO_refl ..)
  simpa only [Pi.mul_def, one_mul, ← mul_div_assoc] using hmul

end

section

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem ekg_weak_pnt :
    ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 2 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - x / Real.log x| ≤
        ε * (x / Real.log x) := by
  intro ε hε
  have hbound := pi_alt'.isLittleO.def hε
  have hbound' : ∀ᶠ x : ℝ in Filter.atTop,
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - x / Real.log x| ≤
        ε * |x / Real.log x| := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using hbound
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp hbound'
  refine ⟨max 2 Y, le_max_left _ _, ?_⟩
  intro x hx
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hnonneg : 0 ≤ x / Real.log x :=
    div_nonneg (by linarith) (Real.log_nonneg (by linarith))
  simpa only [abs_of_nonneg hnonneg] using hY x ((le_max_right _ _).trans hx)
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.CanonicalEndpoint

open Real Filter Asymptotics
open scoped Topology

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem endpoint_realPrimeCount_equivalent :
    realPrimeCount ~[atTop] logRate := by
  change (fun x : ℝ => realPrimeCount x - logRate x) =o[atTop] logRate
  apply isLittleO_iff.mpr
  intro ε hε
  obtain ⟨X, hX, hbound⟩ := ekg_weak_pnt ε hε
  filter_upwards [eventually_ge_atTop X] with x hx
  have hx1 : 1 < x := by linarith
  change |realPrimeCount x - logRate x| ≤ ε * |logRate x|
  rw [abs_of_nonneg (logRate_nonneg hx1)]
  exact hbound x hx

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem endpoint_log_div_equivalent (k : ℝ) (hk : 0 < k) :
    (fun x : ℝ => Real.log (x / k)) ~[atTop] Real.log := by
  have h := (IsEquivalent.refl : Real.log ~[atTop] Real.log).sub_isLittleO
    (Real.isLittleO_const_log_atTop (c := Real.log k))
  apply h.congr_left
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (Real.log_div hx.ne' hk.ne').symm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem endpoint_logRate_div_equivalent (k : ℝ) (hk : 0 < k) :
    (fun x : ℝ => logRate (x / k)) ~[atTop] (fun x => logRate x / k) := by
  have h := (IsEquivalent.refl : (fun x : ℝ => x / k) ~[atTop]
      (fun x : ℝ => x / k)).div (endpoint_log_div_equivalent k hk)
  convert! h using 1 <;> ext x <;> simp only [Pi.div_apply, logRate] <;> ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem endpoint_primeCounting_div (k : ℕ) (hk : 0 < k) :
    (fun t : ℕ => (Nat.primeCounting (frontier canonical t / k) : ℝ) -
      logRate (frontier canonical t : ℝ) / (k : ℝ)) =o[atTop]
      (fun t => logRate (frontier canonical t : ℝ)) := by
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdiv : Tendsto (fun x : ℝ => x / (k : ℝ)) atTop atTop :=
    tendsto_id.atTop_div_const hk'
  have hp := (endpoint_realPrimeCount_equivalent.comp_tendsto hdiv).trans
    (endpoint_logRate_div_equivalent (k : ℝ) hk')
  have hf : Tendsto (fun t : ℕ => (frontier canonical t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)
  have hp' := (hp.comp_tendsto hf).isLittleO
  simp only [Function.comp_def, realPrimeCount, Nat.floor_div_eq_div, Nat.floor_natCast] at hp'
  have hp'' : (fun t : ℕ =>
      (Nat.primeCounting (frontier canonical t / k) : ℝ) -
        logRate (frontier canonical t : ℝ) / (k : ℝ)) =o[atTop]
      (fun t => (k : ℝ)⁻¹ * logRate (frontier canonical t : ℝ)) := by
    convert! hp' using 1 <;> ext t <;>
      simp only [Pi.sub_apply, div_eq_mul_inv, mul_comm]
  exact hp''.of_const_mul_right

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem canonical_prime_combination_littleO :
    (fun t : ℕ => (Nat.primeCounting (frontier canonical t) : ℝ) -
      2 * (Nat.primeCounting (frontier canonical t / 2) : ℝ) +
      (Nat.primeCounting (frontier canonical t / 3) : ℝ) -
      logRate (frontier canonical t : ℝ) / 3) =o[atTop]
      (fun t => logRate (frontier canonical t : ℝ)) := by
  have h1 := endpoint_primeCounting_div 1 (by omega)
  have h2 := endpoint_primeCounting_div 2 (by omega)
  have h3 := endpoint_primeCounting_div 3 (by omega)
  have h := (h1.sub (h2.const_mul_left 2)).add h3
  apply h.congr_left
  intro t
  simp only [Pi.add_apply, Pi.sub_apply, Nat.div_one, Nat.cast_one, div_one,
    Nat.cast_ofNat]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem canonical_frontier_clock_frontier_littleO :
    (fun t : ℕ => (frontier canonical t : ℝ) - ((t : ℝ) + 1) -
      logRate (frontier canonical t : ℝ) / 3) =o[atTop]
      (fun t => logRate (frontier canonical t : ℝ)) := by
  have h := canonical_prime_combination_littleO.add canonical_counting_remainder_littleO
  apply h.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (8 : ℕ)] with t ht
  have hc := (ekg_exact_counting t ht).2.2.2.2.2.2.2
  have hc' : (CanonicalCounting.e t : ℝ) - ((t + 1 : ℕ) : ℝ) =
      (Nat.primeCounting (CanonicalCounting.e t) : ℝ) -
      2 * (Nat.primeCounting (CanonicalCounting.e t / 2) : ℝ) +
      (Nat.primeCounting (CanonicalCounting.e t / 3) : ℝ) +
      (CanonicalCounting.H t : ℝ) - (CanonicalCounting.K t : ℝ) -
      (CanonicalCounting.O t : ℝ) + (CanonicalCounting.correction t : ℝ) := by
    exact_mod_cast hc
  simp only [CanonicalCounting.e, Nat.cast_add, Nat.cast_one] at hc'
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem canonical_frontier_equivalent_time :
    (fun t : ℕ => (frontier canonical t : ℝ)) ~[atTop]
      (fun t => (t : ℝ) + 1) := by
  have hf : Tendsto (fun t : ℕ => (frontier canonical t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)
  have h := (frontier_error_isBigO canonical).trans_isLittleO
    (logRate_isLittleO_self.comp_tendsto hf)
  have h' : (fun t : ℕ => (t : ℝ) + 1) ~[atTop]
      (fun t => (frontier canonical t : ℝ)) := by
    change (fun t : ℕ => ((t : ℝ) + 1) - (frontier canonical t : ℝ)) =o[atTop]
      (fun t => (frontier canonical t : ℝ))
    convert! h.neg_left using 1 <;> ext t <;>
      simp only [Function.comp_def, Pi.neg_apply, Nat.cast_add, Nat.cast_one, neg_sub]
  exact h'.symm

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem canonical_frontier_logRate_equivalent_time :
    (fun t : ℕ => logRate (frontier canonical t : ℝ)) ~[atTop]
      (fun t => logRate ((t : ℝ) + 1)) := by
  have ht : Tendsto (fun t : ℕ => (t : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  convert! canonical_frontier_equivalent_time.div
    (canonical_frontier_equivalent_time.log ht) using 1 <;> rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem canonical_sharp_frontier_clock :
    (fun t : ℕ => (frontier canonical t : ℝ) - ((t : ℝ) + 1) -
      logRate ((t : ℝ) + 1) / 3) =o[atTop]
      (fun t => logRate ((t : ℝ) + 1)) := by
  have hclock := canonical_frontier_clock_frontier_littleO.trans_isBigO
    canonical_frontier_logRate_equivalent_time.isBigO
  have hchange := canonical_frontier_logRate_equivalent_time.isLittleO.const_mul_left
    (1 / 3 : ℝ)
  have h := hclock.add hchange
  apply h.congr_left
  intro t
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

end EKG.CanonicalEndpoint
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.CanonicalEndpoint

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def a (n : ℕ) : ℕ := EKG.canonical.a (n - 1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def smoothValue (m : ℕ) : ℕ :=
  if m.Prime ∧ m ≠ 2 then 2 * m
  else if (m / 3).Prime ∧ m / 3 ≠ 2 ∧ m = 3 * (m / 3) then
    2 * (m / 3)
  else m

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def b (n : ℕ) : ℕ := smoothValue (a n)

end EKG.CanonicalEndpoint
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.PartB

open Real Filter

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem canonical_missing_composite_upper_bound {i u e : ℕ}
    (hi : 8 ≤ i) (hu : 1 < u) (hnp : ¬ u.Prime)
    (hbelow : u < frontier canonical i)
    (hfree : ¬ UsedBefore canonical.a (i + 1) u) (hue : u ≤ e) :
    (frontier canonical i : ℝ) - (u : ℝ) ≤
      2 * (u.minFac : ℝ) * (13 * Nat.primeCounting (Nat.sqrt e) + 724 : ℕ) := by
  have h15 := HoleCounting.missing_composite_ge_fifteen canonical
    hi hu hnp hbelow hfree
  have hbase := canonical.missing_composite_bound h15 hnp hbelow hfree
  have hpi : Nat.primeCounting (Nat.sqrt u) ≤ Nat.primeCounting (Nat.sqrt e) :=
    Nat.monotone_primeCounting (Nat.sqrt_le_sqrt hue)
  have hcount : 13 * Nat.primeCounting (Nat.sqrt u) + 724 ≤
      13 * Nat.primeCounting (Nat.sqrt e) + 724 := by omega
  have hnat : frontier canonical i - u ≤
      2 * u.minFac * (13 * Nat.primeCounting (Nat.sqrt e) + 724) :=
    hbase.trans (Nat.mul_le_mul_left (2 * u.minFac) hcount)
  have hreal : ((frontier canonical i - u : ℕ) : ℝ) ≤
      ((2 * u.minFac * (13 * Nat.primeCounting (Nat.sqrt e) + 724) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_sub hbelow.le] at hreal
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hreal

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem canonical_missing_composite_rough {i u e : ℕ} {B : ℝ}
    (hi : 8 ≤ i) (hu : 1 < u) (hnp : ¬ u.Prime)
    (hbelow : u < frontier canonical i)
    (hfree : ¬ UsedBefore canonical.a (i + 1) u) (hue : u ≤ e)
    (hgap : 2 * B * (13 * Nat.primeCounting (Nat.sqrt e) + 724 : ℕ) <
      (frontier canonical i : ℝ) - (u : ℝ)) :
    ∀ p : ℕ, p.Prime → p ∣ u → B < (p : ℝ) := by
  have hbound := canonical_missing_composite_upper_bound hi hu hnp hbelow hfree hue
  intro p hp hpd
  have hmin : u.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpd
  have hminreal : (u.minFac : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmin
  by_contra h
  have hpB : (p : ℝ) ≤ B := le_of_not_gt h
  have hmul := mul_le_mul_of_nonneg_right (hminreal.trans hpB)
    (show (0 : ℝ) ≤ (13 * Nat.primeCounting (Nat.sqrt e) + 724 : ℕ) by positivity)
  nlinarith only [hbound, hgap, hmul]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem canonical_missing_composite_geometry {t h e : ℕ}
    (ht : 8 ≤ t) (hh : 1 < h) (hnp : ¬ h.Prime)
    (hbelow : h < frontier canonical t)
    (hfree : ¬ UsedBefore canonical.a (t + 1) h) (hhe : h ≤ e) :
    h.minFac.Prime ∧ h.minFac ∣ h ∧ h.minFac ^ 2 ≤ h ∧
      (frontier canonical t : ℝ) - (h : ℝ) ≤
        2 * (h.minFac : ℝ) * (13 * Nat.primeCounting (Nat.sqrt e) + 724 : ℕ) := by
  refine ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd h,
    Nat.minFac_sq_le_self (by omega) hnp, ?_⟩
  exact canonical_missing_composite_upper_bound ht hh hnp hbelow hfree hhe

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem eventually_hole_factor_count_real :
    ∀ᶠ x : ℝ in atTop,
      13 * sqrtPrimeCount x + 724 ≤ 802 * sqrtLogRate x := by
  filter_upwards [eventually_sqrtPrimeCount_le, eventually_one_le_sqrtLogRate]
    with x hp hr
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem eventually_hole_factor_count :
    ∀ᶠ e : ℕ in atTop,
      ((13 * Nat.primeCounting (Nat.sqrt e) + 724 : ℕ) : ℝ) ≤
        802 * sqrtLogRate (e : ℝ) := by
  have h := (tendsto_natCast_atTop_atTop :
    Tendsto (fun e : ℕ => (e : ℝ)) atTop atTop).eventually
      eventually_hole_factor_count_real
  filter_upwards [h] with e he
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, primeCounting_sqrt_nat_eq]
    using he

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem eventually_canonical_hole_factor_count :
    ∀ᶠ t : ℕ in atTop,
      ((13 * Nat.primeCounting (Nat.sqrt (frontier canonical t)) + 724 : ℕ) : ℝ) ≤
        802 * sqrtLogRate (frontier canonical t : ℝ) :=
  (frontier_tendsto_atTop canonical).eventually eventually_hole_factor_count

end EKG.PartB
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.PartB

open Real Filter

structure HoleParameters (delta : ℝ) (t h M : ℕ) (B : ℝ) : Prop where
  factor_prime : h.minFac.Prime
  factor_dvd : h.minFac ∣ h
  factor_sq : h.minFac ^ 2 ≤ h
  gap_upper : (frontier canonical t : ℝ) - (h : ℝ) ≤
    1604 * logRate (frontier canonical t)
  scale_large : 3 < B
  multiplier_lt : (M : ℝ) < B
  cube : (frontier canonical t : ℝ) < B ^ 3
  stride : (frontier canonical t : ℝ) ≤ (2 * h.minFac * M : ℕ) * B
  rough_scale : 2 * B *
    (13 * Nat.primeCounting (Nat.sqrt (frontier canonical t)) + 724 : ℕ) ≤
      delta / 3 * logRate (frontier canonical t)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem eventually_hole_parameters (delta : ℝ) (hdelta : 0 < delta) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ᶠ t : ℕ in atTop, ∀ h : ℕ,
      2 ≤ h → ¬ h.Prime → h < frontier canonical t →
      ¬ UsedBefore canonical.a (t + 1) h →
      delta * logRate (frontier canonical t) ≤
        (frontier canonical t : ℝ) - (h : ℝ) →
      HoleParameters delta t h M
        (delta / (6 * 802) * Real.sqrt (frontier canonical t)) := by
  let alpha : ℝ := delta / 1604
  let beta : ℝ := delta / (6 * 802)
  have ha : 0 < alpha := by dsimp [alpha]; positivity
  have hb : 0 < beta := by dsimp [beta]; positivity
  have hab : 0 < alpha * beta := mul_pos ha hb
  have hb3 : 0 < beta ^ 3 := pow_pos hb 3
  have halpha : 1604 * alpha = delta := by dsimp [alpha]; ring
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (alpha * beta))
  let M := N + 2
  have hM : 2 ≤ M := by dsimp [M]; omega
  have hMN : (N : ℝ) ≤ M := by dsimp [M]; push_cast; linarith
  have hN' : 1 < (N : ℝ) * (alpha * beta) := (div_lt_iff₀ hab).mp hN
  have habM : 1 ≤ (alpha * beta) * M := by
    have h := mul_le_mul_of_nonneg_left hMN hab.le
    nlinarith only [h, hN']
  have hf : Tendsto (fun t => (frontier canonical t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)
  have hroot : Tendsto (fun t => Real.sqrt (frontier canonical t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hf
  refine ⟨M, hM, ?_⟩
  filter_upwards [eventually_canonical_hole_factor_count,
    eventually_ge_atTop (8 : ℕ), hf.eventually (eventually_gt_atTop (2 : ℝ)),
    hroot.eventually (eventually_gt_atTop ((M : ℝ) / beta)),
    hroot.eventually (eventually_gt_atTop (3 / beta)),
    hroot.eventually (eventually_gt_atTop (1 / beta ^ 3))]
    with t hcount ht he2 hrootM hroot3 hrootcube
  intro h hh hnp hbelow hfree hgap
  let e : ℝ := frontier canonical t
  let q : ℝ := Real.sqrt e
  let s : ℝ := h.minFac
  let F : ℝ := (13 * Nat.primeCounting (Nat.sqrt (frontier canonical t)) + 724 : ℕ)
  let B : ℝ := beta * q
  have he : 0 < e := by dsimp [e]; linarith
  have helog : 0 < Real.log e := Real.log_pos (by dsimp [e]; linarith)
  have hq : 0 < q := Real.sqrt_pos.2 he
  have hq0 : 0 ≤ q := hq.le
  have hsq : q ^ 2 = e := Real.sq_sqrt he.le
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hF0 : 0 ≤ F := by dsimp [F]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨hsprime, hsdvd, hssq, hbound⟩ :=
    canonical_missing_composite_geometry ht (by omega : 1 < h) hnp hbelow hfree hbelow.le
  have hssqreal : s ^ 2 ≤ (h : ℝ) := by dsimp [s]; exact_mod_cast hssq
  have hhe : (h : ℝ) ≤ e := by dsimp [e]; exact_mod_cast hbelow.le
  have hsroot : s ≤ q := Real.le_sqrt_of_sq_le (hssqreal.trans hhe)
  change e - (h : ℝ) ≤ 2 * s * F at hbound
  change F ≤ 802 * sqrtLogRate e at hcount
  have hmajor : e - (h : ℝ) ≤ 1604 * logRate e := by
    have hsf := mul_le_mul_of_nonneg_right hsroot hF0
    calc
      e - (h : ℝ) ≤ 2 * s * F := hbound
      _ ≤ 2 * q * F := by nlinarith only [hsf]
      _ ≤ 2 * q * (802 * sqrtLogRate e) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = 1604 * logRate e := by
        rw [← sqrtLogRate_mul_sqrt he.le]
        dsimp [q]
        ring
  have hupper : e - (h : ℝ) ≤ (1604 * s * q) / Real.log e := by
    calc
      e - (h : ℝ) ≤ 2 * s * F := hbound
      _ ≤ 2 * s * (802 * sqrtLogRate e) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = (1604 * s * q) / Real.log e := by dsimp [sqrtLogRate, q]; ring
  have hscaled : delta * e ≤ 1604 * s * q := by
    change delta * (e / Real.log e) ≤ e - (h : ℝ) at hgap
    rw [← mul_div_assoc] at hgap
    have hlo := (div_le_iff₀ helog).mp hgap
    have hhi := (le_div_iff₀ helog).mp hupper
    exact hlo.trans hhi
  have hcancel : (alpha * q) * (1604 * q) ≤ s * (1604 * q) := by
    calc
      (alpha * q) * (1604 * q) = delta * e := by rw [← halpha, ← hsq]; ring
      _ ≤ s * (1604 * q) := by nlinarith only [hscaled]
  have hslower : alpha * q ≤ s :=
    (mul_le_mul_iff_left₀ (show (0 : ℝ) < 1604 * q by positivity)).mp hcancel
  have hthree : 3 < B := by
    have h := (div_lt_iff₀ hb).mp hroot3
    dsimp [B, q, e]
    nlinarith only [h]
  have hMlt : (M : ℝ) < B := by
    have h := (div_lt_iff₀ hb).mp hrootM
    dsimp [B, q, e]
    nlinarith only [h]
  have hcube : e < B ^ 3 := by
    have hrootcube' : 1 < beta ^ 3 * q := by
      have h := (div_lt_iff₀ hb3).mp hrootcube
      dsimp [q, e]
      nlinarith only [h]
    have hmul := mul_lt_mul_of_pos_right hrootcube' he
    have hid : (beta ^ 3 * q) * e = B ^ 3 := by
      dsimp [B]
      rw [← hsq]
      ring
    simpa only [one_mul, hid] using hmul
  have hstride : e ≤ (2 * s * M) * B := by
    have hm := mul_le_mul_of_nonneg_right habM he.le
    have hsmul := mul_le_mul_of_nonneg_right hslower
      (show (0 : ℝ) ≤ 2 * (M : ℝ) * B by positivity)
    calc
      e ≤ (2 * ((alpha * beta) * M)) * e := by nlinarith only [hm, he]
      _ = (alpha * q) * (2 * (M : ℝ) * B) := by
        dsimp [B]
        rw [← hsq]
        ring
      _ ≤ s * (2 * (M : ℝ) * B) := hsmul
      _ = (2 * s * M) * B := by ring
  have hrough : 2 * B * F ≤ delta / 3 * logRate e := by
    calc
      2 * B * F ≤ 2 * B * (802 * sqrtLogRate e) :=
        mul_le_mul_of_nonneg_left hcount (by positivity)
      _ = delta / 3 * logRate e := by
        rw [← sqrtLogRate_mul_sqrt he.le]
        dsimp [B, beta, q]
        ring
  refine ⟨hsprime, hsdvd, hssq, hmajor, hthree, hMlt, hcube, ?_, hrough⟩
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hstride

end EKG.PartB
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.PartB

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def rungs (t h s M : ℕ) : Finset ℕ :=
  progressionIndices ((h + frontier canonical t)/2) (frontier canonical t) (2*s*M)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def successorRungs (t h s M : ℕ) : Finset ℕ := by
  classical
  exact (rungs t h s M).filter (fun j => 2*s*M*j ≠ canonical.a t)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
noncomputable def discardedRungs (t h s M : ℕ) : Finset ℕ := by
  classical
  exact (rungs t h s M).filter (fun j => 2*s*M*j = canonical.a t)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem rungs_card_exact (t h s M : ℕ) :
    (rungs t h s M).card =
      ((frontier canonical t-1)/(2*s*M)+1) -
        (((h+frontier canonical t)/2)/(2*s*M)+1) := by
  simp only [rungs, progressionIndices, Nat.card_Ico]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem rungs_card_split (t h s M : ℕ) :
    (successorRungs t h s M).card + (discardedRungs t h s M).card =
      (rungs t h s M).card := by
  classical
  simpa only [successorRungs, discardedRungs, not_not] using
    (Finset.card_filter_add_card_filter_not (s := rungs t h s M)
      (fun j => 2*s*M*j ≠ canonical.a t))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem discarded_card_le_one {t h s M : ℕ} (hs : 0 < s) (hM : 0 < M) :
    (discardedRungs t h s M).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro j hj k hk
  have hjval := (Finset.mem_filter.mp hj).2
  have hkval := (Finset.mem_filter.mp hk).2
  have hd : 0 < 2*s*M := by positivity
  exact Nat.eq_of_mul_eq_mul_left hd (hjval.trans hkval.symm)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem successor_rungs_count {t h s M : ℕ} (hs : 0 < s) (hM : 0 < M) :
    (frontier canonical t : ℝ) - (h : ℝ) ≤
      4 * (s : ℝ) * M * ((successorRungs t h s M).card + 2 : ℕ) := by
  have hd : 0 < 2*s*M := by positivity
  have hc := progression_span_le (e := (h+frontier canonical t)/2)
    (v := frontier canonical t) hd (le_refl (rungs t h s M).card)
  have hmid : 2*((h+frontier canonical t)/2) ≤ h+frontier canonical t := by omega
  have hreal : (frontier canonical t : ℝ) ≤
      (((h+frontier canonical t)/2 : ℕ) : ℝ) +
        (2 : ℝ)*s*M*((rungs t h s M).card+1 : ℕ) := by exact_mod_cast hc
  have hmidreal : 2*(((h+frontier canonical t)/2 : ℕ) : ℝ) ≤
      (h : ℝ)+frontier canonical t := by exact_mod_cast hmid
  have hcard : (rungs t h s M).card ≤ (successorRungs t h s M).card+1 := by
    have := rungs_card_split t h s M
    have := discarded_card_le_one (t:=t) (h:=h) hs hM
    omega
  have hcardreal : ((rungs t h s M).card+1 : ℕ) ≤
      ((successorRungs t h s M).card+2 : ℕ) := by omega
  have hcast : (((rungs t h s M).card+1 : ℕ) : ℝ) ≤
      (((successorRungs t h s M).card+2 : ℕ) : ℝ) := by exact_mod_cast hcardreal
  have hm := mul_le_mul_of_nonneg_left hcast (show (0:ℝ) ≤ 4*s*M by positivity)
  linarith

structure SuccessorWitness (t h s M j i : ℕ) : Prop where
  index_ge : 2 ≤ i
  index_lt : i < t
  value_eq : canonical.a i = 2*s*M*j
  successor_lt : canonical.a (i+1) < h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem many_successors {t h s M : ℕ}
    (hh : 2 ≤ h) (hbelow : h < frontier canonical t)
    (hfree : ¬ UsedBefore canonical.a (t+1) h)
    (hs : s.Prime) (hsh : s ∣ h) (hM : 2 ≤ M) :
    ∃ index : ℕ → ℕ,
      (∀ j ∈ successorRungs t h s M, SuccessorWitness t h s M j (index j)) ∧
      Set.InjOn (fun j => canonical.a (index j+1))
        (successorRungs t h s M : Set ℕ) := by
  classical
  have hd : 0 < 2*s*M := by have := hs.pos; positivity
  have hex : ∀ j : ℕ, ∃ i : ℕ, j ∈ successorRungs t h s M →
      SuccessorWitness t h s M j i := by
    intro j
    by_cases hj : j ∈ successorRungs t h s M
    · obtain ⟨hjr,hjlast⟩ := Finset.mem_filter.mp hj
      obtain ⟨hylo,hyhi⟩ := progressionIndices_bounds hd hjr
      have hyh : h < 2*s*M*j := by omega
      have hypos : 0 < 2*s*M*j := by omega
      have heven : 2 ∣ 2*s*M*j :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_right 2 s) M) j
      obtain ⟨i,hi,hval⟩ := smaller_even_used canonical hypos heven hyhi
      have hit : i < t := by
        have hil : i ≤ t := by omega
        have hne : i ≠ t := by intro heq; subst i; exact hjlast hval.symm
        omega
      have hi2 : 2 ≤ i := by
        by_contra hn
        have hc : i=0 ∨ i=1 := by omega
        rcases hc with hc | hc
        · rw [hc,canonical.seed_zero] at hval
          omega
        · rw [hc,canonical.seed_one] at hval
          omega
      have hsi : s ∣ canonical.a i := by
        rw [hval]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_left s 2) M) j
      exact ⟨i,fun _ => ⟨hi2,hit,hval,
        MissingComposites.successor_lt_missing canonical hit (by omega) hfree hs hsi hsh⟩⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  let index : ℕ → ℕ := fun j => Classical.choose (hex j)
  have hw : ∀ j ∈ successorRungs t h s M, SuccessorWitness t h s M j (index j) :=
    fun j => Classical.choose_spec (hex j)
  refine ⟨index,hw,?_⟩
  intro j hj k hk heq
  have hij : index j = index k := by
    have := canonical.injective heq
    omega
  have hval : (2*s*M)*j = (2*s*M)*k := by
    rw [← (hw j hj).value_eq, ← (hw k hk).value_eq,hij]
  exact Nat.eq_of_mul_eq_mul_left hd hval

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem successor_ordinary {s M j i : ℕ}
    (hi : 2 ≤ i) (hs : s.Prime) (hM : 2 ≤ M) (hj : 0 < j)
    (hy : canonical.a i = 2*s*M*j)
    (hbelow : canonical.a (i+1) < frontier canonical i) :
    ¬ (canonical.a (i+1)).Prime ∧
      ¬ spanTickValue (canonical.a (i+1)) ∧
      smoothValue (canonical.a (i+1)) = canonical.a (i+1) := by
  have hfree : ¬ UsedBefore canonical.a (i+1) (canonical.a (i+1)) := term_unused canonical (i+1)
  have hodd : ¬ 2 ∣ canonical.a (i+1) := by
    intro heven
    exact hfree (smaller_even_used canonical (canonical.positive _) heven hbelow)
  have heven : 2 ∣ canonical.a i := by
    rw [hy]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_right 2 s) M) j
  have hcomp : ¬ (canonical.a (i+1)).Prime := by
    intro hp
    have hp2 : canonical.a (i+1) ≠ 2 := by intro heq; apply hodd; rw [heq]
    have hb := prime_occurrence_block canonical hp hp2 rfl
    have htwice : canonical.a i = 2*canonical.a (i+1) := by simpa using hb.2.1
    have heq : canonical.a (i+1) = s*(M*j) := by nlinarith [hy]
    have hMj : 2 ≤ M*j := by nlinarith
    have hsdiv : s ∣ canonical.a (i+1) := by rw [heq]; exact Nat.dvd_mul_right s _
    have hslt : s < canonical.a (i+1) := by rw [heq]; nlinarith [hs.pos]
    exact (Nat.not_prime_of_dvd_of_lt hsdiv hs.two_le hslt) hp
  have hnottick : ¬ spanTickValue (canonical.a (i+1)) := by
    rintro ⟨p,hp,hp2,hval⟩
    obtain ⟨n,hn,hindex,hprev⟩ := odd_prime_tick_unique canonical hp hp2 hval
    have heq : canonical.a i = p := by simpa using hprev
    exact primeStructure_odd_not_two_dvd hp hp2 (by rwa [←heq])
  exact ⟨hcomp,hnottick,smoothValue_of_ordinary hcomp hnottick
    (by intro heq; apply hodd; rw [heq]; norm_num)⟩

end EKG.PartB
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.PartB

open Real Filter

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem occurrence_late (N : ℕ) :
    ∃ X : ℝ, ∀ e : ℝ, X ≤ e → ∀ i : ℕ,
      e / 2 < (canonical.a i : ℝ) → N ≤ i := by
  classical
  let F : ℕ := (Finset.range N).sup canonical.a
  refine ⟨2 * (F : ℝ), ?_⟩
  intro e he i hy
  by_contra h
  have hi : i < N := by omega
  have hbound : canonical.a i ≤ F :=
    Finset.le_sup (Finset.mem_range.mpr hi)
  have hboundreal : (canonical.a i : ℝ) ≤ (F : ℝ) := by
    exact_mod_cast hbound
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem logRate_mono_of_one_le_log {f e : ℝ}
    (hf : 0 < f) (hlogf : 1 ≤ Real.log f) (hfe : f ≤ e) :
    logRate f ≤ logRate e := by
  have he : 0 < e := hf.trans_le hfe
  have hlogfpos : 0 < Real.log f := by linarith
  have hloge : 0 < Real.log e :=
    hlogfpos.trans_le (Real.log_le_log hf hfe)
  have hexpf : Real.exp 1 ≤ f := (Real.le_log_iff_exp_le hf).mp hlogf
  have hratio := Real.log_div_self_antitoneOn hexpf (hexpf.trans hfe) hfe
  have hcross := (div_le_div_iff₀ he hf).mp hratio
  unfold logRate
  apply (div_le_div_iff₀ hlogfpos hloge).mpr
  nlinarith only [hcross]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem successor_localization :
    ∃ H : ℝ, 0 < H ∧ ∀ N : ℕ, ∃ X : ℝ,
      ∀ e : ℝ, X ≤ e → ∀ i : ℕ,
        e / 2 < (canonical.a i : ℝ) → (canonical.a i : ℝ) ≤ e →
        smoothValue (canonical.a i) = canonical.a i →
        smoothValue (canonical.a (i + 1)) = canonical.a (i + 1) →
        N ≤ i ∧
          |(canonical.a (i + 1) : ℝ) - (canonical.a i : ℝ)| ≤
            H * logRate e := by
  classical
  obtain ⟨C, hC, N₀, hN₀⟩ := smoothed_rate canonical
  have htime : Tendsto (fun i : ℕ => ((i + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  obtain ⟨Nlog, hNlog⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp htime).eventually
      (eventually_ge_atTop (max (2 * C) (2 * Real.log 2))))
  refine ⟨32 * C + 1, by positivity, ?_⟩
  intro N
  obtain ⟨Xocc, hocc⟩ := occurrence_late (N + N₀ + Nlog + 2)
  refine ⟨max 6 (max Xocc (Real.exp (2 * Real.log 4))), ?_⟩
  intro e he i hy hyupper hysmooth husmooth
  have he6 : 6 ≤ e := (le_max_left _ _).trans he
  have heinner : max Xocc (Real.exp (2 * Real.log 4)) ≤ e :=
    (le_max_right _ _).trans he
  have heocc : Xocc ≤ e := (le_max_left _ _).trans heinner
  have heexp : Real.exp (2 * Real.log 4) ≤ e :=
    (le_max_right _ _).trans heinner
  have hepos : 0 < e := by linarith
  have heone : 1 < e := by linarith
  have hi : N + N₀ + Nlog + 2 ≤ i := hocc e heocc i hy
  have hiN : N ≤ i := by omega
  have hibase : N₀ ≤ i := by omega
  have hinextbase : N₀ ≤ i + 1 := by omega
  have hilog : Nlog ≤ i := by omega
  let T : ℝ := ((i + 1 : ℕ) : ℝ)
  let U : ℝ := ((i + 1 + 1 : ℕ) : ℝ)
  have hTpos : 0 < T := by dsimp [T]; positivity
  have hTone : 1 ≤ T := by
    dsimp [T]
    exact_mod_cast (show 1 ≤ i + 1 by omega)
  have hUT : U = T + 1 := by simp [T, U]
  have hlogTbound : max (2 * C) (2 * Real.log 2) ≤ Real.log T := hNlog i hilog
  have hlogTlarge : 2 * C ≤ Real.log T :=
    (le_max_left _ _).trans hlogTbound
  have hlogTtwo : 2 * Real.log 2 ≤ Real.log T :=
    (le_max_right _ _).trans hlogTbound
  have hlogTpos : 0 < Real.log T := by linarith
  have hcurrent := hN₀ i hibase
  rw [hysmooth] at hcurrent
  change |(canonical.a i : ℝ) - T| ≤ C * logRate T at hcurrent
  have hhalf : C * logRate T ≤ T / 2 := by
    unfold logRate
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hlogTpos).mpr
    have hmul := mul_le_mul_of_nonneg_left hlogTlarge hTpos.le
    nlinarith only [hmul]
  have hcurrenthalf := abs_le.mp (hcurrent.trans hhalf)
  have hTlower : e / 4 ≤ T := by linarith [hcurrenthalf.2]
  have hTupper : T ≤ 2 * e := by linarith [hcurrenthalf.1]
  have hlogE : 2 * Real.log 4 ≤ Real.log e := by
    have h := Real.log_le_log (Real.exp_pos (2 * Real.log 4)) heexp
    rwa [Real.log_exp] at h
  have hL : 0 ≤ logRate e := logRate_nonneg heone
  have hrateTfour : logRate T ≤ 4 * logRate e :=
    logRate_le_of_quarter_comparable hepos hTlower hTupper hlogE
  have hrateT : logRate T ≤ 16 * logRate e := by linarith
  have hrateUT : logRate U ≤ 4 * logRate T :=
    logRate_le_of_comparable hTpos (by linarith) (by linarith) hlogTtwo
  have hrateU : logRate U ≤ 16 * logRate e := by linarith
  have hrateone : 1 ≤ logRate e := by
    unfold logRate
    apply (le_div_iff₀ (Real.log_pos heone)).mpr
    have h := Real.log_le_sub_one_of_pos hepos
    linarith
  have hnext := hN₀ (i + 1) hinextbase
  rw [husmooth] at hnext
  change |(canonical.a (i + 1) : ℝ) - U| ≤ C * logRate U at hnext
  have hcurrentbound : |(canonical.a i : ℝ) - T| ≤ C * (16 * logRate e) :=
    hcurrent.trans (mul_le_mul_of_nonneg_left hrateT hC.le)
  have hnextbound : |(canonical.a (i + 1) : ℝ) - U| ≤ C * (16 * logRate e) :=
    hnext.trans (mul_le_mul_of_nonneg_left hrateU hC.le)
  have hunit : |U - T| = 1 := by
    have h : U - T = 1 := by linarith
    rw [h]
    norm_num
  have htriangle := abs_sub_le (canonical.a (i + 1) : ℝ) U (canonical.a i : ℝ)
  have htriangle' := abs_sub_le U T (canonical.a i : ℝ)
  rw [hunit, abs_sub_comm T (canonical.a i : ℝ)] at htriangle'
  refine ⟨hiN, ?_⟩
  nlinarith only [htriangle, htriangle', hcurrentbound, hnextbound, hrateone]

end EKG.PartB
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.PartB

open Real Filter

structure PrimeSuccessorWitness (t h s M : ℕ) (H : ℝ) (j i q : ℕ) : Prop
    extends SuccessorWitness t h s M j i where
  cofactor_prime : q.Prime
  successor_eq : canonical.a (i+1) = s*q
  window_lower : (frontier canonical t : ℝ) - H*logRate (frontier canonical t) <
    (canonical.a (i+1) : ℝ)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem many_prime_successors :
    ∃ H : ℝ, 0 < H ∧ ∀ delta : ℝ, 0 < delta → ∃ X : ℝ,
      ∀ t h s M : ℕ, ∀ B : ℝ,
      X ≤ (frontier canonical t : ℝ) →
      2 ≤ h → h < frontier canonical t →
      ¬ UsedBefore canonical.a (t+1) h →
      s.Prime → s ∣ h → 2 ≤ M → 3 < B → (M : ℝ) < B →
      delta*logRate (frontier canonical t) ≤ (frontier canonical t : ℝ)-(h : ℝ) →
      (frontier canonical t : ℝ)-(h : ℝ) ≤ 1604*logRate (frontier canonical t) →
      2*B*(13*Nat.primeCounting (Nat.sqrt (frontier canonical t))+724 : ℕ) ≤
        delta/3*logRate (frontier canonical t) →
      (frontier canonical t : ℝ) ≤ (2*s*M : ℕ)*B →
      (frontier canonical t : ℝ) < B^3 →
      ∃ index cofactor : ℕ → ℕ,
        (∀ j ∈ successorRungs t h s M,
          PrimeSuccessorWitness t h s M H j (index j) (cofactor j)) ∧
        Set.InjOn cofactor (successorRungs t h s M : Set ℕ) := by
  obtain ⟨H₀,hH₀,hlocal⟩ := successor_localization
  refine ⟨H₀+802,by linarith,?_⟩
  intro delta hdelta
  obtain ⟨NA,hA⟩ := PartA.canonical_upper_excursion (delta/6) (by positivity)
  have hf : Tendsto (fun i => (frontier canonical i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)
  obtain ⟨Nlog,hNlog⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp hf).eventually (eventually_ge_atTop (1:ℝ)))
  let N := NA+Nlog+8
  obtain ⟨Xlate,hlate⟩ := occurrence_late N
  obtain ⟨Xloc,hloc⟩ := hlocal N
  refine ⟨max 32 (max Xlate Xloc),?_⟩
  intro t h s M B hX hh hbelow hfree hs hsh hM hB hMB hgap hupper hscale hstride hcube
  classical
  let e : ℝ := frontier canonical t
  have he32 : 32 ≤ e := (le_max_left _ _).trans hX
  have heinner : max Xlate Xloc ≤ e := (le_max_right _ _).trans hX
  have heXlate : Xlate ≤ e := (le_max_left _ _).trans heinner
  have heXloc : Xloc ≤ e := (le_max_right _ _).trans heinner
  have hepos : 0 < e := by linarith
  have hLpos : 0 < logRate e := div_pos hepos (Real.log_pos (by linarith))
  have hd : 0 < 2*s*M := by have := hs.pos; positivity
  obtain ⟨index,hindex,hsuccinj⟩ := many_successors hh hbelow hfree hs hsh hM
  let cofactor : ℕ → ℕ := fun j => canonical.a (index j+1)/s
  have hw : ∀ j ∈ successorRungs t h s M,
      PrimeSuccessorWitness t h s M (H₀+802) j (index j) (cofactor j) := by
    intro j hj
    let n := index j
    let u := canonical.a (n+1)
    have w : SuccessorWitness t h s M j n := hindex j hj
    have hjr := (Finset.mem_filter.mp hj).1
    obtain ⟨hylo,hyhi⟩ := progressionIndices_bounds hd hjr
    have hymid : h+frontier canonical t < 2*(2*s*M*j) := by omega
    have hymidreal : (h : ℝ)+e < 2*(canonical.a n : ℝ) := by
      rw [w.value_eq]
      dsimp [e]
      exact_mod_cast hymid
    have hyhalf : e/2 < (canonical.a n : ℝ) := by
      have hhreal : (0:ℝ) ≤ h := by positivity
      linarith
    have hyupper : (canonical.a n : ℝ) ≤ e := by
      rw [w.value_eq]
      dsimp [e]
      exact_mod_cast hyhi.le
    have hnN : N ≤ n := hlate e heXlate n hyhalf
    have hn8 : 8 ≤ n := by dsimp [N] at hnN; omega
    have hjpos : 0 < j := by
      by_contra hn
      have hz : j=0 := by omega
      rw [hz,Nat.mul_zero] at hylo
      omega
    have heven : 2 ∣ canonical.a n := by
      rw [w.value_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_mul_right 2 s) M) j
    have hybig : 6 < canonical.a n := by
      have hyreal : (6:ℝ) < canonical.a n := by linarith
      exact_mod_cast hyreal
    have hycomp : ¬ (canonical.a n).Prime :=
      Nat.not_prime_of_dvd_of_lt heven (by decide) (by omega)
    have hysmooth : smoothValue (canonical.a n)=canonical.a n :=
      smoothValue_of_ordinary hycomp (even_not_tick heven) (by omega)

    have hnA : NA ≤ n := by dsimp [N] at hnN; omega
    have hnlog : Nlog ≤ n := by dsimp [N] at hnN; omega
    have hlogf : 1 ≤ Real.log (frontier canonical n : ℝ) := hNlog n hnlog
    have hfpos : (0:ℝ) < frontier canonical n := by
      exact_mod_cast (frontier_spec canonical n).1
    have hfmono : (frontier canonical n : ℝ) ≤ e := by
      dsimp [e]
      exact_mod_cast (frontier_monotone canonical w.index_lt.le)
    have hrate := logRate_mono_of_one_le_log hfpos hlogf hfmono
    have ha : max ((nonTickTop canonical n : ℝ)-(frontier canonical n : ℝ)) 0 ≤
        (delta/6)*logRate (frontier canonical n) := by
      simpa only [logRate,←mul_div_assoc] using hA n hnA
    have hyTop : (canonical.a n : ℝ) ≤ nonTickTop canonical n := by
      exact_mod_cast (nonTick_le_top canonical (le_refl n) (even_not_tick heven))
    have hfdown : (canonical.a n : ℝ)-(frontier canonical n : ℝ) ≤
        (delta/6)*logRate e := by
      have hmul := mul_le_mul_of_nonneg_left hrate (show (0:ℝ) ≤ delta/6 by positivity)
      have hmax := le_max_left ((nonTickTop canonical n : ℝ)-(frontier canonical n : ℝ)) 0
      linarith
    have hult : (u : ℝ) < (h : ℝ) := by exact_mod_cast w.successor_lt
    have hpost : delta/3*logRate e < (frontier canonical n : ℝ)-(u : ℝ) := by
      nlinarith only [hfdown,hymidreal,hult,hgap]
    have hubelow : u < frontier canonical n := by
      have : (u : ℝ) < (frontier canonical n : ℝ) := by
        have : 0 < delta/3*logRate e := by positivity
        linarith
      exact_mod_cast this
    obtain ⟨hucomp,hunottick,husmooth⟩ :=
      successor_ordinary w.index_ge hs hM hjpos w.value_eq hubelow
    have hufree : ¬ UsedBefore canonical.a (n+1) u := term_unused canonical (n+1)
    have huone : 1 < u := by
      have hup := canonical.positive (n+1)
      have hune : u ≠ 1 := by
        intro heq
        have := canonical.injective (heq.trans canonical.seed_zero.symm)
        omega
      omega

    have hu15 := HoleCounting.missing_composite_ge_fifteen canonical
      hn8 huone hucomp hubelow hufree
    have hue : u ≤ frontier canonical t := (lt_trans w.successor_lt hbelow).le
    have hrough : ∀ p : ℕ, p.Prime → p ∣ u → B < (p : ℝ) := by
      apply canonical_missing_composite_rough hn8 huone hucomp hubelow hufree hue
      exact hscale.trans_lt hpost
    have hshared : SharedPrime u (2*s*M*j) := by
      obtain ⟨p,hp,hpy,hpu⟩ := canonical.eligible (n+1) (by omega)
      refine ⟨p,hp,hpu,?_⟩
      simpa only [Nat.add_sub_cancel,w.value_eq] using hpy
    have hjreal : (2*s*M : ℕ)*(j : ℝ) < e := by
      dsimp [e]
      exact_mod_cast hyhi
    have hdreal : (0:ℝ) < (2*s*M : ℕ) := by exact_mod_cast hd
    have hjB : (j : ℝ) < B := by nlinarith
    have hsd : s ∣ u := partA_factor_forcing hs hshared hrough hB hM hjpos hMB hjB
    have hprime : (cofactor j).Prime := by
      apply partA_prime_cofactor (canonical.positive (n+1)) hucomp hs hsd hrough
        (by linarith : 0<B)
      have huereal : (u : ℝ) < e := by
        dsimp [e,u]
        exact_mod_cast (lt_of_lt_of_le w.successor_lt hbelow.le)
      exact huereal.trans hcube
    have heq : u=s*cofactor j := (Nat.mul_div_cancel' hsd).symm
    have hlocbound := (hloc e heXloc n hyhalf hyupper hysmooth husmooth).2
    have hlocal_lower := (abs_le.mp hlocbound).1
    have hwindow : e-(H₀+802)*logRate e < (u : ℝ) := by
      nlinarith only [hlocal_lower,hymidreal,hupper]
    exact ⟨w,hprime,heq,hwindow⟩
  refine ⟨index,cofactor,hw,?_⟩
  intro j hj k hk heq
  have wj := hw j hj
  have wk := hw k hk
  apply hsuccinj hj hk
  change canonical.a (index j+1)=canonical.a (index k+1)
  rw [wj.successor_eq,wk.successor_eq,heq]

end EKG.PartB
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.PartB

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem window_gap_bound :
    ∃ H : ℝ, 0 < H ∧ ∀ delta : ℝ, 0 < delta → ∃ X : ℝ,
      ∀ eta : ℝ, 0 < eta → ∃ C : ℝ, 0 ≤ C ∧
      ∀ t h s M : ℕ, ∀ B : ℝ,
      X ≤ (frontier canonical t : ℝ) →
      2 ≤ h → h < frontier canonical t →
      ¬ UsedBefore canonical.a (t+1) h →
      s.Prime → s ∣ h → 2 ≤ M → 3 < B → (M : ℝ) < B →
      delta*logRate (frontier canonical t) ≤ (frontier canonical t : ℝ)-(h : ℝ) →
      (frontier canonical t : ℝ)-(h : ℝ) ≤ 1604*logRate (frontier canonical t) →
      2*B*(13*Nat.primeCounting (Nat.sqrt (frontier canonical t))+724 : ℕ) ≤
        delta/3*logRate (frontier canonical t) →
      (frontier canonical t : ℝ) ≤ (2*s*M : ℕ)*B →
      (frontier canonical t : ℝ) < B^3 →
      (frontier canonical t : ℝ)-(h : ℝ) ≤
        4*H*eta*(M : ℝ)*logRate (frontier canonical t) +
          4*(s : ℝ)*M*(C+2) := by
  classical
  obtain ⟨H,hH,hinjection⟩ := many_prime_successors
  refine ⟨H,hH,?_⟩
  intro delta hdelta
  obtain ⟨X,hinj⟩ := hinjection delta hdelta
  refine ⟨max 3 X,?_⟩
  intro eta heta
  obtain ⟨C,hC,hcapacity⟩ := PartA.prime_capacity_real_windows eta heta
  refine ⟨C,hC,?_⟩
  intro t h s M B hX hh hbelow hfree hs hsh hM hB hMB hgap hupper hscale hstride hcube
  let e : ℝ := frontier canonical t
  have he3 : 3 ≤ e := (le_max_left _ _).trans hX
  have heX : X ≤ e := (le_max_right _ _).trans hX
  have hL : 0 ≤ logRate e := logRate_nonneg (by linarith)
  have hsreal : (0:ℝ) < s := by exact_mod_cast hs.pos
  obtain ⟨index,cofactor,hw,hcofactor⟩ :=
    hinj t h s M B heX hh hbelow hfree hs hsh hM hB hMB
      hgap hupper hscale hstride hcube
  let F := (successorRungs t h s M).image cofactor
  have hcard : F.card=(successorRungs t h s M).card :=
    Finset.card_image_of_injOn hcofactor
  have hmembers : ∀ q ∈ F, q.Prime ∧
      (e-H*logRate e)/(s : ℝ) ≤ (q : ℝ) ∧
      (q : ℝ) ≤ (e-H*logRate e)/(s : ℝ)+H*logRate e/(s : ℝ) := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    have w := hw j hj
    have heq : (canonical.a (index j+1) : ℝ)=(s : ℝ)*(cofactor j : ℝ) := by
      exact_mod_cast w.successor_eq
    refine ⟨w.cofactor_prime,?_,?_⟩
    · apply (div_le_iff₀ hsreal).mpr
      nlinarith only [w.window_lower,heq]
    · have hu : (canonical.a (index j+1) : ℝ) ≤ e := by
        dsimp [e]
        exact_mod_cast (le_trans w.successor_lt.le hbelow.le)
      have hupperq : (cofactor j : ℝ) ≤ e/(s : ℝ) := by
        apply (le_div_iff₀ hsreal).mpr
        nlinarith only [hu,heq]
      have hid : (e-H*logRate e)/(s : ℝ)+H*logRate e/(s : ℝ)=e/(s : ℝ) := by ring
      rwa [hid]
  have hcap := hcapacity F ((e-H*logRate e)/(s : ℝ))
    (H*logRate e/(s : ℝ)) (by positivity) hmembers
  rw [hcard] at hcap
  have hcount : e-(h : ℝ) ≤ 4*(s : ℝ)*(M : ℝ)*
      (((successorRungs t h s M).card : ℝ)+2) := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      (successor_rungs_count (t:=t) (h:=h) hs.pos (by omega : 0<M))
  have hmulpos : (0:ℝ) ≤ 4*(s : ℝ)*M := by positivity
  calc
    e-(h : ℝ) ≤ 4*(s : ℝ)*(M : ℝ)*
        (((successorRungs t h s M).card : ℝ)+2) := hcount
    _ ≤ 4*(s : ℝ)*(M : ℝ)*(eta*(H*logRate e/(s : ℝ))+C+2) :=
      mul_le_mul_of_nonneg_left (by linarith) hmulpos
    _ = 4*H*eta*(M : ℝ)*logRate e+4*(s : ℝ)*M*(C+2) := by
      field_simp [ne_of_gt hsreal]
      <;> ring

end EKG.PartB
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.PartB

open Real Filter Asymptotics

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem canonical_missing_composite :
    ∀ delta : ℝ, 0 < delta → ∃ u0 : ℕ, ∀ u : ℕ, u0 ≤ u →
      ∀ h : ℕ, 2 ≤ h → ¬ h.Prime → h < frontier canonical u →
        ¬ UsedBefore canonical.a (u+1) h →
        (frontier canonical u : ℝ)-(h : ℝ) <
          delta*(frontier canonical u : ℝ)/Real.log (frontier canonical u) := by
  obtain ⟨H,hH,hwindow⟩ := window_gap_bound
  intro delta hdelta
  obtain ⟨M,hM,hparameters⟩ := eventually_hole_parameters delta hdelta
  obtain ⟨X,hwin⟩ := hwindow delta hdelta
  have hMpos : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  let eta : ℝ := delta/(16*H*M)
  have heta : 0<eta := by dsimp [eta]; positivity
  obtain ⟨C,hC,hcapacity⟩ := hwin eta heta
  let R : ℝ := 4*M*(C+2)
  have hR : 0<R := by dsimp [R]; positivity
  have hf : Tendsto (fun t => (frontier canonical t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (frontier_tendsto_atTop canonical)
  have hsmall : ∀ᶠ e : ℝ in atTop,
      |Real.log e| ≤ (delta/(4*R))*Real.sqrt e := by
    have h := (isLittleO_log_rpow_atTop (r:=(1/2:ℝ)) (by norm_num)).bound
      (by positivity : 0<delta/(4*R))
    filter_upwards [h,eventually_gt_atTop (0:ℝ)] with e he he0
    simpa only [Real.norm_eq_abs,←Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg e)] using he
  have heventual : ∀ᶠ t : ℕ in atTop, ∀ h : ℕ,
      2 ≤ h → ¬ h.Prime → h < frontier canonical t →
      ¬ UsedBefore canonical.a (t+1) h →
      (frontier canonical t : ℝ)-(h : ℝ) < delta*logRate (frontier canonical t) := by
    filter_upwards [hparameters,hf.eventually (eventually_ge_atTop X),
      hf.eventually (eventually_gt_atTop (3:ℝ)),hf.eventually hsmall]
      with t hparams hX he3 hlogsmall
    intro h hh hnp hbelow hfree
    let e : ℝ := frontier canonical t
    let B : ℝ := delta/(6*802)*Real.sqrt e
    have he : 0<e := by dsimp [e]; linarith
    have helog : 0<Real.log e := Real.log_pos (by dsimp [e]; linarith)
    have hL : 0<logRate e := div_pos he helog
    by_contra hno
    have hgap : delta*logRate e ≤ e-(h : ℝ) := le_of_not_gt hno
    have p := hparams h hh hnp hbelow hfree hgap
    have hbound := hcapacity t h h.minFac M B hX hh hbelow hfree
      p.factor_prime p.factor_dvd hM p.scale_large p.multiplier_lt hgap
      p.gap_upper p.rough_scale p.stride p.cube
    have hssq : (h.minFac : ℝ)^2 ≤ (h : ℝ) := by exact_mod_cast p.factor_sq
    have hhe : (h : ℝ) ≤ e := by dsimp [e]; exact_mod_cast hbelow.le
    have hs0 : (0:ℝ) ≤ h.minFac := by positivity
    have hroot0 : 0 ≤ Real.sqrt e := Real.sqrt_nonneg e
    have hroot2 : (Real.sqrt e)^2=e := Real.sq_sqrt he.le
    have hsbound : (h.minFac : ℝ) ≤ Real.sqrt e := by nlinarith
    have herr : 4*(h.minFac : ℝ)*M*(C+2) ≤ R*Real.sqrt e := by
      have hm := mul_le_mul_of_nonneg_right hsbound
        (show (0:ℝ) ≤ 4*M*(C+2) by positivity)
      dsimp [R]
      nlinarith only [hm]
    have hfirst : 4*H*eta*(M : ℝ)*logRate e=delta/4*logRate e := by
      dsimp [eta]
      field_simp [ne_of_gt hH,ne_of_gt hMpos]
      <;> ring
    have hlog : Real.log e ≤ delta/(4*R)*Real.sqrt e :=
      (le_abs_self _).trans hlogsmall
    have hlog' : Real.log e*(4*R) ≤ delta*Real.sqrt e := by
      apply (le_div_iff₀ (show 0<4*R by positivity)).mp
      simpa only [div_mul_eq_mul_div] using hlog
    have hlogmul := mul_le_mul_of_nonneg_right hlog' hroot0
    have herror : R*Real.sqrt e ≤ delta/4*logRate e := by
      change R*Real.sqrt e ≤ delta/4*(e/Real.log e)
      rw [←mul_div_assoc]
      apply (le_div_iff₀ helog).mpr
      have hdsq : delta*(Real.sqrt e)^2=delta*e := by rw [hroot2]
      nlinarith only [hlogmul,hdsq]
    change e-(h : ℝ) ≤ 4*H*eta*(M : ℝ)*logRate e+
      4*(h.minFac : ℝ)*M*(C+2) at hbound
    rw [hfirst] at hbound
    have hpositive : 0<delta*logRate e := mul_pos hdelta hL
    linarith
  obtain ⟨u0,hu0⟩ := eventually_atTop.mp heventual
  refine ⟨u0,?_⟩
  intro u hu h hh hnp hbelow hfree
  simpa only [logRate,←mul_div_assoc] using hu0 u hu h hh hnp hbelow hfree

end EKG.PartB
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.CanonicalEndpoint

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem smoothValue_eq_archive {m : ℕ} (hm2 : m ≠ 2) (hm6 : m ≠ 6) :
    smoothValue m = EKG.smoothValue m := by
  by_cases hp : m.Prime
  · simp [smoothValue, EKG.smoothValue, hp, hm2]
  · by_cases ht : (m / 3).Prime ∧ m = 3 * (m / 3)
    · have ht2 : m / 3 ≠ 2 := by
        intro he
        apply hm6
        omega
      have hnew : (m / 3).Prime ∧ m / 3 ≠ 2 ∧ m = 3 * (m / 3) :=
        ⟨ht.1, ht2, ht.2⟩
      simp only [smoothValue, EKG.smoothValue,
        if_neg (show ¬ (m.Prime ∧ m ≠ 2) from fun h => hp h.1),
        if_neg hp, if_pos ht, if_pos hnew]
    · have ht' : ¬ ((m / 3).Prime ∧ m / 3 ≠ 2 ∧ m = 3 * (m / 3)) := by
        rintro ⟨hprime, _, heq⟩
        exact ht ⟨hprime, heq⟩
      simp only [smoothValue, EKG.smoothValue, if_neg hp,
        show ¬ (m.Prime ∧ m ≠ 2) from fun h => hp h.1,
        if_false, if_neg ht, if_neg ht']

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem smoothValue_of_odd_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    smoothValue p = 2 * p := by
  simp [smoothValue, hp, hp2]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem smoothValue_of_odd_prime_tick {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    smoothValue (3 * p) = 2 * p := by
  have hpge := hp.two_le
  have htwo : 3 * p ≠ 2 := by omega
  have hsix : 3 * p ≠ 6 := by omega
  rw [smoothValue_eq_archive htwo hsix]
  exact EKG.smoothValue_of_three_mul_prime hp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem b_eq_archive_smoothing {n : ℕ} (hn : 5 ≤ n) :
    b n = EKG.smoothValue (canonical.a (n - 1)) := by
  have hm2 : canonical.a (n - 1) ≠ 2 := by
    intro he
    have hi := canonical.injective (he.trans canonical.seed_one.symm)
    omega
  have hsix : canonical.a 3 = 6 := by
    simpa [FiniteBase.value] using
      (FiniteBase.first_thirteen canonical (n := 3) (by omega))
  have hm6 : canonical.a (n - 1) ≠ 6 := by
    intro he
    have hi := canonical.injective (he.trans hsix.symm)
    omega
  exact smoothValue_eq_archive hm2 hm6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem frontier_post_eq_pre {i : ℕ} (hi : 1 ≤ i)
    (hne : canonical.a i ≠ frontier canonical (i - 1)) :
    frontier canonical i = frontier canonical (i - 1) := by
  apply Nat.le_antisymm
  · have hs := frontier_spec canonical (i - 1)
    apply frontier_le canonical i _ hs.1 hs.2.1
    rintro ⟨j, hj, he⟩
    by_cases hji : j = i
    · subst j
      exact hne he
    · apply hs.2.2
      exact ⟨j, by omega, he⟩
  · exact frontier_monotone canonical (by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem eventual_ordinary_proximity (delta : ℝ) (hdelta : 0 < delta) :
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
      1 < canonical.a i → ¬ (canonical.a i).Prime →
      ¬ spanTickValue (canonical.a i) →
      |(canonical.a i : ℝ) - (frontier canonical (i - 1) : ℝ)| ≤
        delta * logRate (frontier canonical (i - 1)) := by
  obtain ⟨NA, hA⟩ := PartA.canonical_upper_excursion delta hdelta
  obtain ⟨NB, hB⟩ := PartB.canonical_missing_composite delta hdelta
  refine ⟨NA + NB + 4, ?_⟩
  intro i hi hbig hcomp hnt
  have hi4 : 4 ≤ i := by omega
  have he4 := frontier_ge_four canonical (t := i - 1) (by omega)
  have he1 : (1 : ℝ) < (frontier canonical (i - 1) : ℝ) := by
    exact_mod_cast (show 1 < frontier canonical (i - 1) by omega)
  have hR : 0 ≤ delta * logRate (frontier canonical (i - 1)) := by
    unfold logRate
    exact mul_nonneg hdelta.le (div_nonneg (by positivity)
      (Real.log_pos he1).le)
  apply abs_le.mpr
  constructor
  · by_cases hbelow : canonical.a i < frontier canonical (i - 1)
    · have hfree : ¬ UsedBefore canonical.a (i - 1 + 1) (canonical.a i) := by
        simpa only [show i - 1 + 1 = i by omega] using term_unused canonical i
      have hb := hB (i - 1) (by omega) (canonical.a i) (by omega)
        hcomp hbelow hfree
      have hb' : (frontier canonical (i - 1) : ℝ) - (canonical.a i : ℝ) <
          delta * logRate (frontier canonical (i - 1)) := by
        simpa only [logRate, ← mul_div_assoc] using hb
      linarith
    · have hlo : (frontier canonical (i - 1) : ℝ) ≤ (canonical.a i : ℝ) := by
        exact_mod_cast (Nat.le_of_not_gt hbelow)
      linarith
  · by_cases heq : canonical.a i = frontier canonical (i - 1)
    · rw [heq, sub_self]
      exact hR
    · have hf := frontier_post_eq_pre (by omega : 1 ≤ i) heq
      have ha := hA i (by omega)
      rw [hf] at ha
      have ha' : max ((nonTickTop canonical i : ℝ) -
          (frontier canonical (i - 1) : ℝ)) 0 ≤
          delta * logRate (frontier canonical (i - 1)) := by
        simpa only [logRate, ← mul_div_assoc] using ha
      have htop : (canonical.a i : ℝ) ≤ (nonTickTop canonical i : ℝ) := by
        exact_mod_cast nonTick_le_top canonical (i := i) le_rfl hnt
      have hmax := le_max_left ((nonTickTop canonical i : ℝ) -
        (frontier canonical (i - 1) : ℝ)) (0 : ℝ)
      linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem eventual_frontier_proxy (delta : ℝ) (hdelta : 0 < delta) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ j : ℕ,
      2 ≤ j ∧ j ≤ 4 ∧
      |(b n : ℝ) - (frontier canonical (n - j) : ℝ)| ≤
        delta * logRate (frontier canonical (n - j)) := by
  obtain ⟨N, hN⟩ := eventual_ordinary_proximity delta hdelta
  refine ⟨N + 10, ?_⟩
  intro n hn
  have hn10 : 10 ≤ n := by omega
  have hsmooth := b_eq_archive_smoothing (n := n) (by omega)
  rcases canonical.smoothed_position_cases (n := n - 1) (by omega) with ho | hf
  · refine ⟨2, by omega, by omega, ?_⟩
    rw [hsmooth, ho.2.2.2]
    have hnear := hN (n - 1) (by omega) ho.1 ho.2.1 ho.2.2.1
    simpa only [show n - 1 - 1 = n - 2 by omega] using hnear
  · rcases hf with hf | hf
    · refine ⟨3, by omega, by omega, ?_⟩
      rw [hsmooth, hf, show n - 1 - 2 = n - 3 by omega, sub_self, abs_zero]
      unfold logRate
      have he4 := frontier_ge_four canonical (t := n - 3) (by omega)
      have he1 : (1 : ℝ) < (frontier canonical (n - 3) : ℝ) := by
        exact_mod_cast (show 1 < frontier canonical (n - 3) by omega)
      exact mul_nonneg hdelta.le (div_nonneg (by positivity) (Real.log_pos he1).le)
    · refine ⟨4, by omega, by omega, ?_⟩
      rw [hsmooth, hf, show n - 1 - 3 = n - 4 by omega, sub_self, abs_zero]
      unfold logRate
      have he4 := frontier_ge_four canonical (t := n - 4) (by omega)
      have he1 : (1 : ℝ) < (frontier canonical (n - 4) : ℝ) := by
        exact_mod_cast (show 1 < frontier canonical (n - 4) by omega)
      exact mul_nonneg hdelta.le (div_nonneg (by positivity) (Real.log_pos he1).le)

end EKG.CanonicalEndpoint
end

section
open OMA.S_oeis_a152519_c2

namespace EKG.CanonicalEndpoint

open Real Filter Asymptotics
open scoped Topology

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem canonical_endpoint_error_littleO :
    (fun n : ℕ => (b n : ℝ) - (n : ℝ) - EKG.logRate (n : ℝ)/3)
      =o[atTop] (fun n : ℕ => EKG.logRate (n : ℝ)) := by
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨N, hN⟩ := eventual_frontier_proxy (ε/8) (by positivity)
  have h2 := (endpoint_shift_expansion canonical_sharp_frontier_clock 2).def (half_pos hε)
  have h3 := (endpoint_shift_expansion canonical_sharp_frontier_clock 3).def (half_pos hε)
  have h4 := (endpoint_shift_expansion canonical_sharp_frontier_clock 4).def (half_pos hε)
  filter_upwards [eventually_ge_atTop N, h2, h3, h4, endpoint_shift_frontier_scale,
    eventually_ge_atTop (3 : ℕ)] with n hn hc2 hc3 hc4 hscale hn3
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hL : 0 ≤ EKG.logRate (n : ℝ) := EKG.logRate_nonneg hn1
  have hclock : ∀ j : ℕ, 2 ≤ j → j ≤ 4 →
      |(frontier canonical (n-j) : ℝ) - (n : ℝ) - EKG.logRate (n : ℝ)/3| ≤
        (ε/2) * EKG.logRate (n : ℝ) := by
    intro j hj2 hj4
    have hj : j=2 ∨ j=3 ∨ j=4 := by omega
    rcases hj with rfl | rfl | rfl
    · simpa only [Real.norm_eq_abs, abs_of_nonneg hL] using hc2
    · simpa only [Real.norm_eq_abs, abs_of_nonneg hL] using hc3
    · simpa only [Real.norm_eq_abs, abs_of_nonneg hL] using hc4
  obtain ⟨j, hj2, hj4, hnear⟩ := hN n hn
  have hnear' : |(b n : ℝ) - (frontier canonical (n-j) : ℝ)| ≤
      (ε/8) * (4 * EKG.logRate (n : ℝ)) :=
    hnear.trans (mul_le_mul_of_nonneg_left (hscale j hj2 hj4) (by positivity))
  change |(b n : ℝ) - (n : ℝ) - EKG.logRate (n : ℝ)/3| ≤
    ε * |EKG.logRate (n : ℝ)|
  rw [abs_of_nonneg hL]
  calc
    _ = |((b n : ℝ)-(frontier canonical (n-j) : ℝ)) +
        ((frontier canonical (n-j) : ℝ)-(n : ℝ)-EKG.logRate (n : ℝ)/3)| := by
      congr 1
      ring
    _ ≤ |(b n : ℝ)-(frontier canonical (n-j) : ℝ)| +
        |(frontier canonical (n-j) : ℝ)-(n : ℝ)-EKG.logRate (n : ℝ)/3| := abs_add_le _ _
    _ ≤ (ε/8)*(4*EKG.logRate (n : ℝ)) + (ε/2)*EKG.logRate (n : ℝ) :=
      add_le_add hnear' (hclock j hj2 hj4)
    _ = ε*EKG.logRate (n : ℝ) := by ring

end EKG.CanonicalEndpoint
end

section
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem ekg_part_a :
    ∀ delta : ℝ, 0 < delta → ∃ u0 : ℕ, ∀ u : ℕ, u0 ≤ u →
      max ((EKG.nonTickTop EKG.canonical u : ℝ) -
        (EKG.frontier EKG.canonical u : ℝ)) 0 ≤
        delta * (EKG.frontier EKG.canonical u : ℝ) /
          Real.log (EKG.frontier EKG.canonical u) :=
  EKG.PartA.canonical_upper_excursion
end

section
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem ekg_part_b :
    ∀ delta : ℝ, 0 < delta → ∃ u0 : ℕ, ∀ u : ℕ, u0 ≤ u →
      ∀ h : ℕ, 2 ≤ h → ¬ h.Prime → h < EKG.frontier EKG.canonical u →
        ¬ EKG.UsedBefore EKG.canonical.a (u + 1) h →
        (EKG.frontier EKG.canonical u : ℝ) - (h : ℝ) <
          delta * (EKG.frontier EKG.canonical u : ℝ) /
            Real.log (EKG.frontier EKG.canonical u) :=
  EKG.PartB.canonical_missing_composite
end

section
open EKG EKG.CanonicalCounting

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem ekg_pnt_compatibility :
    (∀ delta : ℝ, 0 < delta → ∃ u0 : ℕ, ∀ u : ℕ, u0 ≤ u →
       max ((EKG.nonTickTop EKG.canonical u : ℝ) -
         (EKG.frontier EKG.canonical u : ℝ)) 0 ≤
         delta * (EKG.frontier EKG.canonical u : ℝ) /
           Real.log (EKG.frontier EKG.canonical u)) ∧
    (∀ delta : ℝ, 0 < delta → ∃ u0 : ℕ, ∀ u : ℕ, u0 ≤ u →
       ∀ h : ℕ, 2 ≤ h → ¬ h.Prime → h < EKG.frontier EKG.canonical u →
         ¬ EKG.UsedBefore EKG.canonical.a (u + 1) h →
         (EKG.frontier EKG.canonical u : ℝ) - (h : ℝ) <
           delta * (EKG.frontier EKG.canonical u : ℝ) /
             Real.log (EKG.frontier EKG.canonical u)) ∧
    (∀ u : ℕ, 8 ≤ u →
       (Clock.missingPrimes canonical u).card = (P1 u).card + theta1 u ∧
       (Clock.tickAbove canonical u spanTickValue).card + theta2 u = (P2 u).card ∧
       (P1 u).card + Nat.primeCounting (EKG.CanonicalCounting.e u / 2) =
         Nat.primeCounting (EKG.CanonicalCounting.e u) + halfPrimeIndicator u ∧
       (P2 u).card + Nat.primeCounting (EKG.CanonicalCounting.e u / 3) + halfPrimeIndicator u =
         Nat.primeCounting (EKG.CanonicalCounting.e u / 2) ∧
       theta u ≤ 2 ∧ 1 ≤ correction u ∧ correction u ≤ 5 ∧
       (EKG.CanonicalCounting.e u : ℤ) - ((u + 1 : ℕ) : ℤ) =
         (Nat.primeCounting (EKG.CanonicalCounting.e u) : ℤ) -
           2 * (Nat.primeCounting (EKG.CanonicalCounting.e u / 2) : ℤ) +
           (Nat.primeCounting (EKG.CanonicalCounting.e u / 3) : ℤ) +
           (H u : ℤ) - (K u : ℤ) - (O u : ℤ) + (correction u : ℤ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 2 ≤ X ∧ ∀ x : ℝ, X ≤ x →
       |(Nat.primeCounting ⌊x⌋₊ : ℝ) - x / Real.log x| ≤
         ε * (x / Real.log x)) := by
  exact ⟨ekg_part_a, ekg_part_b, ekg_exact_counting, ekg_weak_pnt⟩
end

section

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem ekg_sharp_all_index :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      |(EKG.CanonicalEndpoint.b n : ℝ) - (n : ℝ) -
        (n : ℝ) / (3 * Real.log (n : ℝ))| ≤
          ε * ((n : ℝ) / Real.log (n : ℝ)) := by
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (EKG.CanonicalEndpoint.canonical_endpoint_error_littleO.def hε)
  refine ⟨max 3 N, le_max_left _ _, ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    exact_mod_cast (show 1 < n by have := (le_max_left 3 N).trans hn; omega)
  have hb := hN n ((le_max_right _ _).trans hn)
  have heq : (n : ℝ)/(3*Real.log (n : ℝ)) = EKG.logRate (n : ℝ)/3 := by
    simp only [EKG.logRate, div_div, mul_comm]
  change |(EKG.CanonicalEndpoint.b n : ℝ) - (n : ℝ) -
      (n : ℝ)/(3*Real.log (n : ℝ))| ≤ ε*EKG.logRate (n : ℝ)
  rw [heq]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (EKG.logRate_nonneg hn1)] using hb
end

section

open EKG.CanonicalEndpoint

namespace EKG.Corollaries

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem b_window (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (n : ℝ) < b n ∧ (b n : ℝ) ≤ (1 + η) * n := by
  obtain ⟨N₁, hN₁3, hN₁⟩ := ekg_sharp_all_index (1 / 6) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (Real.exp (1 / (2 * η)))
  refine ⟨max N₁ N₂, le_trans hN₁3 (le_max_left _ _), fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have h1 := hN₁ n hn1
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast le_trans hN₁3 hn1
  have hnpos : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hq : 0 < (n : ℝ) / Real.log n := div_pos hnpos hlog
  have e3 : (n : ℝ) / (3 * Real.log n) = (1 / 3) * ((n : ℝ) / Real.log n) := by
    field_simp
  rw [e3] at h1
  have habs := abs_le.mp h1
  constructor
  · nlinarith [habs.1]
  · have hexp : Real.exp (1 / (2 * η)) ≤ n :=
      le_trans hN₂ (by exact_mod_cast hn2)
    have hL : 1 / (2 * η) ≤ Real.log n := by
      have := Real.log_le_log (Real.exp_pos _) hexp
      rwa [Real.log_exp] at this
    have h2η : 1 ≤ 2 * η * Real.log n := by
      have h := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ 2 * η)
      have hc : 2 * η * (1 / (2 * η)) = 1 := by field_simp
      linarith
    have hnl : (n : ℝ) / Real.log n ≤ 2 * η * n := by
      rw [div_le_iff₀ hlog]
      nlinarith
    nlinarith [habs.2]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem eventual_branch_facts :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ((a n).Prime → n < 2 * a n ∧ 3 * (2 * a n) ≤ 4 * n) ∧
      (¬ (a n).Prime → n < a n ∧ 2 * a n ≠ 3 * n) := by
  obtain ⟨N, hN3, hN⟩ := b_window (1 / 3) (by norm_num)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hlo, hhi⟩ := hN n hn
  have hn3 : 3 ≤ n := le_trans hN3 hn
  have hlo' : n < b n := by exact_mod_cast hlo
  have hhi' : 3 * b n ≤ 4 * n := by
    have : ((3 * b n : ℕ) : ℝ) ≤ ((4 * n : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  simp only [b] at hlo' hhi'
  unfold EKG.CanonicalEndpoint.smoothValue at hlo' hhi'
  by_cases h2 : a n = 2
  · rw [h2] at hlo'
    norm_num at hlo'
    omega
  split_ifs at hlo' hhi' with h1 h3
  · exact ⟨fun _ => by omega, fun hp => absurd h1.1 hp⟩
  · refine ⟨fun hp => absurd ⟨hp, h2⟩ h1, fun _ => by omega⟩
  · refine ⟨fun hp => absurd ⟨hp, h2⟩ h1, fun _ => by omega⟩

end EKG.Corollaries

open EKG.Corollaries

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem ekg_eventual_sign :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ((a n).Prime → a n < n) ∧ (¬ (a n).Prime → n < a n) := by
  obtain ⟨N, hN⟩ := eventual_branch_facts
  refine ⟨N, fun n hn => ⟨fun hp => ?_, fun hp => (hN n hn).2 hp |>.1⟩⟩
  have := (hN n hn).1 hp
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem ekg_jasinski_finite :
    {k : ℕ | 0 < k ∧ 2 * a k = k}.Finite ∧
    {k : ℕ | 0 < k ∧ a k = k}.Finite ∧
    {k : ℕ | 0 < k ∧ 2 * a k = 3 * k}.Finite := by
  obtain ⟨N, hN⟩ := eventual_branch_facts
  have key : ∀ k : ℕ, N ≤ k → 2 * a k ≠ k ∧ a k ≠ k ∧ 2 * a k ≠ 3 * k := by
    intro k hk
    by_cases hp : (a k).Prime
    · have := (hN k hk).1 hp
      omega
    · have := (hN k hk).2 hp
      omega
  refine ⟨(Set.finite_lt_nat N).subset ?_, (Set.finite_lt_nat N).subset ?_,
    (Set.finite_lt_nat N).subset ?_⟩ <;>
  · intro k hk
    simp only [Set.mem_ofPred_eq] at hk ⊢
    by_contra hlt
    have := key k (by omega)
    omega

end

theorem OMA.solution : type_of% @OMA.S_oeis_a152519_c2.main := by
  obtain ⟨h₁, h₂, h₃⟩ := ekg_jasinski_finite
  apply ((h₂.union h₃).union h₁).subset
  rintro k ⟨hk, h | h | h⟩
  · exact Or.inl (Or.inl ⟨hk, h⟩)
  · exact Or.inl (Or.inr ⟨hk, h⟩)
  · exact Or.inr ⟨hk, h⟩
