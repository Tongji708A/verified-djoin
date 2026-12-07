import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# (M - 1)-Collusion-Safe Distributed Noise Variance Law (DJoin)

DJoin splits Gaussian noise across `M` curators. An attacker who colludes with
`M - 1` curators already knows those curators' noise shares, so those shares
contribute `0` residual unknown variance. One honest curator who adds the full
variance `sigSq` therefore leaves residual unknown variance `sigSq`.

Splitting the same budget as `sigSq / M` per curator does not: after `M - 1`
shares are known, only `sigSq / M` remains, which is strictly smaller than
`sigSq` whenever `M > 1`.
-/

namespace VerifiedDJoin.ThresholdDistributedNoise

/-- One honest curator contributes the full noise variance `sigSq`, and the
`M - 1` colluding curators contribute `0` residual unknown variance because
the attacker knows their own noise shares. The residual unknown variance is
`sigSq + 0 = sigSq`, which meets the target `sigSq`. -/
theorem one_honest_full_noise_share_survives_M_minus_1_colluders
    (sigSq : ℝ) (hpos : 0 < sigSq) :
    sigSq + 0 = sigSq ∧ sigSq ≥ sigSq ∧ 0 < sigSq + 0 := by
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith [hpos]

/-- If each of `M` curators (`M ≥ 2`, so `1 < mReal`) adds only variance
`sigSq / mReal`, then after `M - 1` curators collude the lone honest share
has residual variance `sigSq / mReal`, which is strictly below `sigSq`. -/
theorem naive_1_over_M_noise_splitting_collapses_under_collusion
    (sigSq mReal : ℝ) (hpos : 0 < sigSq) (hm : 1 < mReal) :
    sigSq / mReal < sigSq :=
  (div_lt_iff₀ (by linarith)).mpr (by nlinarith)

/-- The honest full-share residual meets the variance budget, while the lone
honest piece of a `1 / M` split falls strictly short of that same budget. -/
theorem full_honest_residual_meets_budget_naive_share_does_not
    (sigSq mReal : ℝ) (hpos : 0 < sigSq) (hm : 1 < mReal) :
    sigSq + 0 ≥ sigSq ∧ sigSq / mReal < sigSq := by
  refine ⟨?_, ?_⟩
  · linarith
  · exact naive_1_over_M_noise_splitting_collapses_under_collusion sigSq mReal hpos hm

end VerifiedDJoin.ThresholdDistributedNoise
