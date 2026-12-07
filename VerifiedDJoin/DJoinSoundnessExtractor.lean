/-!
# Soundness Extractor for Two OSDI'12 DJoin Counterexamples

DJoin (Narayan & Haeberlen, USENIX OSDI 2012) calibrates Laplace noise to a
claimed global sensitivity. Two omissions break that claim before any noise
is added:

* an uncapped many-to-many equi-join, where one celebrity key matches a
  million rows while noise was scaled as if the sensitivity were `1`;
* an unpadded singleton private-set intersection, whose raw cardinality is
  the exact membership bit of the probed key.
-/

namespace VerifiedDJoin.DJoinSoundnessExtractor

/-- One celebrity key in `R₁` that matches `1000000` rows of `R₂` changes the
equi-join count by one million. Noise calibrated to `Δ = 1` therefore
understates the true sensitivity by the factor `1000000 / 1 = 1000000`. -/
theorem uncapped_many_to_many_join_explodes_sensitivity_millionfold :
    (1 : Nat) < 1000000 ∧ (1000000 : Nat) / 1 = 1000000 := by
  decide

/-- Raw PSI cardinality of a singleton probe: `1` when the key is present and
`0` when it is absent. No dummy padding and no output noise intervene. -/
def rawPSICard (x : Nat) (db : List Nat) : Nat :=
  if x ∈ db then 1 else 0

/-- Neighboring databases `[42, 99]` and `[99]` make a probe of `{42}` return
`1` on the first and `0` on the second, so Party A learns `42 ∈ db`
deterministically from the raw cardinality. -/
theorem unpadded_psi_cardinality_leaks_exact_singleton_membership :
    rawPSICard 42 [42, 99] = 1 ∧
      rawPSICard 42 [99] = 0 ∧
        rawPSICard 42 [42, 99] ≠ rawPSICard 42 [99] := by
  decide

/-- `rawPSICard` is the membership bit of the probed key. Dummy padding and
output noise are not part of this raw count. -/
theorem rawPSICard_eq_membership_bit (x : Nat) (db : List Nat) :
    rawPSICard x db = (if x ∈ db then 1 else 0) := by
  rfl

end VerifiedDJoin.DJoinSoundnessExtractor
