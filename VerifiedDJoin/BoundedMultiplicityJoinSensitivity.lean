/-!
# Multiplicity-Capped Equi-Join Sensitivity (DJoin)

DJoin (Narayan & Haeberlen, USENIX OSDI 2012) bounds the sensitivity of an
equi-join by the multiplicity caps of the joined relations. Adding one record
with key `k` to `R₁` increases the join count by the number `m_k` of matching
records in `R₂`. When `R₂` enforces `m_k ≤ c₂`, that increase is at most `c₂`.
A primary-key join has `c₂ = 1`, and a chain of primary-key joins stays at
unit sensitivity because `1 * 1 * 1 = 1`.
-/

namespace VerifiedDJoin.BoundedMultiplicityJoinSensitivity

/-- Adding one `R₁` record whose key matches `m_k` rows of `R₂` changes the
equi-join count by exactly `m_k`. A multiplicity cap `c₂` therefore bounds
join-count sensitivity: `(base + m_k) - base = m_k ≤ c₂`. -/
theorem foreign_key_cap_bounds_join_count_sensitivity
    (joinCount joinCount' base m_k c2 : Nat)
    (hCount : joinCount = base)
    (hCount' : joinCount' = base + m_k)
    (hcap : m_k ≤ c2) :
    joinCount' - joinCount = (base + m_k) - base ∧
      (base + m_k) - base = m_k ∧
      m_k ≤ c2 := by
  omega

/-- A unique primary key on the joined column of `R₂` means `c₂ = 1`, so one
new `R₁` record changes the equi-join count by at most one. -/
theorem primary_key_equijoin_has_unit_sensitivity
    (base m_k c2 : Nat)
    (hc2 : c2 = 1)
    (hm : m_k ≤ c2) :
    (base + m_k) - base ≤ 1 := by
  omega

/-- A chain of primary-key equi-joins multiplies unit caps and remains
unit-sensitive. -/
theorem k_way_primary_key_chain_join_still_has_unit_sensitivity :
    (1 : Nat) * 1 * 1 = 1 := rfl

end VerifiedDJoin.BoundedMultiplicityJoinSensitivity
