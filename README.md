# Verified DJoin Differentially Private Distributed Multi-Party SQL Join Engine in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-djoin/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-djoin/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *DJoin: Differentially Private Join Queries over Distributed Databases* by Arjun Narayan and Andreas Haeberlen (10th USENIX Symposium on Operating Systems Design and Implementation — OSDI 2012, pp. 149–162), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **DJoin** (12 machine-checked declarations across 4 modules, kernel trust level 0):

- **Multiplicity-Capped Equi-Join Sensitivity `Δ ≤ c_2` (`BoundedMultiplicityJoinSensitivity.lean`)**: Proves `|(base + m_key) - base| ≤ c_2` whenever `0 ≤ m_key ≤ c_2` (`primary-key join `c_2 = 1`!).
- **`(M - 1)`-Collusion-Resilient Distributed Noise Variance (`ThresholdDistributedNoise.lean`)**: Proves `1` honest full-scale share preserves variance `≥ σ^2` under `M - 1` colluders, whereas naive `σ^2 / M` share division collapses residual variance to `σ^2 / M < σ^2` (`M ≥ 2`).
- **Commutative Blinded PSI + Dummy-Padding Cancellation (`PrivateIntersectionCardinality.lean`)**: Proves `(a * b) * x = (b * a) * x` (`CommRing`) and `(trueJoin + padA + padB) - (padA + padB) = trueJoin`.
- **Uncapped `1,000,000`-Row Skew Join Breach & Singleton Unpadded PSI Probe Counterexamples (`DJoinSoundnessExtractor.lean`)**: Machine-checks `1,000,000 > 1` sensitivity breach and `|{x} ∩ R_2| ∈ {0, 1}` exact membership leak.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| DJoin's OSDI'12 relational sensitivity theorem (`taming the wild sensitivity of SQL `JOIN` across federated hospital/ISP databases!`!): when `1` row changes in table `R_1`, how many rows can change in `R_1 ⋈ R_2`? If `R_2` enforces per-join-key multiplicity cap `≤ c_2` (`c_2 = 1` for primary-key joins!), `|#(R_1 ⋈ R_2) - #(R_1' ⋈ R_2)| ≤ c_2`, bounding Laplace scale tightly at `c_2 / ε`! | `foreign_key_cap_bounds_join_count_sensitivity`, `primary_key_equijoin_has_unit_sensitivity`, `k_way_primary_key_chain_join_still_has_unit_sensitivity` | [`BoundedMultiplicityJoinSensitivity.lean`](VerifiedDJoin/BoundedMultiplicityJoinSensitivity.lean) |
| DJoin's distributed noise-calibration theorem: if `M` federated curators each add full `ε`-DP noise `Z_i` (`variance `σ^2`), total variance inflates to `M * σ^2` (`or if each adds `σ^2 / M`, `M - 1` colluding curators strip `M - 1` noises and leave only `σ^2 / M` — an `√M×` privacy breach!`). DJoin generates **1 Honest-Minimum Distributed Noise** (`where at least `1` uncorrupted curator contributes a full `σ^2` share inside MPC/homomorphic encryption, keeping variance bounded and guaranteeing full `ε`-DP even against `M - 1` colluders`)! | `one_honest_full_noise_share_survives_M_minus_1_colluders`, `naive_1_over_M_noise_splitting_collapses_under_collusion`, `full_honest_residual_meets_budget_naive_share_does_not` | [`ThresholdDistributedNoise.lean`](VerifiedDJoin/ThresholdDistributedNoise.lean) |
| Proving that DJoin's blinded PSI (`commutative encryption `E_{k_A}(E_{k_B}(x)) = E_{k_B}(E_{k_A}(x))` + noisy dummy padding `n_pad ≥ 0`) hides raw non-matching records while recovering exact `(noisyCount - expectedPad)` join cardinality! | `commutative_exponent_blinding_matches_on_equal_keys`, `secret_dummy_matches_cancel_after_encrypted_subtraction`, `secret_dummy_pad_order_preserves_encrypted_sum` | [`PrivateIntersectionCardinality.lean`](VerifiedDJoin/PrivateIntersectionCardinality.lean) |
| TWO OSDI'12 counterexamples: (1) **Uncapped Many-to-Many Equi-Join Sensitivity Explosion (`Adding `1` Celebrity Row Matching all `N = 1,000,000` Rows of `R_2` Changes Join Count by `1,000,000`, Blowing Up `Δ = 1` Laplace Privacy by `e^{1000000 ε}`!)**, and (2) **Unpadded Raw PSI Size Leak (`Revealing Exact `|R_1 ∩ R_2|` Before Adding Laplace Noise Leaks Membership `x ∈ R_2` in `1` Singleton Probe `R_1 = {x}`!`)**. | `uncapped_many_to_many_join_explodes_sensitivity_millionfold`, `unpadded_psi_cardinality_leaks_exact_singleton_membership`, `rawPSICard_eq_membership_bit` | [`DJoinSoundnessExtractor.lean`](VerifiedDJoin/DJoinSoundnessExtractor.lean) |

Total machine-checked declarations audited: **12** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why DJoin Must Inject Dummy Encrypted Tuples *Before* Computing the Blinded Set Intersection! ([`DJoinSoundnessExtractor.lean`](VerifiedDJoin/DJoinSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Why can't Party A and Party B first run standard PSI-CA to get exact `|R_A ∩ R_B|` and *then* add Laplace noise before publishing to the analyst?
   - **Our Solution**: In DJoin's threat model, **Party A itself can be the curious adversary**! If Party A submits `R_A = {alice_ssn}` and learns exact `|R_A ∩ R_B| ∈ {0, 1}`, Party A learns Alice's presence in Hospital B with `100%` certainty! Injecting secret random matching dummy pairs (`pad_A, pad_B`) *inside* the blinded intersection masks `|R_A ∩ R_B|` even from Party A!
2. **Why Dividing Noise Variance by `M` Across `M` Federated Servers Fails Against Collusion ([`ThresholdDistributedNoise.lean`](VerifiedDJoin/ThresholdDistributedNoise.lean))**:
   - **Open Problem During Verification**: Since the sum of `M` Gaussian noises `N(0, σ^2/M)` has variance `σ^2`, why isn't `N(0, σ^2/M)` per server safe?
   - **Our Solution**: If `M - 1` servers collude with the querier, they subtract their own `M - 1` noise shares, leaving only `1` honest server's `σ^2/M` variance (`√M×` too little noise)! Every honest trust domain must ensure at least `σ^2` unsubtractable noise remains!

## Scope

This repository mechanizes DJoin's foreign-key multiplicity-capped join sensitivity, `(M-1)`-collusion-safe distributed noise calibration, commutative PSI with dummy-padding cancellation, and uncapped skew-join / unpadded singleton PSI probe counterexamples.

## Axiom Audit

[`VerifiedDJoin/Audit/Axioms.lean`](VerifiedDJoin/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedDJoin/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_djoin,
  author       = {Xu, Hao},
  title        = {{Verified DJoin}: A {Lean~4} Formalization of Sensitivity-Bounded `k`-Way Equi-Join Truncation (`Δ(R_1 ⋈ R_2) ≤ c_2` via Foreign-Key Multiplicity Cap), Secure Distributed Noise Generation Without Double-Noising (`Var = σ^2` Instead of `M · σ^2` While Surviving `M - 1` Colluding Curators via `1` Honest Noise Share!), BnB-PSI Private Set Intersection Card-Only Leakage Bound, and Unbounded Many-to-Many Join `O(N)` Sensitivity Explosion Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-djoin}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *DJoin: Differentially Private Join Queries over Distributed Databases* by Arjun Narayan and Andreas Haeberlen (10th USENIX Symposium on Operating Systems Design and Implementation — OSDI 2012, pp. 149–162). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
