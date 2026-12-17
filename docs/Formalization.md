# Proof map

## Statements and model

[Policy](../FreeOrder/Model/Policy.lean) defines a finite independent product
of real laws, the maximum with a zero outside option, and a plan. For a
learner, the seed of the plan is a training array together with independent
private randomness. The rank map takes only this seed. Observability is an
invariance condition under changes to future values. The training array has
exactly `k` slots per label. [Training](../FreeOrder/Model/Training.lean)
describes adaptive requests for the next unused slot.

The universal benchmark is the supremum of all ratios guaranteed on every
finite product by a plan chosen with knowledge of the laws.
[Purification](../FreeOrder/FullInfo/Purification.lean) fixes a seed with
payoff at least the average on any given instance. The least budgets
take values in the extended natural numbers, so finiteness is part of
each target statement.

## Results proved in Lean

| Paper argument | Entry point | Content |
| --- | --- | --- |
| Order and information | [ClockPayoff](../FreeOrder/Upper/ClockPayoff.lean) | A measurable clock, with ties broken by label, induces an actual learner. Its reward is an integral of the accepted means times survival products. |
| Bellman losses | [IID](../FreeOrder/Model/IID.lean) | Exact expected regret by rank for any precommitted order and observable stopping rule on identical laws. |
| First experiment | [NearCritical](../FreeOrder/Lower/NearCritical.lean) | For each positive horizon there is a bounded i.i.d. instance on which all budgets and all learners have ratio at most the i.i.d. root plus a constant divided by the horizon. |
| Full-information converse | [Benchmark](../FreeOrder/FullInfo/Benchmark.lean) | The optimal free-order ratio is at most the i.i.d. root. The reverse inequality follows from the verified learner guarantees in the combined theorem. |
| Clock margin | [ClockLoss](../FreeOrder/FullInfo/ClockLoss.lean) | The normalized gain exceeds half the loss integral by more than 7/10000 at the i.i.d. root. |
| Pilot and censoring | [Censor](../FreeOrder/Statistics/Censor.lean) | The integrated error after any measurable nonnegative pilot-dependent cutoff has second moment at most nine times the total first moment divided by the sample count. |
| Pooling | [PoissonBounds](../FreeOrder/Upper/PoissonBounds.lean) | The loss in expected maximum is between zero and twice the square root of the sum of squared means for bounded products. The sharper split estimate requires a low-value CDF bound. |
| Threshold calibration | [CheckpointCalibration](../FreeOrder/Upper/CheckpointCalibration.lean) and [ThresholdLoss](../FreeOrder/Upper/ThresholdLoss.lean) | Rank calibration and quadratic threshold loss under their stated input conditions. |
| Unbounded excess | [CapLift](../FreeOrder/Upper/CapLift.lean) | Exact excess recovery from a cap-compatible rule and simultaneous per-label reach bounds. |
| Two experiments | [FiniteObstruction](../FreeOrder/Lower/FiniteObstruction.lean) | A quantitative test for two product laws. It requires the density, separation, likelihood and benchmark comparisons for the chosen pair. |
| Budget reductions | [Completion](../FreeOrder/Statistics/Completion.lean) and [Transfer](../FreeOrder/Statistics/Transfer.lean) | The prescribed-budget guarantee and an i.i.d. hard pair imply the finite bound at the identified benchmark. The finite bound implies the uniform bound. Padding by zero offers preserves the payoff path by path. |

## Main reduction

[LinearLower](../FreeOrder/Lower/LinearLower.lean) establishes the two
bounded i.i.d. instances and the finite sample lower bound at the i.i.d.
root. The laws are chosen before the learner. This proof uses a clipped
logarithmic displacement and an upper bound on the likelihood second
moment. [The standalone test](../scripts/Lower.lean) spells out the
quantifiers and reports the axiom dependencies.

[BoundedReduction](../FreeOrder/Statistics/BoundedReduction.lean) reduces
both headline statements and identification of the benchmark to
`BoundedRate` at the i.i.d. root. The positive-rate comparison in
[PoolActual](../FreeOrder/Upper/PoolActual.lean) derives the low-value CDF
bound and the split pooling estimate from an actual bounded product.
[NearEquality](../FreeOrder/Upper/NearEquality.lean) and
[TerminalLimit](../FreeOrder/Upper/TerminalLimit.lean) give quantitative
controls on the path and the terminal survival probability.
[BottomBudget](../FreeOrder/Upper/BottomBudget.lean) lifts the bounded
guarantee to arbitrary integrable products, including the exact endpoint.
[BottomCombine](../FreeOrder/Upper/BottomCombine.lean) implements the
branch selection and the extra cap-only coin, leaving two bounded
learning guarantees in `BranchRates`. [FixedRatio](../FreeOrder/Statistics/FixedRatio.lean)
proves the fixed-horizon converse and derives the two-sided margin from
the same pair of bounded learning guarantees.

## From the two learning problems to the sample bounds

[CertificateCover](../FreeOrder/Statistics/CertificateCover.lean) proves `FreeOrder.sharp_sample_bounds` without hypotheses. The proof verifies the coefficient ranges and all subdivisions, then invokes [AdaptiveCover](../FreeOrder/Statistics/AdaptiveCover.lean). The three projections give the following statements.

| Declaration in `FreeOrder` | Guarantee |
| --- | --- |
| `full_information_constant` | The sharp free-order ratio equals the [Hill–Kertz constant](../FreeOrder/FullInfo/Extremal.lean) `Cert.IID.Scalar.fraction`. |
| `uniform_budget_bounds` | For every sufficiently small positive error, the least budget per marginal lies between two positive constants times the reciprocal error. |
| `finite_budget_bounds` | For every sufficiently large horizon and all sufficiently small nonnegative errors, the scale is the smaller of the horizon and the reciprocal error. At zero error the scale is the horizon. |

[ActualRows](../FreeOrder/Upper/ActualRows.lean) proves `FreeOrder.Upper.Clock.Design.small_rate` unconditionally. The learner is chosen before the product law. Its simultaneous reward and reach guarantees use a linear number of samples per marginal and hold for every finite horizon in the normalized small-mean regime. [BottomSecond](../FreeOrder/Upper/BottomSecond.lean) gives the complementary learner from the load inequality. [BranchClosure](../FreeOrder/Upper/BranchClosure.lean) combines the two budgets.

[JointDensity](../FreeOrder/Upper/JointDensity.lean) samples the time from one jointly measurable map. [PilotDevice](../FreeOrder/Upper/PilotDevice.lean) assigns one reserve sample, one sample for the centered hazard, and a fixed number of trigger samples per simulation or deployment. [BottomNearCDF](../FreeOrder/Upper/BottomNearCDF.lean) identifies the checkpoint score CDF with the actual expected duration. [BottomNearClosure](../FreeOrder/Upper/BottomNearClosure.lean) combines calibration with the branch away from equality. [BottomFirst](../FreeOrder/Upper/BottomFirst.lean) accounts for the pilot, all independent simulations, and the fresh deployment.

[LocalClock](../FreeOrder/Upper/LocalClock.lean) averages independent local clock seeds after integrating the live values. [Reserved](../FreeOrder/Upper/Reserved.lean) proves the three-block Bellman identity and the reach and reward bounds for reserved labels. [ClockDeploy](../FreeOrder/Upper/ClockDeploy.lean) obtains the three-block laws from actual acceptance decisions and the clock law. [SplitClock](../FreeOrder/Upper/SplitClock.lean) implements the reserve and split coins. [Trigger](../FreeOrder/Upper/Trigger.lean) integrates out the first-trigger randomness with a finite sum that also covers zero means.

[ElevatedMargin](../FreeOrder/Upper/ElevatedMargin.lean) proves a uniform strict margin for the raised threshold on the compact profile space. [RealRow](../FreeOrder/Upper/RealRow.lean) maps positive-mean marginals to admissible profiles. [PayRows](../FreeOrder/Upper/PayRows.lean) adds the individual gains. [RewardIntegral](../FreeOrder/Upper/RewardIntegral.lean) pays the row errors with the strict margin and the action loss. [UniformInspection](../FreeOrder/Upper/UniformInspection.lean) supplies the terminal payment and reach estimates. [RewardCost](../FreeOrder/Upper/RewardCost.lean) absorbs the remaining errors.

## Numerical verification in Lean

[Slopes](../FreeOrder/FullInfo/Slopes.lean) proves all 98,304 price steps. [LargeCache](../FreeOrder/FullInfo/LargeCache.lean) verifies 131,073 cache entries and [Panels](../FreeOrder/FullInfo/Panels.lean) verifies the fifteen coefficient panels. The [small-weight search](../FreeOrder/FullInfo/SmallComplete.lean) covers all 235,768 leaves in 197 blocks. In [SearchReduction](../FreeOrder/FullInfo/SearchReduction.lean), `small_complete` proves the Boolean certificate and `small_profile` establishes integrability and the load bound for every profile of weight at most 1/500.

The proof covers all weights above 0.48. [DirectLarge](../FreeOrder/FullInfo/DirectLarge.lean) handles weights of at least 0.72 with 24 subintervals for the integrated price and eight supporting lines for the logarithm. [PriceCap](../FreeOrder/FullInfo/PriceCap.lean) accounts for the terminal atom. From 0.48 to 0.72 the kernel has verified the [small](../FreeOrder/FullInfo/Small13Complete.lean), [long](../FreeOrder/FullInfo/Long13Complete.lean), and [post](../FreeOrder/FullInfo/Post13Complete.lean) branches.

For the remaining weights the table gives the number of nodes in each verified subdivision. Every row includes both endpoints. The [combined theorem](../FreeOrder/Statistics/CertificateCover.lean) uses one potential for each row, including the row spanning 0.20 to 0.48.

| Weight interval | Small | Long | Post |
|---|---:|---:|---:|
| 0.002 to 0.006 | [2,901](../FreeOrder/FullInfo/ZeroSmallComplete.lean) | [32,195](../FreeOrder/FullInfo/ZeroLongComplete.lean) | [5,647](../FreeOrder/FullInfo/ZeroPostComplete.lean) |
| 0.006 to 0.012 | [4,119](../FreeOrder/FullInfo/OneSmallComplete.lean) | [69,929](../FreeOrder/FullInfo/OneLongComplete.lean) | [8,197](../FreeOrder/FullInfo/OnePostComplete.lean) |
| 0.012 to 0.020 | [9,785](../FreeOrder/FullInfo/TwoSmallComplete.lean) | [71,529](../FreeOrder/FullInfo/TwoLongComplete.lean) | [10,359](../FreeOrder/FullInfo/TwoPostComplete.lean) |
| 0.020 to 0.030 | [13,635](../FreeOrder/FullInfo/ThreeSmallComplete.lean) | [83,123](../FreeOrder/FullInfo/ThreeLongComplete.lean) | [15,257](../FreeOrder/FullInfo/ThreePostComplete.lean) |
| 0.030 to 0.042 | [26,383](../FreeOrder/FullInfo/FourSmallComplete.lean) | [165,435](../FreeOrder/FullInfo/FourLongComplete.lean) | [25,869](../FreeOrder/FullInfo/FourPostComplete.lean) |
| 0.042 to 0.055 | [30,813](../FreeOrder/FullInfo/FiveSmallComplete.lean) | [333,817](../FreeOrder/FullInfo/FiveLongComplete.lean) | [29,405](../FreeOrder/FullInfo/FivePostComplete.lean) |
| 0.055 to 0.069 | [36,771](../FreeOrder/FullInfo/SixSmallComplete.lean) | [426,679](../FreeOrder/FullInfo/SixLongComplete.lean) | [32,323](../FreeOrder/FullInfo/SixPostComplete.lean) |
| 0.069 to 0.085 | [41,499](../FreeOrder/FullInfo/SevenSmallComplete.lean) | [290,859](../FreeOrder/FullInfo/SevenLongComplete.lean) | [48,857](../FreeOrder/FullInfo/SevenPostComplete.lean) |
| 0.085 to 0.106 | [27,715](../FreeOrder/FullInfo/EightSmallComplete.lean) | [151,993](../FreeOrder/FullInfo/EightLongComplete.lean) | [32,123](../FreeOrder/FullInfo/EightPostComplete.lean) |
| 0.106 to 0.140 | [23,317](../FreeOrder/FullInfo/MidNineSmallComplete.lean) | [93,827](../FreeOrder/FullInfo/RawNineLongComplete.lean) | [20,669](../FreeOrder/FullInfo/MidNinePostComplete.lean) |
| 0.140 to 0.200 | [4,393](../FreeOrder/FullInfo/MidTenSmallComplete.lean) | [20,137](../FreeOrder/FullInfo/MidTenLongComplete.lean) | [4,797](../FreeOrder/FullInfo/MidTenPostComplete.lean) |
| 0.200 to 0.480 | [3,919](../FreeOrder/FullInfo/WideSmallComplete.lean) | [25,191](../FreeOrder/FullInfo/WideLongComplete.lean) | [3,113](../FreeOrder/FullInfo/WidePostComplete.lean) |

[FreeSplitSound](../FreeOrder/FullInfo/FreeSplitSound.lean) proves that the two children of each split cover all admissible states. [PanelTransfer](../FreeOrder/Statistics/PanelTransfer.lean) permits a single potential to cover adjacent intervals. [ZeroPostInv](../FreeOrder/FullInfo/ZeroPostInv.lean) calculates a rounded midpoint without adding two large endpoints. [ExactPayment](../FreeOrder/FullInfo/ExactPayment.lean) uses unbounded integer arithmetic when a reciprocal would exceed the width of a packed entry.

The kernel checks every packed calculation. [SourceCells](../FreeOrder/FullInfo/SourceCells.lean) proves the validity of the table fields. [ShortRead](../FreeOrder/FullInfo/ShortRead.lean) verifies the local address in each table lookup. [PackedLeaves](../FreeOrder/FullInfo/PackedLeaves.lean) checks batches of terminal boxes, and [PackedAssemble](../FreeOrder/FullInfo/PackedAssemble.lean) links both children at every split. None of these proofs trusts a generator or the C++ output.

## Scope of the verification

[Headline](../scripts/Headline.lean) checks all three statements, including their quantifiers. [CheckAxioms](../scripts/CheckAxioms.lean) checks the public imports and the transitive axiom dependencies of project declarations. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed.

The paper also proves a polynomial running time. [PolynomialRounds](../FreeOrder/Upper/PolynomialRounds.lean) bounds the number of optimization rounds. A complete formal analysis of runtime and encoding length remains open.
