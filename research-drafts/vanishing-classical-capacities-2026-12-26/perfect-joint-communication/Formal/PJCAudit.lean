import PJCGram
import PJCNormalization
import PJCRankLift
import PJCPacked
import PJCWindow
import PJCRado
import PJCStabLoss
import PJCDual
import PJCReverse
import PJCSpin
import PJCBinary
import PJCResolvent
import PJCAbsolute
import PJCTrace
import PJCTypes
import PJCMixture
import PJCSectors
import PJCLift
import PJCMarginal
import PJCTilt
import PJCVariance
import PJCKernel
import PJCSchur
import PJCDrift
import PJCDirections
import PJCGrid
import PJCEntropy
import PJCSandwich
import PJCParseval
import PJCOverlap

#print axioms PerfectJoint.Gram.col_bound
#print axioms PerfectJoint.Gram.row_bound
#print axioms PerfectJoint.Gram.amplify
#print axioms PerfectJoint.Gram.sharp
#print axioms PerfectJoint.Gram.gram_norm
#print axioms PerfectJoint.Gram.johnson_count
#print axioms PerfectJoint.Gram.two_bounds
#print axioms PerfectJoint.Gram.major_from_squares
#print axioms PerfectJoint.Entropy.log_mean
#print axioms PerfectJoint.Entropy.entropy_collision
#print axioms PerfectJoint.Entropy.relative_collision
#print axioms PerfectJoint.Entropy.sandwiched_collision
#print axioms PerfectJoint.Parseval.intersection
#print axioms PerfectJoint.Parseval.support_cancel
#print axioms PerfectJoint.Parseval.flagged
#print axioms PerfectJoint.Parseval.nonnegative
#print axioms PerfectJoint.Parseval.old_trace_fails
#print axioms PerfectJoint.Grid.sample
#print axioms PerfectJoint.Grid.independently
#print axioms PerfectJoint.Grid.grid
#print axioms PerfectJoint.Grid.test_value
#print axioms PerfectJoint.Grid.reference_charge
#print axioms PerfectJoint.Grid.finite_error
#print axioms PerfectJoint.Grid.exact_limit
#print axioms PerfectJoint.Drift.log_bound
#print axioms PerfectJoint.Geometry.slopes_parallel
#print axioms PerfectJoint.Geometry.Net.near_line
#print axioms PerfectJoint.Geometry.Net.no_edge_after_four
#print axioms PerfectJoint.Geometry.Plan.exists_walk
#print axioms PerfectJoint.Geometry.Plan.four_paths
#print axioms PerfectJoint.Schur.nullity
#print axioms PerfectJoint.Schur.fixed_shift
#print axioms PerfectJoint.Schur.extension
#print axioms PerfectJoint.Schur.principal
#print axioms PerfectJoint.Variance.observable
#print axioms PerfectJoint.Variance.squares
#print axioms PerfectJoint.Variance.many
#print axioms PerfectJoint.Variance.compressed
#print axioms PerfectJoint.Tilt.leakage
#print axioms PerfectJoint.Tilt.tilt_identity
#print axioms PerfectJoint.Tilt.pay_reference
#print axioms PerfectJoint.Tilt.weighted
#print axioms PerfectJoint.Tilt.matrix_leakage
#print axioms PerfectJoint.Marginal.compatible
#print axioms PerfectJoint.Marginal.inverse
#print axioms PerfectJoint.Marginal.pinch
#print axioms PerfectJoint.Marginal.local_estimate
#print axioms PerfectJoint.Lift.norm
#print axioms PerfectJoint.Lift.scalar
#print axioms PerfectJoint.Lift.strong_right
#print axioms PerfectJoint.Lift.strong_units
#print axioms PerfectJoint.Lift.of_span
#print axioms PerfectJoint.Lift.pair_offset
#print axioms PerfectJoint.Lift.helper
#print axioms PerfectJoint.Sectors.dimension
#print axioms PerfectJoint.Sectors.commute
#print axioms PerfectJoint.Sectors.signs
#print axioms PerfectJoint.Sectors.incidence
#print axioms PerfectJoint.Types.uniform
#print axioms PerfectJoint.Types.H_copies
#print axioms PerfectJoint.Types.decomposition
#print axioms PerfectJoint.Types.finite_cost
#print axioms PerfectJoint.Types.discount
#print axioms PerfectJoint.Types.concave
#print axioms PerfectJoint.Types.measured
#print axioms PerfectJoint.Absolute.swap
#print axioms PerfectJoint.Absolute.overlap
#print axioms PerfectJoint.Absolute.convolution
#print axioms PerfectJoint.Trace.norm_le_trace
#print axioms PerfectJoint.Trace.hs_product
#print axioms PerfectJoint.Trace.single
#print axioms PerfectJoint.Trace.gram
#print axioms PerfectJoint.Trace.signed
#print axioms PerfectJoint.Resolvent.compare
#print axioms PerfectJoint.Resolvent.inverse_order
#print axioms PerfectJoint.Resolvent.spectral
#print axioms PerfectJoint.Binary.strict
#print axioms PerfectJoint.Binary.mono
#print axioms PerfectJoint.Binary.upper
#print axioms PerfectJoint.Binary.posterior
#print axioms PerfectJoint.Binary.separate
#print axioms PerfectJoint.Binary.sylvester
#print axioms PerfectJoint.Binary.calibration
#print axioms PerfectJoint.Binary.exact_score
#print axioms PerfectJoint.Binary.measured
#print axioms PerfectJoint.Binary.attained
#print axioms PerfectJoint.Binary.sign_bound
#print axioms PerfectJoint.Spin.split
#print axioms PerfectJoint.Spin.at_two
#print axioms PerfectJoint.Spin.power_at_two
#print axioms PerfectJoint.Spin.log_sobolev
#print axioms PerfectJoint.Spin.sum_flips
#print axioms PerfectJoint.Spin.pauli
#print axioms PerfectJoint.Spin.affinity
#print axioms PerfectJoint.Spin.entropy
#print axioms PerfectJoint.Reverse.coefficient
#print axioms PerfectJoint.Reverse.dyadic
#print axioms PerfectJoint.Reverse.pinch
#print axioms PerfectJoint.Reverse.dual
#print axioms PerfectJoint.Reverse.small_slice
#print axioms PerfectJoint.Reverse.reverse
#print axioms PerfectJoint.Reverse.interpolate
#print axioms PerfectJoint.Reverse.johnson
#print axioms PerfectJoint.Reverse.support
#print axioms PerfectJoint.Dual.same_flag
#print axioms PerfectJoint.Dual.spatial
#print axioms PerfectJoint.Dual.frequency
#print axioms PerfectJoint.Dual.positive
#print axioms PerfectJoint.Dual.synthesis
#print axioms PerfectJoint.Dual.spectrum
#print axioms PerfectJoint.Dual.compare
#print axioms PerfectJoint.Dual.exact_support
#print axioms PerfectJoint.Rado.largest
#print axioms PerfectJoint.Rado.step
#print axioms PerfectJoint.Rado.representatives
#print axioms PerfectJoint.Rado.spanning
#print axioms PerfectJoint.Rado.quota
#print axioms PerfectJoint.Rado.block_tests
#print axioms PerfectJoint.StabLoss.site_cut
#print axioms PerfectJoint.StabLoss.counts
#print axioms PerfectJoint.StabLoss.mix
#print axioms PerfectJoint.StabLoss.stabilize
#print axioms PerfectJoint.StabLoss.relative
#print axioms PerfectJoint.StabLoss.thin
#print axioms PerfectJoint.StabLoss.companions
#print axioms PerfectJoint.StabLoss.rectangle
#print axioms PerfectJoint.Packed.expand
#print axioms PerfectJoint.Packed.dot_product
#print axioms PerfectJoint.Packed.right_inverse
#print axioms PerfectJoint.Packed.independent
#print axioms PerfectJoint.Window.diagonal_vanish
#print axioms PerfectJoint.Window.rank9
#print axioms PerfectJoint.Window.rank22
#print axioms PerfectJoint.Window.rank23
#print axioms PerfectJoint.Window.rank32
#print axioms PerfectJoint.Window.rank33
#print axioms PerfectJoint.Window.rank34
#print axioms PerfectJoint.Window.rank43
#print axioms PerfectJoint.Window.rank44
#print axioms PerfectJoint.Normalization.dominance
#print axioms PerfectJoint.Normalization.positive
#print axioms PerfectJoint.Normalization.solved₁
#print axioms PerfectJoint.Normalization.solved₃
#print axioms PerfectJoint.Normalization.pd₁
#print axioms PerfectJoint.Normalization.pd₃
#print axioms PerfectJoint.Normalization.lift
#print axioms PerfectJoint.Normalization.independent11
#print axioms PerfectJoint.Normalization.independent13
#print axioms PerfectJoint.Normalization.independent31
#print axioms PerfectJoint.Normalization.independent33
