import Checks
import RocmLeanVerify.Packets
import RocmLeanVerify.Descriptor
import FP4Shuffle
import TransposeHandoff
import GemmBackedge
import GemmGuarded
import GemmOutput
import GemmEndToEnd
import RouterHoldout
import GemmRounding
import AdamFrame
import AdamMath
import AdamInput
import AdamAccuracy
#print axioms GemmLaunch.startup
#print axioms GemmLaunch.operands
#print axioms GemmLaunch.exposed
#print axioms GemmGuarded.startup
#print axioms GemmGuarded.order
#print axioms GemmOutput.fullTile
#print axioms GemmOutput.edgeTile
#print axioms GemmOutput.lane_address
#print axioms GemmOutput.lane_bounds
#print axioms GemmOutput.member_iff
#print axioms GemmOutput.stored_dot
#print axioms RocmLeanVerify.Retirement.frontiers
#print axioms RocmLeanVerify.Retirement.unique_version
#print axioms RocmLeanVerify.Ingress.Resource.packet_bounds
#print axioms GemmFlow.operand_byte
#print axioms GemmMatrix.packet_to_operand
#print axioms RocmLeanVerify.Offset.binary_sound
#print axioms GemmPackets.at_lane
#print axioms GemmPackets.delivered
#print axioms GemmPackets.physical_eq
#print axioms GemmEndToEnd.raw_packet
#print axioms GemmEndToEnd.pinned
#print axioms GemmEndToEnd.inverse
#print axioms GemmEndToEnd.frame
#print axioms GemmEndToEnd.covers
#print axioms GemmEndToEnd.dispatch
#print axioms GemmEndToEnd.result
#print axioms GemmMatrix.exit_pending
#print axioms GemmMatrix.exit_ready
#print axioms GemmMatrix.bindings
#print axioms GemmMatrix.dot_error
#print axioms GemmMatrix.fp8_dot
#print axioms GemmMatrix.backedges
#print axioms GemmMatrix.axes
#print axioms GemmMatrix.unique_output
#print axioms GemmMatrix.wrong_column
#print axioms GemmMatrix.all_exits
#print axioms GemmMatrix.direct_exit
#print axioms GemmMatrix.protocol_uniform
#print axioms GemmMatrix.exit_war
#print axioms RocmLeanVerify.GridDot.bf8_domain
#print axioms RocmLeanVerify.GridDot.tree_exact
#print axioms AdamAccuracy.from_entry
#print axioms AdamAccuracy.exact_moments
#print axioms RocmLeanVerify.Packed.division_eval
#print axioms RocmLeanVerify.Packed.root_eval
#print axioms AdamAccuracy.loaded_row
#print axioms AdamAccuracy.certified
#print axioms AdamAccuracy.regular_inputs
#print axioms RocmLeanVerify.DivideBound.finite_macro
#print axioms AdamMath.bad_root
#print axioms AdamAccuracy.reference
#print axioms AdamMath.parameters
#print axioms AdamMath.bad_refinement
#print axioms AdamMath.parameter_error
#print axioms RocmLeanVerify.DivideBound.moderate
#print axioms RocmLeanVerify.Seeds.f32_grid
#print axioms AdamInput.setup
#print axioms AdamInput.preserved
#print axioms AdamInput.dispatch
#print axioms AdamInput.tail_control
#print axioms AdamMath.computed
#print axioms AdamMath.sign_control
#print axioms AdamMath.boundary
#print axioms RocmLeanVerify.Fused.modest
#print axioms RocmLeanVerify.Rounding.pack_sign
#print axioms GemmRounding.result
#print axioms GemmRounding.boundary
#print axioms AdamFrame.stores
#print axioms AdamFrame.member
#print axioms AdamFrame.misdirected
#print axioms RouterHoldout.preload_paths
#print axioms RouterHoldout.equal_scores
#print axioms RouterHoldout.sentinel
#print axioms RouterHoldout.scatter_witness
#print axioms RocmLeanVerify.VMWindow.aligned_or
#print axioms GemmBackedge.exit_bound
#print axioms GemmBackedge.exit_separated
#print axioms GemmBackedge.backedge
#print axioms GemmBackedge.trace_bound
#print axioms GemmBackedge.original_gap
#print axioms GemmBackedge.guarded_war
#print axioms GemmBackedge.cross_phase
#print axioms GemmBackedge.misroute
#print axioms TransposeHandoff.predicates
#print axioms TransposeHandoff.full_tile
#print axioms TransposeHandoff.bound_handoff
#print axioms TransposeHandoff.half_readers
#print axioms TransposeHandoff.decoded
#print axioms TransposeHandoff.owner
#print axioms TransposeHandoff.ordered
#print axioms TransposeHandoff.bad_gather
#print axioms TransposeHandoff.controls
#print axioms RocmLeanVerify.Copy.wrong_iff
#print axioms FP4Shuffle.small
#print axioms FP4Shuffle.small_coverage
#print axioms FP4Shuffle.interior
#print axioms FP4Shuffle.wide
#print axioms RocmLeanVerify.Descriptor.covered
#print axioms RocmLeanVerify.Descriptor.witness
#print axioms RocmLeanVerify.scatter_read
#print axioms RocmLeanVerify.group_progress
#print axioms RocmLeanVerify.group_decreases
#print axioms RocmLeanVerify.phase_before_next
#print axioms RocmLeanVerify.premature_reuse
#print axioms RocmLeanVerify.retired_before_reuse
#print axioms RocmLeanVerify.Gfx950.run_checked
#print axioms RocmLeanVerify.byte_owner
#print axioms RocmLeanVerify.storage_read_bounds
#print axioms RocmLeanVerify.producer_payload
#print axioms RocmLeanVerify.ready_before_consume
#print axioms RocmLeanVerify.published_before_consume
#print axioms RocmLeanVerify.lockstep
#print axioms Examples.published_payload
#print axioms Examples.dense_output
#print axioms Examples.exchange_checked
#print axioms Examples.fragment_checked
#print axioms Examples.swizzled_checked
#print axioms Examples.one_sided_rejected
#print axioms Examples.overrun_rejected
#print axioms Examples.misaligned_rejected
#print axioms Examples.collision_rejected
#print axioms Examples.wrong_source_rejected
#print axioms Examples.wrong_gather_rejected
#print axioms Examples.missing_wait_rejected
#print axioms Examples.wrong_wait_rejected
#print axioms Examples.missing_barrier_rejected
#print axioms Examples.empty_storage_legal
#print axioms Examples.empty_zero_width_rejected
#print axioms Examples.empty_zero_alignment_rejected
#print axioms Examples.zero_lane_rejected
