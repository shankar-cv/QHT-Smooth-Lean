/- Which axioms does each theorem rest on? Run `lake env lean` on this file. -/
import QHTSmooth.SquareEstimate.Open
import QHTSmooth.SquareEstimate.Quantile
import QHTSmooth.SquareEstimate.Endpoint
import QHTSmooth.SquareEstimate.Iteration
import QHTSmooth.SquareEstimate.Disk
import QHTSmooth.SquareEstimate.ProductVC
import QHTSmooth.SquareEstimate.VCExp
import QHTSmooth.SquareEstimate.VCQuadratic
import QHTSmooth.SquareEstimate.OneSidedEA
import QHTSmooth.SquareEstimate.ThinRectangle

#print axioms QHTSmooth.chord_bound
#print axioms QHTSmooth.weak_linear_of_weak_sine
#print axioms QHTSmooth.test_bound_of_integral_ineq
#print axioms QHTSmooth.exponent_bound
#print axioms QHTSmooth.remainder_bounds_of_incr_ge
#print axioms QHTSmooth.rescale
#print axioms QHTSmooth.oneSidedLaw_reflSupp
#print axioms QHTSmooth.productSelection_of_incr_ge
#print axioms QHTSmooth.productSelection
#print axioms QHTSmooth.abs_deriv_truncExp_le
#print axioms QHTSmooth.integral_truncExp
#print axioms QHTSmooth.testIntegral
#print axioms QHTSmooth.quantile_le_iff
#print axioms QHTSmooth.cumul_quantile
#print axioms QHTSmooth.map_quantile
#print axioms QHTSmooth.weakMixedIneq_of_oneSidedLaw
#print axioms QHTSmooth.quantile_mem_set
#print axioms QHTSmooth.map_qext
#print axioms QHTSmooth.compression
#print axioms QHTSmooth.square_estimate_of_steps
#print axioms QHTSmooth.constants_ok
#print axioms QHTSmooth.one_sided_estimate
#print axioms QHTSmooth.square_estimate
#print axioms QHTSmooth.mul_le_integral_add_integral
#print axioms QHTSmooth.endpoint_averaging
#print axioms QHTSmooth.real_inter_Icc
#print axioms QHTSmooth.endpoint_iteration
#print axioms QHTSmooth.disk_estimate_of_squares
#print axioms QHTSmooth.disk_estimate_of_squares_ea
#print axioms QHTSmooth.VCSquare.reflect
#print axioms QHTSmooth.productSelectionVC
#print axioms QHTSmooth.vc_exp_square
#print axioms QHTSmooth.vc_exp_of_square
#print axioms QHTSmooth.vc_subdisks_of_squares
#print axioms QHTSmooth.vc_quadratic_square
#print axioms QHTSmooth.vc_quadratic_of_square
#print axioms QHTSmooth.one_sided_estimate_ea
#print axioms QHTSmooth.constants_ea_ok
#print axioms QHTSmooth.square_estimate_ea
#print axioms QHTSmooth.thin_rectangle_mixed_derivatives
