/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Teddy Tennant
-/
import IEANTN.Nodes.FKSTransfer.v1.Conclusions
import Solution.Result

theorem FKSTransfer.v1.challenge_psi_classical_above_e200000
    (fksinputs_v1_perron : FKSInputs.v1.perron)
    (fksinputs_v1_density_bound : FKSInputs.v1.density_bound)
    (mt_v1_zero_free_region_sharpened : MT.v1.zero_free_region_sharpened)
    (zetazeroes_v1_zeroes_off_axis_in_strip : ZetaZeroes.v1.zeroes_off_axis_in_strip)
    (lowzeroes_v1_no_zeroes_below_first_ordinate : LowZeroes.v1.no_zeroes_below_first_ordinate)
    (zerocountopen_v1_rvm_error_bound_open : ZeroCountOpen.v1.rvm_error_bound_open) :
    FKSTransfer.v1.psi_classical_above_e200000 :=
  FKSTransfer.v1.Saddle.row fksinputs_v1_perron fksinputs_v1_density_bound
    mt_v1_zero_free_region_sharpened zetazeroes_v1_zeroes_off_axis_in_strip
    lowzeroes_v1_no_zeroes_below_first_ordinate zerocountopen_v1_rvm_error_bound_open
