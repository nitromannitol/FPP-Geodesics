/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartF.Route.VarParamCovariance.DichotomySetupParam

/-!
# The translated profile at every good time

Differentiate covariance through the continuous
local inverse of the increasing parameter map, then use cocycle additivity.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
open VarParamCovarianceAux in
theorem Route.F725 (hF711 : Stmt.F711) (hF719 : Stmt.F719) (hF723 : Stmt.F723) :
    Stmt.F725 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms X D hD z
  filter_upwards [hF711 P hP hμ hQ hC hJ hO Ms X D hD,
    hF719 P hP hμ hQ hC hJ hO Ms X D hD z,
    hF723 P hP hμ hQ hC hJ hO Ms X D hD z] with ω hadd hbil hcov
  intro ρ hρ t ht
  have hb := hbil ρ hρ
  have hc : 0 < ((2 : ℝ) ^ (z.1.natAbs + z.2.natAbs))⁻¹ := inv_pos.mpr (by positivity)
  have hl := fun s hs v hv hle => (hb.2.2 s hs v hv hle).1
  have ha := fun v hv => (hadd ρ hρ v hv).1
  have hzero : rParam (D.lAt ρ) (D.bAt ρ) ω z 0 = 0 := by simp [rParam]
  have hu := mem_Ioo_of_lower_bound hc hb.2.1 hzero hl ht.1
  refine ⟨mShift_pos_of_goodTime ht z, hu.1, hu.2, fun x => ?_⟩
  have hd := hasDerivAt_shift_coordinate hc hb.2.1 hl (hcov ρ hρ) ha ht 0 x
  have hdf := differentiableAt_coordinate_of_edges ha ht.1 ht.2.1
  have heq : (fun v => D.b ω ρ v (0 + z) (x + z)) =ᶠ[𝓝 t]
      fun v => D.b ω ρ v 0 (x + z) - D.b ω ρ v 0 z := by
    filter_upwards [Icc_mem_nhds ht.1.1 ht.1.2] with v hv
    rw [(ha v hv).eq_sub (0 + z) (x + z), zero_add]
  change deriv (fun v => D.b (latticeShift z ω) ρ v 0 x)
    (rParam (D.lAt ρ) (D.bAt ρ) ω z t) = _
  rw [hd.deriv, heq.deriv_eq, deriv_fun_sub (hdf 0 (x + z)) (hdf 0 z)]
  rfl

end AhlbergHoffman.A2.PartF
