/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.RecordReturnsTelescoping
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.RecordReturnsLimit
/-!
# Marked record block telescoping and asymptotics

Combine the positions of the concatenated blocks,
the finite telescoping identity, and the asymptotic vanishing of the defect.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

theorem Route.F865 (hF862 : Stmt.F862) (hF859 : Stmt.F859) (hF855 : Stmt.F855)
    (hF811 : Stmt.F811) (hF856 : Stmt.F856) (hF809 : Stmt.F809) (hF854 : Stmt.F854)
    (hF711 : Stmt.F711) (hF712 : Stmt.F712) (hF502 : Stmt.F502) (hF530 : Stmt.F530)
    (hF744 : Stmt.F744) : Stmt.F865 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM ι σ hσ R₀ hR₀
  have hblocks := MarkedRecordAux.marked_record_blocks hF862 hF855 hF809 hF859 hF856
    P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ R₀ hR₀
  have hsum := MarkedRecordAux.marked_record_defect_sum hF862 hF855 hF809 hF859 hF856 hF854 hF711 hF712 hF502
    P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ R₀ hR₀
  have hlim := MarkedRecordAux.marked_record_defect_tendsto hF862 hF859 hF856 hF811 hF530 hF744 hF712
    P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ R₀ hR₀
  filter_upwards [hblocks, hsum, hlim] with ξ hb hs hl hξ
  exact ⟨hb hξ, hs hξ, hl hξ⟩

end AhlbergHoffman.A2.PartF
