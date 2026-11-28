/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.VarParamE4Graph

/-!
# Covariance of node extrema and endpoint divergence

Order transport gives the extrema;
root independence and cocycle covariance give both divergence sets.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamGraphAux

theorem divergence_shift_iff {g g' : Vertex → Ray} {B b B' b' : Cocycle} {z : Vertex}
    (hg : ∀ x, g' x = fun n => g (x + z) n - z)
    (hB : ∀ x y, B' x y = B (x + z) (y + z))
    (hb : ∀ x y, b' x y = b (x + z) (y + z)) :
    (∀ x, divergesAlong (g' x) (fun w => B' x w - b' x w)) ↔
      ∀ x, divergesAlong (g x) (fun w => B x w - b x w) := by
  have he (x : Vertex) :
      divergesAlong (g' x) (fun w => B' x w - b' x w) ↔
        divergesAlong (g (x + z)) (fun w => B (x + z) w - b (x + z) w) := by
    simp only [divergesAlong, hg, hB, hb, sub_add_cancel]
  constructor
  · intro h x
    simpa only [sub_add_cancel] using (he (x - z)).mp (h (x - z))
  · intro h x
    exact (he x).mpr (h (x + z))

end VarParamGraphAux

/-- Proved transport, conditional only on the listed statement inputs. -/
theorem Route.F741 (hF707 : Stmt.F707) (hF719 : Stmt.F719) (hF722 : Stmt.F722)
    (hF723 : Stmt.F723) (hF727 : Stmt.F727) (hF502 : Stmt.F502) : Stmt.F741 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint D hD z
  have hroot := hF727 P hP hμ hQ hC hJ hO Ms Xint D hD
  filter_upwards [hD.length, hF707 P hP hμ hQ hC hJ hO Ms Xint,
    hF719 P hP hμ hQ hC hJ hO Ms Xint D hD z,
    hF722 P hP hμ hQ hC hJ hO Ms Xint D hD z,
    hF723 P hP hμ hQ hC hJ hO Ms Xint D hD z,
    hF502 P hP hμ hQ hC hJ hO, hroot,
    (hP.ergodic.1 z).quasiMeasurePreserving.ae hroot]
    with ω hlen hnodes hbil himage hcov hside hrt hrt'
  intro ρ hρ t ht
  have hρ0 : ρ ∈ slopeSet P ∩ J.int μ := ⟨hρ.1.1, hρ.1.2.1⟩
  have hρ' : ρ ∈ jumpSetIntPlus P μ J O Ms Xint (latticeShift z ω) :=
    VarParamGraphAux.jumpSetIntPlus_shift_of_covariance
      (fun r hr x => (hside z r hr x x).1)
      (fun r hr x => (hside z r hr x x).2.1)
      (fun r hr x y => (hside z r hr x y).2.2.2.2.1)
      (fun r hr x y => (hside z r hr x y).2.2.2.2.2.1) hρ
  have hK := VarParamGraphAux.marked_nodes_interval (hlen ρ hρ).1 (hlen ρ hρ).2 (hnodes ρ hρ).2
  have hmono : StrictMonoOn (rParam (D.lAt ρ) (D.bAt ρ) ω z) (Icc 0 (D.L ω ρ)) :=
    VarParamGraphAux.strictMonoOn_of_lower_bound (inv_pos.mpr (by positivity))
      (fun s hs v hv h => ((hbil ρ hρ).2.2 s hs v hv h).1)
  have hext := VarParamGraphAux.node_extrema_transport
    (isClosed_varNodes C J O ω ρ) (isClosed_varNodes C J O (latticeShift z ω) ρ)
    hK.1 hK.2.1 hK.2.2 (hbil ρ hρ).2.1 hmono (himage ρ hρ) ht
  have hdiv (u : ℝ) (hu : u ∈ varNodes C J O ω ρ) :
      (rParam (D.lAt ρ) (D.bAt ρ) ω z u ∈ D.divPlus C J O (latticeShift z ω) ρ ↔
        u ∈ D.divPlus C J O ω ρ) ∧
      (rParam (D.lAt ρ) (D.bAt ρ) ω z u ∈ D.divMinus C J O (latticeShift z ω) ρ ↔
        u ∈ D.divMinus C J O ω ρ) := by
    have hu' := (himage ρ hρ) ▸ mem_image_of_mem (rParam (D.lAt ρ) (D.bAt ρ) ω z) hu
    rw [(hrt' ρ hρ' _ hu').1, (hrt ρ hρ u hu).1,
      (hrt' ρ hρ' _ hu').2, (hrt ρ hρ u hu).2]
    exact ⟨VarParamGraphAux.divergence_shift_iff
      (fun x => (hside z ρ hρ0 x x).1)
      (fun x y => (hside z ρ hρ0 x y).2.2.2.2.1) (hcov ρ hρ u (hK.1 hu)),
      VarParamGraphAux.divergence_shift_iff
      (fun x => (hside z ρ hρ0 x x).2.1)
      (fun x y => (hside z ρ hρ0 x y).2.2.2.2.2.1) (hcov ρ hρ u (hK.1 hu))⟩
  refine ⟨hext.1, hext.2, ?_, ?_⟩
  · ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (hdiv u hu.1).1.mpr hu
    · intro hv
      obtain ⟨u, hu, rfl⟩ := (himage ρ hρ).symm ▸ hv.1
      exact ⟨u, (hdiv u hu).1.mp hv, rfl⟩
  · ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (hdiv u hu.1).2.mpr hu
    · intro hv
      obtain ⟨u, hu, rfl⟩ := (himage ρ hρ).symm ▸ hv.1
      exact ⟨u, (hdiv u hu).2.mp hv, rfl⟩

end AhlbergHoffman.A2.PartF
