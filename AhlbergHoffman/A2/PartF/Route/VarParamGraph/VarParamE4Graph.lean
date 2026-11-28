/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.VarParamE4Order
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartA.TheoremC.SublevelAuxShift
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics

/-!
# Tight trajectories of marked arrow fields

Helpers for the tightness of the trajectories: first-neighbour covariance, endpoint
compatibility, and calibration of the interior trajectories.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace VarParamGraphAux

theorem markedRay_succ (G : MarkedArrows) (ω : Config) (ρ : Slope) (u : ℝ) (x : Vertex) (n : ℕ) :
    markedRay G ω ρ u x (n + 1) = markedRay G ω ρ u x n +
      PartE.unitStep (G ω ρ u (markedRay G ω ρ u x n)) := by
  exact arrowPath_succ _ x n

theorem markedRay_eq_compatible {G : MarkedArrows} {ω : Config} {ρ : Slope} {u : ℝ}
    {H : Vertex → Ray} (hroot : ∀ x, H x 0 = x)
    (hcomp : ∀ x k n, H (H x k) n = H x (k + n))
    (hstep : ∀ x, x + PartE.unitStep (G ω ρ u x) = H x 1) (x : Vertex) :
    markedRay G ω ρ u x = H x := by
  funext n
  induction n with
  | zero => exact (hroot x).symm
  | succ n ih => rw [markedRay_succ, ih, hstep, hcomp]

theorem unitStep_injective_for_graph_transport : Function.Injective PartE.unitStep := by
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all [PartE.unitStep]

theorem tightRaysFrom_shift_iff {ω : Config} {B B' : Cocycle} {z x : Vertex}
    (hB : ∀ x y, B' x y = B (x + z) (y + z)) (γ : Ray) :
    γ ∈ tightRaysFrom (latticeShift z ω) B' x ↔
      (fun k => γ k + z) ∈ tightRaysFrom ω B (x + z) := by
  unfold tightRaysFrom TightFor
  refine and_congr (add_left_inj z).symm (and_congr
    PartA.theoremC_mem_rays_latticeShift_iff (forall_congr' fun k => ?_))
  rw [hB, passageTime_latticeShift]

theorem tight_first_step_shift {ω : Config} {B B' : Cocycle} {z x : Vertex}
    (hB : ∀ x y, B' x y = B (x + z) (y + z)) (i : Fin 4) :
    (∃ γ ∈ tightRaysFrom (latticeShift z ω) B' x, γ 1 = x + PartE.unitStep i) ↔
      ∃ γ ∈ tightRaysFrom ω B (x + z), γ 1 = (x + z) + PartE.unitStep i := by
  constructor
  · rintro ⟨γ, hγ, h1⟩
    refine ⟨fun k => γ k + z, (tightRaysFrom_shift_iff hB γ).mp hγ, ?_⟩
    dsimp only
    rw [h1]
    abel
  · rintro ⟨γ, hγ, h1⟩
    refine ⟨fun k => γ k - z, (tightRaysFrom_shift_iff hB _).mpr ?_, ?_⟩
    · simpa only [sub_add_cancel] using hγ
    · dsimp only
      rw [h1]
      abel

theorem firstNeighbour_eq_of_shift {ω : Config} {B B' : Cocycle} {z x : Vertex}
    (hB : ∀ x y, B' x y = B (x + z) (y + z)) {i j : Fin 4}
    (hi : IsFirstNeighbour (tightRaysFrom (latticeShift z ω) B' x) x i)
    (hj : IsFirstNeighbour (tightRaysFrom ω B (x + z)) (x + z) j) : i = j := by
  apply le_antisymm
  · by_contra hn
    exact hi.2 j (lt_of_not_ge hn) ((tight_first_step_shift hB j).mpr hj.1)
  · by_contra hn
    exact hj.2 i (lt_of_not_ge hn) ((tight_first_step_shift hB i).mp hi.1)

/-- A calibrated step of a geodesic ray is a tight successor. -/
theorem tight_step_successor {ω : Config} {B : Cocycle} {γ : Ray}
    (hγ : TightFor ω B γ) (n : ℕ) : IsTightSuccessor ω B (γ n) (γ (n + 1)) := by
  refine ⟨hγ.1.2.1 n, (hγ.2 n).trans ?_⟩
  have hh := congrArg ((↑) : NNReal → ℝ) (hγ.1.2.2 n 1)
  rw [R418.Exist.walkCost_raySegment] at hh
  simpa only [Finset.sum_range_one, add_zero] using hh.symm

theorem markedRay_tight_of_firstNeighbour {G : MarkedArrows} {ω : Config} {ρ : Slope}
    {u : ℝ} {B : Cocycle} (hadd : Additive B) (hdom : IsDominated ω B)
    (hfirst : ∀ x, IsFirstNeighbour (tightRaysFrom ω B x) x (G ω ρ u x)) (x : Vertex) :
    markedRay G ω ρ u x ∈ tightRaysFrom ω B x := by
  have hstep (n : ℕ) : IsTightSuccessor ω B (markedRay G ω ρ u x n)
      (markedRay G ω ρ u x (n + 1)) := by
    obtain ⟨γ, hγ, h1⟩ := (hfirst (markedRay G ω ρ u x n)).1
    have hh := tight_step_successor hγ.2 0
    rw [hγ.1, h1, ← markedRay_succ] at hh
    exact hh
  obtain ⟨hray, hcal⟩ := PartA.mem_rays_of_isTightSuccessor hadd hdom hstep
  exact ⟨markedRay_zero G ω ρ u x, hray, fun k => hcal k (k + 1) (Nat.le_succ k)⟩

end VarParamGraphAux
/-- Proved covariance and tightness from the indicated statement inputs. -/
theorem Route.F747 (hF707 : Stmt.F707) (hF711 : Stmt.F711) (hF712 : Stmt.F712)
    (hF719 : Stmt.F719) (hF722 : Stmt.F722) (hF723 : Stmt.F723)
    (hF744 : Stmt.F744) (hF219 : Stmt.F219) (hF502 : Stmt.F502) : Stmt.F747 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO Ms Xint D hD G hG z
  filter_upwards [hD.length, hF707 P hP hμ hQ hC hJ hO Ms Xint,
    hF711 P hP hμ hQ hC hJ hO Ms Xint D hD,
    hF712 P hP hμ hQ hC hJ hO Ms Xint D hD,
    hF719 P hP hμ hQ hC hJ hO Ms Xint D hD z,
    hF722 P hP hμ hQ hC hJ hO Ms Xint D hD z,
    hF723 P hP hμ hQ hC hJ hO Ms Xint D hD z,
    hF744 P hP hμ hQ hC hJ hO Ms Xint D hD,
    hF219 P hP hμ hQ hC hJ hO, hF502 P hP hμ hQ hC hJ hO,
    hG.left_end, hG.right_end, hG.interior,
    (hP.ergodic.1 z).quasiMeasurePreserving.ae hG.left_end,
    (hP.ergodic.1 z).quasiMeasurePreserving.ae hG.right_end,
    (hP.ergodic.1 z).quasiMeasurePreserving.ae hG.interior]
    with ω hlen hnodes hreg hend hbil himage hcov hinterval hgraph hside hl hr hi hl' hr' hi'
  intro ρ hρ u hu x
  have hρ0 : ρ ∈ slopeSet P ∩ J.int μ := ⟨hρ.1.1, hρ.1.2.1⟩
  have hρ' : ρ ∈ jumpSetIntPlus P μ J O Ms Xint (latticeShift z ω) :=
    VarParamGraphAux.jumpSetIntPlus_shift_of_covariance
      (fun r hr x => (hside z r hr x x).1)
      (fun r hr x => (hside z r hr x x).2.1)
      (fun r hr x y => (hside z r hr x y).2.2.2.2.1)
      (fun r hr x y => (hside z r hr x y).2.2.2.2.2.1) hρ
  have hK := VarParamGraphAux.marked_nodes_interval (hlen ρ hρ).1 (hlen ρ hρ).2 (hnodes ρ hρ).2
  have hut := hK.1 hu
  have hmono : StrictMonoOn (rParam (D.lAt ρ) (D.bAt ρ) ω z) (Icc 0 (D.L ω ρ)) :=
    VarParamGraphAux.strictMonoOn_of_lower_bound (inv_pos.mpr (by positivity))
      (fun s hs v hv h => ((hbil ρ hρ).2.2 s hs v hv h).1)
  have hep := VarParamGraphAux.interval_order_transport (hlen ρ hρ).1 (hbil ρ hρ).2.1 hmono
  have hp := hgraph ρ hρ0 (O.Gp ρ ω, O.Bp ρ ω) (by simp)
  have hm := hgraph ρ hρ0 (O.Gm ρ ω, O.Bm ρ ω) (by simp)
  have htight : markedRay G ω ρ u x ∈ tightRaysFrom ω (D.b ω ρ u) x := by
    by_cases hz : u = 0
    · subst u
      rw [VarParamGraphAux.markedRay_eq_compatible
        (fun y => (hp.2.2.1 y).1) hp.2.2.2.2 (hl ρ hρ), (hend ρ hρ).1]
      exact ⟨(hp.2.2.1 x).1, hp.2.2.2.1 x⟩
    by_cases hL : u = D.L ω ρ
    · subst u
      rw [VarParamGraphAux.markedRay_eq_compatible
        (fun y => (hm.2.2.1 y).1) hm.2.2.2.2 (hr ρ hρ), (hend ρ hρ).2]
      exact ⟨(hm.2.2.1 x).1, hm.2.2.2.1 x⟩
    · exact VarParamGraphAux.markedRay_tight_of_firstNeighbour (hreg ρ hρ u hut).1
        (hreg ρ hρ u hut).2.1
        (hi ρ hρ u ⟨hu, lt_of_le_of_ne hut.1 (Ne.symm hz), lt_of_le_of_ne hut.2 hL⟩) x
  refine ⟨?_, htight, ((hinterval ρ hρ u hut x).2 _ htight).2⟩
  by_cases hz : u = 0
  · subst u
    rw [hep.1]
    apply VarParamGraphAux.unitStep_injective_for_graph_transport
    apply add_left_cancel (a := x)
    calc
      x + PartE.unitStep (G (latticeShift z ω) ρ 0 x) = O.Gp ρ (latticeShift z ω) x 1 := hl' ρ hρ' x
      _ = O.Gp ρ ω (x + z) 1 - z := congrFun (hside z ρ hρ0 x x).1 1
      _ = x + PartE.unitStep (G ω ρ 0 (x + z)) := by rw [← hl ρ hρ (x + z)]; abel
  by_cases hL : u = D.L ω ρ
  · subst u
    rw [hep.2]
    apply VarParamGraphAux.unitStep_injective_for_graph_transport
    apply add_left_cancel (a := x)
    calc
      x + PartE.unitStep (G (latticeShift z ω) ρ (D.L (latticeShift z ω) ρ) x) =
        O.Gm ρ (latticeShift z ω) x 1 := hr' ρ hρ' x
      _ = O.Gm ρ ω (x + z) 1 - z := congrFun (hside z ρ hρ0 x x).2.1 1
      _ = x + PartE.unitStep (G ω ρ (D.L ω ρ) (x + z)) := by rw [← hr ρ hρ (x + z)]; abel
  · have huI : u ∈ Ioo 0 (D.L ω ρ) :=
      ⟨lt_of_le_of_ne hut.1 (Ne.symm hz), lt_of_le_of_ne hut.2 hL⟩
    have huI' : rParam (D.lAt ρ) (D.bAt ρ) ω z u ∈ Ioo 0 (D.L (latticeShift z ω) ρ) := by
      constructor
      · rw [← hep.1]; exact hmono ⟨le_rfl, (hlen ρ hρ).1⟩ hut huI.1
      · rw [← hep.2]; exact hmono hut ⟨(hlen ρ hρ).1, le_rfl⟩ huI.2
    exact VarParamGraphAux.firstNeighbour_eq_of_shift (hcov ρ hρ u hut)
      (hi' ρ hρ' _ ⟨(himage ρ hρ) ▸ mem_image_of_mem _ hu, huI'⟩ x)
      (hi ρ hρ u ⟨hu, huI⟩ (x + z))

end AhlbergHoffman.A2.PartF
