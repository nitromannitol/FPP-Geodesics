/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.NoExtremal
public import AhlbergHoffman.A2.PartA.SlopeSymmetryAux
public import AhlbergHoffman.A2.PartA.Obligations.TheoremA

/-!
# Half-turn transport of canonical and one-sided data

The graph automorphism is the square of the quarter turn.
The two arms in each one-sided limit are exchanged.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace NoExtremalAux

/-- The half turn of the grid. -/
def gridHalfTurn : grid ≃g grid := gridRot.trans gridRot

theorem gridHalfTurn_apply (x : Vertex) : gridHalfTurn x = -x := by
  change gridRot (gridRot x) = -x
  exact Prod.ext (by simp [gridRot]) (by simp [gridRot])

theorem gridHalfTurn_symm_apply (x : Vertex) : gridHalfTurn.symm x = -x := by
  apply gridHalfTurn.injective
  rw [RelIso.apply_symm_apply, gridHalfTurn_apply, neg_neg]

theorem halfTurn_config (ω : Config) :
    rotateConfig (rotateConfig ω) = PartA.configMap gridHalfTurn ω := by
  funext e
  change ω (gridRot.mapEdgeSet (gridRot.mapEdgeSet e)) = ω (gridHalfTurn.mapEdgeSet e)
  congr 1
  apply Subtype.ext
  change Sym2.map gridRot (Sym2.map gridRot e.1) = Sym2.map gridHalfTurn e.1
  rw [Sym2.map_map]
  rfl

theorem halfTurn_involutive {ι : Config → Config}
    (hι : ∀ ω, ι ω = rotateConfig (rotateConfig ω)) : Function.Involutive ι := by
  intro ω
  rw [hι, hι, halfTurn_config, halfTurn_config]
  funext e
  change ω (gridHalfTurn.mapEdgeSet (gridHalfTurn.mapEdgeSet e)) = ω e
  congr 1
  apply Subtype.ext
  change Sym2.map gridHalfTurn (Sym2.map gridHalfTurn e.1) = e.1
  rw [Sym2.map_map]
  have hh : (⇑gridHalfTurn ∘ ⇑gridHalfTurn) = id := by
    funext x
    simp only [Function.comp_apply, gridHalfTurn_apply, neg_neg, id_eq]
  rw [hh, Sym2.map_id]
  rfl

theorem halfTurn_preserving {P : Measure Config} (hP : AssumptionA2 P)
    {ι : Config → Config} (hι : ∀ ω, ι ω = rotateConfig (rotateConfig ω)) :
    MeasurePreserving ι P P := by
  have he : ι = fun ω => rotateConfig (rotateConfig ω) := funext hι
  rw [he]
  exact hP.symmetric.1.comp hP.symmetric.1

theorem slopeSet_neg_mem (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Slope} (hr : r ∈ slopeSet P) : -r ∈ slopeSet P := by
  obtain ⟨r₁, hr₁, h₁⟩ := PartA.exists_mem_slopeSet_planeRot P hP hr
  obtain ⟨r₂, hr₂, h₂⟩ := PartA.exists_mem_slopeSet_planeRot P hP hr₁
  have he : r₂ = -r := by
    ext u
    rw [h₂, h₁]
    have hu : planeRot (planeRot u) = -u := by
      ext i
      fin_cases i <;> simp [planeRot]
    rw [hu, map_neg, neg_apply]
  exact he ▸ hr₂

/-- Canonical families and their cocycles transport by the half turn. -/
theorem isCanon_halfTurn (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {C : Canon} (hC : IsCanon P C) {ι : Config → Config}
    (hι : ∀ ω, ι ω = rotateConfig (rotateConfig ω)) :
    IsCanon P {
      G := fun r ω x n => -(C.G (-r) (ι ω) (-x) n)
      B := fun r ω x y => C.B (-r) (ι ω) (-x) (-y) } := by
  intro r hr
  obtain ⟨hG, hB⟩ := hC (-r) (slopeSet_neg_mem P hP hr)
  have hmp := halfTurn_preserving hP hι
  constructor
  · have hbase := PartA.isCanonicalFamily_map_configMap gridHalfTurn
      (by simp only [gridHalfTurn_apply, neg_zero])
      (fun x y => by simp only [gridHalfTurn_apply, neg_add])
      (-ContinuousLinearMap.id ℝ Plane)
      (fun z => by simp only [gridHalfTurn_symm_apply, R418.toPlane_neg,
        neg_apply, ContinuousLinearMap.id_apply])
      (fun z => by simp only [gridHalfTurn_symm_apply, R418.toPlane_neg, norm_neg])
      (show MeasurePreserving (PartA.configMap gridHalfTurn) P P from by
        have he : ι = PartA.configMap gridHalfTurn := funext fun ω => (hι ω).trans (halfTurn_config ω)
        rwa [← he]) hG
    have hs : (-r).comp (-ContinuousLinearMap.id ℝ Plane) = r := by ext u; simp
    rw [hs] at hbase
    simpa only [gridHalfTurn_apply, gridHalfTurn_symm_apply, ← halfTurn_config, ← hι] using hbase
  · filter_upwards [hmp.quasiMeasurePreserving.ae hB] with ω hω x
    have hb : IsBusemann (PartA.configMap gridHalfTurn ω)
        (C.G (-r) (ι ω) (-x)) (C.B (-r) (ι ω)) := by
      rw [← halfTurn_config, ← hι]
      exact hω (-x)
    simpa only [gridHalfTurn_apply, gridHalfTurn_symm_apply] using
      PartA.isBusemann_map_configMap gridHalfTurn ω hb

/-- Negation of all vertices is continuous in the product topology on rays. -/
theorem continuous_neg_ray : Continuous (fun g : Ray => fun n => -(g n)) := by
  exact continuous_pi fun n => (continuous_apply n).neg

/-- Swapping and negating the two ray limits transports one side of the specification. -/
theorem oneSideSpec_halfTurn {C : Canon} {acc : Prop} {F : Filter Slope}
    {ρ : Slope} {ω : Config} {x y : Vertex} {g gn : Ray} {b bn : ℝ}
    (ι : Config → Config)
    (h : OneSideSpec C acc F ρ (ι ω) (-x) (-y) g gn b bn) :
    OneSideSpec
      { G := fun r ω x n => -(C.G (-r) (ι ω) (-x) n)
        B := fun r ω x y => C.B (-r) (ι ω) (-x) (-y) }
      acc F ρ ω x y (fun n => -(gn n)) (fun n => -(g n)) bn b := by
  constructor
  · intro ha
    obtain ⟨hg, hb, hgn, hbn⟩ := h.1 ha
    refine ⟨continuous_neg_ray.continuousAt.tendsto.comp hgn, hbn, ?_, ?_⟩
    · simpa only [neg_neg, Function.comp_def] using continuous_neg_ray.continuousAt.tendsto.comp hg
    · simpa only [neg_neg] using hb
  · intro ha
    obtain ⟨hg, hb, hgn, hbn⟩ := h.2 ha
    exact ⟨congrArg (fun g : Ray => fun n => -(g n)) hgn, hbn,
      by simpa only [neg_neg] using congrArg (fun g : Ray => fun n => -(g n)) hg,
      by simpa only [neg_neg] using hb⟩

end NoExtremalAux

/-- The half-turn-transported data meet the canonical and one-sided specifications. -/
theorem Route.F559 : Stmt.F559 := by
  intro P _ hP μ _ Q _ C hC J _ O hO ι hι
  let C' : Canon := {
    G := fun r ω x n => -(C.G (-r) (ι ω) (-x) n)
    B := fun r ω x y => C.B (-r) (ι ω) (-x) (-y) }
  let O' : OneSided := {
    Gp := fun ρ ω x n => -(O.Gnp ρ (ι ω) (-x) n)
    Gm := fun ρ ω x n => -(O.Gnm ρ (ι ω) (-x) n)
    Bp := fun ρ ω x y => O.Bnp ρ (ι ω) (-x) (-y)
    Bm := fun ρ ω x y => O.Bnm ρ (ι ω) (-x) (-y)
    Gnp := fun ρ ω x n => -(O.Gp ρ (ι ω) (-x) n)
    Gnm := fun ρ ω x n => -(O.Gm ρ (ι ω) (-x) n)
    Bnp := fun ρ ω x y => O.Bp ρ (ι ω) (-x) (-y)
    Bnm := fun ρ ω x y => O.Bm ρ (ι ω) (-x) (-y) }
  refine ⟨C', O', fun _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    NoExtremalAux.isCanon_halfTurn P hP hC hι, ?_⟩
  filter_upwards [(NoExtremalAux.halfTurn_preserving hP hι).quasiMeasurePreserving.ae hO]
    with ω hω ρ hρ x y
  exact ⟨NoExtremalAux.oneSideSpec_halfTurn ι (hω ρ hρ (-x) (-y)).1,
    NoExtremalAux.oneSideSpec_halfTurn ι (hω ρ hρ (-x) (-y)).2⟩

end AhlbergHoffman.A2.PartF
