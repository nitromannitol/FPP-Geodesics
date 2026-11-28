/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.TerminalFilter
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.LevelClosed
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.EndSelector
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.EndCollection
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.PrefixShift

/-!
# Lemma `lem:collection`, angular filter
Part III, Section 2 (lem:collection, first paragraph).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- **Lemma `lem:collection`, angular filter** (Part III, Section 2). For a nonempty compact set
`U` of unit directions there is a measurably enumerated covariant collection of represented ends such that, almost
surely, each member is the joint prefix limit at all sites of the geodesics to one sequence of terminals tending to
`U`, and at each root the members' rays are dense in `D_x(U)`. -/
theorem exists_endCollection (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (U : Set Plane) (hUc : IsCompact U) (hUne : U.Nonempty) (hU1 : ∀ u ∈ U, ‖u‖ = 1) :
    ∃ (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ),
      IsEndCollection P H B ∧ ∀ᵐ ω ∂P,
        (∀ i : ℕ, ∃ z : ℕ → ℤ × ℤ, Tendsto z atTop (terminalFilter U) ∧
          ∀ (x : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop, ∃ p : grid.Walk x (z k), IsGeodesic ω p ∧
            m < p.length ∧ ∀ l ≤ m, p.getVert l = H i ω x l) ∧
        ∀ x : ℤ × ℤ, ∀ g ∈ prefixLimitSet ω x U, ∀ m : ℕ, ∃ i : ℕ, ∀ l ≤ m, H i ω x l = g l := by
  classical
  -- Compactness is not needed for the countably based filter construction.
  have _ := hUc
  obtain ⟨hFne, hF, hFshift⟩ := terminalFilter_basic U hUne hU1
  have := hFne
  let T : ℕ → Set (ℤ × ℤ) := fun j => terminalTail U (j + 1)
  have hT := terminalFilter_hasBasis U
  have hTmono := terminalTail_succ_antitone U
  obtain ⟨δ, hδ, hclosed⟩ :=
    ae_level_subset_level_succ P hP (terminalFilter U) T hT hTmono hF
  -- Use the defining events before taking the countable intersection.
  let J₀ (a : ℤ × ℤ) (L : List (Σ u : ℤ × ℤ, grid.Walk u a))
      (v : ℤ × ℤ) (h : ℤ) : Set Config :=
    {ω | ∃ (a' : ℤ × ℤ) (W : grid.Walk a a'), ∃ᶠ z in terminalFilter U,
      (∀ x ∈ L, ∃ p : grid.Walk x.1 z, IsGeodesic ω p ∧
        (x.2.append W).length < p.length ∧
        ∀ l ≤ (x.2.append W).length, p.getVert l = (x.2.append W).getVert l) ∧
      ENNReal.ofReal ((passageTime ω a z : ℝ) + (h : ℝ) * δ) ≤
        deletedPassageTime ω {f | f ∈ W.edges} v z}
  let Cl : Config → Prop := fun ω =>
    ∀ (a : ℤ × ℤ) (L : List (Σ u : ℤ × ℤ, grid.Walk u a)),
      (⟨a, SimpleGraph.Walk.nil⟩ : Σ u : ℤ × ℤ, grid.Walk u a) ∈ L →
      ∀ (v : ℤ × ℤ) (h : ℤ), ω ∈ J₀ a L v h → ω ∈ J₀ a L v (h + 1)
  have hCl : ∀ᵐ ω ∂P, Cl ω := by
    apply ae_all_iff.2
    intro a
    apply ae_all_iff.2
    intro L
    by_cases hnil : (⟨a, SimpleGraph.Walk.nil⟩ : Σ u : ℤ × ℤ, grid.Walk u a) ∈ L
    · have hv : ∀ᵐ ω ∂P, ∀ v : ℤ × ℤ, ∀ h : ℤ,
          ω ∈ J₀ a L v h → ω ∈ J₀ a L v (h + 1) :=
        ae_all_iff.2 fun v => hclosed a L hnil v (J₀ a L v) (fun _ => rfl)
      exact hv.mono fun ω hω _ => hω
    · exact Filter.Eventually.of_forall fun _ h => (hnil h).elim
  obtain ⟨H₀, hH₀m, hH₀⟩ :=
    exists_borel_endSelector (terminalFilter U) T hT hTmono δ hδ
  have hselector : ∀ ω : Config, IsMetricConfig ω → Cl ω →
      ∀ (a : ℤ × ℤ) (L : List (Σ u : ℤ × ℤ, grid.Walk u a)),
        (⟨a, SimpleGraph.Walk.nil⟩ : Σ u : ℤ × ℤ, grid.Walk u a) ∈ L →
        ∀ (v : ℤ × ℤ) (J : ℤ → Set Config),
          (∀ h, J h = J₀ a L v h) → ∀ h, ω ∈ J h → ω ∈ J (h + 1) := by
    intro ω _ hω a L hnil v J hJ h
    rw [hJ h, hJ (h + 1)]
    exact hω a L hnil v h
  obtain ⟨H, B, ι, hHB, hlimit, hprefix⟩ :=
    exists_endCollection_of_selector P hP (terminalFilter U) hF hFshift T hT
      Cl hCl H₀ hH₀m (fun ω hω hcl => hH₀ ω hω (hselector ω hω hcl))
  refine ⟨H, B, hHB, ?_⟩
  filter_upwards [hlimit, hprefix] with ω hlim hpre
  refine ⟨hlim, ?_⟩
  intro x g hg m
  obtain ⟨c, hcm, hcg, hcf⟩ :=
    exists_shifted_prefix ω (terminalFilter U) hFshift x g hg m
  refine ⟨ι x c, ?_⟩
  intro l hl
  exact (hpre x c hcf l (hcm ▸ hl)).trans (hcg l hl)

end AhlbergHoffman.A2.Prescribed
