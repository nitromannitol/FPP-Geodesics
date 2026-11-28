/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits

/-!
# Existence of the one-sided objects

Choose the limits furnished by the existence of the one-sided ray limits and of the one-sided cocycle limits,
and use the canonical values on sides which are not accumulated.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

namespace OneSidedLimitsAux

noncomputable def chosenSide {α : Type*} [TopologicalSpace α]
    (acc : Prop) (F : Filter Slope) (f : Slope → α) (a : α) : α := by
  classical
  exact if acc then if h : ∃ b, Tendsto f F (𝓝 b) then h.choose else a else a

theorem chosenSide_tendsto {α : Type*} [TopologicalSpace α]
    {acc : Prop} {F : Filter Slope} {f : Slope → α} {a : α}
    (ha : acc) (h : ∃ b, Tendsto f F (𝓝 b)) :
    Tendsto f F (𝓝 (chosenSide acc F f a)) := by
  classical
  simpa only [chosenSide, ite_eq_left ha, dite_eq_left h] using h.choose_spec

theorem chosenSide_eq {α : Type*} [TopologicalSpace α]
    {acc : Prop} {F : Filter Slope} {f : Slope → α} {a : α} (ha : ¬ acc) :
    chosenSide acc F f a = a := by
  classical
  simp only [chosenSide, ite_eq_right ha]

end OneSidedLimitsAux

open OneSidedLimitsAux in
 theorem Route.F217 (hF215 : Stmt.F215) (hF216 : Stmt.F216) : Stmt.F217 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  let O : OneSided := {
    Gp := fun ρ ω x => chosenSide (ρ ∈ accRight μ (slopeSet P) Q J)
      (rightFilter μ Q J ρ) (fun q => C.G q ω x) (C.G ρ ω x)
    Gm := fun ρ ω x => chosenSide (ρ ∈ accLeft μ (slopeSet P) Q J)
      (leftFilter μ Q J ρ) (fun q => C.G q ω x) (C.G ρ ω x)
    Bp := fun ρ ω x y => chosenSide (ρ ∈ accRight μ (slopeSet P) Q J)
      (rightFilter μ Q J ρ) (fun q => C.B q ω x y) (C.B ρ ω x y)
    Bm := fun ρ ω x y => chosenSide (ρ ∈ accLeft μ (slopeSet P) Q J)
      (leftFilter μ Q J ρ) (fun q => C.B q ω x y) (C.B ρ ω x y)
    Gnp := fun ρ ω x => chosenSide (ρ ∈ accRight μ (slopeSet P) Q J)
      (rightFilter μ Q J ρ) (fun q => C.G (-q) ω x) (C.G (-ρ) ω x)
    Gnm := fun ρ ω x => chosenSide (ρ ∈ accLeft μ (slopeSet P) Q J)
      (leftFilter μ Q J ρ) (fun q => C.G (-q) ω x) (C.G (-ρ) ω x)
    Bnp := fun ρ ω x y => chosenSide (ρ ∈ accRight μ (slopeSet P) Q J)
      (rightFilter μ Q J ρ) (fun q => C.B (-q) ω x y) (C.B (-ρ) ω x y)
    Bnm := fun ρ ω x y => chosenSide (ρ ∈ accLeft μ (slopeSet P) Q J)
      (leftFilter μ Q J ρ) (fun q => C.B (-q) ω x y) (C.B (-ρ) ω x y) }
  refine ⟨O, ?_⟩
  filter_upwards [hF215 P hP hμ hQ hC hJ, hF216 P hP hμ hQ hC hJ] with ω hg hb
  intro ρ hρ x y
  constructor
  · constructor
    · intro ha
      exact ⟨chosenSide_tendsto ha ((hg ρ hρ x).1 ha).1,
        chosenSide_tendsto ha ((hb ρ hρ x y).1 ha).1,
        chosenSide_tendsto ha ((hg ρ hρ x).1 ha).2,
        chosenSide_tendsto ha ((hb ρ hρ x y).1 ha).2⟩
    · intro ha
      exact ⟨chosenSide_eq ha, chosenSide_eq ha, chosenSide_eq ha, chosenSide_eq ha⟩
  · constructor
    · intro ha
      exact ⟨chosenSide_tendsto ha ((hg ρ hρ x).2 ha).1,
        chosenSide_tendsto ha ((hb ρ hρ x y).2 ha).1,
        chosenSide_tendsto ha ((hg ρ hρ x).2 ha).2,
        chosenSide_tendsto ha ((hb ρ hρ x y).2 ha).2⟩
    · intro ha
      exact ⟨chosenSide_eq ha, chosenSide_eq ha, chosenSide_eq ha, chosenSide_eq ha⟩

end AhlbergHoffman.A2.PartF
