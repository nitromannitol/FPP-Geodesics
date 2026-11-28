/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.SelectorAux6
public import AhlbergHoffman.Bigeo.Part2.ForkCountAux2

/-!
# Selector helpers 7: the pathwise characterization (topic `Selector`, P2-13, step S2)

On a configuration satisfying the facts of `SelFacts` (all almost sure), a confined injective bigeodesic `p`
through `0` has upper label in `J.arc \\ D_J` iff its upper arm is weakly between the reference rays
`a = G_{ρ_ℓ}(0)` and `b = G_{ρ_r}(0)` in the chart order.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- The almost sure facts at `ω` used in the characterization. -/
structure SelFacts (J : Chart μ D₀) (DJ : ChartPartition J) (ω : Config) (a b : ℕ → ℤ × ℤ) : Prop where
  base : IsChartBase μ D₀
  injr : Set.InjOn (fun ρ : Plane →L[ℝ] ℝ => ρ J.F.e₁) (upperDual μ J.F)
  huniq : ∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p
  hpos : ∀ e : Edge, 0 < ω e
  ha : a ∈ rays ω 0
  hb : b ∈ rays ω 0
  la : BusemannLinearTo ω a J.ρl
  lb : BusemannLinearTo ω b J.ρr
  ua : ∀ g ∈ rays ω 0, BusemannLinearTo ω g J.ρl → g = a
  ub : ∀ g ∈ rays ω 0, BusemannLinearTo ω g J.ρr → g = b
  label : ∀ g ∈ rays ω 0, ∃ ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧ BusemannLinearTo ω g ρ ∧
    dirFrom g ⊆ contactArc μ ρ
  cone_ab : ∃ H : ℝ, (∀ n, toPlane (a n) ∈ upperCone J 0 H) ∧ ∀ n, toPlane (b n) ∈ upperCone J 0 H
  order29 : ∀ p ∈ rays ω 0, ∀ q ∈ rays ω 0, ∀ ρp ∈ J.arc, ∀ ρq ∈ J.arc, BusemannLinearTo ω p ρp →
    BusemannLinearTo ω q ρq → J.r ρp < J.r ρq →
      DisjointTails p q ∧ ∀ᶠ N in atTop, J.ArrivesLeft p q N
  orderExt : ∀ p ∈ rays ω 0, ∀ q ∈ rays ω 0, ∀ ρp ∈ J.arc, ∀ ρq : Plane →L[ℝ] ℝ, IsSupporting μ ρq →
    (∀ d ∈ contactArc μ ρq, 0 < inner ℝ J.F.e₂ d) → BusemannLinearTo ω p ρp →
    BusemannLinearTo ω q ρq →
      (J.r ρp < J.r ρq → DisjointTails p q ∧ ∀ᶠ N in atTop, J.ArrivesLeft p q N) ∧
      (J.r ρq < J.r ρp → DisjointTails q p ∧ ∀ᶠ N in atTop, J.ArrivesLeft q p N)
  nobig : ∀ g : ℤ → ℤ × ℤ, Function.Injective g → IsBigeodesic ω g → ∀ ρ ∈ D₀ ∪ DJ.all,
    ¬ BusemannLinearTo ω (upperArm g) ρ

variable {J : Chart μ D₀} {DJ : ChartPartition J} {ω : Config} {a b : ℕ → ℤ × ℤ}

theorem SelFacts.planar (hF : SelFacts J DJ ω a b) {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω 0) :
    Planar.IsRay Planar.squareLattice g := Glue.isRay_planar hF.hpos hg.2

theorem SelFacts.treeLike (hF : SelFacts J DJ ω a b) {g h : ℕ → ℤ × ℤ} (hg : g ∈ rays ω 0)
    (hh : h ∈ rays ω 0) : Planar.TreeLike g h := Glue.treeLike_of_mem_rays hF.huniq hg hh

theorem SelFacts.ne_of_label {g h : ℕ → ℤ × ℤ} {ρ σ : Plane →L[ℝ] ℝ}
    (hg : BusemannLinearTo ω g ρ) (hh : BusemannLinearTo ω h σ) (hne : ρ ≠ σ) : g ≠ h := by
  rintro rfl
  exact hne (ForkCount.label_unique hg hh)

theorem SelFacts.ne_ab (hF : SelFacts J DJ ω a b) : a ≠ b := by
  refine SelFacts.ne_of_label hF.la hF.lb fun h => ?_
  have := J.r_lt
  have h2 : J.ρl J.F.e₁ = J.ρr J.F.e₁ := by rw [h]
  linarith

theorem SelFacts.order_ab (hF : SelFacts J DJ ω a b) :
    ∀ᶠ N in atTop, J.ArrivesLeft a b N :=
  (hF.order29 a hF.ha b hF.hb J.ρl J.ρl_mem_arc J.ρr J.ρr_mem_arc hF.la hF.lb J.r_lt).2

theorem SelFacts.heights (hF : SelFacts J DJ ω a b) :
    Tendsto (fun n => J.x2 (a n)) atTop atTop ∧ Tendsto (fun n => J.x2 (b n)) atTop atTop := by
  obtain ⟨H, h1, h2⟩ := hF.cone_ab
  exact ⟨tendsto_x2_of_cone J (hF.planar hF.ha).injective h1,
    tendsto_x2_of_cone J (hF.planar hF.hb).injective h2⟩

end AhlbergHoffman.Bigeo.Part2
