/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.NoExtremal.WlogIntPlusRotation
public import AhlbergHoffman.R418.Sector.Bigeodesic

/-!
# Half-turn identities for heights, paths and slopes

Auxiliary geometric identities for the transport of the Palm space under a half turn.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace NoExtremalAux

/-- The half turn exchanges the two suprema in the cone height. -/
theorem coneHeight_halfTurn {C C' : Canon} {J : Chart} {ι : Config → Config}
    (hG : ∀ r ω x, C'.G r ω x = fun n => -(C.G (-r) (ι ω) (-x) n))
    (ω : Config) (z : Vertex) : coneHeight C' J ω z = coneHeight C J (ι ω) (-z) := by
  have hrange : ∀ r, range (C'.G r ω z) = (fun w : Vertex => -w) ''
      range (C.G (-r) (ι ω) (-z)) := by
    intro r
    rw [hG]
    exact Set.range_comp _ _
  have hplus : ∀ w : Vertex,
      sJ * |(((-w).1 : ℤ) : ℝ) - z.1| - (((-w).2 : ℤ) - z.2) =
        sJ * |(w.1 : ℝ) - ((-z).1 : ℤ)| + ((w.2 : ℝ) - ((-z).2 : ℤ)) := by
    intro w
    simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
    rw [show |-(w.1 : ℝ) - z.1| = |(w.1 : ℝ) + z.1| by rw [← abs_neg]; ring_nf]
    ring_nf
  have hminus : ∀ w : Vertex,
      sJ * |(((-w).1 : ℤ) : ℝ) - z.1| + (((-w).2 : ℤ) - z.2) =
        sJ * |(w.1 : ℝ) - ((-z).1 : ℤ)| - ((w.2 : ℝ) - ((-z).2 : ℤ)) := by
    intro w
    simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
    rw [show |-(w.1 : ℝ) - z.1| = |(w.1 : ℝ) + z.1| by rw [← abs_neg]; ring_nf]
    ring_nf
  unfold coneHeight
  rw [hrange, hrange, hrange, hrange, neg_neg, neg_neg,
    ← image_union, ← image_union, iSup_image, iSup_image, max_comm]
  exact congrArg₂ max (biSup_congr fun w _ => congrArg (fun x : ℝ => (x : EReal)) (hminus w))
    (biSup_congr fun w _ => congrArg (fun x : ℝ => (x : EReal)) (hplus w))

/-- Negation maps a box to the box at the negated root. -/
theorem neg_mem_boxK_iff (R : ℝ) (x u : Vertex) : -u ∈ boxK R (-x) ↔ u ∈ boxK R x := by
  simp only [mem_boxK, mem_cubeK, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg,
    Prod.snd_neg, Int.cast_sub, Int.cast_neg]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Negation preserves the horizontal lattice. -/
theorem neg_mem_horizLattice_iff (H : ℝ) (v : Vertex) :
    -v ∈ horizLattice H ↔ v ∈ horizLattice H := by
  have h : ∀ w : Vertex, w ∈ horizLattice H → -w ∈ horizLattice H := by
    rintro w ⟨k, rfl⟩
    refine ⟨-k, ?_⟩
    exact Prod.ext (by simp) rfl
  exact ⟨fun hv => by simpa only [neg_neg] using h (-v) hv, h v⟩

/-- Passage times under the half turn. -/
theorem passageTime_halfTurn {ι : Config → Config}
    (hι : ∀ ω, ι ω = rotateConfig (rotateConfig ω)) (ω : Config) (x y : Vertex) :
    passageTime (ι ω) x y = passageTime ω (-x) (-y) := by
  rw [hι, halfTurn_config, PartA.passageTime_configMap, gridHalfTurn_apply, gridHalfTurn_apply]

/-- Linearity transports to the opposite slope under vertex negation. -/
theorem busemannLinearTo_halfTurn {ι : Config → Config}
    (hι : ∀ ω, ι ω = rotateConfig (rotateConfig ω)) {ω : Config} {g : Ray} {ρ : Slope}
    (h : BusemannLinearTo ω g ρ) : BusemannLinearTo (ι ω) (fun n => -(g n)) (-ρ) := by
  obtain ⟨B, hB, hT⟩ := h
  refine ⟨fun x y => B (-x) (-y), ?_, ?_⟩
  · intro x y
    simpa only [passageTime_halfTurn hι, neg_neg] using hB (-x) (-y)
  · refine (hT.comp (Equiv.neg Vertex).injective.tendsto_cofinite).congr fun y => ?_
    simp only [Function.comp_apply, Equiv.neg_apply, neg_zero, R418.toPlane_neg,
      norm_neg, map_neg, neg_apply]

/-- A bigeodesic transports by negating all vertices. -/
theorem isBigeodesic_halfTurn {ι : Config → Config}
    (hι : ∀ ω, ι ω = rotateConfig (rotateConfig ω)) {ω : Config} {q : ℤ → Vertex}
    (hq : IsBigeodesic ω q) : IsBigeodesic (ι ω) (fun i => -(q i)) := by
  intro i
  have hr : (fun k : ℕ => q (i + k)) ∈ rays (PartA.configMap gridHalfTurn (ι ω)) (q i) := by
    rw [← halfTurn_config, ← hι, halfTurn_involutive hι]
    exact ⟨by simp, hq i⟩
  have hm := PartA.mem_rays_map_configMap gridHalfTurn (ι ω) hr
  simpa only [gridHalfTurn_apply] using hm.2

/-- The half turn followed by orientation reversal preserves the chart slope. -/
def reverseNeg (q : ℤ → Vertex) : ℤ → Vertex := fun i => -(q (-i))

theorem reverseNeg_involutive (q : ℤ → Vertex) : reverseNeg (reverseNeg q) = q := by
  funext i
  simp only [reverseNeg, neg_neg]

theorem reverseNeg_injective {q : ℤ → Vertex} (hq : Function.Injective q) :
    Function.Injective (reverseNeg q) := by
  intro i j h
  exact neg_injective (hq (neg_injective h))

theorem reverseNeg_bigeodesic {ι : Config → Config}
    (hι : ∀ ω, ι ω = rotateConfig (rotateConfig ω)) {ω : Config} {q : ℤ → Vertex}
    (hq : IsBigeodesic ω q) : IsBigeodesic (ι ω) (reverseNeg q) :=
  isBigeodesic_halfTurn hι (R418.Sector.isBigeodesic_neg hq)

end NoExtremalAux
end AhlbergHoffman.A2.PartF
