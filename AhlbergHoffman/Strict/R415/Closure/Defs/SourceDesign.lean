/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.LocalizedAccess

@[expose] public noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal Classical
namespace AhlbergHoffman.Strict.R415.Closure
open Integrator Recipes Recipes.Access

/-- The weak-law exponent, strictly between both input exponents and one. -/
def gaugeExponent (p : ℝ) : ℝ := (1 + max (P10.initializationExponent p) (chi p)) / 2

/-- Four cell coordinates and four binary choices (two families, two adjacent
wall indices). -/
abbrev TestIndex (Q : ℕ) := (Fin 4 → Fin (2*Q+1)) × (Fin 4 → Fin 2)

/-- The integer coordinate in the prescribed finite box. -/
def testInt (Q : ℕ) (j : Fin (2*Q+1)) : ℤ := (j : ℕ) - Q

/-- A finite type relative to its entry cell. Its slab is rounded outwards,
and both labels are roads adjacent to their stated cells. No random sample
is used to choose the type. -/
def sourceType {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f)
    (o : Fin 2) (Q : ℕ) (i : TestIndex Q) : TestType :=
  let c : ℤ × ℤ := (testInt Q (i.1 0), testInt Q (i.1 1))
  let d : ℤ × ℤ := (testInt Q (i.1 2), testInt Q (i.1 3))
  let a := f.h (Output.outputDirection g o)
  let b := f.h (Output.outputDirection g (Gauges.transverse o))
  { incoming := ⟨i.2 0, (if i.2 0 = 0 then c.2 else c.1) + (i.2 2 : ℕ)⟩
    outgoing := ⟨i.2 1, (if i.2 1 = 0 then d.2 else d.1) + (i.2 3 : ℕ)⟩
    inCell := c
    outCell := d
    window := 2
    box := 4*Q+100
    slabLow := (⌊(c.1 : ℝ)*a + (c.2 : ℝ)*b⌋ : ℤ) - 10
    slabHigh := (⌈(d.1 : ℝ)*a + (d.2 : ℝ)*b⌉ : ℤ) + 10 }

/-- U's windows and local support are fixed before the preliminary exit
radius and before the matched menu. -/
def cutWindow (H : ℕ) : ℕ := 1000*(8*H+21)

/-- The deterministic separated-candidate radius. -/
def candidateRadius (H m : ℕ) : ℕ :=
  100*m*(RealizedAccess.envelopeRadius
    { τ := 0, type := Fin.elim0, labelRadius := 4, window := cutWindow H,
      mult := 100, supportRadius := 100*(8*H+20+4+cutWindow H+1), margin := 100*(8*H+21),
      candidates := ⟨max 4 m, by omega⟩, markRadius := 0, separation := 0,
      localRadius := 0, gaugeExponent := 0 } H + 1)

/-- **The exterior geometry factor** of a road geometry.
With `a = h(A)`, `b = h(B)` (both positive, the road directions lie in the face cone) and
`ρ = max (a/b, b/a, 1/a, 1/b)`, the factor is `max 1 ⌈ρ/2⌉`. The exterior vertices lie
beyond the observed h-faces at a BOUNDED parameter distance: a level
`K(a+b)`, `K = margin + 100(8H+21)`, beyond the slab, which lies within `11` of the attachment
cells, so the arm from an attachment center to its exterior vertex has clock length at most
`(K + 13)(1 + ρ) + 1 ≤ 3·factor·(K + 14) ≤ factor · cutWindow H`. The envelope window and, through
`testRadius`, the corridor spacing are scaled by this factor, so the arms are charged to the enlarged
envelopes and the exterior vertices stay in their own corridor cells for every geometry (the
unscaled spacing fails for degenerate slopes). For a frame close enough to the face
endpoints, `a/b, b/a ≤ 16/9` and `a, b ≥ 3/4`, so the factor is `1`
(`Proofs.Design2.exteriorGeometryFactor_eq_one`). -/
def exteriorGeometryFactor {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f) (o : Fin 2) : ℕ :=
  let a := f.h (Output.outputDirection g o)
  let b := f.h (Output.outputDirection g (Gauges.transverse o))
  max 1 ⌈max (max (a / b) (b / a)) (max (1 / a) (1 / b)) / 2⌉₊

theorem one_le_exteriorGeometryFactor {μ : PlaneNorm} {f : FlatFace μ} (g : RoadGeometry f)
    (o : Fin 2) : 1 ≤ exteriorGeometryFactor g o :=
  le_max_left _ _

/-- One finite test/cut design for each primary orientation. The number of
candidates is chosen by the weak-law balance; its window support does not
depend on the later test size. The envelope window is `cutWindow H` times the exterior
geometry factor; the candidate geometry (support radius, separation,
candidate radius) is that of `cutWindow H`. -/
def sourceDesign {μ : PlaneNorm} {f : FlatFace μ} (p : ℝ) (g : RoadGeometry f)
    (o : Fin 2) (H m : ℕ) : AccessDesign :=
  let R := candidateRadius H m
  let Q := 10000*(R+1)
  { τ := Fintype.card (TestIndex Q)
    type := fun t => sourceType g o Q ((Fintype.equivFin (TestIndex Q)).symm t)
    labelRadius := 4
    window := cutWindow H * exteriorGeometryFactor g o
    mult := 100
    supportRadius := 100*(8*H+20+4+cutWindow H+1)
    margin := 100*(8*H+21)
    candidates := ⟨max 4 m, by omega⟩
    markRadius := R
    separation := 4*(RealizedAccess.envelopeRadius
      { τ := 0, type := Fin.elim0, labelRadius := 4, window := cutWindow H,
        mult := 100, supportRadius := 100*(8*H+20+4+cutWindow H+1), margin := 100*(8*H+21),
        candidates := ⟨max 4 m, by omega⟩, markRadius := 0, separation := 0,
        localRadius := 0, gaugeExponent := 0 } H + 100*(8*H+20+4+cutWindow H+1) + 1)
    localRadius := 100*Q
    gaugeExponent := gaugeExponent p }

/-- The envelope window is at least the unscaled `cutWindow H`. -/
theorem cutWindow_le_sourceDesign_window {μ : PlaneNorm} {f : FlatFace μ} (p : ℝ)
    (g : RoadGeometry f) (o : Fin 2) (H m : ℕ) : cutWindow H ≤ (sourceDesign p g o H m).window :=
  Nat.le_mul_of_pos_right _ (by have := one_le_exteriorGeometryFactor g o; omega)

theorem two_le_sourceDesign_window {μ : PlaneNorm} {f : FlatFace μ} (p : ℝ)
    (g : RoadGeometry f) (o : Fin 2) (H m : ℕ) : 2 ≤ (sourceDesign p g o H m).window :=
  le_trans (by unfold cutWindow; omega) (cutWindow_le_sourceDesign_window p g o H m)

end AhlbergHoffman.Strict.R415.Closure
