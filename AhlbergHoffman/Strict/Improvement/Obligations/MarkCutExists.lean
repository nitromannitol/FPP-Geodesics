/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import AhlbergHoffman.Strict.Improvement.Core.Access
public import AhlbergHoffman.Strict.Improvement.Core.Swap
public import AhlbergHoffman.Strict.Improvement.Obligations.MarkCutExistsAux

/-!
# The cut at a mark, the first half of Lemma 7.3 (`access:selected-cuts`)

Source: Part V, Section 7.3 ("Let `b` be the mark cell corner, `x` the mark and `x_-` the last preceding visit to the
boundary of its `H_m`-square. … Take the first signed coordinate `v` with `v(x) - v(x_-) = H_m`. Every tested wall for
this face separates the two endpoints, since `|v(x) - v(b)| ≤ 1` and `4 > 2 + 2r`. The arc stays in the square. …
Planar separation gives a meeting. The first meeting is a vertex … Use the first matching wall occurrence in its
local window.").
Deterministic given the tracking of the grid roads (a.s., `prepare_tracking`). A lattice walk `γ`; `ξ k` are the `(A,B)`
coordinates of the scaled position of its `k`-th vertex; the mark is the vertex `k₀`, in the unit cell with lower
corner `b`; `e ≤ k₀` is the index of the last preceding visit to the boundary of the mark's `H`-square, so the
terminal arc `γ[e, k₀]` stays within `H + 1` of the mark in both coordinates (`1` absorbs the lattice step at the
exit) and the signed coordinate of the face (`+ξ₁, -ξ₁, +ξ₂, -ξ₂` encoded by `(face, sg, t)`) increases by at least `H`
along it. Then for every tested wall of that face, `j ∈ {1, …, m}` (so in particular for the selected wall) some vertex
of the terminal arc is a vertex occurrence of the wall's road. (The cut vertex of the lemma is then one such
vertex; it is within `H + 1` of the mark by the arc hypothesis.) `H = 4(m+2)` as in Part V, Section 7.1.
Uses `wall_crossing` with `T = ` the `(A,B)` coordinates of scaled space, the tracking of the road in the
`(v,w)` norm and `‖(A,B)-coordinates‖ ≤ 2 ‖·‖_*` (Part V, (3.4)), and the nominal clock tending to `±∞`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Every tested wall of the entry face meets the terminal arc of a mark at a vertex (Part V, Section 7.3). Uniform over the initial
direction neighborhoods (Part V, Section 7); the proof uses no `δ₀`-dependent constant (only tracking, `s < 1/4` and the
coordinate comparison Part V, (3.4)), so any `δ₀` works. -/
theorem markCut_exists
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ s : ℚ, ∀ m H : ℕ, 4 < m → H = 4 * (m + 2) →
      ∀ g : RoadGeometry f, g.s = s → NearFaceEndpoints δ₀ g →
      ∃ q N : ℕ+, ∀ n : ℕ+, (q : ℕ) ∣ (n : ℕ) → N ≤ n → ∀ π : RoadPair P g n,
      letI : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
      ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
        ∀ {u v : ℤ × ℤ} (γ : grid.Walk u v) (e k₀ : ℕ), e ≤ k₀ → k₀ ≤ γ.length →
          let ξ : ℕ → Fin 2 → ℝ := fun k => abCoord g ((1 / (n : ℝ)) • toPlane (γ.getVert k))
          ∀ (b : ℤ × ℤ) (face : Face) (sg : ℝ) (t : Fin 2),
            ((face = Face.plusXi₁ ∧ sg = 1 ∧ t = 0) ∨ (face = Face.minusXi₁ ∧ sg = -1 ∧ t = 0) ∨
              (face = Face.plusXi₂ ∧ sg = 1 ∧ t = 1) ∨ (face = Face.minusXi₂ ∧ sg = -1 ∧ t = 1)) →
            (∀ i : Fin 2, cellCoord b i ≤ ξ k₀ i ∧ ξ k₀ i < cellCoord b i + 1) →
            (∀ k, e ≤ k → k ≤ k₀ → ∀ i : Fin 2, |ξ k i - ξ k₀ i| ≤ (H : ℝ) + 1) →
            (H : ℝ) ≤ sg * (ξ k₀ t - ξ e t) →
            ∀ j ∈ candidateIndices m, ∃ k, e ≤ k ∧ k ≤ k₀ ∧ ∃ i : ℤ,
              (copyWalk π (gridRoad g n 0 (candidateWall b face j)) x).1.1 i = γ.getVert k := by
  refine ⟨1, one_pos, ?_⟩
  intro s m H hm hH g hgs hnear
  refine ⟨1, ⟨⌈8 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1)⌉₊ + 1, Nat.succ_pos _⟩, ?_⟩
  intro n _ hNn π
  let : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
  have hn : 8 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1) ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (8 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1))
    have h2 : ⌈8 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1)⌉₊ + 1 ≤ (n : ℕ) := hNn
    have h3 : ((⌈8 * (‖(g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ + 1)⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast h2
    push_cast at h3
    linarith
  have hall := fun ℓ : Bool × ℤ =>
    WallStripAux.copy_tracking P F hPF p hp hMoment hAtom μ hμ f g n π (gridRoad g n 0 ℓ)
  filter_upwards [ae_all_iff.2 hall] with x hx
  intro u v γ e k₀ he hk ξ b face sg t hface hcell harc hadv j hj
  exact MarkCutExistsAux.main g n hn (fun ℓ => copyWalk π (gridRoad g n 0 ℓ) x) hx m H hm hH γ e k₀ he ξ
    (fun k => rfl) b face sg t hface hcell harc hadv j hj

end AhlbergHoffman.Strict.Improvement
