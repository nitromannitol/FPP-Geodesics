/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.Obligations.GapSet
public import AhlbergHoffman.A2.PartB.GapSetAux.B09Basic
public import AhlbergHoffman.A2.PartA.CyclicOrderAux2FourEnds

/-!
# Wrappers for the interior rays and the segment display

* For `h ∈ 𝒪_J(x)` there is `w ∈ 𝒪_J(x)` with `G_a(x) ≺ w ≺ h`, and symmetrically
  at `G_b`; from prefix approximation (`ae_gap_approach`) and cofinality (`ae_gap_cofinal`).
* The segment display for every `R` on one almost-sure event (`ae_gap_segment` fixes
  `R` before the almost-sure quantifier).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open AhlbergHoffman.A2

/-- Prefix agreement of a sequence with `E` to growing depths gives convergence in the product topology. -/
theorem route_tendsto_of_agreeUpTo {gs : ℕ → ℕ → ℤ × ℤ} {E : ℕ → ℤ × ℤ}
    (h : ∀ m, AgreeUpTo (gs m) E m) : Tendsto gs atTop (𝓝 E) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop i] with m hm
  exact (h m i hm).symm

/-- **Interior rays.**

Given `h ∈ 𝒪_J(x)`, the cofinality of the interior ends supplies `w ∈ 𝒪_J(x)` with `G_a(x) ≺ w ≺ h` (and
symmetrically `h ≺ w ≺ G_b(x)`). Here `𝒪_J(x)` is the set of rays `g ∈ rays ω x` with
`EndsCCW (Ga ω x) g (Gb ω x)`, and `u ≺ w ≺ v` is the strict counterclockwise order of the ends `(u, w, v)`:
almost surely, simultaneously for all roots `x` and all `h ∈ 𝒪_J(x)`, there are `w, w' ∈ 𝒪_J(x)` with
`G_a(x) ≺ w ≺ h` (that is, `(G_a(x), w, h)` and `(w, h, G_b(x))` are counterclockwise) and `h ≺ w' ≺ G_b(x)` (that
is, `(G_a(x), h, w')` and `(h, w', G_b(x))` are counterclockwise). -/
theorem ae_gap_exists_interior_between (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGa : IsCanonicalFamily P Ga a)
    (hGb : IsCanonicalFamily P Gb b) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, ∀ h ∈ rays ω x, EndsCCW (Ga ω x) h (Gb ω x) →
      (∃ w ∈ rays ω x, EndsCCW (Ga ω x) w (Gb ω x) ∧
        EndsCCW (Ga ω x) w h ∧ EndsCCW w h (Gb ω x)) ∧
      (∃ w ∈ rays ω x, EndsCCW (Ga ω x) w (Gb ω x) ∧
        EndsCCW (Ga ω x) h w ∧ EndsCCW h w (Gb ω x)) := by
  filter_upwards [PartB.ae_gap_approach P hP hab hGa hGb, PartB.ae_gap_cofinal P hP hab hGa hGb]
    with ω happroach hcofinal
  intro x h hh hend
  have hnonempty : ∃ x : ℤ × ℤ, ∃ g ∈ rays ω x, EndsCCW (Ga ω x) g (Gb ω x) := ⟨x, h, hh, hend⟩
  have h0 : h 0 = x := hh.1
  have hroot : h ∈ rays ω (h 0) := by rw [h0]; exact hh
  have hend' : EndsCCW (Ga ω (h 0)) h (Gb ω (h 0)) := by rw [h0]; exact hend
  choose gA hgA hendA hagA using fun m => (happroach hnonempty x m).1
  choose gB hgB hendB hagB using fun m => (happroach hnonempty x m).2
  have hlimA : Tendsto gA atTop (𝓝 (Ga ω x)) := route_tendsto_of_agreeUpTo hagA
  have hlimB : Tendsto gB atTop (𝓝 (Gb ω x)) := route_tendsto_of_agreeUpTo hagB
  obtain ⟨nA, hnA⟩ := ((hcofinal x gA (fun n => ⟨hgA n, hendA n⟩) h hroot hend').1 hlimA).exists
  obtain ⟨nB, hnB⟩ := ((hcofinal x gB (fun n => ⟨hgB n, hendB n⟩) h hroot hend').2 hlimB).exists
  refine ⟨⟨gA nA, hgA nA, hendA nA, hnA, ?_⟩, ⟨gB nB, hgB nB, hendB nB, ?_, hnB⟩⟩
  · -- `(w, h, G_b)` from `(G_a, w, h)` and `(G_a, w, G_b)`, `(G_a, h, G_b)`
    refine PartA.endsCCW_replace_third (d := Ga ω x) hnA.rotate (Or.inr ⟨?_, ?_⟩)
    · exact (hendA nA).rotate
    · exact hend.rotate
  · -- `(G_a, h, w)` from `(G_a, h, G_b)`, `(h, w, G_b)` and `(G_a, w, G_b)`
    exact PartA.endsCCW_replace_third (d := Gb ω x) hend (Or.inr ⟨hendB nB, hnB⟩)

end AhlbergHoffman.A2.PartE
