/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.PartD.Route.InvariantEvents
public import AhlbergHoffman.Bigeo.Part1.Obligations.Prelim

/-!
# The zero-one law for the event of (C2)

The realized bigeodesic slopes are shift covariant,
`Sbi(x; θ_z ω) = Sbi(x + z; ω)`, so the event `{Sbi(ω) ∩ int J ≠ ∅}` is invariant under every
lattice shift; with its null measurability, full-group ergodicity gives probability `0` or `1`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace ChartAux

/-- The realized slopes of a shifted configuration are those of the configuration at the shifted root. -/
theorem mem_bigeoSlopes_envAct_iff (ω : Config) (z x : Vertex) (ρ : Slope) :
    ρ ∈ bigeoSlopes (R418.envAct z ω) x ↔ ρ ∈ bigeoSlopes ω (x + z) := by
  constructor
  · rintro ⟨q, hqi, hq, hq0, hlin⟩
    refine ⟨fun n => q n + z, fun i j hij => hqi (add_right_cancel hij),
      (Bigeo.Part1.isBigeodesic_envAct_iff ω z q).1 hq, congrArg (· + z) hq0,
      (Bigeo.Part1.busemannLinearTo_envAct_iff ω z (fun n : ℕ => q n) ρ).1 hlin⟩
  · rintro ⟨q, hqi, hq, hq0, hlin⟩
    refine ⟨fun n => q n - z,
      fun i j hij => hqi (by simpa only [sub_left_inj] using hij), ?_,
      by simp only [hq0, add_sub_cancel_right], ?_⟩
    · apply (Bigeo.Part1.isBigeodesic_envAct_iff ω z _).2
      simpa only [sub_add_cancel] using hq
    · apply (Bigeo.Part1.busemannLinearTo_envAct_iff ω z (fun n : ℕ => q n - z) ρ).2
      simpa only [sub_add_cancel] using hlin

/-- The event `{Sbi(ω) ∩ int J ≠ ∅}` is invariant under every lattice shift. -/
theorem preimage_latticeShift_slopeEvent (μ : PlaneNorm) (J : Chart) (z : Vertex) :
    latticeShift z ⁻¹' {ω : Config | ∃ x : Vertex, ∃ ρ ∈ bigeoSlopes ω x, ρ ∈ J.int μ} =
      {ω : Config | ∃ x : Vertex, ∃ ρ ∈ bigeoSlopes ω x, ρ ∈ J.int μ} := by
  ext ω
  have hshift : latticeShift z ω = R418.envAct z ω := by
    rw [R418.envAct, latticeShift_eq_shift]
  simp only [mem_preimage, mem_ofPred_eq, hshift, mem_bigeoSlopes_envAct_iff]
  constructor
  · rintro ⟨x, h⟩
    exact ⟨x + z, h⟩
  · rintro ⟨x, h⟩
    exact ⟨x - z, by simpa only [sub_add_cancel] using h⟩

end ChartAux

theorem Route.F206 (hF223 : Stmt.F223) : Stmt.F206 := by
  intro P _ hP μ hμ Q hQ J hJ hpos
  have hnull := hF223 P hP hμ hQ hJ
  have hinv : ∀ z : ℤ × ℤ, latticeShift z ⁻¹'
      {ω : Config | ∃ x : Vertex, ∃ ρ ∈ bigeoSlopes ω x, ρ ∈ J.int μ} =ᵐ[P]
      {ω : Config | ∃ x : Vertex, ∃ ρ ∈ bigeoSlopes ω x, ρ ∈ J.int μ} := fun z =>
    (ChartAux.preimage_latticeShift_slopeEvent μ J z).eventuallyEq
  rcases PartD.measure_eq_zero_or_one_of_nullMeasurableSet hP.ergodic hnull hinv with h0 | h1
  · exact absurd h0 hpos.ne'
  · have hc := (prob_compl_eq_zero_iff₀ hnull).2 h1
    exact ae_iff.2 hc

end AhlbergHoffman.A2.PartF
