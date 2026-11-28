/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.TwoSided
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import AhlbergHoffman.A2.PartF.Route.DetourCost.BasicTranslate

/-!
# Translation of the heavy events

Translate bigeodesics, their heavy edges and their slopes.
Cone-height covariance is needed only on a countable intersection of full events.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace TwoSidedAux

theorem bigeoSlopes_translate (ω : Config) (z x : Vertex) :
    bigeoSlopes (latticeShift z ω) x = bigeoSlopes ω (x + z) := by
  have forward : ∀ (ω : Config) (z x : Vertex),
      bigeoSlopes (latticeShift z ω) x ⊆ bigeoSlopes ω (x + z) := by
    rintro ω z x ρ ⟨q, hqi, hq, hroot, hlin⟩
    exact ⟨fun i => q i + z, fun _ _ he => hqi (add_right_cancel he),
      DetourCostAux.bigeodesic_translate ω z q hq, congrArg (· + z) hroot,
      PartA.fixed_busemannLinearTo_shift hlin⟩
  apply Set.Subset.antisymm (forward ω z x)
  have h := forward (latticeShift z ω) (-z) (x + z)
  simpa only [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero,
    add_neg_cancel_right] using h

theorem heavyBigeoSlopes_translate (μ : PlaneNorm) (J : Chart) (t₀ : ℝ)
    (ω : Config) (z x : Vertex) :
    heavyBigeoSlopes μ J t₀ (latticeShift z ω) x =
      heavyBigeoSlopes μ J t₀ ω (x + z) := by
  have forward : ∀ (ω : Config) (z x : Vertex),
      heavyBigeoSlopes μ J t₀ (latticeShift z ω) x ⊆
        heavyBigeoSlopes μ J t₀ ω (x + z) := by
    rintro ω z x ρ ⟨hρ, e, he, hweight, q, hq, hlin, i, hi⟩
    refine ⟨hρ, (gridTranslate z).mapEdgeSet e, ?_, hweight,
      fun i => q i + z, ?_, PartA.fixed_busemannLinearTo_shift hlin, i, ?_⟩
    · exact Sym2.mem_map.mpr ⟨x, he, rfl⟩
    · simpa only [Qbi₀, List.map_nil] using
        DetourCostAux.Qbi_translate ω z x q (J.int μ) [] hq
    · change s(q i + z, q (i + 1) + z) = Sym2.map (gridTranslate z) e.1
      rw [← hi]
      rfl
  apply Set.Subset.antisymm (forward ω z x)
  have h := forward (latticeShift z ω) (-z) (x + z)
  simpa only [latticeShift_latticeShift, add_neg_cancel, latticeShift_zero,
    add_neg_cancel_right] using h

theorem boxK_translate (m : ℝ) (u x z : Vertex) :
    u + z ∈ boxK m (x + z) ↔ u ∈ boxK m x := by
  simp only [mem_boxK, mem_cubeK, add_sub_add_right_eq_sub]

theorem heavyEventA_translate {μ : PlaneNorm} {C : Canon} {J : Chart}
    {ω : Config} {z : Vertex}
    (hc : ∀ u, coneHeight C J (latticeShift z ω) u = coneHeight C J ω (u + z))
    (t₀ H₀ : ℝ) (x : Vertex) :
    latticeShift z ω ∈ heavyEventA μ C J t₀ H₀ x ↔
      ω ∈ heavyEventA μ C J t₀ H₀ (x + z) := by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [heavyBigeoSlopes_translate]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h u hu
    have hu' : u - z ∈ boxK 1 x := by
      simpa only [sub_add_cancel] using (boxK_translate 1 (u - z) x z).mp
        (by simpa only [sub_add_cancel] using hu)
    simpa only [hc, sub_add_cancel] using h (u - z) hu'
  · intro h u hu
    rw [hc]
    exact h (u + z) ((boxK_translate 1 u x z).mpr hu)

theorem horizontalSet_translate {μ : PlaneNorm} {C : Canon} {J : Chart}
    {ω : Config} {z : Vertex}
    (hc : ∀ u, coneHeight C J (latticeShift z ω) u = coneHeight C J ω (u + z))
    (t₀ H₀ : ℝ) (x y : Vertex) (ρ : Slope) :
    y ∈ horizontalSet μ C J t₀ H₀ x ρ (latticeShift z ω) ↔
      y + z ∈ horizontalSet μ C J t₀ H₀ (x + z) ρ ω := by
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [add_sub_add_right_eq_sub, heavyEventA_translate hc, heavyBigeoSlopes_translate]

end TwoSidedAux

open TwoSidedAux in
/-- The left and right events commute with lattice translation almost surely. -/
theorem Route.F432 (hF233 : Stmt.F233) : Stmt.F432 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ _ Er El hEr hEl
  have hcov := (hF233 P hP hμ hQ hC hJ).1
  have hall : ∀ᵐ ω ∂P, ∀ z : Vertex, ∀ u : Vertex,
      coneHeight C J (latticeShift z ω) u = coneHeight C J ω (u + z) := by
    have hs : ∀ᵐ ω ∂P, ∀ z : Vertex, ∀ u : Vertex,
        coneHeight C J (latticeShift z ω) u =
          coneHeight C J (latticeShift u (latticeShift z ω)) 0 :=
      ae_all_iff.mpr fun z => (hP.ergodic.1 z).quasiMeasurePreserving.ae hcov
    filter_upwards [hcov, hs] with ω hω hs z u
    rw [hs z u, hω (u + z), latticeShift_latticeShift, add_comm z u]
  filter_upwards [hall] with ω hω H₀ _ x α β _
  have ha := heavyEventA_translate (μ := μ) (hω x) t₀ (H₀ : ℝ) (0 : Vertex)
  have hb := bigeoSlopes_translate ω x 0
  have hh := heavyBigeoSlopes_translate μ J t₀ ω x 0
  simp only [zero_add] at ha hb hh
  have hevents : ∀ (R : Vertex → Vertex → Prop)
      (hR : ∀ y, R 0 y ↔ R x (y + x)),
      (ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) x ∧
        ∃ ρ, bigeoSlopes ω x ∩ J.openBin μ α β = {ρ} ∧
          ρ ∈ heavyBigeoSlopes μ J t₀ ω x ∧
          ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ ω, R x y) ↔
      (latticeShift x ω ∈ heavyEventA μ C J t₀ (H₀ : ℝ) 0 ∧
        ∃ ρ, bigeoSlopes (latticeShift x ω) 0 ∩ J.openBin μ α β = {ρ} ∧
          ρ ∈ heavyBigeoSlopes μ J t₀ (latticeShift x ω) 0 ∧
          ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ (latticeShift x ω), R 0 y) := by
    intro R hR
    rw [ha, hb, hh]
    refine and_congr Iff.rfl (exists_congr fun ρ => and_congr Iff.rfl
      (and_congr Iff.rfl ?_))
    constructor
    · intro h y hy
      apply (hR y).mpr
      apply h
      simpa only [zero_add] using
        (horizontalSet_translate (hω x) t₀ (H₀ : ℝ) 0 y ρ).mp hy
    · intro h y hy
      have hy' : y - x ∈ horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ (latticeShift x ω) := by
        apply (horizontalSet_translate (hω x) t₀ (H₀ : ℝ) 0 (y - x) ρ).mpr
        simpa only [zero_add, sub_add_cancel] using hy
      simpa only [sub_add_cancel] using (hR (y - x)).mp (h (y - x) hy')
  rw [hEr, hEr, hEl, hEl]
  exact ⟨hevents (fun a b => ¬ a.1 < b.1) (fun y => by
      simp only [Prod.fst_zero, Prod.fst_add]; omega),
    hevents (fun a b => ¬ b.1 < a.1) (fun y => by
      simp only [Prod.fst_zero, Prod.fst_add]; omega)⟩

end AhlbergHoffman.A2.PartF
