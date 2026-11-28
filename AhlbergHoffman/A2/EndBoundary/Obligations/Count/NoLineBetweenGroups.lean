/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Dual
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.Statements.ToPlane
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.NoLineBetweenGroupsAuxClasses
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.LastSite
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.TransversalDirection
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.LineShift

/-!
# No line has its two arms in two prescribed groups
Part IV, Section 5.3 (for a prescribed pair of corner or nontrivial-face groups choose τ outside both compact sets of arm directions; on every row o + Zτ the marks are covered by at most four lines, hence bounded above, so have a last site; their law is stationary along the row, so the marks are empty almost surely; count the prescribed pairs and the lattice rows).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **No line has its two arms in two prescribed groups** (Part IV, Section 5.3). Let `q ω o`
be a covariant selection of bigeodesics through the occupied sites, and `Γ₁`, `Γ₂` translation-covariant properties of
paths such that, almost surely, no three selected arms with pairwise distinct ends all satisfy `Γ₁` (respectively `Γ₂`), and
forward arms satisfying `Γ₁` have accumulation directions in a compact set `K₁` of unit vectors in an open half-plane,
backward arms satisfying `Γ₂` in such a set `K₂`. Then, almost surely, no occupied site has a selected line whose forward arm
satisfies `Γ₁` and whose backward arm satisfies `Γ₂`. -/
theorem ae_no_line_with_arms_in_two_groups (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (q : Config → ℤ × ℤ → ℤ → ℤ × ℤ)
    (hqc : ∀ ω z o k, q (latticeShift z ω) o k = q ω (o + z) k - z)
    (hql : ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o →
      q ω o 0 = o ∧ Function.Injective (q ω o) ∧ IsBigeodesic ω (q ω o))
    (Γ₁ Γ₂ : Config → (ℕ → ℤ × ℤ) → Prop) (K₁ K₂ : Set Plane)
    (hmeas : ∀ o : ℤ × ℤ, NullMeasurableSet {ω | IsOccupied ω o ∧ Γ₁ ω (fun k : ℕ => q ω o k) ∧
      Γ₂ ω (fun k : ℕ => q ω o (-(k : ℤ)))} P)
    (hcov₁ : ∀ (ω : Config) (z : ℤ × ℤ) (g : ℕ → ℤ × ℤ), Tendsto g atTop cofinite →
      (Γ₁ (latticeShift z ω) (fun k => g k - z) ↔ Γ₁ ω g))
    (hcov₂ : ∀ (ω : Config) (z : ℤ × ℤ) (g : ℕ → ℤ × ℤ), Tendsto g atTop cofinite →
      (Γ₂ (latticeShift z ω) (fun k => g k - z) ↔ Γ₂ ω g))
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hS₁ : ∀ v ∈ K₁, ‖v‖ = 1) (hS₂ : ∀ v ∈ K₂, ‖v‖ = 1)
    (hp₁ : ∃ ρ : Plane →L[ℝ] ℝ, ∀ v ∈ K₁, 0 < ρ v) (hp₂ : ∃ ρ : Plane →L[ℝ] ℝ, ∀ v ∈ K₂, 0 < ρ v)
    (hdir : ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o →
      (Γ₁ ω (fun k : ℕ => q ω o k) → dir (fun k : ℕ => q ω o k) ⊆ K₁) ∧
      (Γ₂ ω (fun k : ℕ => q ω o (-(k : ℤ))) → dir (fun k : ℕ => q ω o (-(k : ℤ))) ⊆ K₂))
    (h₁ : ∀ᵐ ω ∂P, ∀ (o : Fin 3 → ℤ × ℤ) (s : Fin 3 → ℤ), (∀ i, IsOccupied ω (o i)) →
      (∀ i, s i = 1 ∨ s i = -1) →
      (∀ i j, i ≠ j → ¬ Coalesce (fun k : ℕ => q ω (o i) (s i * k)) (fun k : ℕ => q ω (o j) (s j * k))) →
      ¬ ∀ i, Γ₁ ω (fun k : ℕ => q ω (o i) (s i * k)))
    (h₂ : ∀ᵐ ω ∂P, ∀ (o : Fin 3 → ℤ × ℤ) (s : Fin 3 → ℤ), (∀ i, IsOccupied ω (o i)) →
      (∀ i, s i = 1 ∨ s i = -1) →
      (∀ i j, i ≠ j → ¬ Coalesce (fun k : ℕ => q ω (o i) (s i * k)) (fun k : ℕ => q ω (o j) (s j * k))) →
      ¬ ∀ i, Γ₂ ω (fun k : ℕ => q ω (o i) (s i * k))) :
    ∀ᵐ ω ∂P, ∀ o, IsOccupied ω o →
      ¬ (Γ₁ ω (fun k : ℕ => q ω o k) ∧ Γ₂ ω (fun k : ℕ => q ω o (-(k : ℤ)))) := by
  classical
  obtain ⟨τ, hτ, hτ₁, hτ₂⟩ :=
    exists_lattice_direction_avoiding K₁ K₂ hK₁ hK₂ hS₁ hS₂ hp₁ hp₂
  let M (o : ℤ × ℤ) (ω : Config) : Set ℤ :=
    {i | IsOccupied ω (o + i • τ) ∧
      Γ₁ ω (fun k : ℕ => q ω (o + i • τ) k) ∧
      Γ₂ ω (fun k : ℕ => q ω (o + i • τ) (-(k : ℤ)))}
  have hlast : ∀ o : ℤ × ℤ, ∀ᵐ ω ∂P, ∀ i ∈ M o ω, ∃ j ∈ M o ω, i < j := by
    intro o
    apply ae_no_last_site_of_stationary P hP τ (M o) (fun i => hmeas (o + i • τ))
    intro k
    filter_upwards [hql] with ω hq
    ext i
    change (IsOccupied (latticeShift (k • τ) ω) (o + i • τ) ∧
      Γ₁ (latticeShift (k • τ) ω) (fun n : ℕ => q (latticeShift (k • τ) ω) (o + i • τ) n) ∧
      Γ₂ (latticeShift (k • τ) ω) (fun n : ℕ => q (latticeShift (k • τ) ω) (o + i • τ) (-(n : ℤ)))) ↔
      (IsOccupied ω (o + (i + k) • τ) ∧
      Γ₁ ω (fun n : ℕ => q ω (o + (i + k) • τ) n) ∧
      Γ₂ ω (fun n : ℕ => q ω (o + (i + k) • τ) (-(n : ℤ))))
    have hx : o + i • τ + k • τ = o + (i + k) • τ := by rw [add_smul, add_assoc]
    rw [(latticeShift_line_iff ω (k • τ)).2.2 (o + i • τ), hx]
    by_cases ho : IsOccupied ω (o + (i + k) • τ)
    · simp only [ho, true_and]
      have hinj := (hq _ ho).2.1
      have he₁ : Tendsto (fun n : ℕ => q ω (o + (i + k) • τ) n) atTop cofinite := by
        rw [← Nat.cofinite_eq_atTop]
        exact (Bigeo.injective_upperArm hinj).tendsto_cofinite
      have he₂ : Tendsto (fun n : ℕ => q ω (o + (i + k) • τ) (-(n : ℤ))) atTop cofinite := by
        rw [← Nat.cofinite_eq_atTop]
        exact (Bigeo.injective_lowerArm hinj).tendsto_cofinite
      simpa only [hqc, hx] using
        and_congr (hcov₁ ω (k • τ) _ he₁) (hcov₂ ω (k • τ) _ he₂)
    · simp only [ho, false_and]
  have hlastAll : ∀ᵐ ω ∂P, ∀ o : ℤ × ℤ, ∀ i ∈ M o ω, ∃ j ∈ M o ω, i < j :=
    ae_all_iff.mpr hlast
  filter_upwards [ae_isMetricConfig P hP, hql, hdir, h₁, h₂, hlastAll] with ω hω hq hd h1 h2 hl
  intro o ho hΓ
  have hbound : BddAbove (M o ω) := by
    apply Prescribed.noLine_bddAbove_marks ω hω (fun i => q ω (o + i • τ)) o τ hτ (M o ω)
    · intro i hi
      exact ⟨(hq _ hi.1).1, (hq _ hi.1).2.2⟩
    · intro i hi hu
      exact hτ₁ ((hd _ hi.1).1 hi.2.1 hu)
    · intro i hi hu
      exact hτ₂ ((hd _ hi.1).2 hi.2.2 hu)
    · intro f hf hp
      apply h1 (fun i => o + f i • τ) (fun _ => 1) (fun i => (hf i).1)
        (fun _ => Or.inl rfl) (by simpa only [one_mul] using hp)
      intro i
      simpa only [one_mul] using (hf i).2.1
    · intro f hf hp
      apply h2 (fun i => o + f i • τ) (fun _ => -1) (fun i => (hf i).1)
        (fun _ => Or.inr rfl) (by simpa only [neg_one_mul] using hp)
      intro i
      simpa only [neg_one_mul] using (hf i).2.2
  have hzero : (0 : ℤ) ∈ M o ω := by
    simpa only [M, mem_ofPred_eq, zero_smul, add_zero] using And.intro ho hΓ
  obtain ⟨i, hi, hmax⟩ := hbound.exists_isGreatest_of_nonempty ⟨0, hzero⟩
  obtain ⟨j, hj, hij⟩ := hl o i hi
  exact (not_lt_of_ge (hmax hj)) hij

end AhlbergHoffman.A2.EndBoundary
