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
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.PositiveAreaAux
public import AhlbergHoffman.A2.Faces.Obligations.Area.PositiveCone
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.OppositeArmCone
public import AhlbergHoffman.A2.Faces.Obligations.Order.CcwLabeling
public import AhlbergHoffman.A2.Faces.Obligations.Cone.BusemannPositive
public import AhlbergHoffman.A2.EndBoundary.Obligations.Count.ArmCovariance
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceArea
public import AhlbergHoffman.Bigeo.Core.Paths
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics

/-!
# Three ends of a group give positive area
Part II, Section 5.1; Part IV, Section 4 (three distinct selected ends of one group; exterior end E = opposite arm of the selected line supplying one of them), Part IV, Section 5.2 (positive area contradicts zero area).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.EndBoundary

/-- **Three ends of a group give positive area** (Part II, Section 5.1; Part IV, Sections 4 and 5.2, with the
exterior end the opposite arm of the line supplying one of the three ends). On a metric configuration, let `G` select a family of represented ends with
Busemann functions, `i₁, i₂, i₃` three members of `G` with pairwise distinct ends, and `q` a bigeodesic one of whose arms
has the same end as `i₁` (the selected line supplying one of the three). Let `C` be a closed convex cone containing the
accumulation directions of the three ends in its interior, and let the Busemann function of each member of `G` be
asymptotically linear to a form that is positive on `C` away from `0`. Then some unit face has positive face supremum for
the sub-collection `G`. -/
theorem exists_faceSup_pos_of_arms_in_cone (ω : Config) (hω : IsMetricConfig ω) {ι : Type*}
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ) (G : ι → Prop)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (i₁ i₂ i₃ : ι) (h₁ : G i₁) (h₂ : G i₂) (h₃ : G i₃)
    (h12 : ¬ Coalesce (H i₁ 0) (H i₂ 0)) (h13 : ¬ Coalesce (H i₁ 0) (H i₃ 0))
    (h23 : ¬ Coalesce (H i₂ 0) (H i₃ 0))
    (q : ℤ → ℤ × ℤ) (hinj : Function.Injective q) (hbi : IsBigeodesic ω q) (σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1) (hsup : Coalesce (H i₁ 0) (fun k : ℕ => q (σ * k)))
    (C : Set Plane) (hCc : IsClosed C) (hCv : Convex ℝ C) (hCk : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C)
    (ρ : ι → Plane →L[ℝ] ℝ) (hlin : ∀ i, G i → BusemannLinearTo ω (H i 0) (ρ i))
    (hρ : ∀ i, G i → ∀ x ∈ C, x ≠ 0 → 0 < ρ i x) (hdir : ∀ i, G i → dir (H i 0) ⊆ interior C) :
    ∃ c : ℤ × ℤ, 0 < faceSup ω (fun i : {i : ι // G i} => H i.1) (fun i => B i.1) (unitFace c) := by
  -- the exterior end: the opposite arm of the line supplying `i₁`, outside the cone
  have key : ∀ q' : ℤ → ℤ × ℤ, Function.Injective q' → IsBigeodesic ω q' →
      Coalesce (H i₁ 0) (fun k : ℕ => q' (k : ℤ)) →
      ∃ E : ℕ → ℤ × ℤ, E ∈ rays ω (E 0) ∧ ∀ v ∈ dir E, v ∉ C := by
    intro q' hq'inj hq'bi hco
    have hlinA : BusemannLinearTo ω (fun k : ℕ => q' (k : ℤ)) (ρ i₁) :=
      ((arm_properties_latticeShift ω 0).2.2.2 _ _ _ hco).1 (hlin i₁ h₁)
    refine ⟨fun k : ℕ => q' (-(k : ℤ)), ?_,
      dir_oppositeArm_disjoint_cone ω hω q' hq'inj hq'bi (ρ i₁) hlinA C hCk (hρ i₁ h₁)⟩
    have h0 : (fun k : ℕ => q' (-(k : ℤ))) 0 = q' 0 := by simp
    rw [h0]
    exact Bigeo.lowerArm_mem_rays hq'bi
  obtain ⟨hqinj, hqbi⟩ := positiveArea_reparam hinj hbi hσ
  obtain ⟨E, hE, hEC⟩ := key _ hqinj hqbi hsup
  obtain ⟨v, hv⟩ := (PartA.dir_nonempty_isCompact_isConnected hω hE).1
  have hEout : ∃ v ∈ dir E, v ∉ C := ⟨v, hv, hEC v hv⟩
  -- the exterior end is not an end of the group
  have hEg : ∀ i, G i → ¬ Coalesce E (H i 0) := by
    intro i hi hc
    have hd : dir E = dir (H i 0) := (arm_properties_latticeShift ω 0).2.2.1 _ _ hc
    exact hEC v hv (interior_subset (hdir i hi (hd ▸ hv)))
  -- the three ends of the group
  let idx : Fin 3 → ι := ![i₁, i₂, i₃]
  have hidx : ∀ j, G (idx j) := by
    intro j
    fin_cases j
    · exact h₁
    · exact h₂
    · exact h₃
  have hgg : ∀ j k : Fin 3, j ≠ k → ¬ Coalesce (H (idx j) 0) (H (idx k) 0) := by
    intro j k hjk
    fin_cases j <;> fin_cases k <;>
      first
        | exact absurd rfl hjk
        | exact h12
        | exact h13
        | exact h23
        | exact fun h => h12 (positiveArea_coalesce_symm h)
        | exact fun h => h13 (positiveArea_coalesce_symm h)
        | exact fun h => h23 (positiveArea_coalesce_symm h)
  have hroot : ∀ j, H (idx j) 0 ∈ rays ω (H (idx j) 0 0) := by
    intro j
    rw [(hH (idx j)).apply_zero 0]
    exact (hH (idx j)).mem_rays 0
  -- the circular order `a, b, c, E`
  obtain ⟨π, hπ1, hπ2⟩ := Faces.exists_ccw_labeling_with_exterior ω hω E
    (fun j => H (idx j) 0) hE hroot hgg (fun j => hEg _ (hidx j))
  have hne : ∀ j k : Fin 3, j ≠ k → π j ≠ π k := fun j k hjk h => hjk (π.injective h)
  have hab := hgg _ _ (hne 0 1 (by decide))
  have hac := hgg _ _ (hne 0 2 (by decide))
  have hbc := hgg _ _ (hne 1 2 (by decide))
  have ha := hidx (π 0)
  have hb := hidx (π 1)
  have hc := hidx (π 2)
  -- `eq:cone-positive` for the third end
  have hcpos : ∀ (w : ℤ × ℤ) (p : Plane), ∃ R : ℝ, ∀ z : ℤ × ℤ, R ≤ ‖toPlane z‖ →
      toPlane z - p ∈ C → 0 < B (idx (π 2)) w z := fun w p =>
    Faces.busemann_pos_of_mem_translatedCone ω (H (idx (π 2)) 0) (B (idx (π 2)))
      (hB _) (ρ (idx (π 2)))
      (positiveArea_tendsto_of_busemannLinearTo (hB _) (hlin _ hc)) C hCc hCk (hρ _ hc) w p
  -- a face of positive area
  obtain ⟨c₀, hc₀⟩ := Faces.exists_faceArea_pos_of_cone ω hω (H (idx (π 0))) (H (idx (π 1)))
    (H (idx (π 2))) (B (idx (π 0))) (B (idx (π 1))) (B (idx (π 2))) (hH _) (hH _) (hH _)
    (hB _) (hB _) (hB _) E hE hπ1 hπ2 C hCc hCv hCk (ρ (idx (π 0))) (hρ _ ha) (hdir _ ha)
    (hdir _ hb) hcpos hEout
  refine ⟨c₀, ?_⟩
  rw [Faces.faceArea_eq_listSum ω hω (H (idx (π 0))) (H (idx (π 1))) (H (idx (π 2)))
    (B (idx (π 0))) (B (idx (π 1))) (B (idx (π 2))) (hH _) (hH _) (hH _) (hB _) (hB _) (hB _)
    hπ1 c₀] at hc₀
  have hl : IsCCWEndList (([⟨idx (π 0), ha⟩, ⟨idx (π 1), hb⟩, ⟨idx (π 2), hc⟩] :
      List {i : ι // G i}).map fun i => H i.1 0) :=
    positiveArea_isCCWEndList_triple hab hac hbc hπ1
  exact lt_of_lt_of_le hc₀ (le_faceSup ω (fun i : {i : ι // G i} => H i.1) (fun i => B i.1)
    (unitFace c₀) _ hl)

end AhlbergHoffman.A2.EndBoundary
