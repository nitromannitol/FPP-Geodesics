/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots.CrossingShift
public import AhlbergHoffman.Strict.R415.Recipes.Output.PrimarySlots
import Mathlib.Tactic

/-! # Optional path records under a translation

The transition routes are built from optional path records (`forwardSI`, `appendSI`,
`chainSI`, `Option.bind`). Two optional records correspond when both are absent or both are
present with translated walks (`Option.Rel (SIShift z)`), and every construction preserves the
correspondence: forward portions of reindexed translates of a road, concatenation (the endpoint
test holds on one side exactly when it holds on the other), chains, binds and maps.
The slot regions and anchors translate by whole periods, so the bounded primary vertex is
translated whenever the cut vertex is, inside or outside its region (`boundedVertex_reindex`).
-/

@[expose] public noncomputable section

open scoped Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots

open AhlbergHoffman.Strict.R415.Deterministic.Slots AhlbergHoffman.Strict.R415.Recipes.Output

/-- Two path records are translates. -/
def SIShift (z : ℤ × ℤ) (P P' : SIPath) : Prop :=
  WalkShift P.walk P'.walk z

theorem SIShift.start {z : ℤ × ℤ} {P P' : SIPath} (h : SIShift z P P') :
    P.start = P'.start + z := by
  have h0 := h.2 0
  simpa only [SimpleGraph.Walk.getVert_zero] using h0

theorem SIShift.finish {z : ℤ × ℤ} {P P' : SIPath} (h : SIShift z P P') :
    P.finish = P'.finish + z := by
  have h1 := h.2 P.walk.length
  rw [SimpleGraph.Walk.getVert_length, h.1, SimpleGraph.Walk.getVert_length] at h1
  exact h1

/-! ### Options -/

theorem rel_bind {α β γ δ : Type*} {r : α → β → Prop} {s : γ → δ → Prop} {a : Option α}
    {b : Option β} (h : Option.Rel r a b) {f : α → Option γ} {g : β → Option δ}
    (hfg : ∀ x y, r x y → Option.Rel s (f x) (g y)) : Option.Rel s (a.bind f) (b.bind g) := by
  cases h with
  | some hxy => exact hfg _ _ hxy
  | none => exact Option.Rel.none

theorem rel_map {α β γ δ : Type*} {r : α → β → Prop} {s : γ → δ → Prop} {a : Option α}
    {b : Option β} (h : Option.Rel r a b) {f : α → γ} {g : β → δ}
    (hfg : ∀ x y, r x y → s (f x) (g y)) : Option.Rel s (a.map f) (b.map g) := by
  cases h with
  | some hxy => exact Option.Rel.some (hfg _ _ hxy)
  | none => exact Option.Rel.none

theorem rel_isSome {α β : Type*} {r : α → β → Prop} {a : Option α} {b : Option β}
    (h : Option.Rel r a b) : a.isSome ↔ b.isSome := by
  cases h <;> simp

theorem rel_get {α β : Type*} {r : α → β → Prop} {a : Option α} {b : Option β}
    (h : Option.Rel r a b) (ha : a.isSome) (hb : b.isSome) : r (a.get ha) (b.get hb) := by
  cases h with
  | some hxy => exact hxy
  | none => simp at ha

/-! ### Forward portions, concatenations and chains -/

/-- Forward portions of a road and of its reindexed translate correspond. -/
theorem forwardSI_rel (R R' : ParametrizedWalk) (m : ℤ) (z : ℤ × ℤ)
    (hv : ∀ q, R.1.1 (q + m) = R'.1.1 q + z) {a b a₁ b₁ : ℤ} (ha : a₁ = a + m)
    (hb : b₁ = b + m) :
    Option.Rel (SIShift z) (forwardSI R a₁ b₁) (forwardSI R' a b) := by
  unfold forwardSI
  by_cases h : a ≤ b
  · have h₁ : a₁ ≤ b₁ := by omega
    rw [dite_eq_left h₁, dite_eq_left h]
    exact Option.Rel.some (walkShift_slotsForwardPortion R R' m z hv ha hb h₁ h)
  · have h₁ : ¬a₁ ≤ b₁ := by omega
    rw [dite_eq_right h₁, dite_eq_right h]
    exact Option.Rel.none

theorem appendSI_rel {z : ℤ × ℤ} {P P' Q Q' : SIPath} (hP : SIShift z P P')
    (hQ : SIShift z Q Q') : Option.Rel (SIShift z) (appendSI P Q) (appendSI P' Q') := by
  unfold appendSI
  have hiff : P.finish = Q.start ↔ P'.finish = Q'.start := by
    rw [hP.finish, hQ.start]
    exact ⟨add_right_cancel, fun h => by rw [h]⟩
  by_cases h : P'.finish = Q'.start
  · rw [dite_eq_left (hiff.mpr h), dite_eq_left h]
    exact Option.Rel.some (WalkShift.append hP
      ((WalkShift.copy_left _ _).mpr ((WalkShift.copy_right _ _).mpr hQ)))
  · rw [dite_eq_right (mt hiff.mp h), dite_eq_right h]
    exact Option.Rel.none

theorem chainSI_rel {z : ℤ × ℤ} : ∀ {P P' : SIPath} {L L' : List SIPath}, SIShift z P P' →
    List.Forall₂ (SIShift z) L L' → Option.Rel (SIShift z) (chainSI P L) (chainSI P' L')
  | _, _, [], [], hP, .nil => Option.Rel.some hP
  | _, _, _ :: _, _ :: _, hP, .cons hQ hL => by
    simp only [chainSI]
    exact rel_bind (appendSI_rel hP hQ) fun _ _ hxy => chainSI_rel hxy hL

/-! ### Slot regions and bounded vertices -/

/-- Slot regions translate by whole periods. -/
theorem mem_slotVertexRegion_add (frame : Plane ≃L[ℝ] (Fin 2 → ℝ)) (n r : ℝ) (z : ℤ × ℤ)
    (hz : frame ((1 / n) • toPlane z) = Pi.single 0 1) (x : ℤ × ℤ) (j k : ℤ) :
    x + k • z ∈ slotVertexRegion frame n r (j + k) ↔ x ∈ slotVertexRegion frame n r j := by
  have he : frame ((1 / n) • toPlane (x + k • z)) =
      frame ((1 / n) • toPlane x) + (k : ℝ) • Pi.single 0 1 := by
    have h1 : (1 / n) • toPlane (x + k • z) =
        (1 / n) • toPlane x + (k : ℝ) • ((1 / n) • toPlane z) := by
      rw [R418.toPlane_add, R418.toPlane_zsmul, smul_add, smul_comm (1 / n) (k : ℝ)]
    rw [h1, map_add, map_smul frame (k : ℝ), hz]
  have e0 : frame ((1 / n) • toPlane (x + k • z)) 0 - ((j + k : ℤ) : ℝ) =
      frame ((1 / n) • toPlane x) 0 - (j : ℝ) := by
    rw [he]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Int.cast_add]
    ring
  have e1 : frame ((1 / n) • toPlane (x + k • z)) 1 = frame ((1 / n) • toPlane x) 1 := by
    rw [he]
    simp
  unfold slotVertexRegion
  simp only [Set.mem_ofPred_eq]
  rw [e0, e1]

section Slots

open AhlbergHoffman.Strict.R415.Integrator

variable {μ : PlaneNorm} {P : MeasureTheory.Measure Config} [MeasureTheory.IsProbabilityMeasure P]
  {p : ℝ} {S : Schedule μ} (I : Run P p S) (o : Fin 2)

theorem mem_slotRegion_add (x : ℤ × ℤ) (j k : ℤ) :
    x + k • I.periods o ∈ slotRegion I o (j + k) ↔ x ∈ slotRegion I o j :=
  mem_slotVertexRegion_add _ _ _ (Recipes.Primary.improvedPeriod I o) (networkFrame_period I o) x j k

/-- **The bounded slot vertex is translated whenever the vertex is**, inside or outside its
region. -/
theorem boundedVertex_reindex (x x' : ℤ × ℤ) (j k : ℤ) (hx : x = x' + k • I.periods o) :
    (boundedVertex (slotRegion I o (j + k)) (slotAnchor I o (j + k)) x).val =
      (boundedVertex (slotRegion I o j) (slotAnchor I o j) x').val + k • I.periods o := by
  subst hx
  unfold boundedVertex
  by_cases h : x' ∈ slotRegion I o j
  · rw [dite_eq_left ((mem_slotRegion_add I o x' j k).mpr h), dite_eq_left h]
  · rw [dite_eq_right (fun h' => h ((mem_slotRegion_add I o x' j k).mp h')), dite_eq_right h]
    change (j + k) • Recipes.Primary.improvedPeriod I o =
      j • Recipes.Primary.improvedPeriod I o + k • I.periods o
    rw [add_zsmul]
    rfl

end Slots

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots
