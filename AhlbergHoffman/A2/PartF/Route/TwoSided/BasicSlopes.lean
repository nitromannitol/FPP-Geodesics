/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.TwoSided
public import AhlbergHoffman.A2.PartB.GapSetAux.Reflection
public import AhlbergHoffman.A2.PartC.Barrier.Angles
public import AhlbergHoffman.A2.Statements.Main.ShapeTheorem
public import AhlbergHoffman.A2.PartA.Obligations.TheoremA

/-!
# The reflection of slopes, arcs and bins

Proof of `reflect_slope_correspondence`. With `H u = (-u₁, u₂)`
(`planeH`, the composite `planeRefl ∘ planeRot ∘ planeRot`) and `Hs ρ = ρ ∘ H`, the slope map `Hs`
is an involution commuting with `-`, with `r (Hs ρ) = -r ρ`; it preserves supporting functionals
(`μ ∘ H = μ`), the net `Q` and the slope set `D`, and reverses the counterclockwise order, since the
normal of `Hs ρ` is `-conj` of that of `ρ`. The arc, interior and bin clauses follow by rewriting.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal ComplexConjugate

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace TwoSidedAux

/-- The horizontal reflection `u ↦ (-u₁, u₂)` of the plane, as `σ ∘ Rot ∘ Rot`. -/
noncomputable def planeH (u : Plane) : Plane := planeRefl (planeRot (planeRot u))

theorem planeH_apply_zero (u : Plane) : planeH u 0 = -u 0 := by
  simp [planeH, planeRefl, planeRot]

theorem planeH_apply_one (u : Plane) : planeH u 1 = u 1 := by
  simp [planeH, planeRefl, planeRot]

theorem planeH_planeH (u : Plane) : planeH (planeH u) = u := by
  ext i
  fin_cases i
  · simp [planeH_apply_zero]
  · simp [planeH_apply_one]

theorem planeH_toPlane_one_zero : planeH (toPlane (1, 0)) = -toPlane (1, 0) := by
  ext i
  fin_cases i <;> simp [planeH_apply_zero, planeH_apply_one, toPlane]

theorem planeH_toPlane_zero_one : planeH (toPlane (0, 1)) = toPlane (0, 1) := by
  ext i
  fin_cases i <;> simp [planeH_apply_zero, planeH_apply_one, toPlane]

theorem seminorm_planeH {μ : PlaneNorm} (hsym : ∀ x, μ.1 (planeRot x) = μ.1 x ∧
    μ.1 (planeRefl x) = μ.1 x) (u : Plane) : μ.1 (planeH u) = μ.1 u := by
  rw [planeH, (hsym _).2, (hsym _).1, (hsym _).1]

section Slopes

variable {Hs : Slope → Slope} (hHs : ∀ ρ u, Hs ρ u = ρ (planeH u))
include hHs

theorem Hs_Hs (ρ : Slope) : Hs (Hs ρ) = ρ :=
  ContinuousLinearMap.ext fun u => by rw [hHs, hHs, planeH_planeH]

theorem Hs_neg (ρ : Slope) : Hs (-ρ) = -Hs ρ :=
  ContinuousLinearMap.ext fun u => by simp [hHs]

theorem r_Hs (ρ : Slope) : Chart.r (Hs ρ) = -Chart.r ρ := by
  rw [Chart.r, Chart.r, hHs, planeH_toPlane_one_zero, map_neg]

theorem isSupporting_Hs {μ : PlaneNorm} (hsym : ∀ x, μ.1 (planeRot x) = μ.1 x ∧
    μ.1 (planeRefl x) = μ.1 x) {ρ : Slope} (h : IsSupporting μ ρ) : IsSupporting μ (Hs ρ) := by
  obtain ⟨p, hp1, hp2, hp3⟩ := h
  refine ⟨planeH p, by rw [seminorm_planeH hsym, hp1], by rw [hHs, planeH_planeH, hp2],
    fun q hq => ?_⟩
  rw [hHs]
  exact hp3 _ (by rw [seminorm_planeH hsym]; exact hq)

theorem isSupporting_Hs_iff {μ : PlaneNorm} (hsym : ∀ x, μ.1 (planeRot x) = μ.1 x ∧
    μ.1 (planeRefl x) = μ.1 x) (ρ : Slope) : IsSupporting μ (Hs ρ) ↔ IsSupporting μ ρ := by
  refine ⟨fun h => ?_, isSupporting_Hs hHs hsym⟩
  simpa only [Hs_Hs hHs] using isSupporting_Hs hHs hsym h

/-- The normal of `Hs ρ` is `-conj` of the normal of `ρ`. -/
theorem slopeNormal_Hs (ρ : Slope) :
    PartA.slopeNormal (Hs ρ) = -conj (PartA.slopeNormal ρ) := by
  apply Complex.ext
  · simp only [PartA.slopeNormal, Complex.neg_re, Complex.conj_re]
    rw [hHs, planeH_toPlane_one_zero, map_neg]
  · simp only [PartA.slopeNormal, Complex.neg_im, Complex.conj_im, neg_neg]
    rw [hHs, planeH_toPlane_zero_one]

end Slopes

theorem argCCW_neg_conj_iff {a b c : ℂ} :
    ArgCCW (-conj a) (-conj b) (-conj c) ↔ ArgCCW c b a := by
  by_cases h : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0
  · obtain ⟨ha, hb, hc⟩ := h
    have e : ∀ z : ℂ, -conj z = (-1) * conj z := fun z => by ring
    rw [e, e, e, PartC.Barrier.argCCW_mul_left_iff (by norm_num) (by simpa using ha)
      (by simpa using hb) (by simpa using hc), PartB.GapSetAux.argCCW_conj_flip_iff]
    exact ⟨fun h => h.rotate, fun h => h.rotate.rotate⟩
  · have hl : ¬ ArgCCW (-conj a) (-conj b) (-conj c) := fun hh => by
      obtain ⟨h1, h2, h3, -⟩ := hh
      exact h ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    have hr : ¬ ArgCCW c b a := fun hh => by
      obtain ⟨h1, h2, h3, -⟩ := hh
      exact h ⟨h3, h2, h1⟩
    exact ⟨fun hh => absurd hh hl, fun hh => absurd hh hr⟩

theorem slopeCCW_Hs_iff {Hs : Slope → Slope} (hHs : ∀ ρ u, Hs ρ u = ρ (planeH u)) (a b c : Slope) :
    SlopeCCW (Hs a) (Hs b) (Hs c) ↔ SlopeCCW c b a := by
  change ArgCCW (PartA.slopeNormal (Hs a)) (PartA.slopeNormal (Hs b)) (PartA.slopeNormal (Hs c)) ↔
    ArgCCW (PartA.slopeNormal c) (PartA.slopeNormal b) (PartA.slopeNormal a)
  rw [slopeNormal_Hs hHs, slopeNormal_Hs hHs, slopeNormal_Hs hHs]
  exact argCCW_neg_conj_iff

theorem Hs_mem_net {Hs : Slope → Slope} (hHs : ∀ ρ u, Hs ρ u = ρ (planeH u)) {D Q : Set Slope}
    (hQ : IsSlopeNet D Q) {q : Slope} (hq : q ∈ Q) : Hs q ∈ Q := by
  obtain ⟨q₁, hq₁, e₁⟩ := (hQ.2.2.2.2 q hq).2
  obtain ⟨q₂, hq₂, e₂⟩ := (hQ.2.2.2.2 q₁ hq₁).1
  obtain ⟨q₃, hq₃, e₃⟩ := (hQ.2.2.2.2 q₂ hq₂).1
  have : Hs q = q₃ := ContinuousLinearMap.ext fun u => by
    rw [hHs, e₃, e₂, e₁]
    rfl
  rw [this]
  exact hq₃

theorem Hs_mem_slopeSet {Hs : Slope → Slope} (hHs : ∀ ρ u, Hs ρ u = ρ (planeH u))
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) {ρ : Slope}
    (hρ : ρ ∈ slopeSet P) : Hs ρ ∈ slopeSet P := by
  obtain ⟨r₁, hr₁, e₁⟩ := PartA.exists_mem_slopeSet_planeRefl P hP hρ
  obtain ⟨r₂, hr₂, e₂⟩ := PartA.exists_mem_slopeSet_planeRot P hP hr₁
  obtain ⟨r₃, hr₃, e₃⟩ := PartA.exists_mem_slopeSet_planeRot P hP hr₂
  have : Hs ρ = r₃ := ContinuousLinearMap.ext fun u => by
    rw [hHs, e₃, e₂, e₁]
    rfl
  rw [this]
  exact hr₃

end TwoSidedAux

open TwoSidedAux in
/-- **The reflection of slopes, arcs and bins.** -/
theorem Route.F459 : Stmt.F459 := by
  intro P _ hP μ hμ Q hQ J Hs hHs J' hJ'l hJ'r
  have hsym := isShapeNorm_symmetric P hP.symmetric hμ
  have hHs' : ∀ ρ u, Hs ρ u = ρ (planeH u) := hHs
  have hSupp := isSupporting_Hs_iff hHs' hsym
  have hCCW := slopeCCW_Hs_iff hHs'
  have hHH := Hs_Hs hHs'
  have hr := r_Hs hHs'
  have harc : ∀ ρ, ρ ∈ J'.arc μ ↔ Hs ρ ∈ J.arc μ := fun ρ => by
    simp only [Chart.arc, mem_ofPred_eq]
    rw [hSupp, hJ'l, hJ'r]
    have e1 : Hs ρ = J.ρl ↔ ρ = Hs J.ρl := by
      constructor
      · intro h
        rw [← h, hHH]
      · intro h
        rw [h, hHH]
    have e2 : Hs ρ = J.ρr ↔ ρ = Hs J.ρr := by
      constructor
      · intro h
        rw [← h, hHH]
      · intro h
        rw [h, hHH]
    have e3 : SlopeCCW J.ρr (Hs ρ) J.ρl ↔ SlopeCCW (Hs J.ρl) ρ (Hs J.ρr) := by
      have h := hCCW (Hs J.ρr) ρ (Hs J.ρl)
      rw [hHH, hHH] at h
      exact h
    rw [e1, e2, e3]
    tauto
  have hint : ∀ ρ, ρ ∈ J'.int μ ↔ Hs ρ ∈ J.int μ := fun ρ => by
    simp only [Chart.int, mem_ofPred_eq]
    rw [hSupp, hJ'l, hJ'r]
    have e3 : SlopeCCW J.ρr (Hs ρ) J.ρl ↔ SlopeCCW (Hs J.ρl) ρ (Hs J.ρr) := by
      have h := hCCW (Hs J.ρr) ρ (Hs J.ρl)
      rw [hHH, hHH] at h
      exact h
    rw [e3]
  refine ⟨hHH, Hs_neg hHs', hr, hSupp, ?_, fun q hq => Hs_mem_net hHs' hQ hq,
    fun ρ hρ => Hs_mem_slopeSet hHs' P hP hρ, harc, hint, ?_⟩
  · intro a b c
    exact hCCW a b c
  · intro α β ρ
    simp only [Chart.openBin, mem_ofPred_eq]
    rw [harc, hr, hr, hr]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linarith, by linarith⟩

end AhlbergHoffman.A2.PartF
