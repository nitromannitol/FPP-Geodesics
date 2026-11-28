/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.FinalCovAux
public import AhlbergHoffman.Bigeo.Part2.TripleLawAux

/-!
# Covariance of the thinned marks and site independence of their probabilities
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem thinMark_tripleShift {S : PertSetup μ D₀} {P : Measure Config} (hS : IsCanonicalData P μ D₀ S.D)
    (h09 : TripleIdentities S P) (R₀ R : ℕ) (M K : ℝ) (l : ℕ) (Smax : ℝ) (j : ℕ) (m d : ℤ)
    (ω : TripleConfig) :
    tripleShift (S.J.site (d * l)) ω ∈ thinMark S P R₀ R M K l Smax j m ↔
      ω ∈ thinMark S P R₀ R M K l Smax j (m + d) := by
  have hb : ∀ a : ℤ, tripleShift (S.J.site (d * l)) ω ∈ baseMark S P R₀ R M K (a * l) ↔
      ω ∈ baseMark S P R₀ R M K ((a + d) * l) := fun a => by
    rw [baseMark_tripleShift hS h09, show a * (l : ℤ) + d * l = (a + d) * l by ring]
  have hlab : ∀ a : ℤ, S.label P (a * l) R (tripleShift (S.J.site (d * l)) ω) =
      S.label P ((a + d) * l) R ω := fun a => by
    rw [(h09 (d * l) (a * l) 0 R ω).2.2.2.2.2.2, show a * (l : ℤ) + d * l = (a + d) * l by ring]
  unfold thinMark
  simp only [mem_ofPred_eq]
  rw [hb]
  refine and_congr Iff.rfl ⟨fun h m'' hne habs hbm => ?_, fun h m' hne habs hbm => ?_⟩
  · have := h (m'' - d) (fun e => hne (by omega)) (by convert habs using 3; ring)
      ((hb _).2 (by simpa using hbm))
    rw [hlab, hlab] at this
    simpa using this
  · have := h (m' + d) (fun e => hne (by omega)) (by convert habs using 3; ring)
      ((hb _).1 hbm)
    rw [hlab, hlab]
    exact this

theorem thinBinMark_tripleShift {S : PertSetup μ D₀} {P : Measure Config} (hS : IsCanonicalData P μ D₀ S.D)
    (h09 : TripleIdentities S P) (R₀ R : ℕ) (M K : ℝ) (l : ℕ) (Smax : ℝ) (j : ℕ) (m d : ℤ)
    (α β : Plane →L[ℝ] ℝ) (ω : TripleConfig) :
    tripleShift (S.J.site (d * l)) ω ∈ thinMark S P R₀ R M K l Smax j m ∩
        {ω | S.label P (m * l) R ω ∈ S.J.openBin α β} ↔
      ω ∈ thinMark S P R₀ R M K l Smax j (m + d) ∩
        {ω | S.label P ((m + d) * l) R ω ∈ S.J.openBin α β} := by
  rw [mem_inter_iff, mem_inter_iff, thinMark_tripleShift hS h09]
  refine and_congr Iff.rfl ?_
  simp only [mem_ofPred_eq]
  rw [(h09 (d * l) (m * l) 0 R ω).2.2.2.2.2.2, show m * (l : ℤ) + d * l = (m + d) * l by ring]

variable {S : PertSetup μ D₀} {P : Measure Config}

theorem measure_baseMark_eq (hS : IsCanonicalData P μ D₀ S.D) (h09 : TripleIdentities S P)
    [IsProbabilityMeasure P] (Q : Measure TripleConfig) (hQ : IsTripleLaw P S.b₀ Q)
    (R₀ R : ℕ) (M K : ℝ) (k₁ v₁ : ℤ) :
    Q (baseMark S P R₀ R M K (k₁ + v₁)) = Q (baseMark S P R₀ R M K k₁) := by
  have h : tripleShift (S.J.site v₁) ⁻¹' baseMark S P R₀ R M K k₁ = baseMark S P R₀ R M K (k₁ + v₁) := by
    ext ω; exact baseMark_tripleShift hS h09 R₀ R M K k₁ v₁ ω
  rw [← h]
  exact measure_preimage_tripleShift hQ _ _

theorem measure_thinMark_eq (hS : IsCanonicalData P μ D₀ S.D) (h09 : TripleIdentities S P)
    [IsProbabilityMeasure P] (Q : Measure TripleConfig) (hQ : IsTripleLaw P S.b₀ Q)
    (R₀ R : ℕ) (M K : ℝ) (l : ℕ) (Smax : ℝ) (j : ℕ) (m d : ℤ) :
    Q (thinMark S P R₀ R M K l Smax j (m + d)) = Q (thinMark S P R₀ R M K l Smax j m) := by
  have h : tripleShift (S.J.site (d * l)) ⁻¹' thinMark S P R₀ R M K l Smax j m =
      thinMark S P R₀ R M K l Smax j (m + d) := by
    ext ω; exact thinMark_tripleShift hS h09 R₀ R M K l Smax j m d ω
  rw [← h]
  exact measure_preimage_tripleShift hQ _ _

theorem measure_thinBinMark_eq (hS : IsCanonicalData P μ D₀ S.D) (h09 : TripleIdentities S P)
    [IsProbabilityMeasure P] (Q : Measure TripleConfig) (hQ : IsTripleLaw P S.b₀ Q)
    (R₀ R : ℕ) (M K : ℝ) (l : ℕ) (Smax : ℝ) (j : ℕ) (m d : ℤ) (α β : Plane →L[ℝ] ℝ) :
    Q (thinMark S P R₀ R M K l Smax j (m + d) ∩ {ω | S.label P ((m + d) * l) R ω ∈ S.J.openBin α β}) =
      Q (thinMark S P R₀ R M K l Smax j m ∩ {ω | S.label P (m * l) R ω ∈ S.J.openBin α β}) := by
  have h : tripleShift (S.J.site (d * l)) ⁻¹' (thinMark S P R₀ R M K l Smax j m ∩
      {ω | S.label P (m * l) R ω ∈ S.J.openBin α β}) =
      thinMark S P R₀ R M K l Smax j (m + d) ∩ {ω | S.label P ((m + d) * l) R ω ∈ S.J.openBin α β} := by
    ext ω; exact thinBinMark_tripleShift hS h09 R₀ R M K l Smax j m d α β ω
  rw [← h]
  exact measure_preimage_tripleShift hQ _ _

end AhlbergHoffman.Bigeo.Part2
