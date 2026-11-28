/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core.Labels

/-!
# The vertically reflected chart

The statements about lower rays are the statements about upper rays of the chart
seen in the reflected frame `(w₁, w₂) ↦ (w₁, -w₂)`, which preserves `e₁`.

`Chart.flip J hD` is the chart with the flipped frame (`e₂ ↦ -e₂`, the `Frame.flip` of `R418`), arc `-J`
(endpoints `-ρ_r`, `-ρ_l`, which lie in `D₀` when `D₀` is symmetric), and the same constants. Its upper rays
are the lower rays of `J`, its cones are the reflected cones, and its exceptional labels are `E_{-J}`.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Bigeo

open R418

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- `S_{-ρ} = -S_ρ`. -/
theorem mem_contactArc_neg {ρ : Plane →L[ℝ] ℝ} {d : Plane} :
    d ∈ contactArc μ (-ρ) ↔ -d ∈ contactArc μ ρ := by
  simp only [contactArc, mem_ofPred_eq, norm_neg, map_neg_eq_map, map_neg,
    neg_apply]

theorem neg_mem_upperDual_flip {F : Frame} {ρ : Plane →L[ℝ] ℝ} :
    -ρ ∈ upperDual μ F.flip ↔ ρ ∈ upperDual μ F := by
  simp only [upperDual, mem_ofPred_eq, isSupporting_neg_iff, Frame.flip_e₂]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨d, hd, hpos⟩
    refine ⟨-d, mem_contactArc_neg.1 hd, ?_⟩
    rw [inner_neg_right]; rw [inner_neg_left] at hpos; exact hpos
  · rintro ⟨d, hd, hpos⟩
    refine ⟨-d, mem_contactArc_neg.2 (by simpa using hd), ?_⟩
    rw [inner_neg_left, inner_neg_right, neg_neg]; exact hpos

theorem mem_upperDual_flip {F : Frame} {ρ : Plane →L[ℝ] ℝ} :
    ρ ∈ upperDual μ F.flip ↔ -ρ ∈ upperDual μ F := by
  have h := @neg_mem_upperDual_flip μ F (-ρ)
  rwa [neg_neg] at h

/-- **The vertically reflected chart** (`(w₁, w₂) ↦ (w₁, -w₂)`): frame `F.flip`, arc `-J = [-ρ_r, -ρ_ℓ]`, same
constants. -/
noncomputable def Chart.flip (J : Chart μ D₀) (hD : ∀ ρ ∈ D₀, -ρ ∈ D₀) : Chart μ D₀ where
  F := J.F.flip
  ρl := -J.ρr
  ρr := -J.ρl
  c := J.c
  s := J.s
  ρl_mem := hD _ J.ρr_mem
  ρr_mem := hD _ J.ρl_mem
  ρl_upper := neg_mem_upperDual_flip.2 J.ρr_upper
  ρr_upper := neg_mem_upperDual_flip.2 J.ρl_upper
  r_lt := by
    simp only [Frame.flip_e₁, neg_apply, neg_lt_neg_iff]
    exact J.r_lt
  c_pos := J.c_pos
  s_pos := J.s_pos
  sector := by
    intro ρ hρ d hd
    obtain ⟨hup, h1, h2⟩ := hρ
    simp only [Frame.flip_e₁, neg_apply] at h1 h2
    have hJ : -ρ ∈ J.arc := ⟨mem_upperDual_flip.1 hup, by
      simp only [neg_apply]; linarith, by
      simp only [neg_apply]; linarith⟩
    have hd' : -d ∈ contactArc μ (-ρ) := mem_contactArc_neg.2 (by simpa using hd)
    obtain ⟨hc, hs⟩ := J.sector_mem hJ hd'
    simp only [Frame.flip_e₁, Frame.flip_e₂, inner_neg_left, inner_neg_right, abs_neg] at hc hs ⊢
    exact ⟨hc, hs⟩

namespace Chart

variable (J : Chart μ D₀) (hD : ∀ ρ ∈ D₀, -ρ ∈ D₀)

theorem flip_arc : (J.flip hD).arc = J.negArc := by
  ext ρ
  simp only [arc, flip, chartArc, negArc, mem_ofPred_eq, Frame.flip_e₁, neg_apply,
    mem_upperDual_flip]
  constructor
  · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩
  · rintro ⟨h, h1, h2⟩; exact ⟨h, by linarith, by linarith⟩

theorem flip_x1 (w : ℤ × ℤ) : (J.flip hD).x1 w = J.x1 w := rfl

theorem flip_x2 (w : ℤ × ℤ) : (J.flip hD).x2 w = -J.x2 w := rfl

theorem flip_r (ρ : Plane →L[ℝ] ℝ) : (J.flip hD).r ρ = J.r ρ := rfl

end Chart

theorem upperCone_flip (J : Chart μ D₀) (hD : ∀ ρ ∈ D₀, -ρ ∈ D₀) (z : ℤ × ℤ) (H : ℝ) :
    upperCone (J.flip hD) z H = lowerCone J z H := by
  ext w
  simp only [mem_upperCone, mem_lowerCone, Chart.flip, Frame.flip_e₁, Frame.flip_e₂, inner_neg_left]

theorem lowerCone_flip (J : Chart μ D₀) (hD : ∀ ρ ∈ D₀, -ρ ∈ D₀) (z : ℤ × ℤ) (H : ℝ) :
    lowerCone (J.flip hD) z H = upperCone J z H := by
  ext w
  simp only [mem_upperCone, mem_lowerCone, Chart.flip, Frame.flip_e₁, Frame.flip_e₂, inner_neg_left,
    neg_neg]

theorem isUpperRay_flip (J : Chart μ D₀) (hD : ∀ ρ ∈ D₀, -ρ ∈ D₀) (ω : Config) (g : ℕ → ℤ × ℤ) :
    IsUpperRay (J.flip hD) ω g ↔ IsLowerRay J ω g := by
  simp only [IsUpperRay, IsLowerRay, J.flip_arc hD, Chart.negArc, mem_ofPred_eq]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨ρ, hρ, h⟩; exact ⟨-ρ, hρ, by simpa using h⟩
  · rintro ⟨ρ, hρ, h⟩; exact ⟨-ρ, by simpa using hρ, h⟩

theorem isLowerRay_flip (J : Chart μ D₀) (hD : ∀ ρ ∈ D₀, -ρ ∈ D₀) (ω : Config) (g : ℕ → ℤ × ℤ) :
    IsLowerRay (J.flip hD) ω g ↔ IsUpperRay J ω g := by
  simp only [IsUpperRay, IsLowerRay, J.flip_arc hD, Chart.negArc, mem_ofPred_eq]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨ρ, hρ, h⟩; exact ⟨-ρ, hρ, h⟩
  · rintro ⟨ρ, hρ, h⟩; exact ⟨-ρ, by simpa using hρ, by simpa using h⟩

theorem exceptional_flip (J : Chart μ D₀) (hD : ∀ ρ ∈ D₀, -ρ ∈ D₀) (ω : Config) :
    exceptional (J.flip hD) ω = exceptionalNeg J ω := by
  simp only [exceptional, exceptionalNeg, J.flip_arc hD]

theorem confined_flip (J : Chart μ D₀) (hD : ∀ ρ ∈ D₀, -ρ ∈ D₀) (ω : Config) (z : ℤ × ℤ) (H : ℝ) :
    Confined (J.flip hD) ω z H ↔ Confined J ω z H := by
  simp only [Confined, upperCone_flip, lowerCone_flip, isUpperRay_flip, isLowerRay_flip]
  exact and_comm

end AhlbergHoffman.Bigeo
