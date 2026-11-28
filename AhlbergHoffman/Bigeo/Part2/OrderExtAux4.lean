/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part2.OrderExtAux3

/-!
# The extended order lemma

For a chart `J` and a strictly upper label `ρq` outside the arc `J`, the first-arrival order of rays with labels
`ρp ∈ J` and `ρq` follows from the local horizontal ray order for auxiliary charts in the frame of `J`,
indexed by pairs of base labels.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

local notation "⟪" a ", " b "⟫" => (inner ℝ a b : ℝ)

/-- A chart in the frame `F` with prescribed base endpoints strictly inside the upper half circle. -/
theorem exists_chart (F : R418.Frame) {a b : Plane →L[ℝ] ℝ} (haD : a ∈ D₀) (hbD : b ∈ D₀)
    (hsa : IsSupporting μ a) (hsb : IsSupporting μ b) (hua : ∃ d ∈ contactArc μ a, 0 < ⟪F.e₂, d⟫)
    (hub : ∃ d ∈ contactArc μ b, 0 < ⟪F.e₂, d⟫) (ha : -μ.1 F.e₁ < a F.e₁) (hb : b F.e₁ < μ.1 F.e₁)
    (hab : a F.e₁ < b F.e₁) :
    ∃ J' : Chart μ D₀, J'.F = F ∧ J'.ρl = a ∧ J'.ρr = b := by
  obtain ⟨c, hc, hcb⟩ := exists_lower_bound F ha hb
  have he : ‖F.e₁‖ = 1 := Convex.frame_norm_fst F.orth
  refine ⟨⟨F, a, b, c, c / 4, haD, hbD, ⟨hsa, hua⟩, ⟨hsb, hub⟩, hab, hc, by positivity, ?_⟩, rfl, rfl, rfl⟩
  intro ρ hρ d hd
  obtain ⟨⟨hs, hup⟩, hl, hu⟩ := hρ
  have h1 := hcb ρ hs hup hl hu d hd
  refine ⟨h1, ?_⟩
  have h2 : |⟪F.e₁, d⟫| ≤ 1 := by
    have := abs_real_inner_le_norm F.e₁ d
    rw [he, hd.1] at this; simpa using this
  have h3 : 2 * (c / 4) * |⟪F.e₁, d⟫| ≤ c / 2 := by
    have := abs_nonneg ⟪F.e₁, d⟫
    nlinarith
  linarith

theorem Chart.r_congr {J₁ J₂ : Chart μ D₀} (h : J₁.F = J₂.F) (ρ : Plane →L[ℝ] ℝ) : J₁.r ρ = J₂.r ρ := by
  simp [Chart.r, h]

theorem Chart.arrivesLeft_congr {J₁ J₂ : Chart μ D₀} (h : J₁.F = J₂.F) (p q : ℕ → ℤ × ℤ) (N : ℤ) :
    J₁.ArrivesLeft p q N ↔ J₂.ArrivesLeft p q N := by
  simp only [Chart.ArrivesLeft, Chart.row, Chart.x1, Chart.x2, h]

theorem ae_order_ext_of (P : Measure Config) (hD₀ : IsChartBase μ D₀)
    (h16 : ∀ p : Plane, μ.1 p = 1 → ∃! ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧ ρ p = 1)
    (h29 : ∀ J' : Chart μ D₀, ∀ᵐ ω ∂P, ∀ (x y : ℤ × ℤ), ∀ p ∈ rays ω x, ∀ q ∈ rays ω y, ∀ ρp ∈ J'.arc,
      ∀ ρq ∈ J'.arc, BusemannLinearTo ω p ρp → BusemannLinearTo ω q ρq → J'.r ρp < J'.r ρq →
        DisjointTails p q ∧ ∀ᶠ N in Filter.atTop, J'.ArrivesLeft p q N)
    (J : Chart μ D₀) :
    ∀ᵐ ω ∂P, ∀ (x y : ℤ × ℤ), ∀ p ∈ rays ω x, ∀ q ∈ rays ω y, ∀ ρp ∈ J.arc, ∀ ρq : Plane →L[ℝ] ℝ,
      IsSupporting μ ρq → (∀ d ∈ contactArc μ ρq, 0 < inner ℝ J.F.e₂ d) →
      BusemannLinearTo ω p ρp → BusemannLinearTo ω q ρq →
        (J.r ρp < J.r ρq → DisjointTails p q ∧ ∀ᶠ N in Filter.atTop, J.ArrivesLeft p q N) ∧
        (J.r ρq < J.r ρp → DisjointTails q p ∧ ∀ᶠ N in Filter.atTop, J.ArrivesLeft q p N) := by
  classical
  set F := J.F with hF
  set V : D₀ × D₀ → Prop := fun x =>
    (∃ d ∈ contactArc μ x.1.1, 0 < ⟪F.e₂, d⟫) ∧ (∃ d ∈ contactArc μ x.2.1, 0 < ⟪F.e₂, d⟫) ∧
      -μ.1 F.e₁ < x.1.1 F.e₁ ∧ x.2.1 F.e₁ < μ.1 F.e₁ ∧ x.1.1 F.e₁ < x.2.1 F.e₁ with hV
  have hch : ∀ x : {x : D₀ × D₀ // V x}, ∃ J' : Chart μ D₀, J'.F = F ∧ J'.ρl = x.1.1.1 ∧ J'.ρr = x.1.2.1 := by
    intro x
    obtain ⟨h1, h2, h3, h4, h5⟩ := x.2
    exact exists_chart F x.1.1.2 x.1.2.2 (hD₀.2.1 _ x.1.1.2) (hD₀.2.1 _ x.1.2.2) h1 h2 h3 h4 h5
  choose Ch hChF hChl hChr using hch
  have : Countable D₀ := hD₀.1.to_subtype
  have hall : ∀ᵐ ω ∂P, ∀ x : {x : D₀ × D₀ // V x}, ∀ (x' y : ℤ × ℤ), ∀ p ∈ rays ω x', ∀ q ∈ rays ω y,
      ∀ ρp ∈ (Ch x).arc, ∀ ρq ∈ (Ch x).arc, BusemannLinearTo ω p ρp → BusemannLinearTo ω q ρq →
        (Ch x).r ρp < (Ch x).r ρq → DisjointTails p q ∧ ∀ᶠ N in Filter.atTop, (Ch x).ArrivesLeft p q N :=
    ae_all_iff.2 fun x => h29 (Ch x)
  filter_upwards [hall] with ω hω
  intro x y p hp q hq ρp hρp ρq hρq hqup hBp hBq
  have hm0 := apply_nonneg μ.1 F.e₁
  -- both labels are strictly upper
  have hpall : ∀ d ∈ contactArc μ ρp, 0 < ⟪F.e₂, d⟫ := fun d hd =>
    lt_of_lt_of_le J.c_pos (J.sector ρp hρp d hd).1
  have hpI := mem_Ioo_of_all_up (F := F) (J.isSupporting_of_mem_arc hρp) hpall
  have hqI := mem_Ioo_of_all_up (F := F) hρq hqup
  have hpup : ∃ d ∈ contactArc μ ρp, 0 < ⟪F.e₂, d⟫ := hρp.1.2
  have hqup' : ∃ d ∈ contactArc μ ρq, 0 < ⟪F.e₂, d⟫ := by
    obtain ⟨d, hd⟩ := Convex.IsSupporting.contactArc_nonempty hρq
    exact ⟨d, hd, hqup d hd⟩
  set lo := min (ρp F.e₁) (ρq F.e₁) with hlo
  set hi := max (ρp F.e₁) (ρq F.e₁) with hhi
  have hlo1 : -μ.1 F.e₁ < lo := lt_min hpI.1 hqI.1
  have hhi1 : hi < μ.1 F.e₁ := max_lt hpI.2 hqI.2
  have hlohi : lo ≤ hi := (min_le_left _ _).trans (le_max_left _ _)
  obtain ⟨a, haD, hau, ha1, ha2⟩ := exists_base_upper h16 hD₀ F (t₀ := -μ.1 F.e₁) (t₁ := lo) le_rfl hlo1
    (by linarith)
  obtain ⟨b, hbD, hbu, hb1, hb2⟩ := exists_base_upper h16 hD₀ F (t₀ := hi) (t₁ := μ.1 F.e₁)
    (by linarith) hhi1 le_rfl
  have hVab : V (⟨a, haD⟩, ⟨b, hbD⟩) := ⟨hau, hbu, ha1, hb2, by linarith⟩
  set C := Ch ⟨(⟨a, haD⟩, ⟨b, hbD⟩), hVab⟩ with hC
  have hCF : C.F = F := hChF _
  have hCarc : C.arc = chartArc μ F a b := by
    rw [Chart.arc_def, hCF]
    have h1 : C.ρl = a := hChl _
    have h2 : C.ρr = b := hChr _
    rw [h1, h2]
  have hrC : ∀ ρ, C.r ρ = J.r ρ := fun ρ => Chart.r_congr (by rw [hCF]) ρ
  have hAL : ∀ p q N, C.ArrivesLeft p q N ↔ J.ArrivesLeft p q N := fun p q N =>
    Chart.arrivesLeft_congr (by rw [hCF]) p q N
  have hpC : ρp ∈ C.arc := by
    rw [hCarc]
    exact ⟨hρp.1, by have := min_le_left (ρp F.e₁) (ρq F.e₁); linarith,
      by have := le_max_left (ρp F.e₁) (ρq F.e₁); linarith⟩
  have hqC : ρq ∈ C.arc := by
    rw [hCarc]
    exact ⟨⟨hρq, hqup'⟩, by have := min_le_right (ρp F.e₁) (ρq F.e₁); linarith,
      by have := le_max_right (ρp F.e₁) (ρq F.e₁); linarith⟩
  have hω' := hω ⟨_, hVab⟩
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · obtain ⟨h1, h2⟩ := hω' x y p hp q hq ρp hpC ρq hqC hBp hBq (by rw [hrC, hrC]; exact hlt)
    exact ⟨h1, h2.mono fun N hN => (hAL _ _ _).1 hN⟩
  · obtain ⟨h1, h2⟩ := hω' y x q hq p hp ρq hqC ρp hpC hBq hBp (by rw [hrC, hrC]; exact hlt)
    exact ⟨h1, h2.mono fun N hN => (hAL _ _ _).1 hN⟩

end AhlbergHoffman.Bigeo.Part2
