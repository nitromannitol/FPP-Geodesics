/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpSel.Interface
public import AhlbergHoffman.A2.PartF.Route.JumpFlux.IntegrableBound

/-!
# Isolation of large jumps

Finite jump sums give finiteness and the cardinality bound. Chart
injectivity isolates each large jump in a rational bin. The four
inputs from the rest of the proof remain explicit hypotheses of the probabilistic conclusion.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace JumpSelAux

private theorem finite_large_values {α : Type*} {s : Set α} {f : α → ℝ} {c κ : ℝ}
    (hκ : 0 < κ) (h : ∀ F : Finset α, (↑F : Set α) ⊆ s → ∑ x ∈ F, f x ≤ c) :
    {x | x ∈ s ∧ κ < f x}.Finite ∧
      ({x | x ∈ s ∧ κ < f x}.ncard : ℝ) * κ ≤ c := by
  classical
  let t := {x | x ∈ s ∧ κ < f x}
  have bound : ∀ F : Finset α, (↑F : Set α) ⊆ t → (F.card : ℝ) * κ ≤ c := by
    intro F hF
    calc
      (F.card : ℝ) * κ = ∑ x ∈ F, κ := by simp
      _ ≤ ∑ x ∈ F, f x := Finset.sum_le_sum (fun x hx => (hF hx).2.le)
      _ ≤ c := h F (fun x hx => (hF hx).1)
  have ht : t.Finite := by
    by_contra hn
    obtain ⟨n, hn'⟩ := exists_nat_gt (c / κ)
    obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq hn n
    have hb := bound F hF
    rw [hcard] at hb
    have := (div_lt_iff₀ hκ).1 hn'
    linarith
  refine ⟨ht, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ ht]
  exact bound ht.toFinset (by simp)

private theorem rational_bin_of_finite {α : Type*} {s : Set α} (hs : s.Finite)
    {r : α → ℝ} (hinj : Set.InjOn r s) {ρ : α} (hρ : ρ ∈ s)
    {l u : ℝ} (hl : l < r ρ) (hu : r ρ < u) :
    ∃ a b : ℚ, l ≤ (a : ℝ) ∧ (a : ℝ) < r ρ ∧ r ρ < (b : ℝ) ∧ (b : ℝ) ≤ u ∧
      ∀ σ ∈ s, (a : ℝ) < r σ → r σ < (b : ℝ) → σ = ρ := by
  classical
  let L := insert l ((hs.toFinset.filter (fun σ => r σ < r ρ)).image r)
  let U := insert u ((hs.toFinset.filter (fun σ => r ρ < r σ)).image r)
  have hL : L.Nonempty := Finset.insert_nonempty _ _
  have hU : U.Nonempty := Finset.insert_nonempty _ _
  have hLl : L.sup' hL id < r ρ := by
    rw [Finset.sup'_lt_iff]
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hl
    · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hx
      exact (Finset.mem_filter.1 hσ).2
  have hUu : r ρ < U.inf' hU id := by
    rw [Finset.lt_inf'_iff]
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hu
    · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hx
      exact (Finset.mem_filter.1 hσ).2
  obtain ⟨a, ha, haρ⟩ := exists_rat_btwn hLl
  obtain ⟨b, hρb, hb⟩ := exists_rat_btwn hUu
  refine ⟨a, b, ?_, haρ, hρb, ?_, ?_⟩
  · exact (Finset.le_sup' id (Finset.mem_insert_self _ _)).trans ha.le
  · exact hb.le.trans (Finset.inf'_le id (Finset.mem_insert_self _ _))
  · intro σ hσ haσ hσb
    apply hinj hσ hρ
    rcases lt_trichotomy (r σ) (r ρ) with hlt | heq | hgt
    · have hm : r σ ∈ L := Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨σ, Finset.mem_filter.2 ⟨hs.mem_toFinset.2 hσ, hlt⟩, rfl⟩)
      have := Finset.le_sup' id hm
      dsimp at this
      linarith
    · exact heq
    · have hm : r σ ∈ U := Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨σ, Finset.mem_filter.2 ⟨hs.mem_toFinset.2 hσ, hgt⟩, rfl⟩)
      have := Finset.inf'_le id hm
      dsimp at this
      linarith

/-- FJ2–FJ3, conditional on variation, oscillation, domination, and chart order. -/
theorem jumpIsolation (hF531 : Stmt.F531) (hF532 : Stmt.F532)
    (hF219 : Stmt.F219) (hF230 : Stmt.F230) : JumpIsolation := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  have hArc := hJ.isChartArc
  have hinj := OneSidedLimitsAux.chart_r_injOn_for_limits hF230 hArc
  have hρl : J.ρl ∈ Q ∩ J.arc μ := ⟨hJ.1, hJ.2.2.2.1, Or.inl rfl⟩
  have hlt : Chart.r J.ρl < Chart.r J.ρr :=
    (ChartAux.isRationalBin_endpoints hF230 hArc).2.2.2.2
  have hl : ∀ ρ ∈ J.int μ, Chart.r J.ρl < Chart.r ρ := fun ρ hρ =>
    ChartAux.r_left_lt_of_mem_int hF230 hArc.2.2.2.1 hArc.2.2.2.2.2 hρ
  have hr : ∀ ρ ∈ J.int μ, Chart.r ρ < Chart.r J.ρr := fun ρ hρ =>
    ChartAux.r_lt_right_of_mem_int hF230 hArc.2.2.2.2.1 hArc.2.2.2.2.2 hρ
  filter_upwards [hF219 P hP hμ hQ hC hJ hO, hF531 P hP hμ hQ hC hJ,
    hF532 P hP hμ hQ hC hJ hO] with ω h219 h531 h532
  intro a b κ hκ
  have hdom : ∀ ρ ∈ slopeSet P ∩ J.int μ,
      |O.Bp ρ ω a b| ≤ (passageTime ω a b : ℝ) ∧
      |O.Bm ρ ω a b| ≤ (passageTime ω a b : ℝ) := fun ρ hρ =>
    ⟨(h219 ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (by simp)).2.1 a b,
      (h219 ρ hρ (O.Gm ρ ω, O.Bm ρ ω) (by simp)).2.1 a b⟩
  have hb := finite_large_values hκ (fun F hF =>
    JumpFluxAux.sum_jumps_le (P := P) (μ := μ) (Q := Q) (C := C) (J := J) (O := O)
      a b ω hinj hlt hl hr hρl hdom (h531 a b) (h532 a b) F (fun ρ hρ => hF hρ))
  refine ⟨hb.1, hb.2, ?_⟩
  intro ρ hρ hjump
  obtain ⟨r₁, r₂, h1, h2, h3, h4, h5⟩ := rational_bin_of_finite hb.1
    (fun σ hσ τ hτ heq => hinj (J.int_subset_arc μ hσ.1.2)
      (J.int_subset_arc μ hτ.1.2) heq) ⟨hρ, hjump⟩ (hl ρ hρ.2) (hr ρ hρ.2)
  exact ⟨r₁, r₂, h1, h2, h3, h4, fun σ hσ hleft hright hj => h5 σ ⟨hσ, hj⟩ hleft hright⟩

end JumpSelAux

end AhlbergHoffman.A2.PartF
