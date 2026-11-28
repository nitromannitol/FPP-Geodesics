/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.Basic
public import AhlbergHoffman.A2.PartA.CompareAuxCone
public import AhlbergHoffman.A2.PartA.Obligations.Families
public import AhlbergHoffman.R418.Allrays.Setup

/-!
# Finiteness of the cone height

The two linear functions whose minimum is
the signed vertical displacement minus the horizontal defect tend to infinity.
Consequently the defect is bounded above along each canonical boundary ray.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace ConeConfinementAux

theorem contact_cone {μ : PlaneNorm} {J : Chart} (h : J.C1 μ)
    {r : Slope} (hr : r ∈ J.arc μ) {d : Plane} (hd : d ∈ contactArc μ r) :
    2 * sJ * |d 0| < d 1 := by
  obtain ⟨c, -, w, -, hc, hw⟩ := h
  exact hw d hd.1 (hc r hr d hd)

theorem bddAbove_ray_defect {S : Set Plane} (hS : IsCompact S) (hne : S.Nonempty)
    {g : Ray} (hg : R418.IsDirectedIn S g) (a : ℝ)
    (hpos : ∀ u ∈ S, sJ * |u 0| < a * u 1) (z : Vertex) :
    BddAbove (range fun k => sJ * |((g k).1 : ℝ) - z.1| - a * (((g k).2 : ℝ) - z.2)) := by
  have hs : 0 ≤ sJ := by norm_num [sJ]
  have ht (b : ℝ) (hb : b = sJ ∨ b = -sJ) :
      Tendsto (fun k => -(b * ((g k).1 : ℝ) + a * ((g k).2 : ℝ))) atTop atBot := by
    have hp (u : Plane) (hu : u ∈ S) : 0 < R418.linearOfPair b a u := by
      rw [R418.linearOfPair_apply]
      have h := hpos u hu
      have h₁ := neg_abs_le (u 0)
      have h₂ := le_abs_self (u 0)
      rcases hb with rfl | rfl <;> nlinarith
    have ht := PartA.tendsto_linear_atTop_of_directed hS hne hg
      (R418.linearOfPair b a) hp
    simpa only [Function.comp_def, R418.linearOfPair_toPlane] using (tendsto_neg_atTop_atBot.comp ht)
  obtain ⟨B₁, hB₁⟩ := bddAbove_range_of_tendsto_atTop_atBot (ht sJ (Or.inl rfl))
  obtain ⟨B₂, hB₂⟩ := bddAbove_range_of_tendsto_atTop_atBot (ht (-sJ) (Or.inr rfl))
  refine ⟨max B₁ B₂ + sJ * |(z.1 : ℝ)| + a * z.2, ?_⟩
  rintro v ⟨k, rfl⟩
  have h₁ := (hB₁ (mem_range_self k)).trans (le_max_left B₁ B₂)
  have h₂ := (hB₂ (mem_range_self k)).trans (le_max_right B₁ B₂)
  have hab := abs_sub ((g k).1 : ℝ) (z.1 : ℝ)
  have hmul := mul_le_mul_of_nonneg_left hab hs
  rcases le_total 0 ((g k).1 : ℝ) with h | h
  · rw [abs_of_nonneg h] at hmul
    nlinarith
  · rw [abs_of_nonpos h] at hmul
    nlinarith

theorem iSup_defect_lt_top {f : ℕ → ℝ} (hf : BddAbove (range f)) :
    (⨆ k, (f k : EReal)) < ⊤ := by
  obtain ⟨B, hB⟩ := hf
  exact lt_of_le_of_lt (iSup_le fun k => EReal.coe_le_coe_iff.mpr (hB (mem_range_self k)))
    (EReal.coe_lt_top B)

end ConeConfinementAux

theorem Route.F232 : Stmt.F232 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  have hl := hQ.1 hJ.1
  have hr := hQ.1 hJ.2.1
  have hnl := hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hJ.1)
  have hnr := hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hJ.2.1)
  have gl := (hC _ hl).1
  have gr := (hC _ hr).1
  have gnl := (hC _ hnl).1
  have gnr := (hC _ hnr).1
  have hla : J.ρl ∈ J.arc μ := ⟨hJ.2.2.2.1, Or.inl rfl⟩
  have hra : J.ρr ∈ J.arc μ := ⟨hJ.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
  have hc := hJ.2.2.2.2.2.1
  have hp (r : Slope) (ha : r ∈ J.arc μ) (u : Plane) (hu : u ∈ contactArc μ r) :
      sJ * |u 0| < 1 * u 1 := by
    have h := ConeConfinementAux.contact_cone hc ha hu
    have hs : 0 ≤ sJ := by norm_num [sJ]
    nlinarith [abs_nonneg (u 0)]
  have hn (r : Slope) (ha : r ∈ J.arc μ) (u : Plane) (hu : u ∈ contactArc μ (-r)) :
      sJ * |u 0| < (-1) * u 1 := by
    have h := hp r ha (-u) (R418.Allrays.neg_mem_contactArc hu)
    simpa using h
  filter_upwards [ae_isMetricConfig P hP, gl.1.2.1, gr.1.2.1, gnl.1.2.1, gnr.1.2.1,
    PartA.ae_dir_subset_contactArc P hP μ hμ gl,
    PartA.ae_dir_subset_contactArc P hP μ hμ gr,
    PartA.ae_dir_subset_contactArc P hP μ hμ gnl,
    PartA.ae_dir_subset_contactArc P hP μ hμ gnr] with ω hm hgl hgr hgnl hgnr hdl hdr hdnl hdnr z
  have directed {r : Slope} {g : Ray} (hg : g ∈ rays ω z) (hd : dir g ⊆ contactArc μ r) :=
    R418.Deductions.isDirectedIn_of_dir_subset (R418.Deductions.tendsto_cofinite_of_isRay hm.1 hg.2) hd
  have bound {r : Slope} {g : Ray} (hs : IsSupporting μ r) (hg : g ∈ rays ω z)
      (hd : dir g ⊆ contactArc μ r) (a : ℝ)
      (ha : ∀ u ∈ contactArc μ r, sJ * |u 0| < a * u 1) :=
    ConeConfinementAux.iSup_defect_lt_top (ConeConfinementAux.bddAbove_ray_defect
      (Convex.isCompact_contactArc r) (Convex.IsSupporting.contactArc_nonempty hs) (directed hg hd) a ha z)
  constructor
  · have hz : C.G J.ρl ω z 0 = z := (hgl z).1
    have hzero : (0 : EReal) ≤ ⨆ k, ((sJ * |((C.G J.ρl ω z k).1 : ℝ) - z.1| -
        (((C.G J.ρl ω z k).2 : ℝ) - z.2) : ℝ) : EReal) := by
      simpa [hz] using (le_iSup (fun k => ((sJ * |((C.G J.ρl ω z k).1 : ℝ) - z.1| -
        (((C.G J.ρl ω z k).2 : ℝ) - z.2) : ℝ) : EReal)) 0)
    rw [ConeConfinementAux.coneHeight_eq_sup]
    exact hzero.trans ((le_max_left _ _).trans (le_max_left _ _))
  · rw [ConeConfinementAux.coneHeight_eq_sup, max_lt_iff, max_lt_iff, max_lt_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simpa using bound hla.1 (hgl z) (hdl z) 1 (hp _ hla)
    · simpa using bound hra.1 (hgr z) (hdr z) 1 (hp _ hra)
    · simpa only [neg_one_mul, sub_neg_eq_add] using bound (R418.Allrays.isSupporting_neg hla.1) (hgnl z) (hdnl z) (-1) (hn _ hla)
    · simpa only [neg_one_mul, sub_neg_eq_add] using bound (R418.Allrays.isSupporting_neg hra.1) (hgnr z) (hdnr z) (-1) (hn _ hra)

end AhlbergHoffman.A2.PartF
