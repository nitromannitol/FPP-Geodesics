/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Infra.Convex.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Compact projection for the contact tests. -/

public section

open MeasureTheory Set Topology

namespace AhlbergHoffman.Ordinary.JointBorelFormTestAux

/-- Negation preserves supporting forms. -/
theorem supporting_neg {μ : PlaneNorm} {ρ : Plane →L[ℝ] ℝ}
    (h : IsSupporting μ ρ) : IsSupporting μ (-ρ) := by
  obtain ⟨p, hp1, hp2, hp3⟩ := h
  refine ⟨-p, by rw [map_neg_eq_map]; exact hp1, by simp [hp2], fun q hq => ?_⟩
  have h := hp3 (-q) (by rwa [map_neg_eq_map])
  simpa using h

/-- The contact graph cut out by a closed distance bound has compact projection. -/
theorem isClosed_contact_distance (μ : PlaneNorm) (lo hi : ℝ)
    (φ : ℝ → Plane →L[ℝ] ℝ) (hφ : ContinuousOn φ (Icc lo hi)) (u : Plane) (r : ℝ) :
    IsClosed {s : ℝ | s ∈ Icc lo hi ∧
      ∃ v ∈ contactArc μ (φ s), dist u v ≤ r} := by
  let D : Set (ℝ × Plane) := Icc lo hi ×ˢ Metric.sphere 0 1
  have hD : IsCompact D := isCompact_Icc.prod (isCompact_sphere (0 : Plane) 1)
  have heq : IsClosed {p ∈ D | μ.1 p.2 = φ p.1 p.2} :=
    hD.isClosed.isClosed_eq
      ((Convex.continuous_seminorm μ.1).comp continuous_snd).continuousOn
      ((hφ.comp continuous_fst.continuousOn (fun _ hp => hp.1)).clm_apply
        continuous_snd.continuousOn)
  have hG : IsCompact ({p ∈ D | μ.1 p.2 = φ p.1 p.2} ∩
      {p : ℝ × Plane | dist u p.2 ≤ r}) :=
    (hD.of_isClosed_subset heq (fun _ hp => hp.1)).inter_right
      (isClosed_le (continuous_const.dist continuous_snd) continuous_const)
  have himage : Prod.fst '' ({p ∈ D | μ.1 p.2 = φ p.1 p.2} ∩
      {p : ℝ × Plane | dist u p.2 ≤ r}) =
      {s : ℝ | s ∈ Icc lo hi ∧ ∃ v ∈ contactArc μ (φ s), dist u v ≤ r} := by
    ext s
    constructor
    · rintro ⟨⟨t, v⟩, ⟨⟨⟨ht, hv⟩, he⟩, hd⟩, rfl⟩
      exact ⟨ht, v, ⟨by simpa only [Metric.mem_sphere, dist_zero_right] using hv, he⟩, hd⟩
    · rintro ⟨hs, v, hv, hd⟩
      exact ⟨(s, v), ⟨⟨⟨hs, by simpa only [Metric.mem_sphere, dist_zero_right] using hv.1⟩,
        hv.2⟩, hd⟩, rfl⟩
  rw [← himage]
  exact (hG.image continuous_fst).isClosed

/-- Strict contact-distance tests are countable unions of closed projections. -/
theorem measurable_contact_distance (μ : PlaneNorm) (lo hi : ℝ)
    (φ : ℝ → Plane →L[ℝ] ℝ) (hφ : ContinuousOn φ (Icc lo hi))
    (hne : ∀ s ∈ Icc lo hi, (contactArc μ (φ s)).Nonempty) (u : Plane) (c : ℝ) :
    Measurable fun s : ℝ => s ∈ Icc lo hi ∧ Metric.infDist u (contactArc μ (φ s)) < c := by
  have hm : Measurable fun s : ℝ => ∃ q : ℚ, (q : ℝ) < c ∧
      s ∈ Icc lo hi ∧ ∃ v ∈ contactArc μ (φ s), dist u v ≤ (q : ℝ) :=
    Measurable.exists fun q => measurable_const.and
      (measurableSet_setOfPred.mp (isClosed_contact_distance μ lo hi φ hφ u q).measurableSet)
  convert hm using 1
  funext s
  apply propext
  constructor
  · rintro ⟨hs, hd⟩
    obtain ⟨v, hv, hvc⟩ := (Metric.infDist_lt_iff (hne s hs)).mp hd
    obtain ⟨q, hvq, hqc⟩ := exists_rat_btwn hvc
    exact ⟨q, hqc, hs, v, hv, hvq.le⟩
  · rintro ⟨q, hqc, hs, v, hv, hvq⟩
    exact ⟨hs, (Metric.infDist_le_dist_of_mem hv).trans_lt (hvq.trans_lt hqc)⟩

end AhlbergHoffman.Ordinary.JointBorelFormTestAux
