/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.RealizationAuxOrder
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import Mathlib.Topology.Sequences

/-!
# Pathwise realization of every slope in the skeleton closure

Compactness supplies a prefix limit at every root. This construction is carried
out after fixing the configuration, so no exceptional event depends on the slope.
Strict comparisons pass to the limit using intermediate skeleton slopes; the
excluded gap intervals are open in the rooted ray space.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

/-- Canonical skeleton rays are retained and have their own slope as a label. -/
theorem retained_isLabel_canonical {D Q : Set (Plane →L[ℝ] ℝ)}
    (hQ : IsLabelSkeleton D Q)
    {G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {ω : Config} {x : ℤ × ℤ} (hrays : ∀ q ∈ Q, G q ω x ∈ rays ω x)
    (horder : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q,
      EndsCCW (G a ω x) (G b ω x) (G c ω x) ↔ SlopeCCW a b c)
    {r : Plane →L[ℝ] ℝ} (hr : r ∈ Q) :
    IsRetained D G ω (G r ω x) ∧ IsLabel D Q G ω (G r ω x) r := by
  have hroot := (hrays r hr).1
  constructor
  · intro a b hgap ho
    rw [hroot] at ho
    obtain ⟨ha, hb⟩ := hQ.2.2.2.1 a b hgap
    exact hgap.2.2.2 r (hQ.1 hr) ((horder a ha r hr b hb).mp ho)
  · refine ⟨hQ.1 hr, ?_⟩
    intro a ha b hb ho
    rw [hroot]
    exact (horder a ha r hr b hb).mpr ho

/-- Retention passes to a prefix limit of canonical skeleton rays. -/
theorem isRetained_of_tendsto_canonical {ω : Config} (hω : IsMetricConfig ω)
    {D Q : Set (Plane →L[ℝ] ℝ)} (hQ : IsLabelSkeleton D Q)
    {G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {x : ℤ × ℤ} (hrays : ∀ q ∈ Q, G q ω x ∈ rays ω x)
    (horder : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q,
      EndsCCW (G a ω x) (G b ω x) (G c ω x) ↔ SlopeCCW a b c)
    {s : ℕ → Plane →L[ℝ] ℝ} (hs : ∀ n, s n ∈ Q) {g : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω x) (hlim : Tendsto (fun n => G (s n) ω x) atTop (𝓝 g)) :
    IsRetained D G ω g := by
  intro a b hgap ho
  rw [hg.1] at ho
  obtain ⟨ha, hb⟩ := hQ.2.2.2.1 a b hgap
  have he := eventually_endsCCW_of_tendsto hω (hrays b hb) (hrays a ha) hg
    (fun n => hrays (s n) (hs n)) hlim ho.rotate.rotate
  obtain ⟨n, hn⟩ := he.exists
  exact hgap.2.2.2 (s n) (hQ.1 (hs n))
    ((horder a ha (s n) (hs n) b hb).mp hn.rotate)

/-- On the common skeleton order event, every slope is realized by a retained
ray with that label, simultaneously and pathwise at every root. -/
theorem exists_retained_isLabel_of_skeleton {ω : Config} (hω : IsMetricConfig ω)
    {D Q : Set (Plane →L[ℝ] ℝ)} (hQ : IsLabelSkeleton D Q)
    {G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {x : ℤ × ℤ} (hrays : ∀ q ∈ Q, G q ω x ∈ rays ω x)
    (horder : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q,
      EndsCCW (G a ω x) (G b ω x) (G c ω x) ↔ SlopeCCW a b c)
    {r : Plane →L[ℝ] ℝ} (hr : r ∈ D) :
    ∃ g ∈ rays ω x, IsRetained D G ω g ∧ IsLabel D Q G ω g r := by
  classical
  by_cases hrQ : r ∈ Q
  · exact ⟨G r ω x, hrays r hrQ, retained_isLabel_canonical hQ hrays horder hrQ⟩
  · obtain ⟨s, hs, hslim⟩ := mem_closure_iff_seq_limit.mp (hQ.2.2.1 hr)
    obtain ⟨g, hg, p, hp, hglim⟩ := (isCompact_rays ω x).tendsto_subseq
      (fun n => hrays (s n) (hs n))
    refine ⟨g, hg, ?_, ?_⟩
    · exact isRetained_of_tendsto_canonical hω hQ hrays horder
        (fun n => hs (p n)) hg hglim
    · exact isLabel_of_tendsto_canonical hω hQ hrays horder hr hrQ
        (fun n => hs (p n)) (hslim.comp hp.tendsto_atTop) hg hglim

end AhlbergHoffman.A2.PartA
