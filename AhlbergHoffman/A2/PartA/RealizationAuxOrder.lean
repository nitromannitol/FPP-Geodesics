/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.LocalUniquenessAuxPrefixes
public import AhlbergHoffman.A2.PartA.LabelAuxUnique
public import AhlbergHoffman.A2.PartA.Obligations.Variation

/-!
# Strict comparisons for limits of canonical rays

When neither endpoint of an arc is omitted from the slope set, an empty skeleton
arc is a complementary gap. Thus an endpoint outside the skeleton is approached
from either side. Intermediate slopes preserve strict comparisons in a prefix limit.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartA

/-- A skeleton arc with an endpoint outside the skeleton cannot be empty. -/
theorem exists_skeleton_arc_of_endpoint_not_mem {D Q : Set (Plane →L[ℝ] ℝ)}
    (hQ : IsLabelSkeleton D Q) {a b : Plane →L[ℝ] ℝ}
    (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b) (hne : a ∉ Q ∨ b ∉ Q) :
    ∃ c ∈ Q, SlopeCCW a c b := by
  by_contra hempty
  have hgap := isGap_of_skeleton_arc_empty hQ.2.2.1 ha hb hab hempty
  have hend := hQ.2.2.2.1 a b hgap
  exact hne.elim (fun h => h hend.1) (fun h => h hend.2)

/-- The limit of rays in an open end interval is never strictly outside its closure. -/
theorem not_endsCCW_of_tendsto_between {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {a b g : ℕ → ℤ × ℤ} {s : ℕ → ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (hg : g ∈ rays ω x)
    (hs : ∀ n, s n ∈ rays ω x) (hlim : Tendsto s atTop (𝓝 g))
    (hbetween : ∀ᶠ n in atTop, EndsCCW a (s n) b) : ¬ EndsCCW a b g := by
  intro ho
  have he := eventually_endsCCW_of_tendsto hω ha hb hg hs hlim ho
  obtain ⟨n, hn, hn'⟩ := (hbetween.and he).exists
  exact hn.not_swap hn'

/-- A weak bracket strictly inside a larger bracket gives a strict comparison. -/
theorem endsCCW_of_inner_bracket {ω : Config} (hω : IsMetricConfig ω)
    {x : ℤ × ℤ} {a b c d g : ℕ → ℤ × ℤ}
    (ha : a ∈ rays ω x) (hb : b ∈ rays ω x) (hg : g ∈ rays ω x)
    (hacb : EndsCCW a c b) (hcdb : EndsCCW c d b)
    (hweak : ¬ EndsCCW c d g) : EndsCCW a g b := by
  have hcda : EndsCCW c d a := endsCCW_trans hcdb hacb.rotate
  have hag : a ≠ g := fun he => hweak (he ▸ hcda)
  have hgb : g ≠ b := fun he => hweak (he ▸ hcdb)
  have hab : a ≠ b := (endsCCW_pairwise_ne hacb).2.2
  have hnotag : ¬ Coalesce a g := fun h =>
    hag (eq_of_coalesce_of_mem_rays hω ha hg h)
  have hnotgb : ¬ Coalesce g b := fun h =>
    hgb (eq_of_coalesce_of_mem_rays hω hg hb h)
  have hnotab : ¬ Coalesce a b := fun h =>
    hab (eq_of_coalesce_of_mem_rays hω ha hb h)
  rcases endsCCW_or_endsCCW hω ⟨rfl, ha.2⟩ ⟨rfl, hg.2⟩ ⟨rfl, hb.2⟩
      hnotag hnotgb hnotab with ho | ho
  · exact ho
  · have hcbg := (endsCCW_trans ho.rotate hacb.rotate.rotate).rotate.rotate
    exact (hweak (endsCCW_trans hcdb hcbg)).elim

/-- Prefix limits of canonical skeleton rays retain their limiting slope as a label.
The intermediate skeleton slopes make both endpoint comparisons strict. -/
theorem isLabel_of_tendsto_canonical {ω : Config} (hω : IsMetricConfig ω)
    {D Q : Set (Plane →L[ℝ] ℝ)} (hQ : IsLabelSkeleton D Q)
    {G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {x : ℤ × ℤ} (hrays : ∀ q ∈ Q, G q ω x ∈ rays ω x)
    (horder : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q,
      EndsCCW (G a ω x) (G b ω x) (G c ω x) ↔ SlopeCCW a b c)
    {r : Plane →L[ℝ] ℝ} (hr : r ∈ D) (hrQ : r ∉ Q)
    {s : ℕ → Plane →L[ℝ] ℝ} (hs : ∀ n, s n ∈ Q)
    (hslim : Tendsto s atTop (𝓝 r)) {g : ℕ → ℤ × ℤ}
    (hg : g ∈ rays ω x) (hglim : Tendsto (fun n => G (s n) ω x) atTop (𝓝 g)) :
    IsLabel D Q G ω g r := by
  refine ⟨hr, ?_⟩
  intro a ha b hb harb
  rw [hg.1]
  obtain ⟨c, hc, hacr⟩ := exists_skeleton_arc_of_endpoint_not_mem hQ
    (hQ.1 ha) hr (slopeCCW_pairwise_ne harb).1 (Or.inr hrQ)
  obtain ⟨d, hd, hrdb⟩ := exists_skeleton_arc_of_endpoint_not_mem hQ
    hr (hQ.1 hb) (slopeCCW_pairwise_ne harb).2.1 (Or.inl hrQ)
  have hcrb := (slopeCCW_trans harb.rotate hacr.rotate.rotate).rotate.rotate
  have hcrd := (slopeCCW_trans hrdb hcrb.rotate).rotate.rotate
  have hcdb := (slopeCCW_trans hcrb.rotate.rotate hrdb.rotate.rotate).rotate
  have hbet : ∀ᶠ n in atTop, EndsCCW (G c ω x) (G (s n) ω x) (G d ω x) := by
    filter_upwards [hslim.eventually ((isOpen_slopeCCW c d).mem_nhds hcrd)] with n hn
    exact (horder c hc (s n) (hs n) d hd).mpr hn
  exact endsCCW_of_inner_bracket hω (hrays a ha) (hrays b hb) hg
    ((horder a ha c hc b hb).mpr (slopeCCW_trans hacr harb))
    ((horder c hc d hd b hb).mpr hcdb)
    (not_endsCCW_of_tendsto_between hω (hrays c hc) (hrays d hd) hg
      (fun n => hrays (s n) (hs n)) hglim hbet)

end AhlbergHoffman.A2.PartA
