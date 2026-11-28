/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.PalmSystem.Q0MeasureSections
public import AhlbergHoffman.A2.PartF.Route.PalmSystem.Q0AcMeasurable
public import AhlbergHoffman.A2.PartF.Route.PalmSystem.Q0AcCovariance
public import AhlbergHoffman.Infra.MassTransportAE

/-!
# Borel transport between consecutive horizontal Palm sites

Helpers for the invariance of the Palm measure. The transport is defined from a Borel
version of the Palm space and is exactly covariant.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace PalmSystemAux

def markedTranslate (a : Vertex) (z : Config × Slope) : Config × Slope :=
  (latticeShift a z.1, z.2)

theorem measurable_markedTranslate (a : Vertex) : Measurable (markedTranslate a) :=
  ((measurable_latticeShift a).comp measurable_fst).prodMk measurable_snd

@[simp] theorem markedTranslate_zero (z : Config × Slope) : markedTranslate 0 z = z := by
  simp only [markedTranslate, latticeShift_zero]

def consecutivePalmSites (H : ℝ) (B : Set (Config × Slope)) (a b : Vertex) :
    Set (Config × Slope) :=
  {z | markedTranslate a z ∈ B ∧ markedTranslate b z ∈ B ∧
    b - a ∈ horizLattice H ∧ a.1 < b.1 ∧
    ∀ c : Vertex, c - a ∈ horizLattice H → a.1 < c.1 → c.1 < b.1 →
      markedTranslate c z ∉ B}

theorem measurableSet_consecutivePalmSites {H : ℝ} {B : Set (Config × Slope)}
    (hB : MeasurableSet B) (a b : Vertex) : MeasurableSet (consecutivePalmSites H B a b) := by
  unfold consecutivePalmSites
  apply (hB.preimage (measurable_markedTranslate a)).inter
  apply (hB.preimage (measurable_markedTranslate b)).inter
  apply (MeasurableSet.const _).inter
  apply (MeasurableSet.const _).inter
  have hm := MeasurableSet.iInter fun c : Vertex => MeasurableSet.iInter fun (_ : c - a ∈ horizLattice H) =>
    MeasurableSet.iInter fun (_ : a.1 < c.1) => MeasurableSet.iInter fun (_ : c.1 < b.1) =>
      (hB.preimage (measurable_markedTranslate c)).compl
  have heq : {z : Config × Slope | ∀ c : Vertex, c - a ∈ horizLattice H →
      a.1 < c.1 → c.1 < b.1 → markedTranslate c z ∉ B} =
      ⋂ c : Vertex, ⋂ (_ : c - a ∈ horizLattice H), ⋂ (_ : a.1 < c.1),
        ⋂ (_ : c.1 < b.1), (markedTranslate c ⁻¹' B)ᶜ := by
    ext z
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_preimage]
  change MeasurableSet {z : Config × Slope | ∀ c : Vertex, c - a ∈ horizLattice H →
    a.1 < c.1 → c.1 < b.1 → markedTranslate c z ∉ B}
  rw [heq]
  exact hm

theorem consecutivePalmSites_translate (H : ℝ) (B : Set (Config × Slope))
    (ω : Config) (ρ : Slope) (x a b : Vertex) :
    (latticeShift x ω, ρ) ∈ consecutivePalmSites H B a b ↔
      (ω, ρ) ∈ consecutivePalmSites H B (a + x) (b + x) := by
  simp only [consecutivePalmSites, mem_ofPred_eq, markedTranslate, latticeShift_latticeShift,
    add_sub_add_right_eq_sub, Prod.fst_add, add_lt_add_iff_right, add_comm x]
  constructor
  · rintro ⟨ha, hb, hlat, hlt, hgap⟩
    refine ⟨ha, hb, hlat, hlt, fun c hc hac hcb => ?_⟩
    have hh := hgap (c - x)
    have hl : c - x - a = c - (a + x) := by abel
    have he : c - x + x = c := sub_add_cancel _ _
    rw [hl, he] at hh
    exact hh hc (by simpa only [Prod.fst_sub] using (show a.1 < c.1 - x.1 by omega))
      (by simpa only [Prod.fst_sub] using (show c.1 - x.1 < b.1 by omega))
  · rintro ⟨ha, hb, hlat, hlt, hgap⟩
    refine ⟨ha, hb, hlat, hlt, fun c hc hac hcb => ?_⟩
    exact hgap (c + x) (by simpa only [add_sub_add_right_eq_sub] using hc)
      (by simpa only [Prod.fst_add, add_lt_add_iff_right] using hac)
      (by simpa only [Prod.fst_add, add_lt_add_iff_right] using hcb)

noncomputable def palmSectionCount (B : Set (Config × Slope)) (ω : Config) : ℝ≥0∞ :=
  (({ρ : Slope | (ω, ρ) ∈ B}).encard : ℝ≥0∞)

theorem palmSectionCount_eq_tsum (B : Set (Config × Slope)) (ω : Config) :
    palmSectionCount B ω = ∑' ρ : Slope, B.indicator (fun _ => (1 : ℝ≥0∞)) (ω, ρ) := by
  rw [palmSectionCount, ← ENNReal.tsum_set_one, tsum_subtype _ (fun _ : Slope => (1 : ℝ≥0∞))]
  rfl

theorem aemeasurable_palmSectionCount (P : Measure Config) [SFinite P]
    {B : Set (Config × Slope)} (hB : MeasurableSet B) :
    AEMeasurable (palmSectionCount B) P :=
  aemeasurable_section_encard P hB

theorem palmMeasure_eq_lintegral_section {P : Measure Config} {μ : PlaneNorm} {C : Canon}
    {J : Chart} {t H : ℝ} {Q₀ : Measure (Config × Slope)}
    (hQ₀ : IsPalmMeasure P μ C J t H Q₀) {B : Set (Config × Slope)}
    (hB : ∀ᵐ ω ∂P, ∀ ρ, (ω, ρ) ∈ B ↔ (ω, ρ) ∈ palmSpace μ C J t H)
    {F : Set (Config × Slope)} (hF : MeasurableSet F) :
    Q₀ F = ∫⁻ ω, palmSectionCount (B ∩ F) ω ∂P := by
  classical
  rw [hQ₀ F hF]
  apply lintegral_congr_ae
  filter_upwards [hB] with ω hω
  rw [palmSectionCount_eq_tsum, tsum_subtype _ (fun ρ : Slope =>
    F.indicator (fun _ => (1 : ℝ≥0∞)) (ω, ρ) *
      (heavyEventA μ C J t H 0).indicator (fun _ => (1 : ℝ≥0∞)) ω)]
  apply tsum_congr
  intro ρ
  by_cases hr : ρ ∈ heavyBigeoSlopes μ J t ω 0
  · by_cases ha : ω ∈ heavyEventA μ C J t H 0
    · have hb : (ω, ρ) ∈ B := (hω ρ).mpr ⟨hr.1, ha, hr⟩
      by_cases hf : (ω, ρ) ∈ F <;> simp [hr, ha, hb, hf]
    · have hb : (ω, ρ) ∉ B := fun h => ha ((hω ρ).mp h).2.1
      simp [hr, ha, hb]
  · have hb : (ω, ρ) ∉ B := fun h => hr ((hω ρ).mp h).2.2
    simp [hr, hb]

/-- Identify the two ends of a consecutive-site relation using an ordered enumeration. -/
theorem consecutivePalmSites_endpoints {H : ℝ} {B : Set (Config × Slope)}
    {ω : Config} {ρ : Slope} {S : Set Vertex} {x : ℤ → Vertex}
    (he : IsOrderedEnumeration S x)
    (hs : ∀ y, y ∈ S ↔ y ∈ horizLattice H ∧ markedTranslate y (ω, ρ) ∈ B) :
    (∀ b, (ω, ρ) ∈ consecutivePalmSites H B 0 b ↔ x 1 = b) ∧
    (∀ a, (ω, ρ) ∈ consecutivePalmSites H B a 0 ↔ x (-1) = a) := by
  have hz : (0 : Vertex) ∈ S := he.1 ▸ (he.2.2 ▸ mem_range_self 0)
  have hzero := (hs 0).mp hz
  constructor
  · intro b
    rw [orderedEnumeration_neighbor_iff he 1 (Or.inl rfl) b]
    simp only [ite_true]
    constructor
    · rintro ⟨_, hb, hl, ht, hg⟩
      simp only [sub_zero, Prod.fst_zero] at hl ht hg
      refine ⟨(hs b).mpr ⟨hl, hb⟩, ht, ?_⟩
      rintro c hc ⟨hc0, hcb⟩
      exact hg c ((hs c).mp hc).1 hc0 hcb ((hs c).mp hc).2
    · rintro ⟨hb, ht, hg⟩
      refine ⟨hzero.2, (hs b).mp hb |>.2, ?_, ht, ?_⟩
      · simpa only [sub_zero] using ((hs b).mp hb).1
      · intro c hc hc0 hcb hmem
        exact hg c ((hs c).mpr ⟨by simpa only [sub_zero] using hc, hmem⟩) ⟨hc0, hcb⟩
  · intro a
    rw [orderedEnumeration_neighbor_iff he (-1) (Or.inr rfl) a]
    simp only [show (-1 : ℤ) ≠ 1 by omega, ite_false]
    constructor
    · rintro ⟨ha, _, hl, ht, hg⟩
      have hal : a ∈ horizLattice H := by
        simpa only [zero_sub, neg_neg] using TelescopingAux.horizLattice_sub hzero.1 hl
      refine ⟨(hs a).mpr ⟨hal, ha⟩, ht, ?_⟩
      rintro c hc ⟨hac, hc0⟩
      exact hg c (TelescopingAux.horizLattice_sub ((hs c).mp hc).1 hal)
        hac hc0 ((hs c).mp hc).2
    · rintro ⟨ha, ht, hg⟩
      have hal := ((hs a).mp ha).1
      refine ⟨((hs a).mp ha).2, hzero.2,
        TelescopingAux.horizLattice_sub hzero.1 hal, ht, ?_⟩
      intro c hc hac hc0 hmem
      have hcl : c ∈ horizLattice H := by
        simpa only [sub_add_cancel] using TelescopingAux.horizLattice_add hc hal
      exact hg c ((hs c).mpr ⟨hcl, hmem⟩) ⟨hac, hc0⟩

end PalmSystemAux
end AhlbergHoffman.A2.PartF
