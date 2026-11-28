/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part1.Meas.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.R418.Basic.Plane

/-!
# Measurability of the set of asymptotically linear Busemann rays

The set of triples `(ω, g, ρ)` such that the Busemann function of `g` exists and is asymptotically
linear to `ρ` is measurable.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman

/-- The space of triples `(ω, g, ρ)`. -/
abbrev BusQ : Type := Config × ((ℕ → ℤ × ℤ) × (Plane →L[ℝ] ℝ))

/-- The Busemann increment sequence. -/
noncomputable def busD (x y : ℤ × ℤ) (k : ℕ) (q : BusQ) : ℝ :=
  (passageTime q.1 x (q.2.1 k) : ℝ) - passageTime q.1 y (q.2.1 k)

theorem measurable_busD (x y : ℤ × ℤ) (k : ℕ) : Measurable (busD x y k) := by
  have h : ∀ z : ℤ × ℤ, Measurable fun q : BusQ => (passageTime q.1 z (q.2.1 k) : ℝ) :=
    fun z => measurable_two_coords (fun ω a b => (passageTime ω a b : ℝ))
      (fun a b => Shape.measurable_passageTime_real a b) measurable_fst measurable_const
      ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
  exact (h x).sub (h y)

/-- The set where all Busemann increment sequences converge. -/
def busE : Set BusQ := {q | ∀ x y : ℤ × ℤ, ∃ l, Tendsto (fun k => busD x y k q) atTop (𝓝 l)}

theorem measurableSet_busE : MeasurableSet busE := by
  have : busE = ⋂ x : ℤ × ℤ, ⋂ y : ℤ × ℤ,
      {q | ∃ l, Tendsto (fun k => busD x y k q) atTop (𝓝 l)} := by
    ext q; simp [busE]
  rw [this]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
    StronglyMeasurable.measurableSet_exists_tendsto fun k => (measurable_busD x y k).stronglyMeasurable

/-- The candidate Busemann function `B 0 y`. -/
noncomputable def busL (y : ℤ × ℤ) (q : BusQ) : ℝ := limUnder atTop fun k => busD 0 y k q

/-- The asymptotic-linearity quotient. -/
noncomputable def busH (y : ℤ × ℤ) (q : BusQ) : ℝ :=
  |busL y q - q.2.2 (toPlane y)| / ‖toPlane y‖

theorem busemannLinearTo_iff (q : BusQ) :
    BusemannLinearTo q.1 q.2.1 q.2.2 ↔
      q ∈ busE ∧ Tendsto (fun y => busH y q) cofinite (𝓝 0) := by
  constructor
  · rintro ⟨B, hB, hl⟩
    have hE : q ∈ busE := fun x y => ⟨B x y, hB x y⟩
    refine ⟨hE, ?_⟩
    have : ∀ y, busL y q = B 0 y := fun y => (hB 0 y).limUnder_eq
    simpa [busH, this] using hl
  · rintro ⟨hE, hl⟩
    refine ⟨fun x y => limUnder atTop fun k => busD x y k q, fun x y => ?_, hl⟩
    exact tendsto_nhds_limUnder (hE x y)

theorem tendsto_cofinite_iff (h : ℤ × ℤ → ℝ) :
    Tendsto h cofinite (𝓝 0) ↔
      ∀ m : ℕ, ∃ R : ℕ, ∀ y : ℤ × ℤ, (R : ℝ) ≤ ‖toPlane y‖ → |h y| < 1 / ((m : ℝ) + 1) := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro H m
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hfin := Filter.eventually_cofinite.1 (H _ hpos)
    obtain ⟨R, hR⟩ := (hfin.image fun y => ‖toPlane y‖).bddAbove
    refine ⟨⌈R⌉₊ + 1, fun y hy => ?_⟩
    by_contra hc
    have hmem : y ∈ {x | ¬ dist (h x) 0 < 1 / ((m : ℝ) + 1)} := by
      simpa [Real.dist_eq] using hc
    have := hR ⟨y, hmem, rfl⟩
    have h1 : (R : ℝ) ≤ ⌈R⌉₊ := Nat.le_ceil R
    push_cast at hy
    linarith
  · intro H ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨R, hR⟩ := H m
    refine Filter.eventually_cofinite.2 ((R418.finite_setOf_norm_toPlane_lt (R : ℝ)).subset ?_)
    intro y hy
    have hy' : ¬ dist (h y) 0 < ε := hy
    show ‖toPlane y‖ < R
    by_contra hc
    exact hy' (by rw [Real.dist_eq, sub_zero]; exact (hR y (not_lt.1 hc)).trans hm)

theorem measurableSet_busM (y : ℤ × ℤ) (δ : ℝ) :
    MeasurableSet {q : BusQ | q ∈ busE ∧ |busH y q| < δ} := by
  let φ : busE → ℝ := fun s => busL y s.1
  have hφ : Measurable φ := by
    refine measurable_of_tendsto_metrizable' (f := fun k (s : busE) => busD 0 y k s.1)
      (u := atTop) (fun k => (measurable_busD 0 y k).comp measurable_subtype_coe) ?_
    rw [tendsto_pi_nhds]
    intro s
    exact tendsto_nhds_limUnder (s.2 0 y)
  have hρ : Measurable fun q : BusQ => q.2.2 (toPlane y) :=
    (ContinuousLinearMap.measurable_apply (toPlane y)).comp (measurable_snd.comp measurable_snd)
  have hm : Measurable fun s : busE => φ s - s.1.2.2 (toPlane y) :=
    hφ.sub (hρ.comp measurable_subtype_coe)
  have hT : MeasurableSet {s : busE | |φ s - s.1.2.2 (toPlane y)| / ‖toPlane y‖ < δ} :=
    measurableSet_lt ((continuous_abs.measurable.comp hm).div_const _) measurable_const
  have := MeasurableSet.subtype_image measurableSet_busE hT
  have heq : {q : BusQ | q ∈ busE ∧ |busH y q| < δ} =
      Subtype.val '' {s : busE | |φ s - s.1.2.2 (toPlane y)| / ‖toPlane y‖ < δ} := by
    ext q
    have h0 : 0 ≤ busH y q := by unfold busH; positivity
    constructor
    · rintro ⟨hq, h⟩
      refine ⟨⟨q, hq⟩, ?_, rfl⟩
      have h' : busH y q < δ := by rwa [abs_of_nonneg h0] at h
      exact h'
    · rintro ⟨s, hs, rfl⟩
      have h' : busH y s.1 < δ := hs
      exact ⟨s.2, by rwa [abs_of_nonneg (by unfold busH; positivity)]⟩
  rw [heq]
  exact this

theorem measurableSet_busemannLinearTo :
    MeasurableSet {p : Config × ((ℕ → ℤ × ℤ) × (Plane →L[ℝ] ℝ)) |
      BusemannLinearTo p.1 p.2.1 p.2.2} := by
  have : {p : BusQ | BusemannLinearTo p.1 p.2.1 p.2.2} =
      busE ∩ ⋂ m : ℕ, ⋃ R : ℕ, ⋂ y : ℤ × ℤ,
        ({q : BusQ | ‖toPlane y‖ < R} ∪ {q : BusQ | q ∈ busE ∧ |busH y q| < 1 / ((m : ℝ) + 1)}) := by
    ext q
    simp only [busemannLinearTo_iff, tendsto_cofinite_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hE, H⟩
      refine ⟨hE, fun m => ?_⟩
      obtain ⟨R, hR⟩ := H m
      exact ⟨R, fun y => by
        by_cases hy : ‖toPlane y‖ < R
        · exact Or.inl hy
        · exact Or.inr ⟨hE, hR y (not_lt.1 hy)⟩⟩
    · rintro ⟨hE, H⟩
      refine ⟨hE, fun m => ?_⟩
      obtain ⟨R, hR⟩ := H m
      exact ⟨R, fun y hy => by
        rcases hR y with h | h
        · exact absurd hy (not_le.2 h)
        · exact h.2⟩
  rw [this]
  refine measurableSet_busE.inter (MeasurableSet.iInter fun m => MeasurableSet.iUnion fun R =>
    MeasurableSet.iInter fun y => (MeasurableSet.const _).union (measurableSet_busM y _))

end AhlbergHoffman.Bigeo.Part1
