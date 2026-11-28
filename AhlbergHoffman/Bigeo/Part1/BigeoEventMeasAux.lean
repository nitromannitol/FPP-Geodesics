/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part1.Meas.Busemann
public import AhlbergHoffman.Infra.Analytic.NullMeasurable

/-!
# Measurability of the event `B(z)`

The arc of a chart is closed, and the event `B(z)` is the intersection of `Ω₀` with the projection of a
Borel subset of `Config × (ℤ → ℤ × ℤ) × (Plane →L[ℝ] ℝ)`.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman AhlbergHoffman.Bigeo

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

theorem isClosed_chart_arc (J : Chart μ D₀) : IsClosed J.arc := by
  have hle : ∀ ρ ∈ J.arc, ∀ q, ρ q ≤ μ.1 q := fun ρ hρ q =>
    Convex.IsSupporting.le μ.2 hρ.1.1 q
  let T : Set ((Plane →L[ℝ] ℝ) × Metric.sphere (0 : Plane) 1) :=
    {x | μ.1 (x.2 : Plane) = x.1 (x.2 : Plane) ∧ J.c ≤ inner ℝ J.F.e₂ (x.2 : Plane)}
  have hT : IsClosed T := by
    have hA : IsClosed {x : (Plane →L[ℝ] ℝ) × Metric.sphere (0 : Plane) 1 |
        μ.1 (x.2 : Plane) = x.1 (x.2 : Plane)} := by
      refine isClosed_eq ?_ ?_
      · exact (Convex.continuous_seminorm μ.1).comp (continuous_subtype_val.comp continuous_snd)
      · exact continuous_fst.clm_apply (continuous_subtype_val.comp continuous_snd)
    have hB : IsClosed {x : (Plane →L[ℝ] ℝ) × Metric.sphere (0 : Plane) 1 |
        J.c ≤ inner ℝ J.F.e₂ (x.2 : Plane)} :=
      isClosed_le continuous_const (continuous_const.inner (continuous_subtype_val.comp continuous_snd))
    exact hA.inter hB
  have hpr : IsClosed (Prod.fst '' T) := isClosedMap_fst_of_compactSpace _ hT
  have hlow : IsClosed {ρ : Plane →L[ℝ] ℝ | J.ρl J.F.e₁ ≤ ρ J.F.e₁} :=
    isClosed_le continuous_const (ContinuousLinearMap.apply ℝ ℝ J.F.e₁).continuous
  have hup : IsClosed {ρ : Plane →L[ℝ] ℝ | ρ J.F.e₁ ≤ J.ρr J.F.e₁} :=
    isClosed_le (ContinuousLinearMap.apply ℝ ℝ J.F.e₁).continuous continuous_const
  have hdom : IsClosed {ρ : Plane →L[ℝ] ℝ | ∀ q, ρ q ≤ μ.1 q} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun q => isClosed_le (ContinuousLinearMap.apply ℝ ℝ q).continuous
      continuous_const
  have key : J.arc = (Prod.fst '' T) ∩ {ρ | ∀ q, ρ q ≤ μ.1 q} ∩
      {ρ | J.ρl J.F.e₁ ≤ ρ J.F.e₁} ∩ {ρ | ρ J.F.e₁ ≤ J.ρr J.F.e₁} := by
    ext ρ
    simp only [mem_inter_iff, mem_image, mem_ofPred_eq]
    constructor
    · intro hρ
      obtain ⟨⟨hs, d, hd, hd2⟩, h1, h2⟩ := id hρ
      have hdn : d ∈ Metric.sphere (0 : Plane) 1 := by simpa using hd.1
      exact ⟨⟨⟨⟨(ρ, ⟨d, hdn⟩), ⟨hd.2, (J.sector ρ hρ d hd).1⟩, rfl⟩, hle ρ hρ⟩, h1⟩, h2⟩
    · rintro ⟨⟨⟨⟨x, ⟨hx1, hx2⟩, rfl⟩, hdom'⟩, h1⟩, h2⟩
      have hdn : ‖(x.2 : Plane)‖ = 1 := by simp
      have hdpos : 0 < μ.1 (x.2 : Plane) := by
        refine lt_of_le_of_ne (apply_nonneg _ _) fun h0 => ?_
        have := μ.2 _ h0.symm
        rw [this] at hdn
        simp at hdn
      refine ⟨⟨?_, ?_⟩, h1, h2⟩
      · refine ⟨(μ.1 (x.2 : Plane))⁻¹ • (x.2 : Plane), ?_, ?_, ?_⟩
        · rw [map_smul_eq_mul, norm_inv, Real.norm_of_nonneg hdpos.le, inv_mul_cancel₀ hdpos.ne']
        · rw [map_smul, smul_eq_mul, ← hx1, inv_mul_cancel₀ hdpos.ne']
        · intro q hq
          exact (hdom' q).trans hq
      · exact ⟨x.2, ⟨hdn, hx1⟩, lt_of_lt_of_le J.c_pos hx2⟩
  rw [key]
  exact ((hpr.inter hdom).inter hlow).inter hup

/-- The Borel set whose projection to `Config` is the event `B(z)` (before intersecting with `Ω₀`). -/
def bigeoGraph (J : Chart μ D₀) (DJ : ChartPartition J) (H₀ : ℕ) (z : ℤ × ℤ) :
    Set (Config × ((ℤ → ℤ × ℤ) × (Plane →L[ℝ] ℝ))) :=
  {p | Function.Injective p.2.1 ∧ IsBigeodesic p.1 p.2.1 ∧ p.2.1 0 = z ∧
    (∀ n : ℕ, toPlane (upperArm p.2.1 n) ∈ upperCone J z H₀) ∧
    (∀ n : ℕ, toPlane (lowerArm p.2.1 n) ∈ lowerCone J z H₀) ∧
    p.2.2 ∈ J.arc \ DJ.all ∧ BusemannLinearTo p.1 (upperArm p.2.1) p.2.2}

/-- The ambient space of triples `(ω, g, ρ)`. -/
abbrev BGSpace : Type := Config × ((ℤ → ℤ × ℤ) × (Plane →L[ℝ] ℝ))

theorem measurable_bgG : Measurable fun p : BGSpace => p.2.1 :=
  measurable_fst.comp measurable_snd

theorem measurable_bgρ : Measurable fun p : BGSpace => p.2.2 :=
  measurable_snd.comp measurable_snd

theorem measurableSet_bgCoord (n : ℤ) (S : Set (ℤ × ℤ)) : MeasurableSet {p : BGSpace | p.2.1 n ∈ S} :=
  ((measurable_pi_apply n).comp measurable_bgG) (MeasurableSet.of_discrete (s := S))

theorem measurableSet_bgInj : MeasurableSet {p : BGSpace | Function.Injective p.2.1} := by
  have : {p : BGSpace | Function.Injective p.2.1} =
      ⋂ a : ℤ, ⋂ b : ℤ, {p : BGSpace | p.2.1 a = p.2.1 b → a = b} := by
    ext p; simp [Function.Injective]
  rw [this]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  by_cases hab : a = b
  · simp [hab]
  · have : {p : BGSpace | p.2.1 a = p.2.1 b → a = b} = {p : BGSpace | p.2.1 a = p.2.1 b}ᶜ := by
      ext p; simp [hab]
    rw [this]
    exact (measurableSet_eq_fun ((measurable_pi_apply a).comp measurable_bgG)
      ((measurable_pi_apply b).comp measurable_bgG)).compl

theorem measurableSet_bgUpper (J : Chart μ D₀) (H₀ : ℕ) (z : ℤ × ℤ) :
    MeasurableSet {p : BGSpace | ∀ n : ℕ, toPlane (upperArm p.2.1 n) ∈ upperCone J z H₀} := by
  have : {p : BGSpace | ∀ n : ℕ, toPlane (upperArm p.2.1 n) ∈ upperCone J z H₀} =
      ⋂ n : ℕ, {p : BGSpace | p.2.1 (n : ℤ) ∈ {w | toPlane w ∈ upperCone J z H₀}} := by
    ext p; simp [upperArm]
  rw [this]
  exact MeasurableSet.iInter fun n => measurableSet_bgCoord _ _

theorem measurableSet_bgLower (J : Chart μ D₀) (H₀ : ℕ) (z : ℤ × ℤ) :
    MeasurableSet {p : BGSpace | ∀ n : ℕ, toPlane (lowerArm p.2.1 n) ∈ lowerCone J z H₀} := by
  have : {p : BGSpace | ∀ n : ℕ, toPlane (lowerArm p.2.1 n) ∈ lowerCone J z H₀} =
      ⋂ n : ℕ, {p : BGSpace | p.2.1 (-(n : ℤ)) ∈ {w | toPlane w ∈ lowerCone J z H₀}} := by
    ext p; simp [lowerArm]
  rw [this]
  exact MeasurableSet.iInter fun n => measurableSet_bgCoord _ _

theorem measurableSet_bgBigeodesic : MeasurableSet {p : BGSpace | IsBigeodesic p.1 p.2.1} :=
  (measurable_fst.prodMk measurable_bgG) measurableSet_isBigeodesic

theorem measurableSet_bgBusemann :
    MeasurableSet {p : BGSpace | BusemannLinearTo p.1 (upperArm p.2.1) p.2.2} := by
  have hu : Measurable fun p : BGSpace => upperArm p.2.1 :=
    Measurable.of_eval fun n : ℕ => (measurable_pi_apply (n : ℤ)).comp measurable_bgG
  exact (measurable_fst.prodMk (hu.prodMk measurable_bgρ)) measurableSet_busemannLinearTo

theorem measurableSet_bigeoGraph (J : Chart μ D₀) (DJ : ChartPartition J) (H₀ : ℕ) (z : ℤ × ℤ) :
    MeasurableSet (bigeoGraph J DJ H₀ z) := by
  have h6 : MeasurableSet {p : BGSpace | p.2.2 ∈ J.arc \ DJ.all} :=
    measurable_bgρ ((isClosed_chart_arc J).measurableSet.diff DJ.all_countable.measurableSet)
  exact measurableSet_bgInj.inter (measurableSet_bgBigeodesic.inter
    ((measurableSet_bgCoord 0 {z}).inter ((measurableSet_bgUpper J H₀ z).inter
    ((measurableSet_bgLower J H₀ z).inter (h6.inter measurableSet_bgBusemann)))))

theorem nullMeasurableSet_bigeoEvent_aux (P : Measure Config) [SFinite P] {Ω₀ : Set Config}
    (hΩ : MeasurableSet Ω₀) (J : Chart μ D₀) (DJ : ChartPartition J) (H₀ : ℕ) (z : ℤ × ℤ) :
    NullMeasurableSet (bigeoEvent Ω₀ J DJ H₀ z) P := by
  have : bigeoEvent Ω₀ J DJ H₀ z = Ω₀ ∩ Prod.fst '' bigeoGraph J DJ H₀ z := by
    ext ω
    constructor
    · rintro ⟨h0, g, hinj, hbig, hg0, hup, hlow, ρ, hρ, hB⟩
      exact ⟨h0, (ω, g, ρ), ⟨hinj, hbig, hg0, hup, hlow, hρ, hB⟩, rfl⟩
    · rintro ⟨h0, ⟨ω', g, ρ⟩, ⟨hinj, hbig, hg0, hup, hlow, hρ, hB⟩, rfl⟩
      exact ⟨h0, g, hinj, hbig, hg0, hup, hlow, ρ, hρ, hB⟩
  rw [this]
  exact hΩ.nullMeasurableSet.inter
    (nullMeasurableSet_image_fst (measurableSet_bigeoGraph J DJ H₀ z) P)

end AhlbergHoffman.Bigeo.Part1
