/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R418.Rayb.Supporting
public import AhlbergHoffman.R418.Basic.Family
public import AhlbergHoffman.R418.Basic.Modification
public import AhlbergHoffman.R418.Cshape.Main
public import AhlbergHoffman.R418.Metric.Unique

/-!
# The `rayb` lemma: the common cocycle of a coalescing family

Coalescing rays have identical Busemann functions
(`isBusemann_eq_of_coalesce`). For an environment-measurable covariant coalescing family `G`,
the Busemann function of `G ω 0` is therefore the Busemann function of every `G ω x`; it is almost
surely covariant, so it has a dominated covariant modification (`Basic.Modification`), to which
the `cshape` lemma applies on the environment: it is asymptotic to a deterministic `ρ`, which is
supporting by the first part of the `rayb` lemma (`rayb_common_cocycle`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.R418

/-- Coalescing paths have the same Busemann function. -/
theorem isBusemann_eq_of_coalesce {ω : Config} {g h : ℕ → ℤ × ℤ} {B B' : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : IsBusemann ω g B) (hB' : IsBusemann ω h B') (hc : Coalesce g h) : B = B' := by
  obtain ⟨a, c, hac⟩ := hc
  funext x y
  have h1 := (hB x y).comp (tendsto_add_atTop_nat a)
  have h2 := (hB' x y).comp (tendsto_add_atTop_nat c)
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  simp only [Function.comp_apply, add_comm _ a, add_comm _ c, hac n]

/-- If one path of a coalescing pair has a Busemann function, it is the Busemann function of the
other. -/
theorem IsBusemann.of_coalesce {ω : Config} {g h : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : IsBusemann ω g B) (hc : Coalesce g h) : IsBusemann ω h B := by
  obtain ⟨a, c, hac⟩ := hc
  intro x y
  have h1 := (hB x y).comp (tendsto_add_atTop_nat a)
  rw [← tendsto_add_atTop_iff_nat c]
  refine h1.congr fun n => ?_
  simp only [Function.comp_apply, add_comm _ a, add_comm _ c, hac n]

variable {P : Measure Config} {μ : PlaneNorm}

/-- The Busemann limit along the ray `G ω 0`. -/
noncomputable def familyBusemann (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config)
    (x y : ℤ × ℤ) : ℝ :=
  limUnder atTop fun n => (passageTime ω x (G ω 0 n) : ℝ) - passageTime ω y (G ω 0 n)

theorem isBusemann_familyBusemann {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {ω : Config}
    (hr : ∀ x, G ω x ∈ rays ω x) (hc : ∀ x y, Coalesce (G ω x) (G ω y)) (x : ℤ × ℤ) :
    IsBusemann ω (G ω x) (familyBusemann G ω) := by
  obtain ⟨B, hB⟩ := exists_isBusemann ω (hr 0).2
  have h0 : IsBusemann ω (G ω 0) (familyBusemann G ω) := by
    intro u v
    rw [familyBusemann, (hB u v).limUnder_eq]
    exact hB u v
  exact IsBusemann.of_coalesce h0 (hc 0 x)

/-- **The `rayb` lemma, common cocycle.** An environment-measurable covariant coalescing family
of rays has a common Busemann cocycle, which is a dominated covariant cocycle of the environment
and is asymptotic to a deterministic supporting functional. -/
theorem rayb_common_cocycle [IsProbabilityMeasure P] (hP : AssumptionA1 P) (hμ : IsShapeNorm P μ)
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCoalescingRayFamily P envAct id G) :
    ∃ ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧ ∃ b : Config → ℤ × ℤ → ℤ × ℤ → ℝ,
      IsDominatedCocycle P envAct id b ∧
        ∀ᵐ ω ∂P, (∀ x, IsBusemann ω (G ω x) (b ω)) ∧ AsympLinearTo (b ω 0) ρ := by
  obtain ⟨F, hF, hiid, hatom, -⟩ := id hP
  have hE := isStationaryExtension_self hiid
  -- the good event
  have hgood : ∀ᵐ ω ∂P, (∀ x, G ω x ∈ rays ω x) ∧ ∀ x y, Coalesce (G ω x) (G ω y) := by
    filter_upwards [hG.ae_mem_rays, hG.ae_coalesce] with ω h1 h2 using ⟨h1, h2⟩
  have hBus : ∀ᵐ ω ∂P, ∀ x, IsBusemann ω (G ω x) (familyBusemann G ω) := by
    filter_upwards [hgood] with ω h using isBusemann_familyBusemann h.1 h.2
  -- measurability
  have hTm : ∀ x n, Measurable fun ω => (passageTime ω x (G ω 0 n) : ℝ) := by
    intro x n
    have hU : Measurable fun p : Config × (ℤ × ℤ) => (passageTime p.1 x p.2 : ℝ) :=
      measurable_from_prod_countable_left fun v => Shape.measurable_passageTime_real x v
    exact hU.comp (measurable_id.prodMk (hG.measurable 0 n))
  have hm : ∀ x y, AEMeasurable (fun ω => familyBusemann G ω x y) P := by
    intro x y
    refine aemeasurable_of_tendsto_metrizable_ae' (fun n => ((hTm x n).sub (hTm y n)).aemeasurable)
      ?_
    filter_upwards [hBus] with ω h
    exact h 0 x y
  -- almost sure covariance
  have hcov : ∀ z, ∀ᵐ ω ∂P, ∀ x y,
      familyBusemann G (envAct z ω) x y = familyBusemann G ω (x + z) (y + z) := by
    intro z
    filter_upwards [hBus, hE.ae_act z hBus] with ω h1 h2 x y
    refine tendsto_nhds_unique (h2 0 x y) ((h1 z (x + z) (y + z)).congr fun n => ?_)
    simp only [hG.covariant, zero_add, passageTime_envAct, sub_add_cancel]
  obtain ⟨b, hbm, hbc, hbae⟩ := hE.exists_covariant_cocycle hm hcov
  have hbBus : ∀ᵐ ω ∂P, ∀ x, IsBusemann ω (G ω x) (b ω) := by
    filter_upwards [hBus, hbae] with ω h1 h2
    rwa [h2]
  have hb : IsDominatedCocycle P envAct id b := by
    refine ⟨hbm, hbc, ?_, ?_⟩
    · filter_upwards [hbBus] with ω h x y w using isBusemann_add (h 0) x y w
    · filter_upwards [hbBus] with ω h x y using isBusemann_abs_le (h 0) x y
  obtain ⟨ρ, -, hasym, -⟩ := cshape_env hP hμ hb
  -- `ρ` is supporting
  have hsupp : IsSupporting μ ρ := by
    have hne : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
    obtain ⟨ω, h1, h2, h3, h4⟩ := ((rayb_supporting_direction_ae P μ hμ).and
      ((ae_forall_pos F hatom P hiid).and (hgood.and (hbBus.and hasym)))).exists
    exact (h1 h2 (G ω 0) ρ (h3.1 0).2 ⟨b ω, h4.1 0, h4.2⟩).1
  refine ⟨ρ, hsupp, b, hb, ?_⟩
  filter_upwards [hbBus, hasym] with ω h1 h2 using ⟨h1, h2⟩

end AhlbergHoffman.R418
