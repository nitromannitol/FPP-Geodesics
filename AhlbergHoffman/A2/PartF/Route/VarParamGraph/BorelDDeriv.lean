/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.VarParamGraph.BorelDCommon
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.MeasDeriv
public import AhlbergHoffman.A2.PartB.CornerFlux.Marked.Measurable
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Closure

/-!
# Joint measurability of derivatives of functions defined only on `[0, L(ω)]`

A function `F ω` that is jointly measurable and continuous on `[0, L ω]` is extended to all of `ℝ` by
clamping the argument into `[0, L ω]`. The extension is jointly measurable and continuous in the
argument, so its derivative is jointly measurable; on `(0, L ω)` it agrees with that of `F ω`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace VarParamGraphAux

/-- Clamping a parameter into `[0, L]`. -/
def clampTo (L r : ℝ) : ℝ := max 0 (min r L)

theorem continuous_clampTo (L : ℝ) : Continuous (clampTo L) := by
  unfold clampTo
  fun_prop

theorem clampTo_mem {L : ℝ} (hL : 0 ≤ L) (r : ℝ) : clampTo L r ∈ Icc 0 L :=
  ⟨le_max_left _ _, max_le hL (min_le_right _ _)⟩

theorem clampTo_eq {L r : ℝ} (h : r ∈ Icc 0 L) : clampTo L r = r := by
  unfold clampTo
  rw [min_eq_left h.2, max_eq_right h.1]

theorem measurable_clampTo {α : Type*} [MeasurableSpace α] {L r : α → ℝ} (hL : Measurable L)
    (hr : Measurable r) : Measurable (fun a => clampTo (L a) (r a)) := by
  unfold clampTo
  exact measurable_const.max (hr.min hL)

/-- A function measurable on the subtype `t ∈ [0, L]` composed with clamping is measurable. -/
theorem measurable_clamp_comp {Ω : Type*} [MeasurableSpace Ω] {L : Ω → ℝ} (hL : Measurable L)
    (hL0 : ∀ ω, 0 ≤ L ω) {F : Ω → ℝ → ℝ}
    (hF : Measurable (fun p : {q : Ω × ℝ // q.2 ∈ Icc 0 (L q.1)} => F p.1.1 p.1.2)) :
    Measurable (fun p : Ω × ℝ => F p.1 (clampTo (L p.1) p.2)) := by
  have hg : Measurable (fun p : Ω × ℝ => (⟨(p.1, clampTo (L p.1) p.2),
      clampTo_mem (hL0 p.1) p.2⟩ : {q : Ω × ℝ // q.2 ∈ Icc 0 (L q.1)})) :=
    (measurable_fst.prodMk (measurable_clampTo (hL.comp measurable_fst) measurable_snd)).subtype_mk
  exact hF.comp hg

theorem continuous_clamp_comp {L : ℝ} (hL : 0 ≤ L) {F : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 L)) :
    Continuous (fun r => F (clampTo L r)) :=
  hc.comp_continuous (continuous_clampTo L) (clampTo_mem hL)

/-- The derivative of the clamped extension is jointly measurable. -/
theorem measurable_deriv_clamp {Ω : Type*} [MeasurableSpace Ω] {L : Ω → ℝ} (hL : Measurable L)
    (hL0 : ∀ ω, 0 ≤ L ω) {F : Ω → ℝ → ℝ}
    (hF : Measurable (fun p : {q : Ω × ℝ // q.2 ∈ Icc 0 (L q.1)} => F p.1.1 p.1.2))
    (hc : ∀ ω, ContinuousOn (F ω) (Icc 0 (L ω))) :
    Measurable (fun p : Ω × ℝ => deriv (fun r => F p.1 (clampTo (L p.1) r)) p.2) :=
  measurable_deriv_of_continuous (f := fun ω r => F ω (clampTo (L ω) r))
    (measurable_clamp_comp hL hL0 hF) fun ω => continuous_clamp_comp (hL0 ω) (hc ω)

theorem eventuallyEq_clamp {L t : ℝ} (ht : t ∈ Ioo 0 L) (F : ℝ → ℝ) :
    (fun r => F (clampTo L r)) =ᶠ[𝓝 t] F := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  exact congrArg F (clampTo_eq (Ioo_subset_Icc_self hr))

theorem deriv_clamp_eq {L t : ℝ} (ht : t ∈ Ioo 0 L) (F : ℝ → ℝ) :
    deriv (fun r => F (clampTo L r)) t = deriv F t :=
  (eventuallyEq_clamp ht F).deriv_eq

theorem differentiableAt_clamp_iff {L t : ℝ} (ht : t ∈ Ioo 0 L) (F : ℝ → ℝ) :
    DifferentiableAt ℝ (fun r => F (clampTo L r)) t ↔ DifferentiableAt ℝ F t :=
  (eventuallyEq_clamp ht F).differentiableAt_iff

theorem hasDerivAt_clamp_iff {L t F' : ℝ} (ht : t ∈ Ioo 0 L) (F : ℝ → ℝ) :
    HasDerivAt (fun r => F (clampTo L r)) F' t ↔ HasDerivAt F F' t :=
  (eventuallyEq_clamp ht F).hasDerivAt_iff

/-- Differentiability of a jointly measurable function continuous in the second variable is a
Borel event. -/
theorem measurableSet_differentiableAt {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ → ℝ}
    (hf : Measurable (fun p : Ω × ℝ => f p.1 p.2)) (hc : ∀ ω, Continuous (f ω)) :
    MeasurableSet {p : Ω × ℝ | DifferentiableAt ℝ (f p.1) p.2} := by
  let q : ℝ → Ω × ℝ → ℝ := fun h p => diffQuot (f p.1) p.2 h
  have hq (h : ℝ) : Measurable (q h) := by
    have h1 : Measurable fun p : Ω × ℝ => f p.1 (p.2 + h) :=
      hf.comp (measurable_fst.prodMk (measurable_snd.add_const h))
    exact measurable_const.mul (h1.sub hf)
  have hset : {p : Ω × ℝ | DifferentiableAt ℝ (f p.1) p.2} = ⋂ n : ℕ, ⋃ m : ℕ, ⋂ h : ℚ, ⋂ h' : ℚ,
      {p : Ω × ℝ | ((h : ℝ) ≠ 0 ∧ |(h : ℝ)| < 1 / ((m : ℝ) + 1) ∧
        (h' : ℝ) ≠ 0 ∧ |(h' : ℝ)| < 1 / ((m : ℝ) + 1)) →
        |q h p - q h' p| ≤ 1 / ((n : ℝ) + 1)} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion,
      differentiableAt_iff_rat_cauchy (hc p.1) p.2]
    refine forall_congr' fun n => exists_congr fun m => forall_congr' fun h =>
      forall_congr' fun h' => ?_
    tauto
  rw [hset]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m =>
    MeasurableSet.iInter fun h => MeasurableSet.iInter fun h' => ?_
  by_cases hh : ((h : ℝ) ≠ 0 ∧ |(h : ℝ)| < 1 / ((m : ℝ) + 1) ∧
        (h' : ℝ) ≠ 0 ∧ |(h' : ℝ)| < 1 / ((m : ℝ) + 1))
  · have : {p : Ω × ℝ | ((h : ℝ) ≠ 0 ∧ |(h : ℝ)| < 1 / ((m : ℝ) + 1) ∧
          (h' : ℝ) ≠ 0 ∧ |(h' : ℝ)| < 1 / ((m : ℝ) + 1)) →
          |q h p - q h' p| ≤ 1 / ((n : ℝ) + 1)} =
        {p | |q h p - q h' p| ≤ 1 / ((n : ℝ) + 1)} := by
      ext p
      simp only [mem_ofPred_eq]
      exact ⟨fun H => H hh, fun H _ => H⟩
    rw [this]
    exact measurableSet_le (continuous_abs.measurable.comp ((hq _).sub (hq _))) measurable_const
  · have : {p : Ω × ℝ | ((h : ℝ) ≠ 0 ∧ |(h : ℝ)| < 1 / ((m : ℝ) + 1) ∧
          (h' : ℝ) ≠ 0 ∧ |(h' : ℝ)| < 1 / ((m : ℝ) + 1)) →
          |q h p - q h' p| ≤ 1 / ((n : ℝ) + 1)} = univ := by
      ext p
      simp only [mem_ofPred_eq, hh, false_imp_iff, mem_univ]
    rw [this]
    exact MeasurableSet.univ

/-- `HasDerivAt` with a jointly measurable candidate derivative is a Borel event. -/
theorem measurableSet_hasDerivAt {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ → ℝ}
    (hf : Measurable (fun p : Ω × ℝ => f p.1 p.2)) (hc : ∀ ω, Continuous (f ω))
    {m : Ω × ℝ → ℝ} (hm : Measurable m) :
    MeasurableSet {p : Ω × ℝ | HasDerivAt (f p.1) (m p) p.2} := by
  have heq : {p : Ω × ℝ | HasDerivAt (f p.1) (m p) p.2} =
      {p : Ω × ℝ | DifferentiableAt ℝ (f p.1) p.2} ∩ {p : Ω × ℝ | deriv (f p.1) p.2 = m p} := by
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨h.differentiableAt, h.deriv⟩
    · rintro ⟨h1, h2⟩
      rw [← h2]
      exact h1.hasDerivAt
  rw [heq]
  exact (measurableSet_differentiableAt hf hc).inter
    (measurableSet_eq_fun (measurable_deriv_of_continuous hf hc) hm)

/-- A measurable set of a measurable subtype is measurable in the ambient space. -/
theorem measurableSet_inter_subtype {α : Type*} [MeasurableSpace α] {p : α → Prop}
    (hp : MeasurableSet {a | p a}) {R : α → Prop}
    (hR : MeasurableSet {a : {a // p a} | R a.1}) : MeasurableSet {a | p a ∧ R a} := by
  have hi := (MeasurableEmbedding.subtype_coe hp).measurableSet_image.mpr hR
  convert hi using 1
  ext a
  constructor
  · rintro ⟨h, hr⟩
    exact ⟨⟨a, h⟩, hr, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b.2, hb⟩

end VarParamGraphAux

end AhlbergHoffman.A2.PartF
