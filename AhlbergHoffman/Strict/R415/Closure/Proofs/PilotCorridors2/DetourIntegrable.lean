/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2.CorridorMeets
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Strict.MI.Selection.Competitor
public import AhlbergHoffman.Strict.MI.Shape.Means
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Integrability
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.Envelope.FixedPeriods
import Mathlib.Tactic

/-! # Integrability of the exterior detour values

The detour value between two vertices is the infimum, over exterior walks, of the walk cost
corrected by the form and the two gauges. Walk costs are nonnegative. So an exterior walk `γ₀`
pins the value between `−h(y−x) − g_y + g_x` and `cost(γ₀) − h(y−x) − g_y + g_x`, and the value
is `0` when there is none (`abs_detour_le`). The value is jointly measurable in the sample, the
endpoints and the gauges (a countable infimum). When the random endpoints lie a.s. in a finite set
and the gauges are integrable, it is dominated by the costs of finitely many fixed exterior walks
(integrable: the environment has the i.i.d. law) and the gauges (`integrable_detour`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2

open Integrator Recipes Recipes.Access Closure.Proofs.PilotAccess

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ} {F : Measure ℝ≥0} [IsProbabilityMeasure F]

instance countable_gridWalk (u v : ℤ × ℤ) : Countable (grid.Walk u v) :=
  Function.Injective.countable (f := fun q : grid.Walk u v => q.support)
    (fun _ _ h => SimpleGraph.Walk.ext_support h)

/-- **Bounds on a detour value.** -/
theorem abs_detour_le (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType) (Sp : ℕ+)
    (v : Fin 2 → Fin (Sp : ℕ)) (ω : I.Ω) (x y : ℤ × ℤ) (gx gy : ℝ) (γ₀ : grid.Walk x y)
    (h₀ : RealizedAccess.exteriorWalk D I o ty Sp v γ₀) :
    |RealizedAccess.detour D I o ty Sp v ω x y gx gy| ≤
      ((walkCost (RealizedAccess.environment I o ω) γ₀ : ℝ) +
        |I.f.h (toPlane y - toPlane x)| + |gx| + |gy|) / I.β := by
  have hβ := I.β_pos
  set m : ℝ := -I.f.h (toPlane y - toPlane x) - gy + gx with hm
  set r₀ : ℝ := (walkCost (RealizedAccess.environment I o ω) γ₀ : ℝ) -
    I.f.h (toPlane y - toPlane x) - gy + gx with hr₀
  set inf := ⨅ γ : grid.Walk x y, if RealizedAccess.exteriorWalk D I o ty Sp v γ then
    ((walkCost (RealizedAccess.environment I o ω) γ : ℝ) - I.f.h (toPlane y - toPlane x) - gy + gx :
      EReal) else ⊤ with hinf
  have hup : inf ≤ (r₀ : EReal) := by
    refine (iInf_le _ γ₀).trans ?_
    simp only [h₀, ↓reduceIte, hr₀]
    norm_cast
  have hlow : (m : EReal) ≤ inf := by
    refine le_iInf fun γ => ?_
    split_ifs
    · have hc : (0 : ℝ) ≤ (walkCost (RealizedAccess.environment I o ω) γ : ℝ) :=
        NNReal.coe_nonneg _
      have : m ≤ (walkCost (RealizedAccess.environment I o ω) γ : ℝ) -
          I.f.h (toPlane y - toPlane x) - gy + gx := by rw [hm]; linarith
      exact_mod_cast this
    · exact le_top
  have hne_top : inf ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r₀) hup
  have hne_bot : inf ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) hlow
  have hcoe : ((inf.toReal : ℝ) : EReal) = inf := EReal.coe_toReal hne_top hne_bot
  have h1 : m ≤ inf.toReal := by
    have := hlow
    rw [← hcoe] at this
    exact_mod_cast this
  have h2 : inf.toReal ≤ r₀ := by
    have := hup
    rw [← hcoe] at this
    exact_mod_cast this
  have hc : (0 : ℝ) ≤ (walkCost (RealizedAccess.environment I o ω) γ₀ : ℝ) := NNReal.coe_nonneg _
  have hmain : |inf.toReal| ≤ (walkCost (RealizedAccess.environment I o ω) γ₀ : ℝ) +
      |I.f.h (toPlane y - toPlane x)| + |gx| + |gy| := by
    rw [abs_le]
    constructor
    · have := le_abs_self (I.f.h (toPlane y - toPlane x))
      have := neg_abs_le gx
      have := le_abs_self gy
      linarith
    · have := neg_le_abs (I.f.h (toPlane y - toPlane x))
      have := le_abs_self gx
      have := neg_le_abs gy
      linarith
  unfold RealizedAccess.detour
  rw [← hinf, abs_div, abs_of_pos hβ]
  exact div_le_div_of_nonneg_right hmain hβ.le

theorem detour_of_none (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType) (Sp : ℕ+)
    (v : Fin 2 → Fin (Sp : ℕ)) (ω : I.Ω) (x y : ℤ × ℤ) (gx gy : ℝ)
    (h : ¬ ∃ γ : grid.Walk x y, RealizedAccess.exteriorWalk D I o ty Sp v γ) :
    RealizedAccess.detour D I o ty Sp v ω x y gx gy = 0 := by
  push Not at h
  unfold RealizedAccess.detour
  have : (⨅ γ : grid.Walk x y, if RealizedAccess.exteriorWalk D I o ty Sp v γ then
      ((walkCost (RealizedAccess.environment I o ω) γ : ℝ) - I.f.h (toPlane y - toPlane x) - gy + gx :
        EReal) else ⊤) = ⊤ := by
    refine iInf_eq_top.2 fun γ => ?_
    simp only [h γ, ↓reduceIte]
  rw [this, EReal.toReal_top, zero_div]

/-- The detour value is jointly measurable in the sample, the endpoints and the gauges. -/
theorem measurable_detour_joint (D : AccessDesign) (I : Run P p S) (o : Fin 2) (ty : TestType)
    (Sp : ℕ+) (v : Fin 2 → Fin (Sp : ℕ)) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ)) :
    Measurable (fun q : I.Ω × (((ℤ × ℤ) × (ℤ × ℤ)) × (ℝ × ℝ)) =>
      RealizedAccess.detour D I o ty Sp v (withPhases I π q.1) q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2) := by
  have hE := measurable_environment_template I π o
  have hfix : ∀ ab : (ℤ × ℤ) × (ℤ × ℤ), Measurable (fun q : I.Ω × (ℝ × ℝ) =>
      RealizedAccess.detour D I o ty Sp v (withPhases I π q.1) ab.1 ab.2 q.2.1 q.2.2) := by
    intro ab
    unfold RealizedAccess.detour
    refine (Measurable.ereal_toReal (Measurable.iInf fun γ => ?_)).div_const _
    split_ifs
    · have hc : Measurable (fun q : I.Ω × (ℝ × ℝ) =>
          (walkCost (RealizedAccess.environment I o (withPhases I π q.1)) γ : ℝ)) :=
        ((Shape.measurable_walkCost γ).comp (hE.comp measurable_fst)).coe_nnreal_real
      have hr : Measurable (fun q : I.Ω × (ℝ × ℝ) =>
          (walkCost (RealizedAccess.environment I o (withPhases I π q.1)) γ : ℝ) -
            I.f.h (toPlane ab.2 - toPlane ab.1) - q.2.2 + q.2.1) :=
        ((hc.sub_const _).sub (measurable_snd.comp measurable_snd)).add
          (measurable_fst.comp measurable_snd)
      have := measurable_coe_real_ereal.comp hr
      convert this using 2
      rfl
    · exact measurable_const
  have h2 := measurable_from_prod_countable_left
    (f := fun (q : (I.Ω × (ℝ × ℝ)) × ((ℤ × ℤ) × (ℤ × ℤ))) =>
      RealizedAccess.detour D I o ty Sp v (withPhases I π q.1.1) q.2.1 q.2.2 q.1.2.1 q.1.2.2)
    (fun ab => hfix ab)
  have hperm : Measurable (fun q : I.Ω × (((ℤ × ℤ) × (ℤ × ℤ)) × (ℝ × ℝ)) =>
      ((q.1, q.2.2), q.2.1)) :=
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd)
  exact h2.comp hperm

/-- **Integrability of detour values with a.s. finitely many endpoint pairs.** -/
theorem integrable_detour (hPF : IsIIDWeights P F) (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F)
    (I : Run P p S) (o : Fin 2) (D : AccessDesign) (ty : TestType) (Sp : ℕ+)
    (v : Fin 2 → Fin (Sp : ℕ)) (π : WorldKey × (ℤ × ℤ) → Fin (I.plan.phaseSize : ℕ))
    (x y : I.Ω → ℤ × ℤ) (hx : Measurable x) (hy : Measurable y)
    (V : Finset ((ℤ × ℤ) × (ℤ × ℤ))) (hV : ∀ᵐ ω ∂I.Q F, (x ω, y ω) ∈ V)
    (gx gy : I.Ω → ℝ) (hgx : Integrable gx (I.Q F)) (hgy : Integrable gy (I.Q F)) :
    Integrable (fun ω => RealizedAccess.detour D I o ty Sp v (withPhases I π ω) (x ω) (y ω)
      (gx ω) (gy ω)) (I.Q F) := by
  have hβ := I.β_pos
  let W : (ℤ × ℤ) × (ℤ × ℤ) → I.Ω → ℝ := fun ab ω =>
    if h : ∃ γ : grid.Walk ab.1 ab.2, RealizedAccess.exteriorWalk D I o ty Sp v γ then
      (walkCost (RealizedAccess.environment I o (withPhases I π ω)) h.choose : ℝ) else 0
  have hW0 : ∀ ab ω, 0 ≤ W ab ω := by
    intro ab ω
    simp only [W]
    split_ifs
    · exact NNReal.coe_nonneg _
    · exact le_rfl
  have hWi : ∀ ab, Integrable (W ab) (I.Q F) := by
    intro ab
    by_cases h : ∃ γ : grid.Walk ab.1 ab.2, RealizedAccess.exteriorWalk D I o ty Sp v γ
    · have hm := Recipes.Integrator.measurePreserving_environment hPF I (RealizedAccess.world o)
      have hi := hm.integrable_comp_of_integrable (Strict.MI.integrable_walkCost hPF hF h.choose)
      refine hi.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only [W, h, dite_true, Function.comp_apply]
      change (walkCost (World.environment (Gauges.retained I (RealizedAccess.world o))
          (RealizedAccess.world o) ω) h.choose : ℝ) =
        (walkCost (World.environment (Gauges.retained I (RealizedAccess.world o))
          (RealizedAccess.world o) (withPhases I π ω)) h.choose : ℝ)
      rw [Recipes.Integrator.Envelope.environment_withPhases]
    · simp only [W, h, dite_false]
      exact integrable_const 0
  let G : I.Ω → ℝ := fun ω =>
    ((∑ ab ∈ V, (W ab ω + |I.f.h (toPlane ab.2 - toPlane ab.1)|)) + |gx ω| + |gy ω|) / I.β
  have hGi : Integrable G (I.Q F) :=
    (((integrable_finsetSum _ fun ab _ => (hWi ab).add (integrable_const _)).add hgx.abs).add
      hgy.abs).div_const _
  refine hGi.mono' ?_ ?_
  · have hjoint := measurable_detour_joint D I o ty Sp v π
    have hae : AEMeasurable (fun ω => (ω, ((x ω, y ω), (gx ω, gy ω)))) (I.Q F) :=
      measurable_id.aemeasurable.prodMk ((hx.prodMk hy).aemeasurable.prodMk
        (hgx.aemeasurable.prodMk hgy.aemeasurable))
    exact (hjoint.comp_aemeasurable hae).aestronglyMeasurable
  · filter_upwards [hV] with ω hω
    rw [Real.norm_eq_abs]
    have hsum : W (x ω, y ω) ω + |I.f.h (toPlane (y ω) - toPlane (x ω))| ≤
        ∑ ab ∈ V, (W ab ω + |I.f.h (toPlane ab.2 - toPlane ab.1)|) :=
      Finset.single_le_sum (f := fun ab => W ab ω + |I.f.h (toPlane ab.2 - toPlane ab.1)|)
        (fun ab _ => add_nonneg (hW0 ab ω) (abs_nonneg _)) hω
    by_cases h : ∃ γ : grid.Walk (x ω) (y ω), RealizedAccess.exteriorWalk D I o ty Sp v γ
    · have hb := abs_detour_le D I o ty Sp v (withPhases I π ω) (x ω) (y ω) (gx ω) (gy ω)
        h.choose h.choose_spec
      have hWe : W (x ω, y ω) ω =
          (walkCost (RealizedAccess.environment I o (withPhases I π ω)) h.choose : ℝ) := by
        simp only [W, h, dite_true]
      refine hb.trans (div_le_div_of_nonneg_right ?_ hβ.le)
      rw [← hWe]
      linarith
    · rw [detour_of_none D I o ty Sp v _ _ _ _ _ h, abs_zero]
      have : 0 ≤ ∑ ab ∈ V, (W ab ω + |I.f.h (toPlane ab.2 - toPlane ab.1)|) :=
        Finset.sum_nonneg fun ab _ => add_nonneg (hW0 ab ω) (abs_nonneg _)
      exact div_nonneg (by positivity) hβ.le

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCorridors2
