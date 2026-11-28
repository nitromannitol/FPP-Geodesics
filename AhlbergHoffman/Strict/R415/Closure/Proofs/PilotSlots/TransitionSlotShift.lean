/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots.OptionShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots.PrimarySlotShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.TransitionShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.TransitionHits
import Mathlib.Tactic

/-! # The transition pieces under the slot shift

Let `θ` be the slot shift by `k` periods, `z = k • period o`, the baseline at `ω` the reindexed
translate of the baseline at `θ ω` (index shift `m`, clock raised by `k`) and the spare likewise
(index shift `mS`). The transition world of slot `j` at `θ ω` is that of slot `j + k` at `ω`
translated back by `z`, with no column offset and the same rows (`PilotReplacement.TransitionShift`).
* Its selected links have the same wall occurrences and translated walks (the selected
  code of `PilotOutput.SelectedShift` is covariant at every sample with `c = 0`), so its link chains are translated
  (`tChain_rel`).
* On the event where every transition meeting at `ω` is an actual window meeting, the
  meetings move by the roads' index shifts (`transitionMeeting_slotShift`; the default `(0, 0)`
  of `meetPair` is not covariant, which is why the event is needed), the total cuts by `m`
  (`CrossingShift.lean`), so both routes are translated, with spare occurrences moved by `mS`
  (`incomingRoute_rel`, `outgoingRoute_rel`).
* The bounded primary vertices are translated on every input (`OptionShift.lean`) and the
  marked spare cuts move by `mS`, so the arrival and departure tests correspond and the
  arrivals and departures are translated.
With the transition costs equal (`hT`), the tests correspond and the pieces are translated
(`transitionPieces_slotShift_of`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Deterministic.Slots AhlbergHoffman.Strict.R415.Recipes.Output

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The four transition meetings of slot `i` are actual window meetings (the transition hits, unfolded). -/
def TransitionMeetings (I : Run P p S) (o : Fin 2) (i : ℤ) (ω : I.Ω) : Prop :=
  (∃ a b, P1.windowMeeting (((i + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
      (((i + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
      (((i + 1 - i : ℤ) : ℝ) * Recipes.Primary.slope I + 0 -
        Closure.Improvement.wallHeight I (Closure.Improvement.transitionKey I o 0 i) (i + 1) ω -
        Recipes.Primary.heightRadius I)
      (((i + 1 - i : ℤ) : ℝ) * Recipes.Primary.slope I + 0 -
        Closure.Improvement.wallHeight I (Closure.Improvement.transitionKey I o 0 i) (i + 1) ω +
        Recipes.Primary.heightRadius I)
      (Closure.Improvement.baselineRoad I o ω,
        Links.wall I (Closure.Improvement.transitionKey I o 0 i) (i + 1) ω) a b) ∧
    (∃ a b, P1.windowMeeting (((i + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
      (((i + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
      (((i + 63 - i : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I -
        Closure.Improvement.wallHeight I (Closure.Improvement.transitionKey I o 0 i) (i + 63) ω -
        Recipes.Primary.heightRadius I)
      (((i + 63 - i : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I -
        Closure.Improvement.wallHeight I (Closure.Improvement.transitionKey I o 0 i) (i + 63) ω +
        Recipes.Primary.heightRadius I)
      (Closure.Improvement.spareRoad I o ω,
        Links.wall I (Closure.Improvement.transitionKey I o 0 i) (i + 63) ω) a b) ∧
    (∃ a b, P1.windowMeeting (((i - 63 + 1 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
      (((i - 63 + 1 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
      (((i - 63 + 1 - i : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I -
        Closure.Improvement.wallHeight I (Closure.Improvement.transitionKey I o 1 i) (i - 63 + 1) ω -
        Recipes.Primary.heightRadius I)
      (((i - 63 + 1 - i : ℤ) : ℝ) * Recipes.Primary.slope I + 10 * Recipes.Primary.slope I -
        Closure.Improvement.wallHeight I (Closure.Improvement.transitionKey I o 1 i) (i - 63 + 1) ω +
        Recipes.Primary.heightRadius I)
      (Closure.Improvement.spareRoad I o ω,
        Links.wall I (Closure.Improvement.transitionKey I o 1 i) (i - 63 + 1) ω) a b) ∧
    (∃ a b, P1.windowMeeting (((i - 63 + 63 : ℤ) : ℝ) - Recipes.Primary.cutRadius I)
      (((i - 63 + 63 : ℤ) : ℝ) + Recipes.Primary.cutRadius I)
      (((i - 63 + 63 - i : ℤ) : ℝ) * Recipes.Primary.slope I + 0 -
        Closure.Improvement.wallHeight I (Closure.Improvement.transitionKey I o 1 i) (i - 63 + 63) ω -
        Recipes.Primary.heightRadius I)
      (((i - 63 + 63 - i : ℤ) : ℝ) * Recipes.Primary.slope I + 0 -
        Closure.Improvement.wallHeight I (Closure.Improvement.transitionKey I o 1 i) (i - 63 + 63) ω +
        Recipes.Primary.heightRadius I)
      (Closure.Improvement.baselineRoad I o ω,
        Links.wall I (Closure.Improvement.transitionKey I o 1 i) (i - 63 + 63) ω) a b)

/-- Transition walls of slot `i + k` at `ω` are those of slot `i` at the shifted sample,
translated by `z`, with the same occurrence labels. -/
theorem transWall_hv (I : Run P p S) (o side : Fin 2) (k : ℤ) (ω : I.Ω) (i J₁ J : ℤ)
    (hJ : J₁ = J + k) (q : ℤ) :
    (Closure.Improvement.transitionWall I o side (i + k) J₁ ω).1.1 (q + 0) =
      (Closure.Improvement.transitionWall I o side i J (Recipes.Output.slotShift I o k ω)).1.1 q +
        k • I.periods o := by
  subst hJ
  simp only [Closure.Improvement.transitionWall, add_zero]
  rw [PilotReplacement.wall_trans_slotShift I o side k i J ω]
  simp only [P1.translateRoad, neg_add_cancel_right]

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-! ### Selected links -/

/-- **Selected links of a world and of its shifted key correspond**: the same wall occurrences
and translated walks, or absent on both sides. -/
theorem selectedLink_rel (I : Run P p S) (o : Fin 2) (k c : ℤ) {w : WorldKey}
    (ho : Gauges.orientation w = o)
    (ho' : Gauges.orientation (PilotOutput.keyShift I o k w) = o)
    (horigin : Gauges.origin (PilotOutput.keyShift I o k w) =
      Gauges.origin w + (k - c) • I.periods o)
    (hkind : (PilotOutput.keyShift I o k w).1 = w.1) (J : ℤ) (y : ℝ) (ω : I.Ω) :
    Option.Rel (fun q q' => q.1 = q'.1 ∧ SIShift (k • I.periods o) q.2 q'.2)
      (Closure.Output.selectedLink hPF hp hMoment hμ I (PilotOutput.keyShift I o k w) (J + k)
        (y + (I.plan.g.s : ℝ) * c) ω)
      (Closure.Output.selectedLink hPF hp hMoment hμ I w J y (Recipes.Output.slotShift I o k ω)) := by
  have hsel := PilotOutput.selectedCode_slotShift I o k c ho ho' horigin hkind hPF hp hMoment hμ J
    y ω
  unfold Closure.Output.selectedLink
  rw [hsel]
  rcases Closure.Output.selectedCode hPF hp hMoment hμ I (PilotOutput.keyShift I o k w) (J + k)
      (y + (I.plan.g.s : ℝ) * c) ω with _ | κ
  · exact Option.Rel.none
  simp only [Option.bind_some]
  have helig := PilotOutput.vertexEligible_slotShift I o k c ho ho' horigin hkind J y ω κ
  have habs := PilotOutput.absCode_slotShift I o k c ho ho' horigin hkind J y ω κ
  by_cases he : Closure.Output.VertexEligible I (PilotOutput.keyShift I o k w) (J + k)
      (y + (I.plan.g.s : ℝ) * c) ω κ
  · have he' := helig.mpr he
    rw [dite_eq_left he, dite_eq_left he']
    have hpair : ((Closure.Output.absCode I (PilotOutput.keyShift I o k w) (J + k)
          (y + (I.plan.g.s : ℝ) * c) ω κ).1,
        (Closure.Output.absCode I (PilotOutput.keyShift I o k w) (J + k)
          (y + (I.plan.g.s : ℝ) * c) ω κ).2.1) =
        ((Closure.Output.absCode I w J y (Recipes.Output.slotShift I o k ω) κ).1,
          (Closure.Output.absCode I w J y (Recipes.Output.slotShift I o k ω) κ).2.1) := by
      rw [habs]
    refine Option.Rel.some ⟨hpair, ?_⟩
    apply walkShift_of_support
    rw [he.choose_spec.choose_spec.1, he'.choose_spec.choose_spec.1, habs, List.map_map]
    conv_lhs => rw [← List.map_id (Closure.Output.absCode I (PilotOutput.keyShift I o k w) (J + k)
      (y + (I.plan.g.s : ℝ) * c) ω κ).2.2]
    congr 1
    funext v
    simp only [Function.comp_apply, id, neg_add_cancel_right]
  · rw [dite_eq_right he, dite_eq_right (mt helig.mp he)]
    exact Option.Rel.none

/-- The selected links of the transition world of slot `i + k` at `ω` and of slot `i` at the
shifted sample correspond (no column offset). -/
theorem tLink_rel (I : Run P p S) (o side : Fin 2) (k : ℤ) (ω : I.Ω) (i J₁ J : ℤ)
    (hJ : J₁ = J + k) (y : ℝ) :
    Option.Rel (fun q q' => q.1 = q'.1 ∧ SIShift (k • I.periods o) q.2 q'.2)
      (Closure.Output.tLink hPF hp hMoment hμ I o side (i + k) J₁ y ω)
      (Closure.Output.tLink hPF hp hMoment hμ I o side i J y (Recipes.Output.slotShift I o k ω)) := by
  subst hJ
  have hkey : PilotOutput.keyShift I o k (Closure.Improvement.transitionKey I o side i) =
      Closure.Improvement.transitionKey I o side (i + k) :=
    PilotReplacement.transitionKey_slotShift I o side k i
  have ho := PilotReplacement.orientation_transitionKey I o side i
  have ho' : Gauges.orientation (PilotOutput.keyShift I o k
      (Closure.Improvement.transitionKey I o side i)) = o := by
    rw [hkey]
    exact PilotReplacement.orientation_transitionKey I o side (i + k)
  have horigin : Gauges.origin (PilotOutput.keyShift I o k
      (Closure.Improvement.transitionKey I o side i)) =
      Gauges.origin (Closure.Improvement.transitionKey I o side i) + (k - 0) • I.periods o := by
    rw [hkey]
    unfold Closure.Improvement.transitionKey Gauges.transitionWorld
    rw [Gauges.origin_worldKey, Gauges.origin_worldKey, sub_zero, add_zsmul]
  have hkind : (PilotOutput.keyShift I o k (Closure.Improvement.transitionKey I o side i)).1 =
      (Closure.Improvement.transitionKey I o side i).1 := by
    rw [hkey]
    rfl
  have h := selectedLink_rel hPF hp hMoment hμ I o k 0 ho ho' horigin hkind J y ω
  rw [hkey, Int.cast_zero, mul_zero, add_zero] at h
  exact h

/-- The link chains of the transition world of slot `i + k` at `ω` and of slot `i` at the
shifted sample correspond. -/
theorem tChain_rel (I : Run P p S) (o side : Fin 2) (k : ℤ) (ω : I.Ω) (i K₁ K : ℤ)
    (hK : K₁ = K + k) (row row' : ℤ → ℝ) (hrow : ∀ J₁ J, J₁ = J + k → row J₁ = row' J) :
    ∀ n, Option.Rel
      (fun c c' => c.1 = c'.1 ∧ c.2.1 = c'.2.1 ∧ SIShift (k • I.periods o) c.2.2 c'.2.2)
      (Closure.Output.tChain hPF hp hMoment hμ I o side (i + k) K₁ row ω n)
      (Closure.Output.tChain hPF hp hMoment hμ I o side i K row'
        (Recipes.Output.slotShift I o k ω) n)
  | 0 => by
    have hJ : K₁ + 1 = (K + 1) + k := by rw [hK]; ring
    simp only [Closure.Output.tChain]
    rw [hrow _ _ hJ]
    exact rel_map (tLink_rel hPF hp hMoment hμ I o side k ω i _ _ hJ _)
      fun x y h => ⟨h.1, h.1, h.2⟩
  | n + 1 => by
    have hJ : K₁ + 1 + ((n + 1 : ℕ) : ℤ) = (K + 1 + ((n + 1 : ℕ) : ℤ)) + k := by rw [hK]; ring
    simp only [Closure.Output.tChain]
    refine rel_bind (tChain_rel I o side k ω i K₁ K hK row row' hrow n) fun c c' hc => ?_
    rw [hrow _ _ hJ]
    refine rel_bind (tLink_rel hPF hp hMoment hμ I o side k ω i _ _ hJ _) fun l l' hl => ?_
    refine rel_bind (forwardSI_rel _ _ 0 (k • I.periods o)
      (transWall_hv I o side k ω i _ _ hJ) (a := c'.2.1.2) (b := l'.1.1)
      (by rw [hc.2.1, add_zero]) (by rw [hl.1, add_zero])) fun arm arm' harm => ?_
    exact rel_map (chainSI_rel hc.2.2 (.cons harm (.cons hl.2 .nil))) fun x y h => ⟨hc.1, hl.1, h⟩

/-! ### Routes, arrivals and departures -/

section Shift

variable (I : Run P p S) (o : Fin 2) (k : ℤ) (ω : I.Ω) (m mS : ℤ)
  (hv : ∀ i, (Closure.Improvement.baselineRoad I o ω).1.1 (i + m) =
    (Closure.Improvement.baselineRoad I o (Recipes.Output.slotShift I o k ω)).1.1 i +
      k • I.periods o)
  (hc : ∀ t : ℝ, (Closure.Improvement.baselineRoad I o ω).1.2 (t + m) =
    (Closure.Improvement.baselineRoad I o (Recipes.Output.slotShift I o k ω)).1.2 t + k)
  (hvS : ∀ q : ℤ, (Closure.Improvement.spareRoad I o ω).1.1 (q + mS) =
    (Closure.Improvement.spareRoad I o (Recipes.Output.slotShift I o k ω)).1.1 q + k • I.periods o)
  (hcS : ∀ t : ℝ, (Closure.Improvement.spareRoad I o ω).1.2 (t + mS) =
    (Closure.Improvement.spareRoad I o (Recipes.Output.slotShift I o k ω)).1.2 t + k)
  (hhit : ∀ i, TransitionMeetings I o i ω)
include hv hc hvS hcS hhit

omit hvS hcS hhit in
theorem totalCut_reindex (i₁ i : ℤ) (hi : i₁ = i + k) :
    Closure.Output.totalCut I o i₁ ω =
      Closure.Output.totalCut I o i (Recipes.Output.slotShift I o k ω) + m :=
  cut_reindex (R := Closure.Improvement.baselineRoad I o ω)
    (R' := Closure.Improvement.baselineRoad I o (Recipes.Output.slotShift I o k ω))
    (W := Closure.Output.walls I o ω)
    (W' := Closure.Output.walls I o (Recipes.Output.slotShift I o k ω))
    (o := Closure.Output.offsets I o ω)
    (o' := Closure.Output.offsets I o (Recipes.Output.slotShift I o k ω)) m k (k • I.periods o)
    (Recipes.Primary.slope I) (Recipes.Primary.cutRadius I) (Recipes.Primary.heightRadius I) hv hc
    (fun i₁ i hi u => walls_reindex I o k ω i₁ i hi u) (fun i₁ i hi => walls_clock I o k ω i₁ i hi)
    (fun i₁ i hi => offsets_reindex I o k ω i₁ i hi) i₁ i hi

omit hvS hcS hhit in
/-- The bounded primary vertices are translated on every input. -/
theorem primaryVertex_reindex (i₁ i : ℤ) (hi : i₁ = i + k) :
    (Closure.Output.primaryVertex I o i₁ ω).val =
      (Closure.Output.primaryVertex I o i (Recipes.Output.slotShift I o k ω)).val +
        k • I.periods o := by
  subst hi
  exact boundedVertex_reindex I o _ _ i k (cutVertex_reindex I o k ω m hv hc i)

/-- **The incoming routes are translated**, with the spare occurrence moved by `mS`. -/
theorem incomingRoute_rel (j : ℤ) :
    Option.Rel (fun q q' => q.1 = q'.1 + mS ∧ SIShift (k • I.periods o) q.2 q'.2)
      (Closure.Output.incomingRoute hPF hp hMoment hμ I o (j + k) ω)
      (Closure.Output.incomingRoute hPF hp hMoment hμ I o j (Recipes.Output.slotShift I o k ω)) := by
  have hfirst := PilotReplacement.transitionMeeting_slotShift I o 0 k ω m hv hc 0 j (j + 1)
    (j + k + 1) (by ring) (hhit (j + k)).1
  have hlast := PilotReplacement.transitionMeeting_slotShift I o 0 k ω mS hvS hcS
    (10 * Recipes.Primary.slope I) j (j + 63) (j + k + 63) (by ring) (hhit (j + k)).2.1
  unfold Closure.Output.incomingRoute
  dsimp only
  rw [hfirst, hlast]
  refine rel_bind (tChain_rel hPF hp hMoment hμ I o 0 k ω j (j + k) j rfl
    (Closure.Improvement.transitionRow I 0 (j + k)) (Closure.Improvement.transitionRow I 0 j)
    (fun J₁ J hJ => by subst hJ; exact PilotReplacement.transitionRow_add I 0 j k J) 61)
    fun c c' hcc => ?_
  refine rel_bind (forwardSI_rel _ _ m (k • I.periods o) hv
    (totalCut_reindex I o k ω m hv hc (j + k) j rfl)
    (by rw [Prod.fst_add])) fun p₀ p₀' h₀ => ?_
  refine rel_bind (forwardSI_rel _ _ 0 (k • I.periods o)
    (transWall_hv I o 0 k ω j (j + k + 1) (j + 1) (by ring))
    (by simp only [Prod.snd_add, add_zero]) (by rw [hcc.1, add_zero])) fun p₁ p₁' h₁ => ?_
  refine rel_bind (forwardSI_rel _ _ 0 (k • I.periods o)
    (transWall_hv I o 0 k ω j (j + k + 63) (j + 63) (by ring))
    (by rw [hcc.2.1, add_zero]) (by simp only [Prod.snd_add, add_zero])) fun pₑ pₑ' hₑ => ?_
  exact rel_map (chainSI_rel h₀ (.cons h₁ (.cons hcc.2.2 (.cons hₑ .nil))))
    fun r r' hr => ⟨by rw [Prod.fst_add], hr⟩

/-- **The outgoing routes are translated**, with the spare occurrence moved by `mS`. -/
theorem outgoingRoute_rel (j : ℤ) :
    Option.Rel (fun q q' => q.1 = q'.1 + mS ∧ SIShift (k • I.periods o) q.2 q'.2)
      (Closure.Output.outgoingRoute hPF hp hMoment hμ I o (j + k) ω)
      (Closure.Output.outgoingRoute hPF hp hMoment hμ I o j (Recipes.Output.slotShift I o k ω)) := by
  have hfirst := PilotReplacement.transitionMeeting_slotShift I o 1 k ω mS hvS hcS
    (10 * Recipes.Primary.slope I) j (j - 63 + 1) (j + k - 63 + 1) (by ring) (hhit (j + k)).2.2.1
  have hlast := PilotReplacement.transitionMeeting_slotShift I o 1 k ω m hv hc 0 j (j - 63 + 63)
    (j + k - 63 + 63) (by ring) (hhit (j + k)).2.2.2
  unfold Closure.Output.outgoingRoute
  dsimp only
  rw [hfirst, hlast]
  refine rel_bind (tChain_rel hPF hp hMoment hμ I o 1 k ω j (j + k - 63) (j - 63) (by ring)
    (Closure.Improvement.transitionRow I 1 (j + k)) (Closure.Improvement.transitionRow I 1 j)
    (fun J₁ J hJ => by subst hJ; exact PilotReplacement.transitionRow_add I 1 j k J) 61)
    fun c c' hcc => ?_
  refine rel_bind (forwardSI_rel _ _ 0 (k • I.periods o)
    (transWall_hv I o 1 k ω j (j + k - 63 + 1) (j - 63 + 1) (by ring))
    (by simp only [Prod.snd_add, add_zero]) (by rw [hcc.1, add_zero])) fun p₁ p₁' h₁ => ?_
  refine rel_bind (forwardSI_rel _ _ 0 (k • I.periods o)
    (transWall_hv I o 1 k ω j (j + k - 63 + 63) (j - 63 + 63) (by ring))
    (by rw [hcc.2.1, add_zero]) (by simp only [Prod.snd_add, add_zero])) fun pₑ pₑ' hₑ => ?_
  refine rel_bind (forwardSI_rel _ _ m (k • I.periods o) hv (by rw [Prod.fst_add])
    (totalCut_reindex I o k ω m hv hc (j + k + 1) (j + 1) (by ring)))
    fun p_b p_b' h_b => ?_
  exact rel_map (chainSI_rel h₁ (.cons hcc.2.2 (.cons hₑ (.cons h_b .nil))))
    fun r r' hr => ⟨by rw [Prod.fst_add], hr⟩

omit hv hc hvS hhit in
theorem spareCut_reindex (a₁ a : ℤ) (ha : a₁ = a + k) :
    cutParameter (Closure.Improvement.spareRoad I o ω) (a₁ : ℝ) =
      cutParameter (Closure.Improvement.spareRoad I o (Recipes.Output.slotShift I o k ω)) (a : ℝ) +
        mS := by
  rw [show (a₁ : ℝ) = (a : ℝ) + (k : ℝ) by rw [ha]; push_cast; ring]
  exact PilotReplacement.cutParameter_reindex mS k hcS (a : ℝ)

/-- **The incoming arrivals are translated.** -/
theorem incomingArrival_rel (j : ℤ) :
    Option.Rel (fun A A' => A.occurrence = A'.occurrence + mS ∧
        WalkShift A.path A'.path (k • I.periods o))
      (Closure.Output.incomingArrival hPF hp hMoment hμ I o (j + k) ω)
      (Closure.Output.incomingArrival hPF hp hMoment hμ I o j
        (Recipes.Output.slotShift I o k ω)) := by
  unfold Closure.Output.incomingArrival
  refine rel_bind (incomingRoute_rel hPF hp hMoment hμ I o k ω m mS hv hc hvS hcS hhit j)
    fun q q' hq => ?_
  have hpv := primaryVertex_reindex I o k ω m hv hc (j + k) j rfl
  have hcut := spareCut_reindex I o k ω mS hcS (j + k + (Deterministic.Slots.transitionLength : ℤ))
    (j + (Deterministic.Slots.transitionLength : ℤ)) (by ring)
  have hiff : (q.2.start = (Closure.Output.primaryVertex I o (j + k) ω).val ∧
      q.2.finish = (Closure.Improvement.spareRoad I o ω).1.1 q.1 ∧
      (q.1 : ℝ) ≤ cutParameter (Closure.Improvement.spareRoad I o ω)
        ((j + k + (Deterministic.Slots.transitionLength : ℤ) : ℤ) : ℝ)) ↔
      (q'.2.start = (Closure.Output.primaryVertex I o j (Recipes.Output.slotShift I o k ω)).val ∧
        q'.2.finish = (Closure.Improvement.spareRoad I o (Recipes.Output.slotShift I o k ω)).1.1 q'.1 ∧
        (q'.1 : ℝ) ≤ cutParameter (Closure.Improvement.spareRoad I o
          (Recipes.Output.slotShift I o k ω)) ((j + (Deterministic.Slots.transitionLength : ℤ) : ℤ) : ℝ)) := by
    rw [hq.2.start, hq.2.finish, hpv, hq.1, hvS, hcut]
    push_cast
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨add_right_cancel h1, add_right_cancel h2, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by rw [h1], by rw [h2], by linarith⟩
  by_cases h' : q'.2.start = (Closure.Output.primaryVertex I o j
        (Recipes.Output.slotShift I o k ω)).val ∧
      q'.2.finish = (Closure.Improvement.spareRoad I o (Recipes.Output.slotShift I o k ω)).1.1 q'.1 ∧
      (q'.1 : ℝ) ≤ cutParameter (Closure.Improvement.spareRoad I o
        (Recipes.Output.slotShift I o k ω)) ((j + (Deterministic.Slots.transitionLength : ℤ) : ℤ) : ℝ)
  · rw [dite_eq_left (hiff.mpr h'), dite_eq_left h']
    exact Option.Rel.some ⟨hq.1, (WalkShift.copy_left _ _).mpr ((WalkShift.copy_right _ _).mpr hq.2)⟩
  · rw [dite_eq_right (mt hiff.mp h'), dite_eq_right h']
    exact Option.Rel.none

/-- **The outgoing departures are translated.** -/
theorem outgoingDeparture_rel (j : ℤ) :
    Option.Rel (fun D D' => D.occurrence = D'.occurrence + mS ∧
        WalkShift D.suffix D'.suffix (k • I.periods o))
      (Closure.Output.outgoingDeparture hPF hp hMoment hμ I o (j + k) ω)
      (Closure.Output.outgoingDeparture hPF hp hMoment hμ I o j
        (Recipes.Output.slotShift I o k ω)) := by
  unfold Closure.Output.outgoingDeparture
  refine rel_bind (outgoingRoute_rel hPF hp hMoment hμ I o k ω m mS hv hc hvS hcS hhit j)
    fun q q' hq => ?_
  have hpv := primaryVertex_reindex I o k ω m hv hc (j + k + 1) (j + 1) (by ring)
  have hcut := spareCut_reindex I o k ω mS hcS (j + k + 1 - (Deterministic.Slots.transitionLength : ℤ))
    (j + 1 - (Deterministic.Slots.transitionLength : ℤ)) (by ring)
  have hiff : (q.2.start = (Closure.Improvement.spareRoad I o ω).1.1 q.1 ∧
      q.2.finish = (Closure.Output.primaryVertex I o (j + k + 1) ω).val ∧
      cutParameter (Closure.Improvement.spareRoad I o ω)
        ((j + k + 1 - (Deterministic.Slots.transitionLength : ℤ) : ℤ) : ℝ) ≤ (q.1 : ℝ)) ↔
      (q'.2.start = (Closure.Improvement.spareRoad I o (Recipes.Output.slotShift I o k ω)).1.1 q'.1 ∧
        q'.2.finish = (Closure.Output.primaryVertex I o (j + 1)
          (Recipes.Output.slotShift I o k ω)).val ∧
        cutParameter (Closure.Improvement.spareRoad I o (Recipes.Output.slotShift I o k ω))
          ((j + 1 - (Deterministic.Slots.transitionLength : ℤ) : ℤ) : ℝ) ≤ (q'.1 : ℝ)) := by
    rw [hq.2.start, hq.2.finish, hpv, hq.1, hvS, hcut]
    push_cast
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨add_right_cancel h1, add_right_cancel h2, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by rw [h1], by rw [h2], by linarith⟩
  by_cases h' : q'.2.start =
        (Closure.Improvement.spareRoad I o (Recipes.Output.slotShift I o k ω)).1.1 q'.1 ∧
      q'.2.finish = (Closure.Output.primaryVertex I o (j + 1)
        (Recipes.Output.slotShift I o k ω)).val ∧
      cutParameter (Closure.Improvement.spareRoad I o (Recipes.Output.slotShift I o k ω))
        ((j + 1 - (Deterministic.Slots.transitionLength : ℤ) : ℤ) : ℝ) ≤ (q'.1 : ℝ)
  · rw [dite_eq_left (hiff.mpr h'), dite_eq_left h']
    exact Option.Rel.some ⟨hq.1, (WalkShift.copy_left _ _).mpr ((WalkShift.copy_right _ _).mpr hq.2)⟩
  · rw [dite_eq_right (mt hiff.mp h'), dite_eq_right h']
    exact Option.Rel.none

end Shift

/-! ### The transition pieces under the slot shift -/

/-- **The transition pieces under the slot shift**, on the event where every transition meeting is
an actual window meeting. -/
theorem transitionPieces_slotShift_of (I : Run P p S) (hI : Closure.Improvement.Side I)
    (o : Fin 2) (k : ℤ) :
    ∀ᵐ ω ∂I.Q F, ∀ (mS m : ℤ)
      (_hv : ∀ i, (Closure.Improvement.baselineRoad I o ω).1.1 (i + m) =
        (Closure.Improvement.baselineRoad I o (Recipes.Output.slotShift I o k ω)).1.1 i +
          k • I.periods o)
      (_hc : ∀ t : ℝ, (Closure.Improvement.baselineRoad I o ω).1.2 (t + m) =
        (Closure.Improvement.baselineRoad I o (Recipes.Output.slotShift I o k ω)).1.2 t + k)
      (_hvS : ∀ q : ℤ, (Closure.Improvement.spareRoad I o ω).1.1 (q + mS) =
        (Closure.Improvement.spareRoad I o (Recipes.Output.slotShift I o k ω)).1.1 q +
          k • I.periods o)
      (_hcS : ∀ t : ℝ, (Closure.Improvement.spareRoad I o ω).1.2 (t + mS) =
        (Closure.Improvement.spareRoad I o (Recipes.Output.slotShift I o k ω)).1.2 t + k)
      (_hT : ∀ (side : Fin 2) (j : ℤ),
        Closure.Improvement.transition hPF hp hMoment hμ I o side (j + k) ω =
          Closure.Improvement.transition hPF hp hMoment hμ I o side j
            (Recipes.Output.slotShift I o k ω)),
      (∀ j : ℤ, Closure.Output.incomingTest hPF hp hMoment hμ I o
          (Recipes.Output.slotShift I o k ω) j ↔
        Closure.Output.incomingTest hPF hp hMoment hμ I o ω (j + k)) ∧
      (∀ j : ℤ, Closure.Output.outgoingTest hPF hp hMoment hμ I o
          (Recipes.Output.slotShift I o k ω) j ↔
        Closure.Output.outgoingTest hPF hp hMoment hμ I o ω (j + k)) ∧
      (∀ (j j' : ℤ) (h : Closure.Output.incomingTest hPF hp hMoment hμ I o ω j)
        (h' : Closure.Output.incomingTest hPF hp hMoment hμ I o
          (Recipes.Output.slotShift I o k ω) j'), j = j' + k →
        ((Closure.Output.pieces hPF hp hMoment hμ I o ω).incoming j h).occurrence =
            ((Closure.Output.pieces hPF hp hMoment hμ I o
              (Recipes.Output.slotShift I o k ω)).incoming j' h').occurrence + mS ∧
          WalkShift ((Closure.Output.pieces hPF hp hMoment hμ I o ω).incoming j h).path
            ((Closure.Output.pieces hPF hp hMoment hμ I o
              (Recipes.Output.slotShift I o k ω)).incoming j' h').path (k • I.periods o)) ∧
      ∀ (j j' : ℤ) (h : Closure.Output.outgoingTest hPF hp hMoment hμ I o ω j)
        (h' : Closure.Output.outgoingTest hPF hp hMoment hμ I o
          (Recipes.Output.slotShift I o k ω) j'), j = j' + k →
        ((Closure.Output.pieces hPF hp hMoment hμ I o ω).outgoing j h).occurrence =
            ((Closure.Output.pieces hPF hp hMoment hμ I o
              (Recipes.Output.slotShift I o k ω)).outgoing j' h').occurrence + mS ∧
          WalkShift ((Closure.Output.pieces hPF hp hMoment hμ I o ω).outgoing j h).suffix
            ((Closure.Output.pieces hPF hp hMoment hμ I o
              (Recipes.Output.slotShift I o k ω)).outgoing j' h').suffix (k • I.periods o) := by
  filter_upwards [PilotPrimary.ae_transitionHit I hPF hI o] with ω hω
  intro mS m hv hc hvS hcS hT
  have hhit : ∀ i, TransitionMeetings I o i ω :=
    fun i => ⟨(hω 0 i).1, (hω 0 i).2, (hω 1 i).1, (hω 1 i).2⟩
  have hin := incomingArrival_rel hPF hp hMoment hμ I o k ω m mS hv hc hvS hcS hhit
  have hout := outgoingDeparture_rel hPF hp hMoment hμ I o k ω m mS hv hc hvS hcS hhit
  refine ⟨fun j => ?_, fun j => ?_, fun j j' h h' hj => ?_, fun j j' h h' hj => ?_⟩
  · unfold Closure.Output.incomingTest
    rw [← hT 0 j, rel_isSome (hin j)]
  · unfold Closure.Output.outgoingTest
    rw [← hT 1 j, rel_isSome (hout j)]
  · subst hj
    exact rel_get (hin j') h.2 h'.2
  · subst hj
    exact rel_get (hout j') h.2 h'.2

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots
