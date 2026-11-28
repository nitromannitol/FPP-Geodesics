/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Defs.CommonGauge
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.RoadReuse
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.WorldLocal
import Mathlib.Tactic

/-! # The exchange of two comparison worlds

`comparisonSwap w₀ w` exchanges, edge by edge, the coordinate read by `w₀`'s environment with
the one read by `w`'s. Its four properties:
* it permutes independent coordinates of equal laws, so it preserves the world law
  (`measurePreserving_comparisonSwap`);
* it turns `w`'s environment into `w₀`'s (`environment_comparisonSwap`);
* it fixes the common coordinates of the preserved copy: the retained band of the generating
  completion `pw` lies in the retained sets of both comparison worlds, `pw` differs from both, and
  seeds and phases are never moved (`comparisonSwap_fixes`);
* both comparison worlds reuse `pw` for the preserved copy (`RoadReuse`). That road reads only
  `pw`'s coordinates, so the anchors agree (`commonCompletion_exchange_of`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### The coordinate permutation -/

/-- The coordinate read by `comparisonSwap`. -/
def swapIndex (I : Run P p S) (w₀ w : WorldKey) : I.Coord → I.Coord
  | .inl (key, e) => .inl (Equiv.swap
      (if e ∈ Gauges.retained I w₀ then none else some w₀)
      (if e ∈ Gauges.retained I w then none else some w) key, e)
  | .inr r => .inr r

theorem swapIndex_swapIndex (I : Run P p S) (w₀ w : WorldKey) (q : I.Coord) :
    swapIndex I w₀ w (swapIndex I w₀ w q) = q := by
  rcases q with ⟨key, e⟩ | r
  · simp only [swapIndex, Equiv.swap_apply_self]
  · rfl

theorem swapIndex_injective (I : Run P p S) (w₀ w : WorldKey) :
    Function.Injective (swapIndex I w₀ w) :=
  Function.LeftInverse.injective (swapIndex_swapIndex I w₀ w)

/-- The (trivial) identification of the sample spaces of a coordinate and its image. -/
def swapCast (I : Run P p S) (w₀ w : WorldKey) (q : I.Coord) :
    Sample I.U (swapIndex I w₀ w q) ≃ᵐ Sample I.U q := by
  rcases q with q | q <;> exact MeasurableEquiv.refl _

theorem comparisonSwap_eq (I : Run P p S) (w₀ w : WorldKey) :
    comparisonSwap I w₀ w = fun ω q => swapCast I w₀ w q (ω (swapIndex I w₀ w q)) := by
  funext ω q
  rcases q with ⟨key, e⟩ | r <;> rfl

section Law

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- **The exchange preserves the world law.** -/
theorem measurePreserving_comparisonSwap (I : Run P p S) (w₀ w : WorldKey) :
    MeasurePreserving (comparisonSwap I w₀ w) (I.Q F) (I.Q F) := by
  rw [comparisonSwap_eq]
  have hm (q : I.Coord) :
      Measurable (fun ω : I.Ω => swapCast I w₀ w q (ω (swapIndex I w₀ w q))) :=
    (swapCast I w₀ w q).measurable.comp (measurable_pi_apply _)
  have hi := (iIndepFun_infinitePi
    (P := World.coordinateLaw I.U I.periods I.plan.phaseSize F)
    (X := fun _ x => x) (fun _ => measurable_id)).precomp (swapIndex_injective I w₀ w)
  have hc := hi.comp (fun q => swapCast I w₀ w q) (fun q => (swapCast I w₀ w q).measurable)
  refine ⟨measurable_pi_iff.mpr hm, ?_⟩
  have he : (I.Q F).map (fun ω q => swapCast I w₀ w q (ω (swapIndex I w₀ w q))) =
      Measure.infinitePi (fun q => (I.Q F).map
        (fun ω : I.Ω => swapCast I w₀ w q (ω (swapIndex I w₀ w q)))) :=
    hc.map_fun_eq_infinitePi_map hm
  rw [he]
  change Measure.infinitePi _ = Measure.infinitePi _
  congr 1
  funext q
  rcases q with ⟨key, e⟩ | (⟨r, j⟩ | ⟨w', x⟩)
  · exact Measure.infinitePi_map_eval _ _
  · exact Measure.infinitePi_map_eval _ _
  · exact Measure.infinitePi_map_eval _ _

end Law

/-- **The exchange turns `w`'s environment into `w₀`'s.** -/
theorem environment_comparisonSwap (I : Run P p S) (w₀ w : WorldKey) (ω : I.Ω) :
    Gauges.environment I w (comparisonSwap I w₀ w ω) = Gauges.environment I w₀ ω := by
  funext e
  simp only [Gauges.environment, World.environment, World.environmentCoordinate, comparisonSwap]
  exact congrArg (fun k : Option WorldKey => ω (.inl (k, e))) (Equiv.swap_apply_right _ _)

/-- The exchange fixes the common coordinates of a completion whose band both worlds retain. -/
theorem comparisonSwap_fixes (I : Run P p S) (w₀ w pw : WorldKey)
    (c : RoadCopy I.periods I.plan.phaseSize)
    (h₀ : Gauges.retained I pw ⊆ Gauges.retained I w₀)
    (h₁ : Gauges.retained I pw ⊆ Gauges.retained I w) (hne₀ : pw ≠ w₀) (hne₁ : pw ≠ w)
    (ω : I.Ω) : ∀ q ∈ commonCoordinates I pw c, comparisonSwap I w₀ w ω q = ω q := by
  intro q hq
  rcases q with ⟨_ | w', e⟩ | (⟨r, j⟩ | ⟨w', x⟩)
  · have he₀ : e ∈ Gauges.retained I w₀ := h₀ hq
    have he₁ : e ∈ Gauges.retained I w := h₁ hq
    simp only [comparisonSwap]
    refine congrArg (fun k : Option WorldKey => ω (.inl (k, e))) ?_
    split_ifs
    simp_all
  · obtain ⟨rfl, -⟩ := hq
    have hk : Equiv.swap (if e ∈ Gauges.retained I w₀ then none else some w₀)
        (if e ∈ Gauges.retained I w then none else some w) (some w') = some w' := by
      apply Equiv.swap_apply_of_ne_of_ne
      · split_ifs
        · exact Option.some_ne_none _
        · exact fun h => hne₀ (Option.some.inj h)
      · split_ifs
        · exact Option.some_ne_none _
        · exact fun h => hne₁ (Option.some.inj h)
    simp only [comparisonSwap]
    exact congrArg (fun k : Option WorldKey => ω (.inl (k, e))) hk
  · rfl
  · exact absurd hq id

/-! ### Bands -/

theorem retained_mono (I : Run P p S) {w₁ w₂ : WorldKey}
    (h : Gauges.retainedRegion I w₁ ⊆ Gauges.retainedRegion I w₂) :
    Gauges.retained I w₁ ⊆ Gauges.retained I w₂ :=
  fun _ he x y hxy => ⟨h (he x y hxy).1, h (he x y hxy).2⟩

theorem meshPoint_snd_transition (I : Run P p S) (o side : Fin 2) (i : ℤ) (kind : WorldKind)
    (x : Plane) :
    (Gauges.meshPoint I (transitionKey I o side i) x).2 =
      (Gauges.meshPoint I (Gauges.worldKey kind o 0) x).2 := by
  rw [PilotPrimary.transitionKey_eq, PilotPrimary.meshPoint_snd_worldKey,
    PilotPrimary.meshPoint_snd_worldKey, smul_sub, map_sub, Pi.sub_apply,
    PilotPrimary.abFrame_periods_transverse, sub_zero, R418.toPlane_zero', sub_zero]

theorem mem_region_baselineKey (I : Run P p S) (o : Fin 2) {x : Plane}
    (hx : x ∈ Gauges.retainedRegion I (baselineKey o)) :
    |(Gauges.meshPoint I (baselineKey o) x).2| ≤ 4 * ((I.plan.g.s : ℝ) / 1000) := by
  have h0 : (baselineKey o).1 = WorldKind.primaryBaseline := rfl
  have h1 : WorldKind.primaryBaseline ≠ WorldKind.primary := by decide
  have h2 : ¬(WorldKind.primaryBaseline = WorldKind.spare ∨
      WorldKind.primaryBaseline = WorldKind.spareBaseline) := by decide
  simp only [Gauges.retainedRegion, h0, h1, h2, ↓reduceIte] at hx
  exact hx

theorem mem_region_spareKey (I : Run P p S) (o : Fin 2) {x : Plane}
    (hx : x ∈ Gauges.retainedRegion I (spareKey o)) :
    |(Gauges.meshPoint I (spareKey o) x).2 - 10 * (I.plan.g.s : ℝ)| ≤
      4 * ((I.plan.g.s : ℝ) / 1000) := by
  have h0 : (spareKey o).1 = WorldKind.spareBaseline := rfl
  have h1 : WorldKind.spareBaseline ≠ WorldKind.primary := by decide
  simp only [Gauges.retainedRegion, h0, h1, ↓reduceIte] at hx
  simpa using hx

theorem retained_baseline_primary (I : Run P p S) (o : Fin 2) :
    Gauges.retained I (baselineKey o) ⊆ Gauges.retained I (primaryKey o) := by
  have hs := PilotPrimary.slope_pos I
  refine retained_mono I (fun x hx => ?_)
  have h := abs_le.mp (mem_region_baselineKey I o hx)
  refine PilotPrimary.retainedRegion_primary I o 0 x (abs_le.mpr ?_)
  have he : (Gauges.meshPoint I (Gauges.worldKey WorldKind.primary o 0) x).2 =
      (Gauges.meshPoint I (baselineKey o) x).2 := by
    simp only [baselineKey, PilotPrimary.meshPoint_snd_worldKey]
  rw [he]
  constructor <;> linarith

theorem retained_baseline_transition (I : Run P p S) (o side : Fin 2) (i : ℤ) :
    Gauges.retained I (baselineKey o) ⊆ Gauges.retained I (transitionKey I o side i) := by
  have hs := PilotPrimary.slope_pos I
  refine retained_mono I (fun x hx => ?_)
  have h := abs_le.mp (mem_region_baselineKey I o hx)
  refine PilotPrimary.retainedRegion_transition I o side i x ?_
  rw [meshPoint_snd_transition I o side i WorldKind.primaryBaseline]
  change -3 * (I.plan.g.s : ℝ) ≤ (Gauges.meshPoint I (baselineKey o) x).2 ∧
    (Gauges.meshPoint I (baselineKey o) x).2 ≤ 13 * (I.plan.g.s : ℝ)
  constructor <;> linarith

theorem retained_spare_transition (I : Run P p S) (o side : Fin 2) (i : ℤ) :
    Gauges.retained I (spareKey o) ⊆ Gauges.retained I (transitionKey I o side i) := by
  have hs := PilotPrimary.slope_pos I
  refine retained_mono I (fun x hx => ?_)
  have h := abs_le.mp (mem_region_spareKey I o hx)
  refine PilotPrimary.retainedRegion_transition I o side i x ?_
  rw [meshPoint_snd_transition I o side i WorldKind.spareBaseline]
  change -3 * (I.plan.g.s : ℝ) ≤ (Gauges.meshPoint I (spareKey o) x).2 ∧
    (Gauges.meshPoint I (spareKey o) x).2 ≤ 13 * (I.plan.g.s : ℝ)
  constructor <;> linarith

/-! ### The exchange -/

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]

/-- The preserved copy's road read in a comparison world is its own road there. -/
theorem road_swap_eq (I : Run P p S) (w₀ w : WorldKey)
    (c : RoadCopy I.periods I.plan.phaseSize)
    (hfix : ∀ ω : I.Ω, ∀ q ∈ commonCoordinates I c.1.1 c, comparisonSwap I w₀ w ω q = ω q)
    (hw₀ : Gauges.trackingEdges I c ⊆ Gauges.retained I c.1.1 ∩ Gauges.retained I w₀)
    (hw : Gauges.trackingEdges I c ⊆ Gauges.retained I c.1.1 ∩ Gauges.retained I w) (ω : I.Ω) :
    Gauges.road I w c (comparisonSwap I w₀ w ω) = Gauges.road I w₀ c ω := by
  rw [PilotPrimary.road_eq_own_of_subset I w c hw, PilotPrimary.road_eq_own_of_subset I w₀ c hw₀]
  refine PilotReplacement.road_world_congr I c.1.1 c rfl (fun q hq => ?_) rfl
  rcases hq with ⟨e, rfl⟩ | ⟨r, j, rfl, -⟩
  · apply hfix ω
    unfold World.environmentCoordinate
    by_cases he : e ∈ Gauges.retained I c.1.1
    · simp only [he, ↓reduceIte]
      exact he
    · simp only [he, ↓reduceIte]
      exact ⟨rfl, he⟩
  · rfl

/-- **The exchange of two comparison worlds** preserves the law, fixes the common coordinates of
the preserved copy and turns the environment of `w` into that of `w₀`. -/
theorem commonCompletion_exchange_of (I : Run P p S) (hI : Side I) (o b : Fin 2) (w : WorldKey)
    (hw : w = comparisonWorld o b ∨ ∃ side i, w = transitionKey I o side i) :
    MeasurePreserving (comparisonSwap I (comparisonWorld o b) w) (I.Q F) (I.Q F) ∧
      ∀ ω : I.Ω,
        (∀ q ∈ commonCoordinates I (preservedWorld o b) (preservedCopy I o b),
          comparisonSwap I (comparisonWorld o b) w ω q = ω q) ∧
        Gauges.environment I w (comparisonSwap I (comparisonWorld o b) w ω) =
          Gauges.environment I (comparisonWorld o b) ω ∧
        ∀ k : ℤ,
          Gauges.anchor I (w, preservedCopy I o b, k, 0)
              (comparisonSwap I (comparisonWorld o b) w ω) =
            Gauges.anchor I (comparisonWorld o b, preservedCopy I o b, k, 0) ω := by
  -- the bands and tubes of the two comparison worlds
  have key : Gauges.retained I (preservedWorld o b) ⊆ Gauges.retained I (comparisonWorld o b) ∧
      Gauges.retained I (preservedWorld o b) ⊆ Gauges.retained I w ∧
      preservedWorld o b ≠ comparisonWorld o b ∧ preservedWorld o b ≠ w ∧
      (preservedCopy I o b).1.1 = preservedWorld o b ∧
      Gauges.trackingEdges I (preservedCopy I o b) ⊆
        Gauges.retained I (preservedCopy I o b).1.1 ∩ Gauges.retained I (comparisonWorld o b) ∧
      Gauges.trackingEdges I (preservedCopy I o b) ⊆
        Gauges.retained I (preservedCopy I o b).1.1 ∩ Gauges.retained I w := by
    obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · have hp : preservedWorld o 0 = baselineKey o := rfl
      have hc : comparisonWorld o 0 = primaryKey o := rfl
      have hpc : preservedCopy I o 0 = baselineCopy I o := rfl
      rw [hp, hc, hpc]
      have hne : baselineKey o ≠ primaryKey o := fun h => by
        have h' := congrArg Prod.fst h
        change WorldKind.primaryBaseline = WorldKind.primary at h'
        exact absurd h' (by decide)
      rcases hw with rfl | ⟨side, i, rfl⟩
      · exact ⟨retained_baseline_primary I o, retained_baseline_primary I o, hne, hne, rfl,
          Set.subset_inter (PilotPrimary.baseline_tube_own I hI o)
            (PilotPrimary.baseline_tube_primary I hI o),
          Set.subset_inter (PilotPrimary.baseline_tube_own I hI o)
            (PilotPrimary.baseline_tube_primary I hI o)⟩
      · refine ⟨retained_baseline_primary I o, retained_baseline_transition I o side i, hne,
          fun h => ?_, rfl,
          Set.subset_inter (PilotPrimary.baseline_tube_own I hI o)
            (PilotPrimary.baseline_tube_primary I hI o),
          Set.subset_inter (PilotPrimary.baseline_tube_own I hI o)
            (PilotPrimary.baseline_tube_transition I hI o side i)⟩
        have h1 := congrArg Prod.fst h
        change WorldKind.primaryBaseline =
          (if side = 0 then WorldKind.incoming else WorldKind.outgoing) at h1
        split_ifs at h1 <;> exact absurd h1 (by decide)
    · have hp : preservedWorld o 1 = spareKey o := rfl
      have hc : comparisonWorld o 1 = spareComparisonKey o := rfl
      have hpc : preservedCopy I o 1 = spareCopy I o := rfl
      rw [hp, hc, hpc]
      have hne : spareKey o ≠ spareComparisonKey o := fun h => by
        have h' := congrArg Prod.fst h
        change WorldKind.spareBaseline = WorldKind.spare at h'
        exact absurd h' (by decide)
      have hcmp : Gauges.retained I (spareKey o) ⊆ Gauges.retained I (spareComparisonKey o) := by
        rw [PilotPrimary.retained_spareComparison]
      have htc : Gauges.trackingEdges I (spareCopy I o) ⊆
          Gauges.retained I (spareCopy I o).1.1 ∩ Gauges.retained I (spareComparisonKey o) := by
        rw [PilotPrimary.retained_spareComparison]
        exact Set.subset_inter (PilotPrimary.spare_tube_own I hI o)
          (PilotPrimary.spare_tube_own I hI o)
      rcases hw with rfl | ⟨side, i, rfl⟩
      · exact ⟨hcmp, hcmp, hne, hne, rfl, htc, htc⟩
      · refine ⟨hcmp, retained_spare_transition I o side i, hne, fun h => ?_, rfl, htc,
          Set.subset_inter (PilotPrimary.spare_tube_own I hI o)
            (PilotPrimary.spare_tube_transition I hI o side i)⟩
        have h1 := congrArg Prod.fst h
        change WorldKind.spareBaseline =
          (if side = 0 then WorldKind.incoming else WorldKind.outgoing) at h1
        split_ifs at h1 <;> exact absurd h1 (by decide)
  obtain ⟨h₀, h₁, hne₀, hne₁, hpw, ht₀, ht₁⟩ := key
  have hfix : ∀ ω : I.Ω, ∀ q ∈ commonCoordinates I (preservedWorld o b) (preservedCopy I o b),
      comparisonSwap I (comparisonWorld o b) w ω q = ω q :=
    fun ω => comparisonSwap_fixes I _ _ _ _ h₀ h₁ hne₀ hne₁ ω
  refine ⟨measurePreserving_comparisonSwap I _ _, fun ω => ⟨hfix ω,
    environment_comparisonSwap I _ _ ω, fun k => ?_⟩⟩
  have hfix' : ∀ ω : I.Ω, ∀ q ∈ commonCoordinates I (preservedCopy I o b).1.1 (preservedCopy I o b),
      comparisonSwap I (comparisonWorld o b) w ω q = ω q := by
    rw [hpw]
    exact hfix
  have hr := road_swap_eq I _ _ _ hfix' ht₀ ht₁ ω
  simp only [Gauges.anchor, labelWorld, Gauges.anchorParameter_zero, hr]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotCommon
