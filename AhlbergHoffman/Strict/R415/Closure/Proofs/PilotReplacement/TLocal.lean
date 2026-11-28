/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.TransitionGeometry
import Mathlib.Tactic

/-! # Exact locality of the localized transition costs

On worlds agreeing on the non-access primitives within `64 + slotRadius H` of slab `i`:
* the chain walls of the transition world `(o, side, i)` (absolute columns within `64` of `i`) are
  equal, and so are their marked gauges, centers and links, and the masked transition box;
* the primary baseline and the spare road agree near their meetings up to index shifts, so the
  local meetings, the cuts and the spare cuts move with these shifts and the baseline and spare
  portions cost the same (`WindowShift.rawOccurrenceCost_eq`);
* the cut gauges (as in `ZLocal`) and the spare gauges (as in `SpareGauge`) are equal.
Hence `C_i^±` agrees (`localTransition_agree`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Closure.Improvement
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The kind of the transition world of a side. -/
abbrev kT (side : Fin 2) : WorldKind := if side = 0 then WorldKind.incoming else WorldKind.outgoing

theorem kT_ne_access (side : Fin 2) : kT side ≠ WorldKind.access := by
  unfold kT
  split_ifs <;> decide

theorem transitionKey_eq' (I : Run P p S) (o side : Fin 2) (i : ℤ) :
    transitionKey I o side i = Gauges.worldKey (kT side) o (i • I.periods o) := rfl

theorem transitionSupport_mem (I : Run P p S) (o : Fin 2) (i : ℤ) {ρ : ℝ} {q : I.Coord}
    (hrole : roleOf I o q ≠ Role.other)
    (hslab : |slabCoord I o (Output.primitiveLocation q) - i| ≤ 64 + ρ) :
    q ∈ transitionSupport I o ρ i :=
  ⟨hrole, by rw [slab_eq_slabCoord]; exact hslab⟩

/-! ### The chain walls -/

theorem transWallPhase_mem (I : Run P p S) (o side : Fin 2) (i j : ℤ) {ρ : ℝ}
    (hj : |(j : ℝ) - i| ≤ 64 + ρ) :
    copyPhaseCoord I (Gauges.wallCopy I (transitionKey I o side i) j) ∈
      transitionSupport I o ρ i := by
  refine transitionSupport_mem I o i
    (roleOf_ne_other_phase I o _ (transitionKey_fst I o side i) _) ?_
  change |slabCoord I o (toPlane (Gauges.copyOrigin I
    (Gauges.wallCopy I (transitionKey I o side i) j))) - i| ≤ 64 + ρ
  rw [transitionKey_eq', slabCoord_wall_phaseCoord']
  exact hj

theorem transWall_agree (I : Run P p S) (hI : Side I) (o side : Fin 2) (i j : ℤ)
    (hj : |(j : ℝ) - i| ≤ 64) {ρ : ℝ} (hρ : 22 ≤ ρ) {ω ω' : I.Ω}
    (h : ∀ q ∈ transitionSupport I o ρ i, ω q = ω' q) :
    Links.wall I (transitionKey I o side i) j ω = Links.wall I (transitionKey I o side i) j ω' := by
  have hph : ω (copyPhaseCoord I (Gauges.wallCopy I (transitionKey I o side i) j)) =
      ω' (copyPhaseCoord I (Gauges.wallCopy I (transitionKey I o side i) j)) :=
    h _ (transWallPhase_mem I o side i j (by linarith))
  unfold Links.wall Gauges.road
  rw [phase_congr I _ hph, transitionKey_eq',
    roadAtPhase_wall_eq' I (kT side) o (i • I.periods o) j]
  set b := Gauges.phase I (Gauges.wallCopy I (transitionKey I o side i) j) ω'
  set z := wallPhaseOrigin I (Gauges.worldKey (kT side) o (i • I.periods o)) j b
  have hz : slabCoord I o (toPlane z) = j := slabCoord_wallPhaseOrigin' I hI _ o _ j b
  apply eq_of_windowShift
  intro T
  refine worldRoad_windowShift I (inputRoad I (Gauges.transverse o)) _ _ _ z
    (by linarith : -(T : ℝ) - 1 < (T : ℝ) + 1) (transitionSupport I o ρ i) ?_ ?_ ω ω' h
  · intro e he
    have hb := slabCoord_edge_of_tube_transverse I hI o he z
    rw [hz] at hb
    refine transitionSupport_mem I o i (roleOf_ne_other_envCoord I o _ (kT_ne_access side) _ _) ?_
    rw [envCoord_location]
    have := abs_le.mp hb
    have := abs_le.mp hj
    rw [abs_le]
    constructor <;> linarith
  · intro i' hi'
    have hb := slabCoord_private_of_tube_transverse I o hi' z
    rw [hz] at hb
    refine transitionSupport_mem I o i (roleOf_ne_other_seed I o _ (kT_ne_access side) _) ?_
    change |slabCoord I o (I.U.location (I.U.shift z i')) - i| ≤ 64 + ρ
    have := abs_le.mp hb
    have := abs_le.mp hj
    rw [abs_le]
    constructor <;> linarith

theorem transDisplacement_agree (I : Run P p S) (o side : Fin 2) (i j : ℤ) (hj : |(j : ℝ) - i| ≤ 64)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {ω ω' : I.Ω} (h : ∀ q ∈ transitionSupport I o ρ i, ω q = ω' q) :
    Gauges.displacement I (Gauges.wallCopy I (transitionKey I o side i) j) ω =
      Gauges.displacement I (Gauges.wallCopy I (transitionKey I o side i) j) ω' :=
  displacement_congr I _ (h _ (transWallPhase_mem I o side i j (by linarith)))

theorem transCenter_agree (I : Run P p S) (hI : Side I) (o side : Fin 2) (i j : ℤ)
    (hj : |(j : ℝ) - i| ≤ 64) {ρ : ℝ} (hρ : 22 ≤ ρ) {ω ω' : I.Ω}
    (h : ∀ q ∈ transitionSupport I o ρ i, ω q = ω' q) (y : ℝ) :
    Links.center I (transitionKey I o side i) j y ω = Links.center I (transitionKey I o side i) j y ω' := by
  simp only [Links.center, transWall_agree I hI o side i j hj hρ h,
    transDisplacement_agree I o side i j hj (by linarith) h]

theorem transWallHeight_agree (I : Run P p S) (o side : Fin 2) (i j : ℤ) (hj : |(j : ℝ) - i| ≤ 64)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {ω ω' : I.Ω} (h : ∀ q ∈ transitionSupport I o ρ i, ω q = ω' q) :
    Closure.Improvement.wallHeight I (transitionKey I o side i) j ω =
      Closure.Improvement.wallHeight I (transitionKey I o side i) j ω' := by
  simp only [Closure.Improvement.wallHeight, transDisplacement_agree I o side i j hj hρ h]

/-! ### Masked transition environments -/

theorem slabCoord_of_transBox_gen (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i : ℤ)
    (α β x₀ x₁ : ℝ) (hx₀ : α * (1 - (I.plan.g.s : ℝ)^2) ≤ x₀) (hx₁ : x₁ ≤ β * (1 - (I.plan.g.s : ℝ)^2))
    {y₀ y₁ : ℝ} {e : Edge}
    (he : e ∈ coordBox I (Gauges.worldKey kind o (i • I.periods o)) x₀ x₁ y₀ y₁) :
    α ≤ slabCoord I o (Output.edgeMidpoint e) - i ∧ slabCoord I o (Output.edgeMidpoint e) - i ≤ β := by
  obtain ⟨x, y, hxy⟩ := edge_exists_mk e
  obtain ⟨hx1, -, hy1, -⟩ := he x y hxy
  have hd := geometry_d_pos I
  rw [coordinates_transKey_fst] at hx1 hy1
  have hxl : α ≤ slabCoord I o (toPlane x) - i := by
    by_contra hc; push Not at hc; nlinarith [hx1.1]
  have hxu : slabCoord I o (toPlane x) - i ≤ β := by
    by_contra hc; push Not at hc; nlinarith [hx1.2]
  have hyl : α ≤ slabCoord I o (toPlane y) - i := by
    by_contra hc; push Not at hc; nlinarith [hy1.1]
  have hyu : slabCoord I o (toPlane y) - i ≤ β := by
    by_contra hc; push Not at hc; nlinarith [hy1.2]
  rw [edgeMidpoint_eq e hxy, slabCoord_smul, slabCoord_add]
  constructor <;> linarith

theorem maskedEnvironment_trans_eq (I : Run P p S) (o side : Fin 2) (i : ℤ) {ρ : ℝ} (T : Set Edge)
    (hT : ∀ e ∈ T, |slabCoord I o (Output.edgeMidpoint e) - i| ≤ 64 + ρ) {ω ω' : I.Ω}
    (h : ∀ q ∈ transitionSupport I o ρ i, ω q = ω' q) :
    maskedEnvironment I (transitionKey I o side i) T ω =
      maskedEnvironment I (transitionKey I o side i) T ω' := by
  funext e
  unfold maskedEnvironment
  split_ifs with he
  · refine h _ (transitionSupport_mem I o i
      (roleOf_ne_other_envCoord I o _ (transitionKey_fst I o side i) _ _) ?_)
    rw [envCoord_location]
    exact hT e he
  · rfl

theorem transitionEnv_agree (I : Run P p S) (o side : Fin 2) (i : ℤ) {ρ : ℝ} (hρ : 6 ≤ ρ)
    {ω ω' : I.Ω} (h : ∀ q ∈ transitionSupport I o ρ i, ω q = ω' q) :
    transitionEnv I o side i ω = transitionEnv I o side i ω' := by
  unfold transitionEnv
  refine maskedEnvironment_trans_eq I o side i _ (fun e he => ?_) h
  simp only [transitionBox, transitionKey_eq', wallSpacing] at he
  have hb := slabCoord_of_transBox_gen I (kT side) o i (-70) 70 _ _ (by nlinarith [geometry_d_pos I])
    le_rfl he
  rw [abs_le]
  constructor <;> linarith [hb.1, hb.2]

theorem linkBox_trans_slab (I : Run P p S) (o side : Fin 2) (i j : ℤ) (row : ℝ) {e : Edge}
    (he : e ∈ linkBox I (transitionKey I o side i) j row) :
    |slabCoord I o (Output.edgeMidpoint e) - j| ≤ 4 := by
  have hc : Links.columnCoordinate I (Gauges.worldKey (kT side) o (i • I.periods o)) j = (j : ℝ) - i := by
    rw [Links.columnCoordinate, Gauges.originColumn_worldKey_period]
  simp only [linkBox, transitionKey_eq', hc, wallSpacing] at he
  have hb := slabCoord_of_transBox I (kT side) o i ((j : ℝ) - i) _ _ le_rfl le_rfl he
  rw [show (i : ℝ) + ((j : ℝ) - i) = j by ring] at hb
  exact hb

section Gauged

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

/-! ### Gauges and links of the chain -/

theorem transMarkedGauge_agree (I : Run P p S) (hI : Side I) (o side : Fin 2) (i j : ℤ)
    (hj : |(j : ℝ) - i| ≤ 64) {ω ω' : I.Ω}
    (h : ∀ q ∈ transitionSupport I o (slotRadius I.plan.H) i, ω q = ω' q) :
    phasedMarkedGauge hPF hp hMoment hμ I (transitionKey I o side i) j ω =
      phasedMarkedGauge hPF hp hMoment hμ I (transitionKey I o side i) j ω' := by
  have hR0 : (0 : ℝ) ≤ (phasedRadius I : ℝ) := Nat.cast_nonneg _
  have hρ := slotRadius_eq I
  funext K
  refine phasedGauge_world_congr hPF hp hMoment hμ I _ rfl
    (h _ (transWallPhase_mem I o side i j (by rw [hρ]; linarith))) ?_ ?_
  · rintro q hq ⟨a, ha⟩
    have hrole : roleOf I o q ≠ Role.other := by
      rcases hq with ⟨e, rfl⟩ | ⟨r, i', rfl, hr⟩
      · exact roleOf_ne_other_envCoord I o _ (transitionKey_fst I o side i) _ _
      · exact roleOf_ne_other_seed I o r (by rw [hr]; exact transitionKey_fst I o side i) i'
    refine h q (transitionSupport_mem I o i hrole ?_)
    change Gauges.cell I (Gauges.worldKey (kT side) o (i • I.periods o)) a q ∈
      Fields.square (phasedRadius I) (phasedRegistration I a (Gauges.worldKey (kT side) o
        (i • I.periods o), Gauges.wallCopy I (Gauges.worldKey (kT side) o (i • I.periods o)) j, K, 0)
          ω) at ha
    have h1 := slabCoord_of_transCell I (kT side) o i a q ha
    rw [phasedRegistration_transWall_fst I hI (kT side) o i j K a ω] at h1
    push_cast at h1
    have := abs_le.mp h1
    have := abs_le.mp hj
    rw [abs_le, hρ]
    constructor <;> linarith
  · intro a
    refine h _ (transWallPhase_mem I o side i _ ?_)
    change |((((phasedRegistration I a (Gauges.worldKey (kT side) o (i • I.periods o),
        Gauges.wallCopy I (Gauges.worldKey (kT side) o (i • I.periods o)) j, K, 0) ω) +
        (4 * (phasedRadius I : ℤ), 4 * (phasedRadius I : ℤ))).1 +
        Gauges.absoluteStartColumn I (Gauges.worldKey (kT side) o (i • I.periods o)) : ℤ) : ℝ) - i| ≤ _
    rw [Prod.fst_add, phasedRegistration_transWall_fst I hI (kT side) o i j K a ω,
      Gauges.absoluteStartColumn_worldKey_period]
    push_cast
    have := abs_le.mp hj
    rw [abs_le, hρ]
    constructor <;> linarith

theorem transLink_agree (I : Run P p S) (hI : Side I) (o side : Fin 2) (i j : ℤ)
    (hj : |(j : ℝ) - i| ≤ 63) {ω ω' : I.Ω}
    (h : ∀ q ∈ transitionSupport I o (slotRadius I.plan.H) i, ω q = ω' q) :
    localTransitionLink hPF hp hMoment hμ I o side i j ω =
      localTransitionLink hPF hp hMoment hμ I o side i j ω' := by
  have hρ := slotRadius_ge I
  have hj0 : |(j : ℝ) - i| ≤ 64 := hj.trans (by norm_num)
  have hj1 : |((j + 1 : ℤ) : ℝ) - i| ≤ 64 := by
    push_cast
    have := abs_le.mp hj
    rw [abs_le]; constructor <;> linarith
  unfold localTransitionLink
  congr 1
  refine localInfimum_congr hPF hp hMoment hμ I _ j _
    (transWall_agree I hI o side i j hj0 (by linarith) h)
    (transWall_agree I hI o side i (j + 1) hj1 (by linarith) h)
    (transCenter_agree I hI o side i j hj0 (by linarith) h _)
    (transCenter_agree I hI o side i (j + 1) hj1 (by linarith) h _)
    (maskedEnvironment_trans_eq I o side i _ (fun e he => by
      have := abs_le.mp (linkBox_trans_slab I o side i j _ he)
      have := abs_le.mp hj
      rw [abs_le]; constructor <;> linarith) h)
    (transMarkedGauge_agree hPF hp hMoment hμ I hI o side i j hj0 h)
    (transMarkedGauge_agree hPF hp hMoment hμ I hI o side i (j + 1) hj1 h)

theorem transInterpolatedGauge_agree (I : Run P p S) (hI : Side I) (o side : Fin 2) (i j : ℤ)
    (hj : |(j : ℝ) - i| ≤ 64) {ω ω' : I.Ω}
    (h : ∀ q ∈ transitionSupport I o (slotRadius I.plan.H) i, ω q = ω' q) (u : ℝ) :
    localInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o side i) j (transitionBox I o side i)
        ω u =
      localInterpolatedGauge hPF hp hMoment hμ I (transitionKey I o side i) j
        (transitionBox I o side i) ω' u := by
  have hρ := slotRadius_ge I
  have he := transitionEnv_agree I o side i (by linarith) h
  unfold transitionEnv at he
  simp only [localInterpolatedGauge, he, transWall_agree I hI o side i j hj (by linarith) h,
    transMarkedGauge_agree hPF hp hMoment hμ I hI o side i j hj h]

theorem transitionStart_bound (side : Fin 2) (i : ℤ) (m : ℕ) (hm1 : 1 ≤ m) (hm : m ≤ 64) :
    |((transitionStart side i + m : ℤ) : ℝ) - i| ≤ 64 := by
  have : (transitionStart side i + m : ℤ) - i ≤ 64 ∧ -64 ≤ (transitionStart side i + m : ℤ) - i := by
    unfold transitionStart
    split_ifs <;> constructor <;> omega
  have h1 : ((transitionStart side i + m : ℤ) : ℝ) - i ≤ 64 := by exact_mod_cast this.1
  have h2 : -64 ≤ ((transitionStart side i + m : ℤ) : ℝ) - i := by exact_mod_cast this.2
  rw [abs_le]
  exact ⟨h2, h1⟩

theorem localChainInterior_agree (I : Run P p S) (hI : Side I) (o side : Fin 2) (i : ℤ)
    {ω ω' : I.Ω} (h : ∀ q ∈ transitionSupport I o (slotRadius I.plan.H) i, ω q = ω' q) :
    localChainInterior hPF hp hMoment hμ I o side i ω =
      localChainInterior hPF hp hMoment hμ I o side i ω' := by
  have hρ := slotRadius_ge I
  unfold localChainInterior
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    refine transLink_agree hPF hp hMoment hμ I hI o side i _ ?_ h
    have ht := t.isLt
    have hz : (transitionStart side i + 1 + ((t : ℕ) : ℤ)) - i ≤ 63 ∧
        -63 ≤ (transitionStart side i + 1 + ((t : ℕ) : ℤ)) - i := by
      unfold transitionStart
      split_ifs <;> constructor <;> omega
    have h1 : ((transitionStart side i + 1 + ((t : ℕ) : ℤ) : ℤ) : ℝ) - i ≤ 63 := by exact_mod_cast hz.1
    have h2 : -63 ≤ ((transitionStart side i + 1 + ((t : ℕ) : ℤ) : ℤ) : ℝ) - i := by
      exact_mod_cast hz.2
    rw [abs_le]
    exact ⟨h2, h1⟩
  · refine Finset.sum_congr rfl fun t _ => ?_
    have hb2 := transitionStart_bound side i (2 + t) (by omega) (by omega)
    have hb1 := transitionStart_bound side i (1 + t) (by omega) (by omega)
    have e2 : ((transitionStart side i + 2 + (t : ℕ) : ℤ) : ℝ) = ((transitionStart side i +
        ((2 + t : ℕ) : ℤ) : ℤ) : ℝ) := by push_cast; ring
    have he := transitionEnv_agree I o side i (by linarith) h
    simp only [transitionWall, transitionCenter]
    rw [he, transWall_agree I hI o side i _ (by rw [e2]; exact hb2) (by linarith) h,
      transMarkedGauge_agree hPF hp hMoment hμ I hI o side i _ (by rw [e2]; exact hb2) h,
      transCenter_agree I hI o side i _ (by rw [e2]; exact hb2) (by linarith) h,
      transCenter_agree I hI o side i _ (by rw [e2]; exact hb2) (by linarith) h]

theorem localChainEnds_agree (I : Run P p S) (hI : Side I) (o side : Fin 2) (i first last : ℤ)
    {ω ω' : I.Ω} (h : ∀ q ∈ transitionSupport I o (slotRadius I.plan.H) i, ω q = ω' q) :
    localChainEnds hPF hp hMoment hμ I o side i first last ω =
      localChainEnds hPF hp hMoment hμ I o side i first last ω' := by
  have hρ := slotRadius_ge I
  have hb1 := transitionStart_bound side i 1 le_rfl (by norm_num)
  have hb63 := transitionStart_bound side i 63 (by norm_num) (by norm_num)
  have e1 : ((transitionStart side i + 1 : ℤ) : ℝ) = ((transitionStart side i + ((1 : ℕ) : ℤ) : ℤ) : ℝ) := by
    push_cast; ring
  have e63 : ((transitionStart side i + 63 : ℤ) : ℝ) =
      ((transitionStart side i + ((63 : ℕ) : ℤ) : ℤ) : ℝ) := by push_cast; ring
  have hj1 : |((transitionStart side i + 1 : ℤ) : ℝ) - i| ≤ 64 := by rw [e1]; exact hb1
  have hj63 : |((transitionStart side i + 63 : ℤ) : ℝ) - i| ≤ 64 := by rw [e63]; exact hb63
  have he := transitionEnv_agree I o side i (by linarith) h
  simp only [localChainEnds, transitionWall, transitionCenter]
  rw [he, transWall_agree I hI o side i _ hj1 (by linarith) h,
    transWall_agree I hI o side i _ hj63 (by linarith) h,
    transCenter_agree I hI o side i _ hj1 (by linarith) h,
    transCenter_agree I hI o side i _ hj63 (by linarith) h,
    transInterpolatedGauge_agree hPF hp hMoment hμ I hI o side i _ hj1 h,
    transInterpolatedGauge_agree hPF hp hMoment hμ I hI o side i _ hj63 h]

/-! ### Cut gauges and spare gauges -/

theorem localCutGauge_agree (I : Run P p S) (hI : Side I) (o : Fin 2) (i j : ℤ)
    (hj : j = i ∨ j = i + 1) {ω ω' : I.Ω}
    (h : ∀ q ∈ slotSupport I o (slotRadius I.plan.H) Role.primary i, ω q = ω' q) :
    localCutGauge hPF hp hMoment hμ I o j ω = localCutGauge hPF hp hMoment hμ I o j ω' := by
  have hρ := slotRadius_ge I
  have hj1 : |(j : ℝ) - i| ≤ 1 := by rcases hj with rfl | rfl <;> simp
  obtain ⟨d, hw⟩ := baseline_windowShift I hI o i (by linarith) h
  have hC := localCutPoint_shift I hI o i j hj (by linarith) h hw
  have hE := maskedEnvironment_primary_eq I o i (cutBox I (primaryKey o) j) (fun e he => by
    have := abs_le.mp (cutBox_slab I o j he)
    have := abs_le.mp hj1
    rw [abs_le]; constructor <;> linarith) h
  simp only [localCutGauge, localInterpolatedGauge]
  rw [hC, ← hE, ← primaryWall_agree I hI o i j hj1 (by linarith) h,
    ← markedGauge_agree hPF hp hMoment hμ I hI o i j hj1 h]

theorem spareGauge_agree (I : Run P p S) (o : Fin 2) (k : ℤ) {ω ω' : I.Ω}
    (h : ∀ q ∈ slotSupport I o (spareRadius I.plan.H) Role.spare k, ω q = ω' q) :
    spareGauge hPF hp hMoment hμ I o k ω = spareGauge hPF hp hMoment hμ I o k ω' := by
  have hR0 : (0 : ℝ) ≤ (phasedRadius I : ℝ) := Nat.cast_nonneg _
  have hρ := spareRadius_eq I
  apply spareGauge_congr hPF hp hMoment hμ I o k
  · rintro q hq ⟨a, ha⟩
    apply h q
    refine ⟨?_, ?_⟩
    · rcases hq with ⟨w, hw, e, rfl⟩ | ⟨r, i, rfl, hr⟩
      · exact roleOf_envCoord_spareEither I o w hw e
      · exact roleOf_seed_spareEither I o r hr i
    · rw [slab_eq_slabCoord]
      have h1 := slabCoord_of_cell I o a q ha
      have h2 := phasedRegistration_spare_fst I o a k ω
      rw [abs_le] at h1 h2 ⊢
      rw [hρ]
      constructor <;> linarith
  · intro a
    apply h
    refine phase_mem_slotSupport_comparison I o k _ ?_
    rw [slabCoord_wallCopy_comparison]
    have h2 := phasedRegistration_spare_fst I o a k ω
    have hc0 : Gauges.absoluteStartColumn I (spareComparisonKey o) = 0 :=
      Gauges.absoluteStartColumn_worldKey_zero I _ o
    rw [Prod.fst_add, hc0, add_zero]
    push_cast
    rw [abs_le] at h2 ⊢
    rw [hρ]
    constructor <;> linarith

/-! ### Meetings -/

theorem transMeeting_shift (I : Run P p S) (hI : Side I) (o side : Fin 2) (i j : ℤ)
    (hj : |(j : ℝ) - i| ≤ 64) {R R' : ParametrizedWalk} {A B : ℝ} {d : ℤ}
    (hw : WindowShift R R' A B d) (hA : A ≤ (j : ℝ) - Recipes.Primary.cutRadius I)
    (hB : (j : ℝ) + Recipes.Primary.cutRadius I ≤ B) (lift : ℝ) {ω ω' : I.Ω}
    (h : ∀ q ∈ transitionSupport I o (slotRadius I.plan.H) i, ω q = ω' q) :
    localTransitionMeeting I o side i R' lift j ω' =
      localTransitionMeeting I o side i R lift j ω + (d, 0) := by
  have hρ := slotRadius_ge I
  have hc0 := cutRadius_nonneg I
  simp only [localTransitionMeeting, localWallMeeting]
  rw [← transWall_agree I hI o side i j hj (by linarith) h,
    ← transWallHeight_agree I o side i j hj (by linarith) h]
  exact hw.localMeetPair_eq hA (by linarith) hB

theorem transMeeting_fst_mem (I : Run P p S) (o side : Fin 2) (i j : ℤ) (R : ParametrizedWalk)
    {A B : ℝ} (hA : A ≤ (j : ℝ) - Recipes.Primary.cutRadius I)
    (hB : (j : ℝ) + Recipes.Primary.cutRadius I ≤ B) (lift : ℝ) (ω : I.Ω) :
    ⌊cutParameter R A⌋ ≤ (localTransitionMeeting I o side i R lift j ω).1 ∧
      (localTransitionMeeting I o side i R lift j ω).1 ≤ ⌈P1.lastParameter R B⌉ := by
  have hc0 := cutRadius_nonneg I
  exact localMeetPair_fst_mem _ _ hA (by linarith) hB

/-- A cut parameter of a level of the window lies in its occurrence range. -/
theorem cutParameter_mem_range (R : ParametrizedWalk) {A B t : ℝ} (hA : A ≤ t) (hB : t ≤ B) :
    (⌊cutParameter R A⌋ : ℝ) ≤ cutParameter R t ∧ cutParameter R t ≤ ⌈P1.lastParameter R B⌉ := by
  have h1 : cutParameter R A ≤ cutParameter R t := P1.cutParameter_mono R hA
  have h2 : cutParameter R t ≤ P1.lastParameter R B :=
    (P1.le_lastParameter_iff R B _).mpr ((P1.clock_cutParameter R t).trans_le hB)
  exact ⟨(Int.floor_le _).trans h1, h2.trans (Int.le_ceil _)⟩

/-! ### The transition costs -/

theorem transitionSupport_slot (I : Run P p S) (o : Fin 2) (i k : ℤ) {rl : Role}
    (hrl : rl ≠ Role.other) (hk : |(k : ℝ) - i| ≤ 64) {ρ : ℝ} (hρ : ρ ≤ slotRadius I.plan.H)
    {ω ω' : I.Ω} (h : ∀ q ∈ transitionSupport I o (slotRadius I.plan.H) i, ω q = ω' q) :
    ∀ q ∈ slotSupport I o ρ rl k, ω q = ω' q :=
  fun q hq => h q (slotSupport_sub_transitionSupport I o hrl i k (by linarith) hq)

/-- **Exact locality of the localized transition costs.** -/
theorem localTransition_agree (I : Run P p S) (hI : Side I) (o side : Fin 2) (i : ℤ) (ω ω' : I.Ω)
    (h : ∀ q ∈ transitionSupport I o (slotRadius I.plan.H) i, ω q = ω' q) :
    localTransition hPF hp hMoment hμ I o side i ω =
      localTransition hPF hp hMoment hμ I o side i ω' := by
  have hρ := slotRadius_ge I
  have hc0 := cutRadius_nonneg I
  have hc1 := cutRadius_le_one I
  have hspare : spareRadius I.plan.H = slotRadius I.plan.H := rfl
  -- primary agreement at slab i
  have hP : ∀ q ∈ slotSupport I o (slotRadius I.plan.H) Role.primary i, ω q = ω' q :=
    transitionSupport_slot I o i i (by decide) (by simp) le_rfl h
  obtain ⟨db, hwb⟩ := baseline_windowShift I hI o i (by linarith) hP
  have hEnv := transitionEnv_agree I o side i (by linarith) h
  by_cases hs : side = 0
  · subst hs
    -- the spare road near the spare cut i + 64
    have hS : ∀ q ∈ slotSupport I o 26 Role.spare (i + 63), ω q = ω' q :=
      transitionSupport_slot I o i (i + 63) (by decide) (by push_cast; norm_num) (by linarith) h
    obtain ⟨ds, hws⟩ := spare_windowShift I hI o (i + 63) le_rfl hS
    have hG64 := spareGauge_agree hPF hp hMoment hμ I o (i + 64)
      (transitionSupport_slot I o i (i + 64) (by decide) (by push_cast; norm_num) hspare.le h)
    have hCG := localCutGauge_agree hPF hp hMoment hμ I hI o i i (Or.inl rfl) hP
    have hCi := localCutPair_shift I hI o i i (Or.inl rfl) (by linarith) hP hwb
    have hj1 : |((i + 1 : ℤ) : ℝ) - i| ≤ 64 := by push_cast; norm_num
    have hj63 : |((i + 63 : ℤ) : ℝ) - i| ≤ 64 := by push_cast; norm_num
    have hMb := transMeeting_shift I hI o 0 i (i + 1) hj1 hwb (by push_cast; linarith)
      (by push_cast; linarith) 0 h
    have hMs := transMeeting_shift I hI o 0 i (i + 63) hj63 hws (by push_cast; linarith)
      (by push_cast; linarith) (10 * Recipes.Primary.slope I) h
    have hcut : spareCut I o (i + 64) ω' = spareCut I o (i + 64) ω + ds := by
      simp only [spareCut]
      exact hws.cutParameter_eq (by push_cast; linarith) (by push_cast; linarith)
    have hraw : localIncomingRaw hPF hp hMoment hμ I o i ω =
        localIncomingRaw hPF hp hMoment hμ I o i ω' := by
      simp only [localIncomingRaw]
      rw [← hEnv, hCi, hMb, hMs, hcut,
        ← localChainEnds_agree hPF hp hMoment hμ I hI o 0 i _ _ h,
        ← localChainInterior_agree hPF hp hMoment hμ I hI o 0 i h]
      simp only [Prod.fst_add, Prod.snd_add, add_zero]
      have m0 := localCutPair_fst_mem I o i i (Or.inl rfl) ω
      have m1 := transMeeting_fst_mem I o 0 i (i + 1) (baselineRoad I o ω)
        (A := (i : ℝ) - 2) (B := (i : ℝ) + 3) (by push_cast; linarith) (by push_cast; linarith) 0 ω
      have m2 := transMeeting_fst_mem I o 0 i (i + 63) (spareRoad I o ω)
        (A := ((i + 63 : ℤ) : ℝ) - 2) (B := ((i + 63 : ℤ) : ℝ) + 3) (by push_cast; linarith)
        (by push_cast; linarith) (10 * Recipes.Primary.slope I) ω
      have m3 := cutParameter_mem_range (spareRoad I o ω)
        (A := ((i + 63 : ℤ) : ℝ) - 2) (B := ((i + 63 : ℤ) : ℝ) + 3) (t := ((i + 64 : ℤ) : ℝ))
        (by push_cast; linarith) (by push_cast; linarith)
      rw [hwb.rawOccurrenceCost_int I.f.h _ m0.1 m0.2 m1.1 m1.2]
      set u := ((localTransitionMeeting I o 0 i (spareRoad I o ω) (10 * Recipes.Primary.slope I)
          (i + 63) ω).1 : ℤ)
      have hm2 : ((u + ds : ℤ) : ℝ) = (u : ℝ) + ds := by push_cast; ring
      have hu1 : (⌊cutParameter (spareRoad I o ω) (((i + 63 : ℤ) : ℝ) - 2)⌋ : ℝ) ≤ (u : ℝ) := by
        exact_mod_cast m2.1
      have hu2 : (u : ℝ) ≤ (⌈P1.lastParameter (spareRoad I o ω) (((i + 63 : ℤ) : ℝ) + 3)⌉ : ℝ) := by
        exact_mod_cast m2.2
      simp only [spareCut] at m3 ⊢
      rw [hm2, hws.rawOccurrenceCost_eq I.f.h _ hu1 hu2 m3.1 m3.2]
    simp only [localTransition, ↓reduceIte]
    rw [hraw, hG64, hCG]
  · have hs1 : side = 1 := by
      fin_cases side
      · exact absurd rfl hs
      · rfl
    subst hs1
    -- the spare road near the spare cut i - 63
    have hS : ∀ q ∈ slotSupport I o 26 Role.spare (i - 63), ω q = ω' q :=
      transitionSupport_slot I o i (i - 63) (by decide) (by push_cast; norm_num) (by linarith) h
    obtain ⟨ds, hws⟩ := spare_windowShift I hI o (i - 63) le_rfl hS
    have hG63 := spareGauge_agree hPF hp hMoment hμ I o (i - 63)
      (transitionSupport_slot I o i (i - 63) (by decide) (by push_cast; norm_num) hspare.le h)
    have hCG := localCutGauge_agree hPF hp hMoment hμ I hI o i (i + 1) (Or.inr rfl) hP
    have hCi := localCutPair_shift I hI o i (i + 1) (Or.inr rfl) (by linarith) hP hwb
    have hj0 : |((i : ℤ) : ℝ) - i| ≤ 64 := by simp
    have hj62 : |((i - 62 : ℤ) : ℝ) - i| ≤ 64 := by push_cast; norm_num
    have hMb := transMeeting_shift I hI o 1 i i hj0 hwb (by linarith) (by linarith) 0 h
    have hMs := transMeeting_shift I hI o 1 i (i - 62) hj62 hws (by push_cast; linarith)
      (by push_cast; linarith) (10 * Recipes.Primary.slope I) h
    have hcut : spareCut I o (i - 63) ω' = spareCut I o (i - 63) ω + ds := by
      simp only [spareCut]
      exact hws.cutParameter_eq (by push_cast; linarith) (by push_cast; linarith)
    have hraw : localOutgoingRaw hPF hp hMoment hμ I o i ω =
        localOutgoingRaw hPF hp hMoment hμ I o i ω' := by
      simp only [localOutgoingRaw]
      rw [← hEnv, hCi, hMb, hMs, hcut,
        ← localChainEnds_agree hPF hp hMoment hμ I hI o 1 i _ _ h,
        ← localChainInterior_agree hPF hp hMoment hμ I hI o 1 i h]
      simp only [Prod.fst_add, Prod.snd_add, add_zero]
      have m0 := localCutPair_fst_mem I o i (i + 1) (Or.inr rfl) ω
      have m1 := transMeeting_fst_mem I o 1 i i (baselineRoad I o ω)
        (A := (i : ℝ) - 2) (B := (i : ℝ) + 3) (by linarith) (by linarith) 0 ω
      have m2 := transMeeting_fst_mem I o 1 i (i - 62) (spareRoad I o ω)
        (A := ((i - 63 : ℤ) : ℝ) - 2) (B := ((i - 63 : ℤ) : ℝ) + 3) (by push_cast; linarith)
        (by push_cast; linarith) (10 * Recipes.Primary.slope I) ω
      have m3 := cutParameter_mem_range (spareRoad I o ω)
        (A := ((i - 63 : ℤ) : ℝ) - 2) (B := ((i - 63 : ℤ) : ℝ) + 3) (t := ((i - 63 : ℤ) : ℝ))
        (by push_cast; linarith) (by push_cast; linarith)
      rw [hwb.rawOccurrenceCost_int I.f.h _ m1.1 m1.2 m0.1 m0.2]
      set u := ((localTransitionMeeting I o 1 i (spareRoad I o ω) (10 * Recipes.Primary.slope I)
          (i - 62) ω).1 : ℤ)
      have hm2 : ((u + ds : ℤ) : ℝ) = (u : ℝ) + ds := by push_cast; ring
      have hu1 : (⌊cutParameter (spareRoad I o ω) (((i - 63 : ℤ) : ℝ) - 2)⌋ : ℝ) ≤ (u : ℝ) := by
        exact_mod_cast m2.1
      have hu2 : (u : ℝ) ≤ (⌈P1.lastParameter (spareRoad I o ω) (((i - 63 : ℤ) : ℝ) + 3)⌉ : ℝ) := by
        exact_mod_cast m2.2
      simp only [spareCut] at m3 ⊢
      rw [hm2, hws.rawOccurrenceCost_eq I.f.h _ m3.1 m3.2 hu1 hu2]
    simp only [localTransition, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    rw [hraw, hG63, hCG]

end Gauged

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement
