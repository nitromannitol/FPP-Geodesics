/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.ZLocal
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.SpareGauge
import Mathlib.Tactic

/-! # Transition worlds near a slab

* Raw costs whose endpoints are real occurrence coordinates of a window move with its shift
  (`WindowShift.rawOccurrenceCost_eq`).
* The spare road agrees near a slab up to an index shift (`spare_windowShift`).
* A transition world starts at column `i`: its mesh and `(v, B)` coordinates are the absolute ones
  translated by `i` columns, its walls are at their ABSOLUTE columns, the phased registration of a
  label of wall `j` is at relative column `j − i`, and its reference wall at absolute column `j + 4R`.
* Every coordinate of the primary, baseline, spare and transition worlds is non-access.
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

/-! ### Raw costs with real endpoints under a window shift -/

theorem WindowShift.costPrimitive_sub {R R' : ParametrizedWalk} {A B : ℝ} {d : ℤ}
    (hw : WindowShift R R' A B d) (env : Config) {x y : ℤ}
    (hx1 : ⌊cutParameter R A⌋ ≤ x) (hx2 : x ≤ ⌈P1.lastParameter R B⌉)
    (hy1 : ⌊cutParameter R A⌋ ≤ y) (hy2 : y ≤ ⌈P1.lastParameter R B⌉) :
    Roads.costPrimitive env R' (y + d) - Roads.costPrimitive env R' (x + d) =
      Roads.costPrimitive env R y - Roads.costPrimitive env R x := by
  have key : ∀ u v : ℤ, ⌊cutParameter R A⌋ ≤ u → u ≤ v → v ≤ ⌈P1.lastParameter R B⌉ →
      Roads.costPrimitive env R' (v + d) - Roads.costPrimitive env R' (u + d) =
        Roads.costPrimitive env R v - Roads.costPrimitive env R u := by
    intro u v hu huv hv
    have e := costPrimitive_shift (R := R) (R' := R') env (d := d) (u := u) (v - u).toNat
      (fun k hk1 hk2 => hw.pos k (by omega) (by omega))
    rwa [show u + ((v - u).toNat : ℤ) = v by omega] at e
  rcases le_total x y with hxy | hyx
  · exact key x y hx1 hxy hy2
  · have := key y x hy1 hyx hx2
    linarith

/-- The signed occurrence primitive at a real coordinate of the window, relative to a base occurrence,
moves with the shift. -/
theorem WindowShift.signedPrimitive_sub {R R' : ParametrizedWalk} {A B : ℝ} {d : ℤ}
    (hw : WindowShift R R' A B d) (h : Plane →L[ℝ] ℝ) (env : Config) {x : ℝ}
    (hx1 : (⌊cutParameter R A⌋ : ℝ) ≤ x) (hx2 : x ≤ ⌈P1.lastParameter R B⌉) {b : ℤ}
    (hb1 : ⌊cutParameter R A⌋ ≤ b) (hb2 : b ≤ ⌈P1.lastParameter R B⌉) :
    P2.signedOccurrencePrimitive h env R' (x + d) - Roads.costPrimitive env R' (b + d) =
      P2.signedOccurrencePrimitive h env R x - Roads.costPrimitive env R b := by
  set k := ⌊x⌋
  set f := x - k
  have hk1 : ⌊cutParameter R A⌋ ≤ k := Int.le_floor.mpr hx1
  have hk2 : k ≤ ⌈P1.lastParameter R B⌉ := by
    have : (k : ℝ) ≤ x := Int.floor_le x
    exact_mod_cast this.trans hx2
  have hfloor : ⌊x + d⌋ = k + d := Int.floor_add_intCast x d
  have hfrac : x + d - ((k + d : ℤ) : ℝ) = f := by push_cast; ring
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le x)
  -- the next vertex is in range, or the coordinate is an integer
  have hcase : k + 1 ≤ ⌈P1.lastParameter R B⌉ ∨ f = 0 := by
    by_cases hk : k + 1 ≤ ⌈P1.lastParameter R B⌉
    · exact Or.inl hk
    · right
      have hk' : k = ⌈P1.lastParameter R B⌉ := by omega
      have : x ≤ (k : ℝ) := by rw [hk']; exact hx2
      simp only [f]
      linarith [Int.floor_le x]
  have hc0 := hw.costPrimitive_sub env hb1 hb2 hk1 hk2
  have hp0 := hw.pos k hk1 hk2
  rcases hcase with hk | hf
  · simp only [P2.signedOccurrencePrimitive, Roads.interpolateSequence, walkPoint, hfloor, hfrac]
    have hc1 := hw.costPrimitive_sub env hb1 hb2 (by omega : ⌊cutParameter R A⌋ ≤ k + 1) hk
    have hp1 := hw.pos (k + 1) (by omega) hk
    rw [show k + d + 1 = k + 1 + d by ring, hp0, hp1]
    have e : (1 - f) * Roads.costPrimitive env R' (k + d) + f * Roads.costPrimitive env R' (k + 1 + d) -
        Roads.costPrimitive env R' (b + d) =
        (1 - f) * (Roads.costPrimitive env R' (k + d) - Roads.costPrimitive env R' (b + d)) +
          f * (Roads.costPrimitive env R' (k + 1 + d) - Roads.costPrimitive env R' (b + d)) := by ring
    have e' : (1 - f) * Roads.costPrimitive env R k + f * Roads.costPrimitive env R (k + 1) -
        Roads.costPrimitive env R b =
        (1 - f) * (Roads.costPrimitive env R k - Roads.costPrimitive env R b) +
          f * (Roads.costPrimitive env R (k + 1) - Roads.costPrimitive env R b) := by ring
    have hsub : ∀ u v w : ℝ, u - v - w = (u - w) - v := fun u v w => by ring
    rw [hsub, e, hc0, hc1, ← e', ← hsub]
  · have hxk : x = (k : ℝ) := by simp only [f] at hf; linarith
    have hint (Q : ParametrizedWalk) (m : ℤ) : P2.signedOccurrencePrimitive h env Q (m : ℝ) =
        Roads.costPrimitive env Q m - h (toPlane (Q.1.1 m)) := by
      rw [P2.signedOccurrencePrimitive, Roads.walkPoint_int]
      simp [Roads.interpolateSequence]
    have hxd : x + d = ((k + d : ℤ) : ℝ) := by rw [hxk]; push_cast; ring
    rw [hxd, hxk, hint, hint, hp0]
    linarith [hc0]

/-- **Raw costs between real coordinates of a window move with the shift.** -/
theorem WindowShift.rawOccurrenceCost_eq {R R' : ParametrizedWalk} {A B : ℝ} {d : ℤ}
    (hw : WindowShift R R' A B d) (h : Plane →L[ℝ] ℝ) (env : Config) {u v : ℝ}
    (hu1 : (⌊cutParameter R A⌋ : ℝ) ≤ u) (hu2 : u ≤ ⌈P1.lastParameter R B⌉)
    (hv1 : (⌊cutParameter R A⌋ : ℝ) ≤ v) (hv2 : v ≤ ⌈P1.lastParameter R B⌉) :
    P2.rawOccurrenceCost h env R' (u + d) (v + d) = P2.rawOccurrenceCost h env R u v := by
  have hb1 : ⌊cutParameter R A⌋ ≤ ⌊cutParameter R A⌋ := le_rfl
  have hb2 : ⌊cutParameter R A⌋ ≤ ⌈P1.lastParameter R B⌉ := by exact_mod_cast hu1.trans hu2
  have e1 := hw.signedPrimitive_sub h env hu1 hu2 hb1 hb2
  have e2 := hw.signedPrimitive_sub h env hv1 hv2 hb1 hb2
  simp only [P2.rawOccurrenceCost]
  linarith

/-! ### The spare road near a slab -/

theorem spareRoad_eq_inputRoad (I : Run P p S) (o : Fin 2) (ω : I.Ω) :
    spareRoad I o ω = World.road (inputRoad I o) (Gauges.retained I (spareKey o)) (spareKey o)
      (Gauges.seedCopy I (spareCopy I o) (spareShift I o)) (spareShift I o) ω := by
  obtain rfl | rfl : o = 0 ∨ o = 1 := by fin_cases o <;> simp
  · exact spareRoad_eq_zero I ω
  · exact spareRoad_eq_one I ω

/-- **The spare road agrees near slab `k` up to an index shift.** -/
theorem spare_windowShift (I : Run P p S) (hI : Side I) (o : Fin 2) (k : ℤ) {ρ : ℝ} (hρ : 26 ≤ ρ)
    {ω ω' : I.Ω} (h : ∀ q ∈ slotSupport I o ρ Role.spare k, ω q = ω' q) :
    ∃ d, WindowShift (spareRoad I o ω) (spareRoad I o ω') ((k : ℝ) - 2) ((k : ℝ) + 3) d := by
  rw [spareRoad_eq_inputRoad, spareRoad_eq_inputRoad]
  have hz := slabCoord_spareShift I o
  refine worldRoad_windowShift I (inputRoad I o) _ _ _ _ (by linarith) _ ?_ ?_ ω ω' h
  · intro e he
    obtain ⟨t, ht, hbd⟩ := slabCoord_edge_of_tube I hI o he (spareShift I o)
    refine envCoord_mem_slotSupport I o k ?_
    have := abs_le.mp hbd
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, hz.1, hz.2]
  · intro i' hi'
    obtain ⟨t, ht, hbd⟩ := slabCoord_private_of_tube I o hi' (spareShift I o)
    refine seed_mem_slotSupport I o k _ (seedCopy_spare_key I o _) _ ?_
    have := abs_le.mp hbd
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, hz.1, hz.2]

/-! ### Translated (transition) worlds -/

theorem toPlane_zero' : toPlane (0 : ℤ × ℤ) = (0 : Plane) := by ext i; fin_cases i <;> simp [toPlane]

theorem meshPoint_shiftKey (I : Run P p S) (kind : WorldKind) (o : Fin 2) (z : ℤ × ℤ) (x : Plane) :
    Gauges.meshPoint I (Gauges.worldKey kind o z) x =
      Gauges.meshPoint I (Gauges.worldKey kind o 0) (x - toPlane z) := by
  simp only [Gauges.meshPoint, Gauges.origin_worldKey, Gauges.orientation_worldKey, toPlane_zero',
    sub_zero]

theorem coordinates_shiftKey (I : Run P p S) (kind : WorldKind) (o : Fin 2) (z : ℤ × ℤ) (x : Plane) :
    Links.coordinates I (Gauges.worldKey kind o z) x =
      Links.coordinates I (Gauges.worldKey kind o 0) (x - toPlane z) := by
  simp only [Links.coordinates, Gauges.origin_worldKey, Gauges.orientation_worldKey, toPlane_zero',
    sub_zero]

theorem slabCoord_sub (I : Run P p S) (o : Fin 2) (x y : Plane) :
    slabCoord I o (x - y) = slabCoord I o x - slabCoord I o y := by
  simp only [slabCoord, smul_sub, map_sub, Pi.sub_apply]

theorem transCoord_sub (I : Run P p S) (o : Fin 2) (x y : Plane) :
    transCoord I o (x - y) = transCoord I o x - transCoord I o y := by
  simp only [transCoord, smul_sub, map_sub, Pi.sub_apply]

theorem transCoord_periods (I : Run P p S) (o : Fin 2) :
    transCoord I o (toPlane (I.periods o)) = 0 := by
  simp only [transCoord, comparisonFrame_scaled_period]
  simp

theorem meshPoint_transKey (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i : ℤ) (x : Plane) :
    Gauges.meshPoint I (Gauges.worldKey kind o (i • I.periods o)) x =
      (slabCoord I o x - i, transCoord I o x) := by
  rw [meshPoint_shiftKey, meshPoint_zero_key, slabCoord_sub, transCoord_sub, R418.toPlane_zsmul,
    slabCoord_smul, slabCoord_periods, transCoord_smul, transCoord_periods]
  simp

theorem coordinates_transKey_fst (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i : ℤ) (x : Plane) :
    (Links.coordinates I (Gauges.worldKey kind o (i • I.periods o)) x).1 =
      (1 - (I.plan.g.s : ℝ)^2) * (slabCoord I o x - i) := by
  rw [coordinates_shiftKey, coordinates_zeroKey_fst, slabCoord_sub, R418.toPlane_zsmul,
    slabCoord_smul, slabCoord_periods, mul_one]

/-- An edge of a coordinate box `[(c − 3) a₀, (c + 4) a₀] × …` of the world starting at column `i` lies
within `4` slabs of `i + c`. -/
theorem slabCoord_of_transBox (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i : ℤ) (c x₀ x₁ : ℝ)
    (hx₀ : (c - 3) * (1 - (I.plan.g.s : ℝ)^2) ≤ x₀) (hx₁ : x₁ ≤ (c + 4) * (1 - (I.plan.g.s : ℝ)^2))
    {y₀ y₁ : ℝ} {e : Edge}
    (he : e ∈ coordBox I (Gauges.worldKey kind o (i • I.periods o)) x₀ x₁ y₀ y₁) :
    |slabCoord I o (Output.edgeMidpoint e) - (i + c)| ≤ 4 := by
  obtain ⟨x, y, hxy⟩ := edge_exists_mk e
  obtain ⟨hx1, -, hy1, -⟩ := he x y hxy
  have hd := geometry_d_pos I
  rw [coordinates_transKey_fst] at hx1 hy1
  have hxl : c - 3 ≤ slabCoord I o (toPlane x) - i := by
    by_contra hc
    push Not at hc
    nlinarith [hx1.1]
  have hxu : slabCoord I o (toPlane x) - i ≤ c + 4 := by
    by_contra hc
    push Not at hc
    nlinarith [hx1.2]
  have hyl : c - 3 ≤ slabCoord I o (toPlane y) - i := by
    by_contra hc
    push Not at hc
    nlinarith [hy1.1]
  have hyu : slabCoord I o (toPlane y) - i ≤ c + 4 := by
    by_contra hc
    push Not at hc
    nlinarith [hy1.2]
  rw [edgeMidpoint_eq e hxy, slabCoord_smul, slabCoord_add, abs_le]
  constructor <;> linarith

theorem slabCoord_of_transCell (I : Run P p S) (kind : WorldKind) (o : Fin 2) (i : ℤ)
    (a : Fin (I.plan.phaseSize : ℕ)) (q : I.Coord) {R : ℕ} {z : ℤ × ℤ}
    (hq : Gauges.cell I (Gauges.worldKey kind o (i • I.periods o)) a q ∈ Fields.square R z) :
    |slabCoord I o (Output.primitiveLocation q) - (i + z.1)| ≤ R + 1 := by
  have h1 := hq.1
  simp only [Gauges.cell, meshPoint_transKey, gauges_primitiveLocation_eq] at h1
  set X := slabCoord I o (Output.primitiveLocation q) - i
  have h2 : ((⌊X⌋ - z.1 : ℤ) : ℝ) ≤ R ∧ -(R : ℝ) ≤ ((⌊X⌋ - z.1 : ℤ) : ℝ) := by
    obtain ⟨h3, h4⟩ := abs_le.mp h1
    constructor
    · exact_mod_cast h4
    · exact_mod_cast h3
  have hf0 := Int.floor_le X
  have hf1 := Int.lt_floor_add_one X
  push_cast at h2
  rw [abs_le]
  constructor <;> linarith [h2.1, h2.2]

/-- The wall copies of any world of orientation `o` are generated by the transverse input rule. -/
theorem roadAtPhase_wall_eq' (I : Run P p S) (kind : WorldKind) (o : Fin 2) (z : ℤ × ℤ) (j : ℤ)
    (b : Fin (I.plan.phaseSize : ℕ)) :
    Gauges.roadAtPhase I (Gauges.worldKey kind o z) (Gauges.wallCopy I (Gauges.worldKey kind o z) j) b =
      World.road (inputRoad I (Gauges.transverse o)) (Gauges.retained I (Gauges.worldKey kind o z))
        (Gauges.worldKey kind o z)
        (Gauges.seedCopy I (Gauges.wallCopy I (Gauges.worldKey kind o z) j)
          (wallPhaseOrigin I (Gauges.worldKey kind o z) j b))
        (wallPhaseOrigin I (Gauges.worldKey kind o z) j b) := by
  unfold Gauges.roadAtPhase
  rw [inputWorld_wall]
  have ho := Gauges.orientation_worldKey kind o z
  obtain rfl | rfl : o = 0 ∨ o = 1 := by fin_cases o <;> simp
  · simp only [wallPhaseOrigin, Gauges.wallCopy, ho, ite_true]
    rfl
  · have h1 : Gauges.orientation (Gauges.worldKey kind 1 z) ≠ 0 := by rw [ho]; decide
    simp only [wallPhaseOrigin, Gauges.wallCopy, h1, ite_false]
    rfl

theorem slabCoord_wallPhaseOrigin' (I : Run P p S) (hI : Side I) (kind : WorldKind) (o : Fin 2)
    (z : ℤ × ℤ) (j : ℤ) (b : Fin (I.plan.phaseSize : ℕ)) :
    slabCoord I o (toPlane (wallPhaseOrigin I (Gauges.worldKey kind o z) j b)) = j := by
  simp only [wallPhaseOrigin, nominalOrigin_wallCopy, copyOrientation_wallCopy,
    Gauges.orientation_worldKey, R418.toPlane_add, slabCoord_add, slabCoord_zsmul_periods,
    offsetVector_toPlane_side I hI, slabCoord_smul, slabCoord_transverse_periods, mul_zero, add_zero]

theorem slabCoord_wall_phaseCoord' (I : Run P p S) (kind : WorldKind) (o : Fin 2) (z : ℤ × ℤ)
    (j : ℤ) :
    slabCoord I o (toPlane (Gauges.copyOrigin I (Gauges.wallCopy I (Gauges.worldKey kind o z) j))) =
      j := by
  rw [copyOrigin_wallCopy, Gauges.orientation_worldKey, slabCoord_zsmul_periods]

theorem phasedRegistration_transWall_fst (I : Run P p S) (hI : Side I) (kind : WorldKind)
    (o : Fin 2) (i j K : ℤ) (a : Fin (I.plan.phaseSize : ℕ)) (ω : I.Ω) :
    (phasedRegistration I a (Gauges.worldKey kind o (i • I.periods o),
      Gauges.wallCopy I (Gauges.worldKey kind o (i • I.periods o)) j, K, 0) ω).1 = j - i := by
  have hx : (Gauges.meshPoint I (Gauges.worldKey kind o (i • I.periods o))
      (phasedNominalPoint I (Gauges.worldKey kind o (i • I.periods o),
        Gauges.wallCopy I (Gauges.worldKey kind o (i • I.periods o)) j, K, 0) ω)).1 = j - i := by
    rw [meshPoint_transKey]
    simp only [phasedNominalPoint, Gauges.displacement, nominalOrigin_wallCopy,
      copyOrientation_wallCopy, Gauges.orientation_worldKey, R418.toPlane_add, slabCoord_add,
      offsetVector_toPlane_side I hI, slabCoord_smul, slabCoord_transverse_periods, mul_zero, add_zero,
      R418.toPlane_zsmul, slabCoord_periods, mul_one]
  change ⌈(Gauges.meshPoint I (Gauges.worldKey kind o (i • I.periods o)) _).1 - 1 / 2⌉ = j - i
  rw [hx, Int.ceil_eq_iff]
  push_cast
  constructor <;> linarith

/-! ### Non-access roles -/

theorem roleOf_ne_other_original (I : Run P p S) (o : Fin 2) (e : Edge) :
    roleOf I o (.inl (none, e)) ≠ Role.other := by
  simp only [roleOf, primitiveKey]
  split_ifs <;> decide

theorem roleOfKind_ne_other (k : WorldKind) (hk : k ≠ WorldKind.access) : roleOfKind k ≠ Role.other := by
  revert hk
  fin_cases k <;> decide

theorem roleOf_ne_other_envCoord (I : Run P p S) (o : Fin 2) (w : WorldKey) (hw : w.1 ≠ WorldKind.access)
    (T : Set Edge) (e : Edge) : roleOf I o (World.environmentCoordinate T w e) ≠ Role.other := by
  by_cases he : e ∈ T
  · simp only [World.environmentCoordinate, he, ite_true]
    exact roleOf_ne_other_original I o e
  · simp only [World.environmentCoordinate, he, ite_false, roleOf, primitiveKey]
    exact roleOfKind_ne_other _ hw

theorem roleOf_ne_other_seed (I : Run P p S) (o : Fin 2) (r : RoadCopy I.periods I.plan.phaseSize)
    (hr : r.1.1.1 ≠ WorldKind.access) (i : I.U.Index) :
    roleOf I o (.inr (.inl (r, i))) ≠ Role.other := by
  simp only [roleOf, primitiveKey]
  exact roleOfKind_ne_other _ hr

theorem roleOf_ne_other_phase (I : Run P p S) (o : Fin 2) (w : WorldKey) (hw : w.1 ≠ WorldKind.access)
    (x : ℤ × ℤ) : roleOf I o (.inr (.inr (w, x))) ≠ Role.other := by
  simp only [roleOf, primitiveKey]
  exact roleOfKind_ne_other _ hw

theorem transitionKey_fst (I : Run P p S) (o side : Fin 2) (i : ℤ) :
    (transitionKey I o side i).1 ≠ WorldKind.access := by
  simp only [transitionKey, Gauges.transitionWorld, Gauges.worldKey]
  split_ifs <;> decide

theorem transitionKey_eq (I : Run P p S) (o side : Fin 2) (i : ℤ) :
    transitionKey I o side i = Gauges.worldKey (if side = 0 then WorldKind.incoming else
      WorldKind.outgoing) o (i • I.periods o) := rfl

/-- A slot support of a non-access role is contained in a transition support. -/
theorem slotSupport_sub_transitionSupport (I : Run P p S) (o : Fin 2) {rl : Role}
    (hrl : rl ≠ Role.other) (i k : ℤ) {ρ₁ ρ₂ : ℝ} (h : ρ₁ + |(k : ℝ) - i| ≤ 64 + ρ₂) :
    slotSupport I o ρ₁ rl k ⊆ transitionSupport I o ρ₂ i := by
  rintro q ⟨hq1, hq2⟩
  refine ⟨hq1 ▸ hrl, ?_⟩
  have := abs_sub_le (slab I o q) k i
  linarith

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement
