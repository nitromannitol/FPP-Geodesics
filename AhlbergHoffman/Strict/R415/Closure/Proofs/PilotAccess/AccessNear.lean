/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess.AccessCopies
import Mathlib.Tactic

/-! # Near labels of an access cell

Under the fineness `100 (1 + ‖frame‖) ≤ n` a lattice displacement of length `ℓ` moves the mesh vector by at
most `ℓ / 50` (`abs_meshV_le_fine`); points of a frame tube of radius `ρ` around a nominal segment are within
`2ρ` of it in mesh coordinates (`meshV_near`); under tracking the clock increases by less than `1` over two
occurrence units (`clock_le_of_track`). A label within the label radius of a cell `c` runs, at clock `t`,
through mesh points near `(c + 1/2) ± (t − center)` along its axis, so a coordinate whose location is near
such a point lies in the declared neighbourhood of `c` (`near_mem_neighborhood`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Access AhlbergHoffman.Strict.R415.Closure
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- The fineness hypothesis of the local-agreement lemmas. -/
abbrev Fine (I : Run P p S) : Prop :=
  100 * (1 + ‖(I.plan.g.frame : Plane →L[ℝ] Fin 2 → ℝ)‖) ≤ ((I.n : ℕ) : ℝ)

/-! ### Mesh bounds -/

theorem norm_frame_scaled_le_fine (I : Run P p S) (hfine : Fine I) (v : Plane) :
    ‖I.plan.g.frame ((1 / (I.n : ℝ)) • v)‖ ≤ ‖v‖ / 100 := by
  have hn : (0 : ℝ) < I.n := by positivity
  have hop := (I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm ((1 / (I.n : ℝ)) • v)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn)] at hop
  have hf : ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ ≤ (I.n : ℝ) / 100 := by
    have := hfine
    have h0 : 0 ≤ ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ := norm_nonneg _
    change 100 * (1 + _) ≤ ((I.n : ℕ) : ℝ) at this
    have : ((I.n : ℕ) : ℝ) = (I.n : ℝ) := rfl
    linarith
  have hv : 0 ≤ ‖v‖ := norm_nonneg v
  calc ‖I.plan.g.frame ((1 / (I.n : ℝ)) • v)‖
      = ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ)) ((1 / (I.n : ℝ)) • v)‖ := rfl
    _ ≤ ‖(I.plan.g.frame : Plane →L[ℝ] (Fin 2 → ℝ))‖ * (1 / (I.n : ℝ) * ‖v‖) := hop
    _ ≤ (I.n : ℝ) / 100 * (1 / (I.n : ℝ) * ‖v‖) :=
        mul_le_mul_of_nonneg_right hf (by positivity)
    _ = ‖v‖ / 100 := by field_simp

theorem abs_meshV_le_fine (I : Run P p S) (hfine : Fine I) (o : Fin 2) (v : Plane) (i : Fin 2) :
    |meshV I o v i| ≤ ‖v‖ / 50 := by
  have h := PilotReplacement.abs_comparisonFrame_le I o ((1 / (I.n : ℝ)) • v) i
  have h2 := norm_frame_scaled_le_fine I hfine v
  change |comparisonFrame I o ((1 / (I.n : ℝ)) • v) i| ≤ _
  linarith

/-- Points of a frame tube around a nominal segment are near it in mesh coordinates. -/
theorem meshV_near (I : Run P p S) (o : Fin 2) {v : Plane} {axis : Fin 2}
    (hv : comparisonFrame I o v = Pi.single axis 1) {x : Plane} {t ρ : ℝ}
    (h : ‖I.plan.g.frame ((1 / (I.n : ℝ)) • x - t • v)‖ ≤ ρ) (i : Fin 2) :
    |meshV I o x i - t * (Pi.single axis (1 : ℝ) : Fin 2 → ℝ) i| ≤ 2 * ρ := by
  have h1 := PilotReplacement.abs_comparisonFrame_le I o ((1 / (I.n : ℝ)) • x - t • v) i
  have he : comparisonFrame I o ((1 / (I.n : ℝ)) • x - t • v) i =
      meshV I o x i - t * (Pi.single axis (1 : ℝ) : Fin 2 → ℝ) i := by
    simp only [map_sub, map_smul, hv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [he] at h1
  linarith

/-! ### Walk points and clocks -/

theorem norm_walkPoint_sub_vertex (R : ParametrizedWalk) (u : ℝ) :
    ‖walkPoint R u - toPlane (R.1.1 ⌊u⌋)‖ ≤ 1 := by
  have he : walkPoint R u - toPlane (R.1.1 ⌊u⌋) =
      (u - ⌊u⌋) • (toPlane (R.1.1 (⌊u⌋ + 1)) - toPlane (R.1.1 ⌊u⌋)) := by
    simp only [walkPoint]
    module
  rw [he, norm_smul, Roads.norm_toPlane_sub_of_adj (R.2.1 _), mul_one, Real.norm_eq_abs,
    abs_of_nonneg (Roads.occurrenceFraction_nonneg u)]
  exact Roads.occurrenceFraction_le_one u

theorem norm_vertex_sub_vertex (R : ParametrizedWalk) (i : ℤ) (n : ℕ) :
    ‖toPlane (R.1.1 (i + n)) - toPlane (R.1.1 i)‖ ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := Roads.norm_toPlane_sub_of_adj (R.2.1 (i + n))
    have he : toPlane (R.1.1 (i + ((n + 1 : ℕ) : ℤ))) - toPlane (R.1.1 i) =
        (toPlane (R.1.1 (i + n + 1)) - toPlane (R.1.1 (i + n))) +
          (toPlane (R.1.1 (i + n)) - toPlane (R.1.1 i)) := by
      rw [show i + ((n + 1 : ℕ) : ℤ) = i + n + 1 by push_cast; ring]
      abel
    rw [he]
    push_cast
    linarith [norm_add_le (toPlane (R.1.1 (i + n + 1)) - toPlane (R.1.1 (i + n)))
      (toPlane (R.1.1 (i + n)) - toPlane (R.1.1 i))]

theorem norm_walkPoint_sub_le (R : ParametrizedWalk) {u v : ℝ} (huv : u ≤ v) (hvu : v ≤ u + 2) :
    ‖walkPoint R v - walkPoint R u‖ ≤ 5 := by
  have h1 := norm_walkPoint_sub_vertex R u
  have h2 := norm_walkPoint_sub_vertex R v
  have hfl : ⌊u⌋ ≤ ⌊v⌋ := Int.floor_mono huv
  have hfl2 : ⌊v⌋ ≤ ⌊u⌋ + 3 := by
    have := Int.floor_le_floor (show v ≤ u + 2 from hvu)
    have h3 : ⌊u + 2⌋ = ⌊u⌋ + 2 := by
      rw [show (u + 2 : ℝ) = u + ((2 : ℤ) : ℝ) by push_cast; ring, Int.floor_add_intCast]
    omega
  have h3 := norm_vertex_sub_vertex R ⌊u⌋ (⌊v⌋ - ⌊u⌋).toNat
  rw [show ⌊u⌋ + (((⌊v⌋ - ⌊u⌋).toNat : ℕ) : ℤ) = ⌊v⌋ by omega] at h3
  have h4 : (((⌊v⌋ - ⌊u⌋).toNat : ℕ) : ℝ) ≤ 3 := by
    have : (⌊v⌋ - ⌊u⌋).toNat ≤ 3 := by omega
    exact_mod_cast this
  have he : walkPoint R v - walkPoint R u =
      (walkPoint R v - toPlane (R.1.1 ⌊v⌋)) + (toPlane (R.1.1 ⌊v⌋) - toPlane (R.1.1 ⌊u⌋)) -
        (walkPoint R u - toPlane (R.1.1 ⌊u⌋)) := by abel
  rw [he]
  calc ‖(walkPoint R v - toPlane (R.1.1 ⌊v⌋)) + (toPlane (R.1.1 ⌊v⌋) - toPlane (R.1.1 ⌊u⌋)) -
        (walkPoint R u - toPlane (R.1.1 ⌊u⌋))‖
      ≤ ‖(walkPoint R v - toPlane (R.1.1 ⌊v⌋)) + (toPlane (R.1.1 ⌊v⌋) - toPlane (R.1.1 ⌊u⌋))‖ +
          ‖walkPoint R u - toPlane (R.1.1 ⌊u⌋)‖ := norm_sub_le _ _
    _ ≤ ‖walkPoint R v - toPlane (R.1.1 ⌊v⌋)‖ + ‖toPlane (R.1.1 ⌊v⌋) - toPlane (R.1.1 ⌊u⌋)‖ +
          ‖walkPoint R u - toPlane (R.1.1 ⌊u⌋)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ 5 := by linarith

/-- **Under tracking the clock increases by less than one over two occurrence units.** -/
theorem clock_le_of_track (I : Run P p S) (hfine : Fine I) (o : Fin 2) {R : ParametrizedWalk}
    {z : Plane} {axis : Fin 2}
    (htr : ∀ u, |meshV I o (walkPoint R u) axis - meshV I o z axis - R.1.2 u| ≤ 1 / 10)
    {u v : ℝ} (huv : u ≤ v) (hvu : v ≤ u + 2) : R.1.2 v ≤ R.1.2 u + 1 := by
  have hd := abs_meshV_le_fine I hfine o (walkPoint R v - walkPoint R u) axis
  have hn := norm_walkPoint_sub_le R huv hvu
  rw [meshV_sub] at hd
  simp only [Pi.sub_apply] at hd
  have h1 := abs_le.mp (htr u)
  have h2 := abs_le.mp (htr v)
  have h3 := abs_le.mp hd
  linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ### Near labels and the neighbourhood -/

theorem index_of_mem_nearLabels {Lr : ℕ} {c : ℤ × ℤ} {ℓ : RoadLabel} (hℓ : ℓ ∈ nearLabels Lr c) :
    |ℓ.index - (if ℓ.family = 0 then c.2 else c.1)| ≤ Lr := by
  obtain ⟨⟨f, k⟩, hk, rfl⟩ := Finset.mem_image.mp hℓ
  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and] at hk
  rw [abs_le]
  constructor <;> simp only [add_sub_cancel_left] <;> omega

/-- The axis along which a label's road advances: `0` for comparison roads, `1` for walls. -/
def labAxis (ℓ : RoadLabel) : Fin 2 := if ℓ.family = 1 then 1 else 0

theorem comparisonFrame_copyDirection (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) :
    comparisonFrame I o (Recipes.Integrator.copyDirection I (RealizedAccess.copy I o ℓ)) =
      Pi.single (labAxis ℓ) 1 := by
  by_cases hf : ℓ.family = 1
  · rw [copy_of_family_eq I o ℓ hf, copyDirection_world_wall, labAxis, ite_eq_left hf]
    exact comparisonFrame_transverse I o
  · rw [copy_of_family_ne I o ℓ hf, copyDirection_compCopy, labAxis, ite_eq_right hf]
    exact comparisonFrame_direction I o

/-- The displacement of a label's copy at a phase. -/
def labZ (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (b : Fin (I.plan.phaseSize : ℕ)) : ℤ × ℤ :=
  Gauges.nominalOrigin I (RealizedAccess.copy I o ℓ) +
    Gauges.offsetVector I (I.periods (Gauges.copyOrientation I (RealizedAccess.copy I o ℓ))) b

theorem displacement_eq_labZ (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (x : I.Ω) :
    Gauges.displacement I (RealizedAccess.copy I o ℓ) x =
      labZ I o ℓ (Gauges.phase I (RealizedAccess.copy I o ℓ) x) := rfl

theorem centerLevel_eq (I : Run P p S) (o : Fin 2) (ℓ : RoadLabel) (c : ℤ × ℤ) (x : I.Ω) :
    RealizedAccess.centerLevel I o ℓ c x =
      if ℓ.family = 0 then (c.1 : ℝ) + 1/2 - meshV I o (toPlane (Gauges.displacement I
        (RealizedAccess.copy I o ℓ) x)) 0
      else (c.2 : ℝ) + 1/2 - meshV I o (toPlane (Gauges.displacement I
        (RealizedAccess.copy I o ℓ) x)) 1 := by
  simp only [RealizedAccess.centerLevel, meshPoint_world]

/-- **The neighbourhood of a near label.** A spatial coordinate whose location is within `ε` of the point of
clock `t` of the nominal road of a near label lies in the declared neighbourhood when `t` is within `M` of
the window center and `M + Lr + ε + 1 ≤ R`. -/
theorem near_mem_neighborhood (I : Run P p S)
    (hdiv : Integrator.PhaseArithmetic.phaseDivisor I.plan ∣ (I.n : ℕ)) (o : Fin 2) {Lr R : ℕ}
    (c : ℤ × ℤ) {ℓ : RoadLabel} (hℓ : ℓ ∈ nearLabels Lr c) (x : I.Ω) {q : I.Coord}
    (hq : q ∈ spatialSet I) {t M ε : ℝ}
    (ht : |t - RealizedAccess.centerLevel I o ℓ c x| ≤ M)
    (hloc : ∀ i, |meshV I o (Gauges.primitiveLocation I q) i -
      meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) i -
        t * (Pi.single (labAxis ℓ) (1 : ℝ) : Fin 2 → ℝ) i| ≤ ε)
    (hR : M + Lr + ε + 1 ≤ R) :
    q ∈ RealizedAccess.neighborhood I o R c := by
  have hidx := index_of_mem_nearLabels hℓ
  have hidx' : |(ℓ.index : ℝ) - ((if ℓ.family = 0 then c.2 else c.1 : ℤ) : ℝ)| ≤ Lr := by
    exact_mod_cast hidx
  have h0 := abs_le.mp (hloc 0)
  have h1 := abs_le.mp (hloc 1)
  have hM := abs_le.mp ht
  rw [centerLevel_eq] at hM
  apply mem_neighborhood_of_mesh I o R c hq
  all_goals
    generalize hm : meshV I o (Gauges.primitiveLocation I q) = m at h0 h1 ⊢
    by_cases hf : ℓ.family = 1
    · have hz : meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) =
          (ℓ.index : ℝ) • Pi.single 0 1 +
            Gauges.phaseFraction I (Gauges.phase I (RealizedAccess.copy I o ℓ) x) • Pi.single 1 1 := by
        rw [displacement_eq_labZ, labZ, copy_of_family_eq I o ℓ hf]
        exact meshV_wallPhaseOrigin I hdiv o ℓ.index _
      have hf0 : ℓ.family ≠ 0 := by rw [hf]; decide
      generalize Gauges.phaseFraction I (Gauges.phase I (RealizedAccess.copy I o ℓ) x) = φ at hz
      simp only [hz, labAxis, ite_eq_left hf, hf0, ite_false, Pi.add_apply, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul] at h0 h1 hidx' hM
      norm_num at h0 h1 hidx' hM
      rw [abs_le] at hidx' ⊢
      constructor <;> linarith [hidx'.1, hidx'.2, h0.1, h0.2, h1.1, h1.2, hM.1, hM.2]
    · have hz : meshV I o (toPlane (Gauges.displacement I (RealizedAccess.copy I o ℓ) x)) =
          (ℓ.index : ℝ) • Pi.single 1 1 := by
        rw [copy_of_family_ne I o ℓ hf, displacement_compCopy, meshV_zsmul_transverse]
      have hf0 : ℓ.family = 0 := by
        rcases Fin.exists_fin_two.mp ⟨ℓ.family, rfl⟩ with h | h
        · exact h
        · exact absurd h hf
      simp only [hz, labAxis, hf0, ite_true, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul] at h0 h1 hidx' hM
      norm_num at h0 h1 hidx' hM
      rw [abs_le] at hidx' ⊢
      constructor <;> linarith [hidx'.1, hidx'.2, h0.1, h0.2, h1.1, h1.2, hM.1, hM.2]

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
