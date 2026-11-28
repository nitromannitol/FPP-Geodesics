/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.WallExcess
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.WallExcessAuxGeometry
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.SideStationary
public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.BirkhoffDecreasing

/-!
# The excess on one side of a staircase: stationary variables

Setup for the sublinear wall excess bound. Fix a period word `w` and write `ℓ = staircaseLine 0 w`,
`L = w.length`, `q = w.sum`. For a side `S` of `ℓ` and a configuration `ω` let
`wallSubD w S ω m n = D_S(ℓ m, ℓ n)`, `wallSubX w S ω i` the infimum of the increments
`D(ℓ(iL), ℓ n) - D(ℓ((i+1)L), ℓ n)` over `n ≥ (i+1) L` and
`wallSubV w S ω i m = D(iL, (i+m)L) - D((i+1)L, (i+m)L) - X_i`.

* the staircase shifted by `i q` is the staircase re-indexed by `i L`, and its closed sides do not
  change (`wallSub_closedLeftSide_comp_add`);
* covariance: `V_{i,m}(ω) = V_{0,m}(θ_{i q} ω)` (`wallSubV_shift`);
* measurability and integrability of `V_{0,m}` and `D_0`;
* the bounds of `wall_excess_bounds` for `D`, `X`, `V` as above.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-! ### The shifted staircase -/

/-- Moving the index of the staircase through `0` by `i` periods adds `i q`. -/
theorem wallSub_staircaseLine_add_mul (w : List (ℤ × ℤ)) (hw : w ≠ []) (i n : ℤ) :
    staircaseLine 0 w (n + i * (w.length : ℤ)) = staircaseLine 0 w n + i • w.sum := by
  have hL : (w.length : ℤ) ≠ 0 := by
    exact_mod_cast (List.length_pos_iff.mpr hw).ne'
  simp only [staircaseLine, Int.add_mul_ediv_right _ _ hL, Int.add_mul_emod_self_right, add_smul]
  abel

/-- The staircase through `x + z` is the staircase through `x`, translated by `z`. -/
theorem wallSub_staircaseLine_add (x z : ℤ × ℤ) (w : List (ℤ × ℤ)) (n : ℤ) :
    staircaseLine (x + z) w n = staircaseLine x w n + z := by
  simp only [staircaseLine]
  abel

/-- The staircase through `i q` is the staircase through `0` re-indexed by `i` periods. -/
theorem wallSub_staircaseLine_shift (w : List (ℤ × ℤ)) (hw : w ≠ []) (i : ℤ) :
    staircaseLine (0 + i • w.sum) w =
      fun n => staircaseLine 0 w (n + i * (w.length : ℤ)) := by
  funext n
  rw [wallSub_staircaseLine_add 0 _ w n, wallSub_staircaseLine_add_mul w hw]

theorem wallSub_range_comp_add (ℓ : ℤ → ℤ × ℤ) (c : ℤ) :
    Set.range (fun k => ℓ (k + c)) = Set.range ℓ := by
  ext y
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k + c, rfl⟩
  · rintro ⟨k, rfl⟩; exact ⟨k - c, by simp⟩

theorem wallSub_isLeftNeighbor_comp_add (ℓ : ℤ → ℤ × ℤ) (c n : ℤ) (y : ℤ × ℤ) :
    Planar.IsLeftNeighbor (fun k => ℓ (k + c)) n y ↔ Planar.IsLeftNeighbor ℓ (n + c) y := by
  unfold Planar.IsLeftNeighbor
  rw [wallSub_range_comp_add]
  have h1 : n + 1 + c = n + c + 1 := by ring
  have h2 : n - 1 + c = n + c - 1 := by ring
  simp only [h1, h2]

theorem wallSub_isRightNeighbor_comp_add (ℓ : ℤ → ℤ × ℤ) (c n : ℤ) (y : ℤ × ℤ) :
    Planar.IsRightNeighbor (fun k => ℓ (k + c)) n y ↔ Planar.IsRightNeighbor ℓ (n + c) y := by
  unfold Planar.IsRightNeighbor
  rw [wallSub_range_comp_add]
  have h1 : n + 1 + c = n + c + 1 := by ring
  have h2 : n - 1 + c = n + c - 1 := by ring
  simp only [h1, h2]

theorem wallSub_isLeftOf_comp_add_iff (ℓ : ℤ → ℤ × ℤ) (c : ℤ) (z : ℤ × ℤ) :
    Planar.IsLeftOf (fun k => ℓ (k + c)) z ↔ Planar.IsLeftOf ℓ z := by
  unfold Planar.IsLeftOf
  simp only [wallSub_range_comp_add]
  constructor
  · rintro ⟨n, y, hy, p⟩
    exact ⟨n + c, y, (wallSub_isLeftNeighbor_comp_add ℓ c n y).1 hy, p⟩
  · rintro ⟨n, y, hy, p⟩
    exact ⟨n - c, y, (wallSub_isLeftNeighbor_comp_add ℓ c (n - c) y).2 (by rwa [sub_add_cancel]), p⟩

theorem wallSub_isRightOf_comp_add_iff (ℓ : ℤ → ℤ × ℤ) (c : ℤ) (z : ℤ × ℤ) :
    Planar.IsRightOf (fun k => ℓ (k + c)) z ↔ Planar.IsRightOf ℓ z := by
  unfold Planar.IsRightOf
  simp only [wallSub_range_comp_add]
  constructor
  · rintro ⟨n, y, hy, p⟩
    exact ⟨n + c, y, (wallSub_isRightNeighbor_comp_add ℓ c n y).1 hy, p⟩
  · rintro ⟨n, y, hy, p⟩
    exact ⟨n - c, y, (wallSub_isRightNeighbor_comp_add ℓ c (n - c) y).2
      (by rwa [sub_add_cancel]), p⟩

/-- Re-indexing a line by a constant does not change its closed left side. -/
theorem wallSub_closedLeftSide_comp_add (ℓ : ℤ → ℤ × ℤ) (c : ℤ) :
    closedLeftSide (fun n => ℓ (n + c)) = closedLeftSide ℓ := by
  ext z
  simp only [closedLeftSide, Set.mem_union, Set.mem_ofPred_eq, wallSub_range_comp_add,
    wallSub_isLeftOf_comp_add_iff]

/-- Re-indexing a line by a constant does not change its closed right side. -/
theorem wallSub_closedRightSide_comp_add (ℓ : ℤ → ℤ × ℤ) (c : ℤ) :
    closedRightSide (fun n => ℓ (n + c)) = closedRightSide ℓ := by
  ext z
  simp only [closedRightSide, Set.mem_union, Set.mem_ofPred_eq, wallSub_range_comp_add,
    wallSub_isRightOf_comp_add_iff]

/-! ### The variables -/

/-- The real side distance between two vertices of the staircase through `0`. -/
noncomputable def wallSubD (w : List (ℤ × ℤ)) (S : Set (ℤ × ℤ)) (ω : Config) (m n : ℤ) : ℝ :=
  (sideDist ω S (staircaseLine 0 w m) (staircaseLine 0 w n)).toReal

/-- The infimum `X_i` of the increments `D(iL, n) - D((i+1)L, n)`, `n ≥ (i+1) L`. -/
noncomputable def wallSubX (w : List (ℤ × ℤ)) (S : Set (ℤ × ℤ)) (ω : Config) (i : ℤ) : ℝ :=
  ⨅ n : ℕ, (wallSubD w S ω (i * (w.length : ℤ)) ((i + 1) * (w.length : ℤ) + n) -
    wallSubD w S ω ((i + 1) * (w.length : ℤ)) ((i + 1) * (w.length : ℤ) + n))

/-- The variable `V_{i,m} = D(iL, (i+m)L) - D((i+1)L, (i+m)L) - X_i`. -/
noncomputable def wallSubV (w : List (ℤ × ℤ)) (S : Set (ℤ × ℤ)) (ω : Config) (i : ℤ) (m : ℕ) :
    ℝ :=
  wallSubD w S ω (i * (w.length : ℤ)) ((i + m) * (w.length : ℤ)) -
    wallSubD w S ω ((i + 1) * (w.length : ℤ)) ((i + m) * (w.length : ℤ)) - wallSubX w S ω i

theorem wallSubD_nonneg (w : List (ℤ × ℤ)) (S : Set (ℤ × ℤ)) (ω : Config) (m n : ℤ) :
    0 ≤ wallSubD w S ω m n :=
  ENNReal.toReal_nonneg

theorem wallSubD_congr (w : List (ℤ × ℤ)) (S : Set (ℤ × ℤ)) (ω : Config) {a a' b b' : ℤ}
    (ha : a = a') (hb : b = b') : wallSubD w S ω a b = wallSubD w S ω a' b' := by
  subst ha hb
  rfl

/-! ### Covariance -/

/-- Covariance of the real side distance: `D(θ_{i q} ω)(a, b) = D(ω)(a + iL, b + iL)`. -/
theorem wallSubD_shift (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (w : List (ℤ × ℤ)) (hw : w ≠ []) (S : Set (ℤ × ℤ))
    (hS : S = closedLeftSide (staircaseLine 0 w) ∨ S = closedRightSide (staircaseLine 0 w))
    (ω : Config) (i a b : ℤ) :
    wallSubD w S (latticeShift (i • w.sum) ω) a b =
      wallSubD w S ω (a + i * (w.length : ℤ)) (b + i * (w.length : ℤ)) := by
  obtain ⟨-, hcov, -⟩ := sideDist_measurable_covariant_integrable P hP
  have key : ∀ m : ℤ, staircaseLine 0 w m + i • w.sum =
      staircaseLine 0 w (m + i * (w.length : ℤ)) :=
    fun m => (wallSub_staircaseLine_add_mul w hw i m).symm
  unfold wallSubD
  rcases hS with rfl | rfl
  · rw [(hcov (i • w.sum) 0 w ω _ _).1, wallSub_staircaseLine_shift w hw i,
      wallSub_closedLeftSide_comp_add, key, key]
  · rw [(hcov (i • w.sum) 0 w ω _ _).2, wallSub_staircaseLine_shift w hw i,
      wallSub_closedRightSide_comp_add, key, key]

/-- Covariance of `X`: `X_0(θ_{i q} ω) = X_i(ω)`. -/
theorem wallSubX_shift (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (w : List (ℤ × ℤ)) (hw : w ≠ []) (S : Set (ℤ × ℤ))
    (hS : S = closedLeftSide (staircaseLine 0 w) ∨ S = closedRightSide (staircaseLine 0 w))
    (ω : Config) (i : ℤ) :
    wallSubX w S (latticeShift (i • w.sum) ω) 0 = wallSubX w S ω i := by
  unfold wallSubX
  congr 1
  funext n
  rw [wallSubD_shift P hP w hw S hS, wallSubD_shift P hP w hw S hS]
  exact congrArg₂ (f := (· - ·)) (wallSubD_congr w S ω (by ring) (by ring))
    (wallSubD_congr w S ω (by ring) (by ring))

/-- Covariance of `V`: `V_{0,m}(θ_{i q} ω) = V_{i,m}(ω)`. -/
theorem wallSubV_shift (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (w : List (ℤ × ℤ)) (hw : w ≠ []) (S : Set (ℤ × ℤ))
    (hS : S = closedLeftSide (staircaseLine 0 w) ∨ S = closedRightSide (staircaseLine 0 w))
    (ω : Config) (i : ℤ) (m : ℕ) :
    wallSubV w S (latticeShift (i • w.sum) ω) 0 m = wallSubV w S ω i m := by
  unfold wallSubV
  rw [wallSubX_shift P hP w hw S hS, wallSubD_shift P hP w hw S hS,
    wallSubD_shift P hP w hw S hS]
  exact congrArg₂ (f := (· - ·))
    (congrArg₂ (f := (· - ·)) (wallSubD_congr w S ω (by ring) (by ring))
      (wallSubD_congr w S ω (by ring) (by ring))) rfl

/-! ### Measurability and integrability -/

theorem wallSubD_measurable (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (w : List (ℤ × ℤ)) (S : Set (ℤ × ℤ)) (m n : ℤ) :
    Measurable fun ω => wallSubD w S ω m n :=
  ((sideDist_measurable_covariant_integrable P hP).1 S _ _).ennreal_toReal

theorem wallSubX_measurable (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (w : List (ℤ × ℤ)) (S : Set (ℤ × ℤ)) (i : ℤ) :
    Measurable fun ω => wallSubX w S ω i := by
  unfold wallSubX
  exact Measurable.iInf fun n =>
    (wallSubD_measurable P hP w S _ _).sub (wallSubD_measurable P hP w S _ _)

theorem wallSubV_measurable (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (w : List (ℤ × ℤ)) (S : Set (ℤ × ℤ)) (i : ℤ) (m : ℕ) :
    Measurable fun ω => wallSubV w S ω i m := by
  unfold wallSubV
  exact ((wallSubD_measurable P hP w S _ _).sub (wallSubD_measurable P hP w S _ _)).sub
    (wallSubX_measurable P hP w S i)

/-- One period of the side distance is integrable. -/
theorem wallSubD_integrable (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (w : List (ℤ × ℤ)) (hw : IsPeriodWord w) (S : Set (ℤ × ℤ))
    (hS : S = closedLeftSide (staircaseLine 0 w) ∨ S = closedRightSide (staircaseLine 0 w))
    (m n : ℤ) : Integrable (fun ω => wallSubD w S ω m n) P := by
  obtain ⟨-, -, hint⟩ := sideDist_measurable_covariant_integrable P hP
  have h := hint 0 w hw m n
  refine integrable_toReal_of_lintegral_ne_top
    ((sideDist_measurable_covariant_integrable P hP).1 S _ _).aemeasurable ?_
  rcases hS with rfl | rfl
  · exact h.1.ne
  · exact h.2.ne

/-! ### The bounds of the wall excess -/

/-- `X_i` is the greatest lower bound of the increments. -/
theorem wallSubX_isGLB {ω : Config} (hω : IsMetricConfig ω) {w : List (ℤ × ℤ)}
    (hw : IsPeriodWord w) {S : Set (ℤ × ℤ)}
    (hS : S = closedLeftSide (staircaseLine 0 w) ∨ S = closedRightSide (staircaseLine 0 w))
    (i : ℤ) :
    IsGLB {t : ℝ | ∃ n : ℤ, (i + 1) * (w.length : ℤ) ≤ n ∧
        t = wallSubD w S ω (i * (w.length : ℤ)) n -
          wallSubD w S ω ((i + 1) * (w.length : ℤ)) n} (wallSubX w S ω i) := by
  obtain ⟨hsymm, htri, -, -⟩ := wallExcess_realDist_props hω hw hS (wallSubD w S ω)
    (fun _ _ => rfl)
  have habs := wallExcess_abs_incr_le (wallSubD w S ω) (w.length : ℤ) hsymm htri i
  have hset : {t : ℝ | ∃ n : ℤ, (i + 1) * (w.length : ℤ) ≤ n ∧
        t = wallSubD w S ω (i * (w.length : ℤ)) n -
          wallSubD w S ω ((i + 1) * (w.length : ℤ)) n} =
      Set.range (fun n : ℕ => wallSubD w S ω (i * (w.length : ℤ)) ((i + 1) * (w.length : ℤ) + n) -
        wallSubD w S ω ((i + 1) * (w.length : ℤ)) ((i + 1) * (w.length : ℤ) + n)) := by
    ext t
    constructor
    · rintro ⟨n, hn, rfl⟩
      refine ⟨(n - (i + 1) * (w.length : ℤ)).toNat, ?_⟩
      have : ((n - (i + 1) * (w.length : ℤ)).toNat : ℤ) = n - (i + 1) * (w.length : ℤ) :=
        Int.toNat_of_nonneg (by omega)
      simp only [this]
      rw [add_sub_cancel]
    · rintro ⟨n, rfl⟩
      exact ⟨_, by omega, rfl⟩
  rw [hset]
  refine isGLB_ciInf ⟨-wallSubD w S ω (i * (w.length : ℤ)) ((i + 1) * (w.length : ℤ)), ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (abs_le.1 (habs _)).1

/-- `V_{i,m}` is nonnegative and at most `2 D_i` for `m ≥ 1`. -/
theorem wallSubV_bounds {ω : Config} (hω : IsMetricConfig ω) {w : List (ℤ × ℤ)}
    (hw : IsPeriodWord w) {S : Set (ℤ × ℤ)}
    (hS : S = closedLeftSide (staircaseLine 0 w) ∨ S = closedRightSide (staircaseLine 0 w))
    (i : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ wallSubV w S ω i m ∧ wallSubV w S ω i m ≤
      2 * wallSubD w S ω (i * (w.length : ℤ)) ((i + 1) * (w.length : ℤ)) :=
  (wall_excess_bounds ω hω 0 w hw S hS (wallSubD w S ω) (fun _ _ => rfl) (wallSubX w S ω)
    (wallSubX_isGLB hω hw hS) (wallSubV w S ω) (fun _ _ => rfl)).2.2.1 i m hm

/-- `V_{i,m}` decreases in `m ≥ 1`. -/
theorem wallSubV_anti {ω : Config} (hω : IsMetricConfig ω) {w : List (ℤ × ℤ)}
    (hw : IsPeriodWord w) {S : Set (ℤ × ℤ)}
    (hS : S = closedLeftSide (staircaseLine 0 w) ∨ S = closedRightSide (staircaseLine 0 w))
    (i : ℤ) (m : ℕ) (hm : 1 ≤ m) : wallSubV w S ω i (m + 1) ≤ wallSubV w S ω i m :=
  (wall_excess_bounds ω hω 0 w hw S hS (wallSubD w S ω) (fun _ _ => rfl) (wallSubX w S ω)
    (wallSubX_isGLB hω hw hS) (wallSubV w S ω) (fun _ _ => rfl)).2.2.2.1 i m hm

/-- `V_{i,m} → 0` as `m → ∞`. -/
theorem wallSubV_tendsto {ω : Config} (hω : IsMetricConfig ω) {w : List (ℤ × ℤ)}
    (hw : IsPeriodWord w) {S : Set (ℤ × ℤ)}
    (hS : S = closedLeftSide (staircaseLine 0 w) ∨ S = closedRightSide (staircaseLine 0 w))
    (i : ℤ) : Tendsto (fun m : ℕ => wallSubV w S ω i m) atTop (𝓝 0) :=
  (wall_excess_bounds ω hω 0 w hw S hS (wallSubD w S ω) (fun _ _ => rfl) (wallSubX w S ω)
    (wallSubX_isGLB hω hw hS) (wallSubV w S ω) (fun _ _ => rfl)).2.2.2.2.1 i

/-- The telescoped bound for the excess. -/
theorem wallSub_excess_le {ω : Config} (hω : IsMetricConfig ω) {w : List (ℤ × ℤ)}
    (hw : IsPeriodWord w) {S : Set (ℤ × ℤ)}
    (hS : S = closedLeftSide (staircaseLine 0 w) ∨ S = closedRightSide (staircaseLine 0 w))
    (k m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k) (n : ℤ) (hn : 0 ≤ n) :
    wallSubD w S ω (-(k : ℤ) * (w.length : ℤ)) 0 + wallSubD w S ω 0 n -
        wallSubD w S ω (-(k : ℤ) * (w.length : ℤ)) n ≤
      (∑ i ∈ Finset.Icc (-(k : ℤ)) (-(m : ℤ)), wallSubV w S ω i m) +
        2 * ∑ i ∈ Finset.Icc (-(m : ℤ) + 1) (-1),
          wallSubD w S ω (i * (w.length : ℤ)) ((i + 1) * (w.length : ℤ)) :=
  (wall_excess_bounds ω hω 0 w hw S hS (wallSubD w S ω) (fun _ _ => rfl) (wallSubX w S ω)
    (wallSubX_isGLB hω hw hS) (wallSubV w S ω) (fun _ _ => rfl)).2.2.2.2.2 k m hm hmk n hn

/-- A crude bound of the excess for a fixed `k`, uniform in the boundary vertex. -/
theorem wallSub_excess_le_two {ω : Config} (hω : IsMetricConfig ω) {w : List (ℤ × ℤ)}
    (hw : IsPeriodWord w) {S : Set (ℤ × ℤ)}
    (hS : S = closedLeftSide (staircaseLine 0 w) ∨ S = closedRightSide (staircaseLine 0 w))
    (k : ℕ) (n : ℤ) :
    wallSubD w S ω (-(k : ℤ) * (w.length : ℤ)) 0 + wallSubD w S ω 0 n -
        wallSubD w S ω (-(k : ℤ) * (w.length : ℤ)) n ≤
      2 * wallSubD w S ω (-(k : ℤ) * (w.length : ℤ)) 0 := by
  obtain ⟨hsymm, htri, -, -⟩ := wallExcess_realDist_props hω hw hS (wallSubD w S ω)
    (fun _ _ => rfl)
  have h1 := htri 0 (-(k : ℤ) * (w.length : ℤ)) n
  have h2 := hsymm 0 (-(k : ℤ) * (w.length : ℤ))
  linarith

end AhlbergHoffman.A2.Prescribed
