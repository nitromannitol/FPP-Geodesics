/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Extraction.CutSkeleton
public import AhlbergHoffman.Strict.R415.Geometry.Cones
import AhlbergHoffman.Strict.MI.AllPairs.Geometry
import AhlbergHoffman.Infra.Shape.Cylinder

/-! # Fine directions of the long geodesic in the metric event

An edge-only event and fine directions.

The fine exit partition `fp` of radius `ϱ` of the frame coordinates `P` of the
geodesic (`Geometry.FinePartition`, real occurrence times) has planar increments
`z_j = φ⁻¹ (P τ_{j+1} - P τ_j)`. Costs are read at the vertex visits `⌈τ_j⌉`
(`fineVisit`, `fineCost`), so no fractional edge cost is needed:

* `sum_fineCost`: the fine costs add up to the cost of the geodesic;
* `fineCost_ge`: the all-pairs vertex bound gives `n μ(z_j) - e - R₀ ≤ t_j`, where
  `R₀ = 4 μ_max ‖φ⁻¹‖ · frameStepBound φ` pays the rounding of both endpoints;
* `fine_direction_bounds`: with the extreme-point modulus the norm mass of the increments
  directed outside the open set `U`
  is at most `εN`, there are at most `εN/r + 1` such increments, the norm length
  `S = ∑ μ(z_j)` is at most `N + (excess + e'M)/n`, and the transverse variation
  `∑ |y(z_j)|` is at most `ε_y S + C_y εN`.
-/

@[expose] public noncomputable section

open Finset Set
open scoped NNReal Classical

namespace AhlbergHoffman.Strict.R415.Recipes.Extraction

/-- Telescoping over consecutive fine times, in any additive group. -/
theorem fin_sum_telescope {G : Type*} [AddCommGroup G] {M : ℕ} (f : Fin (M + 1) → G) :
    (∑ i : Fin M, (f i.succ - f i.castSucc)) = f (Fin.last M) - f 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hh := ih (fun i => f i.castSucc)
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_zero] at hh
    simp only [Fin.succ_castSucc, Fin.succ_last]
    rw [hh]
    abel

/-- The source's transverse coordinate `y = s ξ₁ + ξ₂` of `(A,B)` frame coordinates. -/
def transverse (s : ℝ) (w : Fin 2 → ℝ) : ℝ := s * w 0 + w 1

theorem transverse_sub (s : ℝ) (v w : Fin 2 → ℝ) :
    transverse s (v - w) = transverse s v - transverse s w := by
  unfold transverse; simp only [Pi.sub_apply]; ring

theorem abs_transverse_le {s : ℝ} (hs : 0 ≤ s) (w : Fin 2 → ℝ) :
    |transverse s w| ≤ (s + 1) * ‖w‖ := by
  unfold transverse
  have h0 : |w 0| ≤ ‖w‖ := by simpa using norm_le_pi_norm w 0
  have h1 : |w 1| ≤ ‖w‖ := by simpa using norm_le_pi_norm w 1
  calc |s * w 0 + w 1| ≤ |s * w 0| + |w 1| := abs_add_le _ _
    _ = s * |w 0| + |w 1| := by rw [abs_mul, abs_of_nonneg hs]
    _ ≤ s * ‖w‖ + ‖w‖ := by gcongr
    _ = (s + 1) * ‖w‖ := by ring

section Fine

variable {φ : Plane ≃L[ℝ] (Fin 2 → ℝ)} {n : ℝ} {z : ℤ × ℤ} {γ : grid.Walk 0 z} {ϱ : ℝ} {M : ℕ}

/-- The planar increment of the `j`-th fine interval. -/
def fineIncrement (fp : Geometry.FinePartition (Geometry.walkCoordinates φ n γ) ϱ 0 γ.length M)
    (j : Fin M) : Plane :=
  φ.symm (Geometry.walkCoordinates φ n γ (fp.time j.succ) -
    Geometry.walkCoordinates φ n γ (fp.time j.castSucc))

/-- The vertex visit after a fine time. -/
def fineVisit (fp : Geometry.FinePartition (Geometry.walkCoordinates φ n γ) ϱ 0 γ.length M)
    (k : Fin (M + 1)) : ℕ :=
  ⌈fp.time k⌉₊

/-- The cost of the `j`-th fine interval, read between vertex visits. -/
def fineCost (ω : Config)
    (fp : Geometry.FinePartition (Geometry.walkCoordinates φ n γ) ϱ 0 γ.length M) (j : Fin M) : ℝ :=
  (walkCost ω (γ.take (fineVisit fp j.succ)) : ℝ) - walkCost ω (γ.take (fineVisit fp j.castSucc))

variable (fp : Geometry.FinePartition (Geometry.walkCoordinates φ n γ) ϱ 0 γ.length M)

theorem fineVisit_mono {k k' : Fin (M + 1)} (h : k ≤ k') : fineVisit fp k ≤ fineVisit fp k' :=
  Nat.ceil_mono (fp.increasing.monotone h)

theorem sum_fineCost (ω : Config) : (∑ j, fineCost ω fp j) = walkCost ω γ := by
  have h := Geometry.fin_cost_telescope (fun k => (walkCost ω (γ.take (fineVisit fp k)) : ℝ))
  unfold fineCost
  rw [h]
  have h0 : fineVisit fp 0 = 0 := by unfold fineVisit; rw [fp.first]; simp
  have hl : fineVisit fp (Fin.last M) = γ.length := by
    unfold fineVisit; rw [fp.last]; exact Nat.ceil_natCast _
  rw [h0, hl, Geometry.walkCost_take_zero, Geometry.walkCost_take_length, NNReal.coe_zero, sub_zero]

theorem dist_ceil_le (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    dist (Geometry.walkCoordinates φ n γ t) (Geometry.walkCoordinates φ n γ (⌈t⌉₊ : ℝ)) ≤
      Geometry.frameStepBound φ / n := by
  have hlip := (Geometry.walkCoordinates_lipschitz φ hn γ).dist_le_mul t (⌈t⌉₊ : ℝ)
  have hd : dist t (⌈t⌉₊ : ℝ) ≤ 1 := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [Nat.le_ceil t])]
    linarith [Nat.ceil_lt_add_one ht]
  have hs : (Geometry.walkSpeed φ hn : ℝ) = Geometry.frameStepBound φ / n := rfl
  rw [hs] at hlip
  have hpos : 0 ≤ Geometry.frameStepBound φ / n :=
    div_nonneg (zero_le_one.trans (Geometry.one_le_frameStepBound φ)) hn.le
  calc _ ≤ Geometry.frameStepBound φ / n * dist t (⌈t⌉₊ : ℝ) := hlip
    _ ≤ Geometry.frameStepBound φ / n * 1 := mul_le_mul_of_nonneg_left hd hpos
    _ = _ := mul_one _

/-- The vertex displacement of a fine interval in terms of frame coordinates. -/
theorem fine_vertex_displacement (hn : 0 < n) (j : Fin M) :
    toPlane (γ.getVert (fineVisit fp j.succ)) - toPlane (γ.getVert (fineVisit fp j.castSucc)) =
      n • φ.symm (Geometry.walkCoordinates φ n γ (fineVisit fp j.succ) -
        Geometry.walkCoordinates φ n γ (fineVisit fp j.castSucc)) := by
  rw [Geometry.walkCoordinates_natCast, Geometry.walkCoordinates_natCast, ← map_sub,
    ContinuousLinearEquiv.symm_apply_apply, ← smul_sub, smul_smul, mul_one_div_cancel hn.ne',
    one_smul]

/-- **The metric lower bound for a fine interval**, with the rounding of both ends. -/
theorem fineCost_ge {ω : Config} {μ : PlaneNorm} (hn : 0 < n) (j : Fin M) {e : ℝ}
    (hmetric : μ.1 (toPlane (γ.getVert (fineVisit fp j.succ)) -
        toPlane (γ.getVert (fineVisit fp j.castSucc))) - e ≤
      passageTime ω (γ.getVert (fineVisit fp j.castSucc)) (γ.getVert (fineVisit fp j.succ))) :
    n * μ.1 (fineIncrement fp j) -
        (e + 4 * muMax μ * ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * Geometry.frameStepBound φ) ≤
      fineCost ω fp j := by
  have hle := fineVisit_mono fp (Fin.castSucc_le_succ j)
  have hp := Shape.passageTime_le_walkCost ω (Geometry.walkPiece γ hle)
  have hc := Geometry.walkPiece_cost ω γ hle
  have hp' : (passageTime ω (γ.getVert (fineVisit fp j.castSucc))
      (γ.getVert (fineVisit fp j.succ)) : ℝ) ≤ walkCost ω (Geometry.walkPiece γ hle) :=
    NNReal.coe_le_coe.2 hp
  -- the rounding error
  have ht0 : 0 ≤ fp.time j.castSucc := (fp.time_mem _).1
  have ht1 : 0 ≤ fp.time j.succ := (fp.time_mem _).1
  have hr0 := dist_ceil_le (γ := γ) (φ := φ) hn ht0
  have hr1 := dist_ceil_le (γ := γ) (φ := φ) hn ht1
  obtain ⟨w, hwdef⟩ : ∃ w : Fin 2 → ℝ, w =
      (Geometry.walkCoordinates φ n γ (fp.time j.succ) -
        Geometry.walkCoordinates φ n γ (fineVisit fp j.succ)) -
      (Geometry.walkCoordinates φ n γ (fp.time j.castSucc) -
        Geometry.walkCoordinates φ n γ (fineVisit fp j.castSucc)) := ⟨_, rfl⟩
  have hw : ‖w‖ ≤ 2 * (Geometry.frameStepBound φ / n) := by
    have h1 : ‖Geometry.walkCoordinates φ n γ (fp.time j.succ) -
        Geometry.walkCoordinates φ n γ (fineVisit fp j.succ)‖ ≤ Geometry.frameStepBound φ / n := by
      rw [← dist_eq_norm]; exact hr1
    have h2 : ‖Geometry.walkCoordinates φ n γ (fp.time j.castSucc) -
        Geometry.walkCoordinates φ n γ (fineVisit fp j.castSucc)‖ ≤
        Geometry.frameStepBound φ / n := by
      rw [← dist_eq_norm]; exact hr0
    rw [hwdef]
    calc _ ≤ _ + _ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hφ := norm_nonneg (φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)
  have hsplit : n • fineIncrement fp j = (toPlane (γ.getVert (fineVisit fp j.succ)) -
      toPlane (γ.getVert (fineVisit fp j.castSucc))) + n • φ.symm w := by
    rw [fine_vertex_displacement fp hn j, ← smul_add, ← map_add]
    unfold fineIncrement
    congr 2
    rw [hwdef]
    abel
  have hround : μ.1 (n • φ.symm w) ≤
      4 * muMax μ * ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * Geometry.frameStepBound φ := by
    have h1 := AllPairs.seminorm_le_muMax μ (n • φ.symm w)
    have h2 := planeL1_le_two_norm (n • φ.symm w)
    have h3 : ‖n • φ.symm w‖ ≤ n * (‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * ‖w‖) := by
      rw [norm_smul, Real.norm_of_nonneg hn.le]
      exact mul_le_mul_of_nonneg_left ((φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane).le_opNorm w) hn.le
    have h4 : n * (‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * ‖w‖) ≤
        2 * ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * Geometry.frameStepBound φ := by
      have := mul_le_mul_of_nonneg_left hw (mul_nonneg hn.le hφ)
      calc _ = n * ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * ‖w‖ := by ring
        _ ≤ n * ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * (2 * (Geometry.frameStepBound φ / n)) := this
        _ = _ := by field_simp
    have hm := AllPairs.muMax_nonneg μ
    nlinarith
  have hnμ : μ.1 (n • fineIncrement fp j) = n * μ.1 (fineIncrement fp j) := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg hn.le]
  have htri := map_add_le_add μ.1 (toPlane (γ.getVert (fineVisit fp j.succ)) -
    toPlane (γ.getVert (fineVisit fp j.castSucc))) (n • φ.symm w)
  rw [← hsplit, hnμ] at htri
  have hfc : fineCost ω fp j = walkCost ω (Geometry.walkPiece γ hle) := by
    unfold fineCost; rw [hc]
  rw [hfc]
  linarith

/-- The lattice distance of the vertices of a fine interval. -/
theorem fine_planeL1_le (hn : 1 ≤ n) (j : Fin M) :
    planeL1 (toPlane (γ.getVert (fineVisit fp j.succ)) -
      toPlane (γ.getVert (fineVisit fp j.castSucc))) ≤
      2 * ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * (ϱ + 2 * Geometry.frameStepBound φ) * n := by
  have hn0 : 0 < n := lt_of_lt_of_le one_pos hn
  have h := planeL1_visits_le φ hn0 γ (fineVisit fp j.castSucc) (fineVisit fp j.succ)
  have ht0 : 0 ≤ fp.time j.castSucc := (fp.time_mem _).1
  have ht1 : 0 ≤ fp.time j.succ := (fp.time_mem _).1
  have hr0 := dist_ceil_le (γ := γ) (φ := φ) hn0 ht0
  have hr1 := dist_ceil_le (γ := γ) (φ := φ) hn0 ht1
  have htr := fp.trace_ball j (fp.time j.succ)
    ⟨(fp.increasing (Fin.castSucc_lt_succ (i := j))).le, le_rfl⟩
  have hfs : Geometry.frameStepBound φ / n ≤ Geometry.frameStepBound φ :=
    div_le_self (zero_le_one.trans (Geometry.one_le_frameStepBound φ)) hn
  have hd : ‖Geometry.walkCoordinates φ n γ (fineVisit fp j.succ) -
      Geometry.walkCoordinates φ n γ (fineVisit fp j.castSucc)‖ ≤
      ϱ + 2 * Geometry.frameStepBound φ := by
    rw [← dist_eq_norm]
    calc _ ≤ dist (Geometry.walkCoordinates φ n γ (fineVisit fp j.succ))
          (Geometry.walkCoordinates φ n γ (fp.time j.succ)) +
        dist (Geometry.walkCoordinates φ n γ (fp.time j.succ))
          (Geometry.walkCoordinates φ n γ (fineVisit fp j.castSucc)) := dist_triangle _ _ _
      _ ≤ dist (Geometry.walkCoordinates φ n γ (fineVisit fp j.succ))
          (Geometry.walkCoordinates φ n γ (fp.time j.succ)) +
        (dist (Geometry.walkCoordinates φ n γ (fp.time j.succ))
          (Geometry.walkCoordinates φ n γ (fp.time j.castSucc)) +
        dist (Geometry.walkCoordinates φ n γ (fp.time j.castSucc))
          (Geometry.walkCoordinates φ n γ (fineVisit fp j.castSucc))) := by
        gcongr; exact dist_triangle _ _ _
      _ ≤ Geometry.frameStepBound φ / n + (ϱ + Geometry.frameStepBound φ / n) := by
        rw [dist_comm] at hr1
        exact add_le_add hr1 (add_le_add htr hr0)
      _ ≤ _ := by linarith
  have hφ := norm_nonneg (φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)
  calc _ ≤ 2 * ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * n * _ := h
    _ ≤ 2 * ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * n * (ϱ + 2 * Geometry.frameStepBound φ) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

/-- The fine increments add up to the scaled target. -/
theorem sum_fineIncrement :
    (∑ j, fineIncrement fp j) = (1 / n) • toPlane z := by
  unfold fineIncrement
  rw [← map_sum, fin_sum_telescope (fun k => Geometry.walkCoordinates φ n γ (fp.time k))]
  rw [fp.last, fp.first]
  have h0 : Geometry.walkCoordinates φ n γ 0 = 0 := by
    have := Geometry.walkCoordinates_natCast φ n γ 0
    simp only [Nat.cast_zero, SimpleGraph.Walk.getVert_zero] at this
    rw [this]
    have hz : toPlane (0 : ℤ × ℤ) = 0 := by ext j; fin_cases j <;> simp [toPlane]
    rw [hz, smul_zero, map_zero]
  rw [h0, sub_zero, Geometry.walkCoordinates_natCast, SimpleGraph.Walk.getVert_length,
    ContinuousLinearEquiv.symm_apply_apply]

end Fine

/-- **Fine directions in the metric event.** For the open
direction set `U` around the extreme endpoint and the extreme-point modulus `d` at level `ε`
(hypothesis `hd`): the norm mass of the bad increments
(direction outside `U`) is at most `εN`, their number at most `εN/r + 1`, the norm
length `S` at most `N + (excess + e'M)/n`, and the transverse variation at most
`ε_y S + C_y εN`. -/
theorem fine_direction_bounds {ω : Config} {μ : PlaneNorm} {a : Plane} {U : Set Plane}
    {φ : Plane ≃L[ℝ] (Fin 2 → ℝ)} {n : ℝ} {z : ℤ × ℤ} {γ : grid.Walk 0 z} {ϱ : ℝ} {M : ℕ}
    (fp : Geometry.FinePartition (Geometry.walkCoordinates φ n γ) ϱ 0 γ.length M)
    (hn : 0 < n) {N ε d e excess cμ s εy : ℝ}
    (hN : 0 < N) (hcμ : 0 < cμ) (hcμle : ∀ x, cμ * ‖x‖ ≤ μ.1 x) (hs : 0 ≤ s) (hϱ : 0 < ϱ)
    (hεy : 0 ≤ εy)
    (hd : ∀ {ι : Type} (s T : Finset ι) (z : ι → Plane) (t : ι → ℝ) (n N e excess : ℝ),
      0 < n → 0 < N → T ⊆ s →
      (∀ i ∈ T, (μ.1 (z i))⁻¹ • z i ∉ U) →
      ‖(∑ i ∈ s, z i) - N • a‖ ≤ d * N →
      (1 - d) * N ≤ μ.1 (∑ i ∈ s, z i) →
      (∀ i ∈ s, n * μ.1 (z i) - e ≤ t i) → (∑ i ∈ s, t i) ≤ n * N + excess →
      (excess + e * s.card) / n ≤ d * N →
      (∑ i ∈ T, μ.1 (z i)) ≤ ε * N)
    (hgoodU : ∀ x ∈ U, |transverse s (φ x)| ≤ εy * μ.1 x)
    (hmetric : ∀ j, n * μ.1 (fineIncrement fp j) - e ≤ fineCost ω fp j)
    (htarget : ‖(1 / n) • toPlane z - N • a‖ ≤ d * N)
    (hlow : (1 - d) * N ≤ μ.1 ((1 / n) • toPlane z))
    (htotal : (walkCost ω γ : ℝ) ≤ n * N + excess)
    (hsmall : (excess + e * M) / n ≤ d * N) :
    (∑ j ∈ Finset.univ.filter (fun j => (μ.1 (fineIncrement fp j))⁻¹ • fineIncrement fp j ∉ U),
        μ.1 (fineIncrement fp j)) ≤ ε * N ∧
    ((Finset.univ.filter (fun j => (μ.1 (fineIncrement fp j))⁻¹ • fineIncrement fp j ∉ U)).card : ℝ) ≤
      ε * N / (cμ * ϱ / ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖) + 1 ∧
    (∑ j, μ.1 (fineIncrement fp j)) ≤ N + (excess + e * M) / n ∧
    (∑ j, |transverse s (φ (fineIncrement fp j))|) ≤
      εy * (∑ j, μ.1 (fineIncrement fp j)) +
        (s + 1) * ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ / cμ *
          (∑ j ∈ Finset.univ.filter (fun j => (μ.1 (fineIncrement fp j))⁻¹ • fineIncrement fp j ∉ U),
            μ.1 (fineIncrement fp j)) := by
  set T := Finset.univ.filter (fun j => (μ.1 (fineIncrement fp j))⁻¹ • fineIncrement fp j ∉ U)
  have hcard : ((univ : Finset (Fin M)).card : ℝ) = M := by simp
  have hsum := sum_fineIncrement fp
  have hcost := sum_fineCost fp ω
  have hmass : (∑ j ∈ T, μ.1 (fineIncrement fp j)) ≤ ε * N := by
    apply hd Finset.univ T (fineIncrement fp) (fineCost ω fp) n N e excess hn hN (filter_subset _ _)
    · intro j hj; exact (mem_filter.1 hj).2
    · rw [hsum]; exact htarget
    · rw [hsum]; exact hlow
    · intro j _; exact hmetric j
    · rw [hcost]; exact htotal
    · rw [hcard]; exact hsmall
  have hφpos : 0 < ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ := by
    apply norm_pos_iff.2
    intro h0
    have h2 : φ (EuclideanSpace.single 0 1) = 0 := by
      have := congrArg (fun L : Plane →L[ℝ] (Fin 2 → ℝ) => L (EuclideanSpace.single 0 1)) h0
      simp at this
    have h3 := congrArg φ.symm h2
    simp only [ContinuousLinearEquiv.symm_apply_apply, map_zero] at h3
    have h4 := congrArg (fun x : Plane => x 0) h3
    simp at h4
  refine ⟨hmass, ?_, ?_, ?_⟩
  · -- the number of bad increments
    have hr : 0 < cμ * ϱ / ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ := by positivity
    have h := Geometry.bad_fine_increment_count μ (fineIncrement fp) Finset.univ T
      (Finset.univ.filter fun j : Fin M => j.val + 1 < M) (filter_subset _ _) ?_ hr ?_
    · exact h.trans (by gcongr)
    · -- only the last increment is incomplete
      apply card_le_one.2
      intro i hi j hj
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_lt] at hi hj
      apply Fin.ext
      have := i.isLt; have := j.isLt
      omega
    · intro j hj
      have hfull := fp.full_step j (mem_filter.1 hj).2
      have hφz : ‖φ (fineIncrement fp j)‖ = ϱ := by
        unfold fineIncrement
        rw [ContinuousLinearEquiv.apply_symm_apply, ← dist_eq_norm, hfull]
      have hle := (φ : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm (fineIncrement fp j)
      simp only [ContinuousLinearEquiv.coe_coe] at hle
      rw [hφz] at hle
      have hz : ϱ / ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ ≤ ‖fineIncrement fp j‖ := by
        rw [div_le_iff₀ hφpos]; linarith
      calc cμ * ϱ / ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ =
          cμ * (ϱ / ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖) := by ring
        _ ≤ cμ * ‖fineIncrement fp j‖ := mul_le_mul_of_nonneg_left hz hcμ.le
        _ ≤ _ := hcμle _
  · -- the norm length
    have h1 : (∑ j, (n * μ.1 (fineIncrement fp j) - e)) ≤ ∑ j, fineCost ω fp j :=
      sum_le_sum fun j _ => hmetric j
    rw [hcost, sum_sub_distrib, ← mul_sum] at h1
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have key : n * (∑ j, μ.1 (fineIncrement fp j)) ≤ n * N + (excess + e * M) := by
      have : (M : ℝ) * e = e * M := mul_comm _ _
      linarith
    calc (∑ j, μ.1 (fineIncrement fp j)) = (n * ∑ j, μ.1 (fineIncrement fp j)) / n := by
          field_simp
      _ ≤ (n * N + (excess + e * M)) / n := div_le_div_of_nonneg_right key hn.le
      _ = N + (excess + e * M) / n := by field_simp
  · -- the transverse variation
    have hφ0 := norm_nonneg (φ : Plane →L[ℝ] (Fin 2 → ℝ))
    rw [← sum_filter_add_sum_filter_not Finset.univ
      (fun j => (μ.1 (fineIncrement fp j))⁻¹ • fineIncrement fp j ∉ U)]
    have hbad : (∑ j ∈ T, |transverse s (φ (fineIncrement fp j))|) ≤
        (s + 1) * ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ / cμ * ∑ j ∈ T, μ.1 (fineIncrement fp j) := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      have h1 := abs_transverse_le hs (φ (fineIncrement fp j))
      have h2 := (φ : Plane →L[ℝ] (Fin 2 → ℝ)).le_opNorm (fineIncrement fp j)
      simp only [ContinuousLinearEquiv.coe_coe] at h2
      have h3 := hcμle (fineIncrement fp j)
      have h4 : ‖fineIncrement fp j‖ ≤ μ.1 (fineIncrement fp j) / cμ := by
        rw [le_div_iff₀ hcμ]; linarith
      calc |transverse s (φ (fineIncrement fp j))| ≤ (s + 1) * ‖φ (fineIncrement fp j)‖ := h1
        _ ≤ (s + 1) * (‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ * ‖fineIncrement fp j‖) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
        _ ≤ (s + 1) * (‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ * (μ.1 (fineIncrement fp j) / cμ)) := by
          gcongr
        _ = _ := by ring
    have hgood : (∑ j ∈ Finset.univ.filter (fun j => ¬ ((μ.1 (fineIncrement fp j))⁻¹ •
        fineIncrement fp j ∉ U)), |transverse s (φ (fineIncrement fp j))|) ≤
        εy * (∑ j, μ.1 (fineIncrement fp j)) := by
      calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j => ¬ ((μ.1 (fineIncrement fp j))⁻¹ •
            fineIncrement fp j ∉ U)), εy * μ.1 (fineIncrement fp j) := by
            apply sum_le_sum
            intro j hj
            have hU : (μ.1 (fineIncrement fp j))⁻¹ • fineIncrement fp j ∈ U := by
              have := (mem_filter.1 hj).2; push Not at this; exact this
            by_cases hz : fineIncrement fp j = 0
            · rw [hz]; simp [transverse]
            · have hμpos : 0 < μ.1 (fineIncrement fp j) := by
                rcases (apply_nonneg μ.1 (fineIncrement fp j)).lt_or_eq with h | h
                · exact h
                · exact absurd (μ.2 _ h.symm) hz
              have h := hgoodU _ hU
              rw [map_smul, transverse, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
                map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hμpos.le),
                inv_mul_cancel₀ hμpos.ne', mul_one] at h
              have hfac : s * ((μ.1 (fineIncrement fp j))⁻¹ * (φ (fineIncrement fp j)) 0) +
                  (μ.1 (fineIncrement fp j))⁻¹ * (φ (fineIncrement fp j)) 1 =
                  (μ.1 (fineIncrement fp j))⁻¹ * transverse s (φ (fineIncrement fp j)) := by
                unfold transverse; ring
              rw [hfac, abs_mul, abs_of_nonneg (inv_nonneg.2 hμpos.le)] at h
              rw [inv_mul_le_iff₀ hμpos] at h
              linarith
        _ ≤ ∑ j, εy * μ.1 (fineIncrement fp j) := by
            apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            intro j _ _; exact mul_nonneg hεy (apply_nonneg _ _)
        _ = _ := by rw [mul_sum]
    linarith

end AhlbergHoffman.Strict.R415.Recipes.Extraction
