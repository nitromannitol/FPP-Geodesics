/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Prescribed.Obligations.Wall.WallExcessSublinearAux
public import AhlbergHoffman.A2.Shape.Basic

/-!
# The sublinear wall excess bound for one word and one side

For a fixed period word `w` and a closed side `S` of the staircase through `0`, with `T = θ_{-q}`
(`q = w.sum`, measure preserving by translation invariance), the sum of `V_{i,m}` over
`i ∈ [-k, -m]` is a Birkhoff sum of `V_{0,m}`. The backward Birkhoff estimate for the decreasing
dominated family `m ↦ V_{0,m+1}` and the telescoped bound of the wall excess give the claim.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- The iterates of the shift `θ_{-q}` are the shifts `θ_{-jq}`. -/
theorem wallSub_iterate_latticeShift (q : ℤ × ℤ) (j : ℕ) (ω : Config) :
    (latticeShift (-q))^[j] ω = latticeShift ((-(j : ℤ)) • q) ω := by
  induction j with
  | zero => simp [latticeShift_zero]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, latticeShift_latticeShift]
    congr 1
    push_cast
    rw [neg_add, add_smul]
    simp

/-- Birkhoff step: almost surely, for every `ε > 0` there are `m` and `K` with
`Σ_{j < k} V_{-j, m+1} ≤ ε k` for all `k ≥ K`. -/
theorem ae_wallSub_birkhoff (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (w : List (ℤ × ℤ)) (hw : IsPeriodWord w) (S : Set (ℤ × ℤ))
    (hS : S = closedLeftSide (staircaseLine 0 w) ∨ S = closedRightSide (staircaseLine 0 w)) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ m K : ℕ, ∀ k : ℕ, K ≤ k →
      ∑ j ∈ Finset.range k, wallSubV w S ω (-(j : ℤ)) (m + 1) ≤ ε * k := by
  have hmet := ae_isMetricConfig P hP
  have hf0 : ∀ᵐ ω ∂P, ∀ m : ℕ, 0 ≤ wallSubV w S ω 0 (m + 1) ∧
      wallSubV w S ω 0 (m + 1) ≤ 2 * wallSubD w S ω 0 (w.length : ℤ) := by
    filter_upwards [hmet] with ω hω m
    have := wallSubV_bounds hω hw hS 0 (m + 1) (by omega)
    simpa using this
  have hanti : ∀ᵐ ω ∂P, ∀ m : ℕ, wallSubV w S ω 0 (m + 1 + 1) ≤ wallSubV w S ω 0 (m + 1) := by
    filter_upwards [hmet] with ω hω m
    exact wallSubV_anti hω hw hS 0 (m + 1) (by omega)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun m : ℕ => wallSubV w S ω 0 (m + 1)) atTop (𝓝 0) := by
    filter_upwards [hmet] with ω hω
    exact (wallSubV_tendsto hω hw hS 0).comp (tendsto_add_atTop_nat 1)
  have hg : Integrable (fun ω => 2 * wallSubD w S ω 0 (w.length : ℤ)) P :=
    (wallSubD_integrable P hP w hw S hS 0 _).const_mul 2
  have key := ae_exists_birkhoffSum_le_of_decreasing P (latticeShift (-w.sum))
    (hP.ergodic.1 (-w.sum)) (fun m ω => wallSubV w S ω 0 (m + 1))
    (fun ω => 2 * wallSubD w S ω 0 (w.length : ℤ))
    (fun m => wallSubV_measurable P hP w S 0 (m + 1)) hg hf0 hanti hlim
  filter_upwards [key] with ω h ε hε
  obtain ⟨m, K, hK⟩ := h ε hε
  refine ⟨m, K, fun k hk => ?_⟩
  have e : ∑ j ∈ Finset.range k, wallSubV w S ω (-(j : ℤ)) (m + 1) =
      ∑ j ∈ Finset.range k, wallSubV w S ((latticeShift (-w.sum))^[j] ω) 0 (m + 1) :=
    Finset.sum_congr rfl fun j _ => by
      rw [wallSub_iterate_latticeShift, wallSubV_shift P hP w hw.ne_nil S hS]
  rw [e]
  exact hK k hk

/-- Reindexing of the sum of `V_{i,M}` over `i ∈ [-k, -M]` as a Birkhoff sum. -/
theorem wallSub_sum_Icc_le (g : ℤ → ℝ) (hg : ∀ i, 0 ≤ g i) (k M : ℕ) :
    ∑ i ∈ Finset.Icc (-(k : ℤ)) (-(M : ℤ)), g i ≤
      ∑ j ∈ Finset.range (k + 1), g (-(j : ℤ)) := by
  have himg : (Finset.range (k + 1)).image (fun j : ℕ => -(j : ℤ)) = Finset.Icc (-(k : ℤ)) 0 := by
    ext i
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · intro hi
      exact ⟨(-i).toNat, by omega, by omega⟩
  have hinj : Set.InjOn (fun j : ℕ => -(j : ℤ)) (Finset.range (k + 1) : Set ℕ) := by
    intro a _ b _ h
    simpa using h
  have h2 : ∑ i ∈ Finset.Icc (-(k : ℤ)) 0, g i = ∑ j ∈ Finset.range (k + 1), g (-(j : ℤ)) := by
    rw [← himg, Finset.sum_image hinj]
  rw [← h2]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hg i)
  intro i
  simp only [Finset.mem_Icc]
  omega

/-- For fixed word and side, almost surely the excess is at most `ε k + C` for every `ε > 0`. -/
theorem ae_wallSub_sublinear (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (w : List (ℤ × ℤ)) (hw : IsPeriodWord w) (S : Set (ℤ × ℤ))
    (hS : S = closedLeftSide (staircaseLine 0 w) ∨ S = closedRightSide (staircaseLine 0 w)) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ k n : ℕ,
      (sideDist ω S (staircaseLine 0 w (-(k : ℤ) * (w.length : ℤ))) (staircaseLine 0 w 0)).toReal +
          (sideDist ω S (staircaseLine 0 w 0) (staircaseLine 0 w n)).toReal -
          (sideDist ω S (staircaseLine 0 w (-(k : ℤ) * (w.length : ℤ)))
            (staircaseLine 0 w n)).toReal ≤ ε * k + C := by
  filter_upwards [ae_isMetricConfig P hP, ae_wallSub_birkhoff P hP w hw S hS] with ω hω hB ε hε
  obtain ⟨m, K, hK⟩ := hB ε hε
  set M : ℕ := m + 1 with hM
  set K₀ : ℕ := max K M with hK₀
  set C₁ : ℝ := 2 * ∑ i ∈ Finset.Icc (-(M : ℤ) + 1) (-1),
    wallSubD w S ω (i * (w.length : ℤ)) ((i + 1) * (w.length : ℤ)) with hC₁
  set C₂ : ℝ := ∑ k ∈ Finset.range K₀,
    2 * wallSubD w S ω (-(k : ℤ) * (w.length : ℤ)) 0 with hC₂
  refine ⟨max (ε + C₁) C₂, fun k n => ?_⟩
  show wallSubD w S ω (-(k : ℤ) * (w.length : ℤ)) 0 + wallSubD w S ω 0 n -
    wallSubD w S ω (-(k : ℤ) * (w.length : ℤ)) n ≤ _
  have hk0 : (0 : ℝ) ≤ ε * k := by positivity
  by_cases hk : K₀ ≤ k
  · have hMk : M ≤ k := le_trans (le_max_right _ _) hk
    have hKk : K ≤ k + 1 := by
      have := le_trans (le_max_left _ _) hk
      omega
    have h1 := wallSub_excess_le hω hw hS k M (by omega) hMk n (Int.natCast_nonneg n)
    have h2 := wallSub_sum_Icc_le (fun i => wallSubV w S ω i M)
      (fun i => (wallSubV_bounds hω hw hS i M (by omega)).1) k M
    have h3 := hK (k + 1) hKk
    push_cast at h3
    have : ε * ((k : ℝ) + 1) = ε * k + ε := by ring
    have h4 : ε + C₁ ≤ max (ε + C₁) C₂ := le_max_left _ _
    linarith
  · have hk' : k < K₀ := not_le.1 hk
    have h1 := wallSub_excess_le_two hω hw hS k n
    have h2 : 2 * wallSubD w S ω (-(k : ℤ) * (w.length : ℤ)) 0 ≤ C₂ :=
      Finset.single_le_sum (f := fun k : ℕ => 2 * wallSubD w S ω (-(k : ℤ) * (w.length : ℤ)) 0)
        (fun i _ => by have := wallSubD_nonneg w S ω (-(i : ℤ) * (w.length : ℤ)) 0; linarith)
        (Finset.mem_range.2 hk')
    have h4 : C₂ ≤ max (ε + C₁) C₂ := le_max_right _ _
    linarith

end AhlbergHoffman.A2.Prescribed
