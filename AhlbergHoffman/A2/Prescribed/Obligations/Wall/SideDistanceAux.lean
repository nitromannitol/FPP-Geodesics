/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Prescribed.Core.Staircase
public import AhlbergHoffman.A2.Shape.GeodesicsAux
public import AhlbergHoffman.Infra.RayGlue

/-!
# Helpers for the intrinsic side distance

On a metric configuration, for an arbitrary set `S` of sites: the intrinsic distance `sideDist ω S a b`
is attained by a walk inside `S` whenever some walk inside `S` joins `a` to `b` (loop erasure and the
finiteness of metric balls reduce the competitors to finitely many simple paths); it is symmetric and
satisfies the triangle inequality.
-/

@[expose] public section

open scoped NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- Reversing a walk does not change its cost. -/
theorem sideDist_walkCost_reverse (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost ω p.reverse = walkCost ω p := by
  simp only [walkCost, SimpleGraph.Walk.darts_reverse, List.map_reverse, List.sum_reverse,
    List.map_map]
  congr 1
  refine List.map_congr_left fun d _ => ?_
  simp only [Function.comp_apply]
  congr 1
  exact Subtype.ext (SimpleGraph.Dart.edge_symm d)

/-- With positive weights a metric configuration has finite balls; a competing simple path inside `S`
of cost at most `C` has all its vertices in the ball `{z | T(a, z) ≤ C}`, hence is short. -/
theorem sideDist_exists_minimizer {ω : Config} (hω : IsMetricConfig ω) {S : Set (ℤ × ℤ)}
    {a b : ℤ × ℤ} (h : ∃ p : grid.Walk a b, ∀ v ∈ p.support, v ∈ S) :
    ∃ p : grid.Walk a b, (∀ v ∈ p.support, v ∈ S) ∧
      ((walkCost ω p : NNReal) : ENNReal) = sideDist ω S a b := by
  classical
  obtain ⟨q₀, hq₀⟩ := h
  let C : ℝ := (walkCost ω q₀ : ℝ)
  have hB : {z : ℤ × ℤ | (passageTime ω a z : ℝ) ≤ C}.Finite := hω.2.1 a C
  let N := hB.toFinset.card + 1
  have hshort : ∀ q : grid.Walk a b, q.IsPath → (walkCost ω q : ℝ) ≤ C → q.length < N := by
    intro q hq hqC
    have hsub : q.support.toFinset ⊆ hB.toFinset := by
      intro z hz
      apply (Set.Finite.mem_toFinset hB).2
      rw [List.mem_toFinset] at hz
      show (passageTime ω a z : ℝ) ≤ C
      have hpass := AhlbergHoffman.A2.passageTime_le_of_mem_support ω q hz
      have hpassR : (passageTime ω a z : ℝ) ≤ (walkCost ω q : ℝ) := by
        exact_mod_cast hpass
      exact hpassR.trans hqC
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hq.support_nodup, SimpleGraph.Walk.length_support] at hcard
    dsimp [N]
    omega
  let T : Finset (grid.Walk a b) :=
    (AhlbergHoffman.A2.finite_setOf_length_lt a b N).toFinset.filter
      (fun q => q.IsPath ∧ (∀ z ∈ q.support, z ∈ S) ∧ (walkCost ω q : ℝ) ≤ C)
  have hq₀bypassS : ∀ z ∈ q₀.bypass.support, z ∈ S := fun z hz =>
    hq₀ z (SimpleGraph.Walk.support_bypass_subset_support q₀ hz)
  have hq₀bypassC : (walkCost ω q₀.bypass : ℝ) ≤ C := by
    dsimp [C]
    exact_mod_cast AhlbergHoffman.A2.walkCost_bypass_le ω q₀
  have hq₀T : q₀.bypass ∈ T := by
    dsimp only [T]
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨hshort q₀.bypass q₀.bypass_isPath hq₀bypassC,
      ⟨q₀.bypass_isPath, hq₀bypassS, hq₀bypassC⟩⟩
  obtain ⟨q, hqT, hqmin⟩ := T.exists_min_image (fun q => walkCost ω q) ⟨q₀.bypass, hq₀T⟩
  have hqdata := (Finset.mem_filter.mp hqT).2
  have hqS : ∀ z ∈ q.support, z ∈ S := hqdata.2.1
  have hqC : (walkCost ω q : ℝ) ≤ C := hqdata.2.2
  have hglobal : ∀ q' : grid.Walk a b, (∀ z ∈ q'.support, z ∈ S) →
      walkCost ω q ≤ walkCost ω q' := by
    intro q' hq'S
    have hq'bypassS : ∀ z ∈ q'.bypass.support, z ∈ S := fun z hz =>
      hq'S z (SimpleGraph.Walk.support_bypass_subset_support q' hz)
    by_cases hq'bypassC : (walkCost ω q'.bypass : ℝ) ≤ C
    · have hmem : q'.bypass ∈ T := by
        dsimp only [T]
        rw [Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨hshort q'.bypass q'.bypass_isPath hq'bypassC,
          ⟨q'.bypass_isPath, hq'bypassS, hq'bypassC⟩⟩
      exact (hqmin q'.bypass hmem).trans (AhlbergHoffman.A2.walkCost_bypass_le ω q')
    · have hlt : C < (walkCost ω q'.bypass : ℝ) := lt_of_not_ge hq'bypassC
      have hle : (walkCost ω q : ℝ) ≤ (walkCost ω q' : ℝ) :=
        (hqC.trans hlt.le).trans (by exact_mod_cast AhlbergHoffman.A2.walkCost_bypass_le ω q')
      exact_mod_cast hle
  refine ⟨q, hqS, le_antisymm ?_ (sideDist_le_walkCost ω S q hqS)⟩
  exact le_iInf₂ fun r hr => ENNReal.coe_le_coe.mpr (hglobal r hr)

/-- The intrinsic distance is `⊤` when no walk inside `S` joins the two points. -/
theorem sideDist_eq_top_of_not {ω : Config} {S : Set (ℤ × ℤ)} {a b : ℤ × ℤ}
    (h : ¬ ∃ p : grid.Walk a b, ∀ v ∈ p.support, v ∈ S) : sideDist ω S a b = ⊤ :=
  iInf_eq_top.2 fun p => iInf_eq_top.2 fun hp => (h ⟨p, hp⟩).elim

/-- The intrinsic distance satisfies the triangle inequality in `[0, ∞]`. -/
theorem sideDist_triangle {ω : Config} (hω : IsMetricConfig ω) (S : Set (ℤ × ℤ))
    (a b c : ℤ × ℤ) : sideDist ω S a c ≤ sideDist ω S a b + sideDist ω S b c := by
  by_cases hab : ∃ p : grid.Walk a b, ∀ v ∈ p.support, v ∈ S
  · by_cases hbc : ∃ p : grid.Walk b c, ∀ v ∈ p.support, v ∈ S
    · obtain ⟨p, hpS, hp⟩ := sideDist_exists_minimizer hω hab
      obtain ⟨q, hqS, hq⟩ := sideDist_exists_minimizer hω hbc
      have hS : ∀ v ∈ (p.append q).support, v ∈ S := fun v hv =>
        ((SimpleGraph.Walk.mem_support_append_iff _ _).mp hv).elim (hpS v) (hqS v)
      have := sideDist_le_walkCost ω S (p.append q) hS
      rwa [AhlbergHoffman.Glue.walkCost_append, ENNReal.coe_add, hp, hq] at this
    · rw [sideDist_eq_top_of_not hbc, add_top]
      exact le_top
  · rw [sideDist_eq_top_of_not hab, top_add]
    exact le_top

/-- Reversal gives one inequality of the symmetry of the intrinsic distance. -/
theorem sideDist_symm_le (ω : Config) (S : Set (ℤ × ℤ)) (a b : ℤ × ℤ) :
    sideDist ω S b a ≤ sideDist ω S a b := by
  refine le_iInf₂ fun p hp => ?_
  have hrev : ∀ v ∈ p.reverse.support, v ∈ S := fun v hv => by
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
    exact hp v hv
  have := sideDist_le_walkCost ω S p.reverse hrev
  rwa [sideDist_walkCost_reverse] at this

/-- The intrinsic distance is symmetric. -/
theorem sideDist_symm (ω : Config) (S : Set (ℤ × ℤ)) (a b : ℤ × ℤ) :
    sideDist ω S a b = sideDist ω S b a :=
  le_antisymm (sideDist_symm_le ω S b a) (sideDist_symm_le ω S a b)

end AhlbergHoffman.A2.Prescribed
