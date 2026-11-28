/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.Restricted
public import AhlbergHoffman.R418.Exist.Rays
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder

/-!
# Restricted geodesic rays (DEFL5)

Additivity of `T_H` along a `T_H`-ray, exact minimizing walks along rays, and the vertex-splitting
characterization of minimizing walks (uniqueness of finite `T_H`-geodesics).
-/

@[expose] public section

open Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

theorem raySegment_cost_add (ω : Config) (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1)))
    (i m n : ℕ) : (walkCost ω (raySegment g hg i (m + n)) : ℝ) =
      walkCost ω (raySegment g hg i m) + walkCost ω (raySegment g hg (i + m) n) := by
  rw [R418.Exist.walkCost_raySegment, R418.Exist.walkCost_raySegment,
    R418.Exist.walkCost_raySegment, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : i + (m + t) = i + m + t := by omega
  let W : ℕ → ℝ := fun j => (ω ⟨s(g j, g (j + 1)), hg j⟩ : ℝ)
  show W (i + (m + t)) = W (i + m + t)
  rw [e]

variable {ω : Config} {H : Set (ℤ × ℤ)} {g : ℕ → ℤ × ℤ}

theorem IsRayIn.adj (h : IsRayIn ω H g) (k : ℕ) : grid.Adj (g k) (g (k + 1)) := h.choose k

theorem IsRayIn.mem (h : IsRayIn ω H g) (k : ℕ) : g k ∈ H := h.choose_spec.1 k

theorem IsRayIn.passageTimeIn_ne_top (h : IsRayIn ω H g) (i m : ℕ) :
    passageTimeIn ω H (g i) (g (i + m)) ≠ ⊤ := by
  obtain ⟨hg, -, hc⟩ := h
  rw [← hc i m]
  exact ENNReal.coe_ne_top

/-- Additivity of `T_H` along a `T_H`-ray. -/
theorem IsRayIn.passageTimeIn_add (h : IsRayIn ω H g) (i m n : ℕ) :
    passageTimeIn ω H (g i) (g (i + m + n)) =
      passageTimeIn ω H (g i) (g (i + m)) + passageTimeIn ω H (g (i + m)) (g (i + m + n)) := by
  obtain ⟨hg, -, hc⟩ := h
  have e : i + m + n = i + (m + n) := by omega
  have h1 := hc i (m + n)
  have h2 := hc i m
  have h3 : (walkCost ω (raySegment g hg (i + m) n) : ℝ≥0∞) =
      passageTimeIn ω H (g (i + m)) (g (i + (m + n))) :=
    (hc (i + m) n).trans (by rw [e])
  have hreal := raySegment_cost_add ω g hg i m n
  have hc' : walkCost ω (raySegment g hg i (m + n)) =
      walkCost ω (raySegment g hg i m) + walkCost ω (raySegment g hg (i + m) n) := by
    exact_mod_cast hreal
  rw [e, ← h1, ← h2, ← h3, hc']
  push_cast
  rfl

/-- An exact minimizing walk along a `T_H`-ray. -/
theorem IsRayIn.exists_walk (h : IsRayIn ω H g) (i m : ℕ) {u v : ℤ × ℤ} (hu : g i = u)
    (hv : g (i + m) = v) :
    ∃ p : grid.Walk u v, (∀ w ∈ p.support, w ∈ H) ∧
      (walkCost ω p : ℝ≥0∞) = passageTimeIn ω H u v ∧ ∀ w ∈ p.support, ∃ j ≤ m, g (i + j) = w := by
  obtain ⟨hg, hH, hc⟩ := h
  refine ⟨(raySegment g hg i m).copy hu hv, ?_, ?_, ?_⟩
  · intro w hw
    rw [SimpleGraph.Walk.support_copy, Glue.support_raySegment] at hw
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hw
    exact hH _
  · rw [Glue.walkCost_copy, hc i m, hu, hv]
  · intro w hw
    rw [SimpleGraph.Walk.support_copy, Glue.support_raySegment] at hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
    exact ⟨j, by simpa [Nat.lt_succ_iff] using hj, rfl⟩

theorem raySegment_getVert (g : ℕ → ℤ × ℤ) (hg : ∀ k, grid.Adj (g k) (g (k + 1)))
    (a n k : ℕ) (hk : k ≤ n) : (raySegment g hg a n).getVert k = g (a + k) := by
  rw [SimpleGraph.Walk.getVert_eq_support_getElem _ (by rw [Glue.length_raySegment]; exact hk)]
  simp only [Glue.support_raySegment, List.getElem_map, List.getElem_range]

/-- The minimizing walk along a `T_H`-ray, with its length and vertices. -/
theorem IsRayIn.exists_walk' (h : IsRayIn ω H g) (i m : ℕ) {u v : ℤ × ℤ} (hu : g i = u)
    (hv : g (i + m) = v) :
    ∃ p : grid.Walk u v, (∀ w ∈ p.support, w ∈ H) ∧
      (walkCost ω p : ℝ≥0∞) = passageTimeIn ω H u v ∧ p.length = m ∧
        ∀ k ≤ m, p.getVert k = g (i + k) := by
  obtain ⟨hg, hH, hc⟩ := h
  refine ⟨(raySegment g hg i m).copy hu hv, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [SimpleGraph.Walk.support_copy, Glue.support_raySegment] at hw
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hw
    exact hH _
  · rw [Glue.walkCost_copy, hc i m, hu, hv]
  · rw [SimpleGraph.Walk.length_copy, Glue.length_raySegment]
  · intro k hk
    rw [SimpleGraph.Walk.getVert_copy]
    exact raySegment_getVert g hg i m k hk

/-- A vertex splitting a minimizing walk additively lies on it. -/
theorem mem_support_of_split (hpos : ∀ e : Edge, 0 < ω e)
    (hne : ∀ (u v : ℤ × ℤ) (p q : grid.Walk u v), p.IsPath → q.IsPath → p ≠ q →
      walkCost ω p ≠ walkCost ω q)
    {u v z : ℤ × ℤ} {q : grid.Walk u v} {p1 : grid.Walk u z} {p2 : grid.Walk z v}
    (hq : ∀ w ∈ q.support, w ∈ H) (hp1 : ∀ w ∈ p1.support, w ∈ H)
    (hp2 : ∀ w ∈ p2.support, w ∈ H) (hqm : (walkCost ω q : ℝ≥0∞) = passageTimeIn ω H u v)
    (h1m : (walkCost ω p1 : ℝ≥0∞) = passageTimeIn ω H u z)
    (h2m : (walkCost ω p2 : ℝ≥0∞) = passageTimeIn ω H z v)
    (hsum : passageTimeIn ω H u z + passageTimeIn ω H z v = passageTimeIn ω H u v) :
    z ∈ q.support := by
  have hm : (walkCost ω (p1.append p2) : ℝ≥0∞) = passageTimeIn ω H u v := by
    rw [Glue.walkCost_append]; push_cast; rw [h1m, h2m, hsum]
  have hs : ∀ w ∈ (p1.append p2).support, w ∈ H := by
    intro w hw
    rw [SimpleGraph.Walk.mem_support_append_iff] at hw
    exact hw.elim (hp1 w) (hp2 w)
  have := eq_of_walkCost_eq_passageTimeIn hpos hne hs hq hm hqm
  rw [← this, SimpleGraph.Walk.mem_support_append_iff]
  exact Or.inl p1.end_mem_support

/-- A `T_H`-ray for one configuration is one for any configuration agreeing on `H`. -/
theorem IsRayIn.of_agree {ω' : Config} (hag : ∀ e ∈ edgesIn H, ω e = ω' e) (h : IsRayIn ω H g) :
    IsRayIn ω' H g := by
  obtain ⟨hg, hH, hc⟩ := h
  refine ⟨hg, hH, fun i m => ?_⟩
  rw [← passageTimeIn_congr hag, ← hc i m]
  have : walkCost ω (raySegment g hg i m) = walkCost ω' (raySegment g hg i m) := by
    refine walkCost_eq_of_agree _ (fun w hw => ?_) hag
    rw [Glue.support_raySegment] at hw
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hw
    exact hH _
  rw [this]

/-- Limits along a ray transfer to any coalescing ray. -/
theorem tendsto_comp_of_coalesce {β : Type*} {l : Filter β} {F : ℤ × ℤ → β} {f g' : ℕ → ℤ × ℤ}
    (hc : Coalesce f g') (h : Tendsto (fun k => F (g' k)) atTop l) :
    Tendsto (fun k => F (f k)) atTop l := by
  obtain ⟨i, j, ht⟩ := hc
  rw [← tendsto_add_atTop_iff_nat i]
  have h2 := (tendsto_add_atTop_iff_nat j).2 h
  refine h2.congr fun m => ?_
  rw [Nat.add_comm m i, ht m, Nat.add_comm j m]

end AhlbergHoffman.A2.PartD
