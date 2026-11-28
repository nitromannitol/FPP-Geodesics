/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.Infra.RayGlue

/-!
# The restricted passage time `T_H` (DEFL5)

Locality (`T_H` depends only on the weights inside `H`), the triangle inequality, near-minimizing
walks, and the fact that a minimizing walk in `H` is a path when all weights are positive.
-/

@[expose] public section

open Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- The cost of a walk inside `H` depends only on the weights of the edges inside `H`. -/
theorem walkCost_eq_of_agree {ω ω' : Config} {H : Set (ℤ × ℤ)} {u v : ℤ × ℤ} (p : grid.Walk u v)
    (hp : ∀ z ∈ p.support, z ∈ H) (hag : ∀ e ∈ edgesIn H, ω e = ω' e) :
    walkCost ω p = walkCost ω' p := by
  unfold walkCost
  congr 1
  refine List.map_congr_left fun d hd => ?_
  apply hag
  intro w hw
  have hw' : w ∈ (d.edge : Sym2 (ℤ × ℤ)) := hw
  have h1 := hp _ (SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts p hd)
  have h2 := hp _ (SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts p hd)
  rw [SimpleGraph.Dart.edge, Sym2.mem_iff] at hw'
  rcases hw' with rfl | rfl
  · exact h1
  · exact h2

/-- `T_H` only depends on the weights inside `H`. -/
theorem passageTimeIn_congr {ω ω' : Config} {H : Set (ℤ × ℤ)} (hag : ∀ e ∈ edgesIn H, ω e = ω' e)
    (x y : ℤ × ℤ) : passageTimeIn ω H x y = passageTimeIn ω' H x y := by
  unfold passageTimeIn
  refine iInf_congr fun p => iInf_congr fun hp => ?_
  rw [walkCost_eq_of_agree p hp hag]

theorem exists_walk_lt_of_passageTimeIn_lt {ω : Config} {H : Set (ℤ × ℤ)} {x y : ℤ × ℤ} {c : ℝ≥0∞}
    (h : passageTimeIn ω H x y < c) :
    ∃ p : grid.Walk x y, (∀ z ∈ p.support, z ∈ H) ∧ (walkCost ω p : ℝ≥0∞) < c := by
  unfold passageTimeIn at h
  rw [iInf_lt_iff] at h
  obtain ⟨p, hp⟩ := h
  rw [iInf_lt_iff] at hp
  obtain ⟨hp', hlt⟩ := hp
  exact ⟨p, hp', hlt⟩

/-- Near-minimizing walks inside `H`. -/
theorem exists_walk_le_add {ω : Config} {H : Set (ℤ × ℤ)} {x y : ℤ × ℤ}
    (h : passageTimeIn ω H x y ≠ ⊤) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ p : grid.Walk x y, (∀ z ∈ p.support, z ∈ H) ∧
      (walkCost ω p : ℝ≥0∞) ≤ passageTimeIn ω H x y + ε := by
  have hlt : passageTimeIn ω H x y < passageTimeIn ω H x y + ε :=
    ENNReal.lt_add_right h (by exact_mod_cast hε.ne')
  obtain ⟨p, hp, hc⟩ := exists_walk_lt_of_passageTimeIn_lt hlt
  exact ⟨p, hp, hc.le⟩

/-- The triangle inequality for `T_H`. -/
theorem passageTimeIn_triangle (ω : Config) (H : Set (ℤ × ℤ)) (x y z : ℤ × ℤ) :
    passageTimeIn ω H x z ≤ passageTimeIn ω H x y + passageTimeIn ω H y z := by
  by_cases h1 : passageTimeIn ω H x y = ⊤
  · simp [h1]
  by_cases h2 : passageTimeIn ω H y z = ⊤
  · simp [h2]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (0 : ℝ≥0) < ε / 2 := by positivity
  obtain ⟨p, hp, hpc⟩ := exists_walk_le_add h1 hε2
  obtain ⟨q, hq, hqc⟩ := exists_walk_le_add h2 hε2
  have hle : passageTimeIn ω H x z ≤ (walkCost ω (p.append q) : ℝ≥0∞) :=
    passageTimeIn_le_walkCost _ (by
      intro w hw
      rw [SimpleGraph.Walk.mem_support_append_iff] at hw
      exact hw.elim (hp w) (hq w))
  refine hle.trans ?_
  rw [walkCost_append]
  push_cast
  calc (walkCost ω p : ℝ≥0∞) + walkCost ω q
      ≤ (passageTimeIn ω H x y + (ε / 2 : ℝ≥0)) + (passageTimeIn ω H y z + (ε / 2 : ℝ≥0)) :=
        add_le_add hpc hqc
    _ = passageTimeIn ω H x y + passageTimeIn ω H y z + ε := by
        have : ((ε / 2 : ℝ≥0) : ℝ≥0∞) + (ε / 2 : ℝ≥0) = ε := by
          rw [← ENNReal.coe_add, add_halves]
        calc _ = passageTimeIn ω H x y + passageTimeIn ω H y z
              + (((ε / 2 : ℝ≥0) : ℝ≥0∞) + (ε / 2 : ℝ≥0)) := by ring
          _ = _ := by rw [this]

/-- Cutting a walk inside `H` at one of its vertices. -/
theorem passageTimeIn_split_le {ω : Config} {H : Set (ℤ × ℤ)} {u v z : ℤ × ℤ} (p : grid.Walk u v)
    (hp : ∀ w ∈ p.support, w ∈ H) (hz : z ∈ p.support) :
    passageTimeIn ω H u z + passageTimeIn ω H z v ≤ walkCost ω p := by
  have hs := p.take_spec hz
  have hc : walkCost ω p = walkCost ω (p.takeUntil z hz) + walkCost ω (p.dropUntil z hz) := by
    conv_lhs => rw [← hs]
    rw [walkCost_append]
  rw [hc]
  push_cast
  exact add_le_add
    (passageTimeIn_le_walkCost _ fun w hw => hp w (p.support_takeUntil_subset_support hz hw))
    (passageTimeIn_le_walkCost _ fun w hw => hp w (p.support_dropUntil_subset_support hz hw))

/-- With positive weights, a non-path walk can be strictly shortened inside its own support. -/
theorem exists_sub_walk_of_not_isPath (ω : Config) (hpos : ∀ e : Edge, 0 < ω e) :
    ∀ {u v : ℤ × ℤ} (p : grid.Walk u v), ¬ p.IsPath →
      ∃ q : grid.Walk u v, (∀ z ∈ q.support, z ∈ p.support) ∧ walkCost ω q < walkCost ω p ∧
        q.length < p.length
  | _, _, .nil, h => absurd SimpleGraph.Walk.IsPath.nil h
  | u, v, .cons (v := w) h p, hn => by
    by_cases hp : p.IsPath
    · have hu : u ∈ p.support := by
        by_contra hu
        exact hn (hp.cons hu)
      have hs := p.take_spec hu
      have hc : walkCost ω (SimpleGraph.Walk.cons h p) =
          (ω ⟨s(u, w), h⟩ + walkCost ω (p.takeUntil u hu)) + walkCost ω (p.dropUntil u hu) := by
        have hp' : walkCost ω p =
            walkCost ω (p.takeUntil u hu) + walkCost ω (p.dropUntil u hu) := by
          conv_lhs => rw [← hs]
          rw [walkCost_append]
        rw [Glue.walkCost_cons, hp', add_assoc]
      refine ⟨p.dropUntil u hu, fun z hz => ?_, ?_, ?_⟩
      · exact SimpleGraph.Walk.support_cons .. ▸ List.mem_cons_of_mem _ (p.support_dropUntil_subset_support hu hz)
      · rw [hc]
        have := hpos ⟨s(u, w), h⟩
        exact lt_add_of_pos_left _ (add_pos_of_pos_of_nonneg this (by positivity))
      · have := p.length_dropUntil_le_length hu
        simp only [SimpleGraph.Walk.length_cons]
        omega
    · obtain ⟨q, hq1, hq, hql⟩ := exists_sub_walk_of_not_isPath ω hpos p hp
      refine ⟨.cons h q, fun z hz => ?_, ?_, ?_⟩
      · rw [SimpleGraph.Walk.support_cons] at hz ⊢
        rcases List.mem_cons.1 hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hq1 z hz)
      · rw [Glue.walkCost_cons, Glue.walkCost_cons]
        exact add_lt_add_right hq _
      · simp only [SimpleGraph.Walk.length_cons]
        omega

/-- A walk inside `H` realizing `T_H` is a path when all weights are positive. -/
theorem isPath_of_walkCost_eq_passageTimeIn {ω : Config} (hpos : ∀ e : Edge, 0 < ω e)
    {H : Set (ℤ × ℤ)} {u v : ℤ × ℤ} {p : grid.Walk u v} (hp : ∀ z ∈ p.support, z ∈ H)
    (hmin : (walkCost ω p : ℝ≥0∞) = passageTimeIn ω H u v) : p.IsPath := by
  by_contra hn
  obtain ⟨q, hq1, hq, -⟩ := exists_sub_walk_of_not_isPath ω hpos p hn
  have h1 := passageTimeIn_le_walkCost (ω := ω) (H := H) q fun z hz => hp z (hq1 z hz)
  have h2 : (walkCost ω q : ℝ≥0∞) < walkCost ω p := by exact_mod_cast hq
  exact absurd (hmin ▸ h1) (not_le.2 h2)

/-- Uniqueness of `T_H`-minimizing walks, from the absence of ties between paths. -/
theorem eq_of_walkCost_eq_passageTimeIn {ω : Config} (hpos : ∀ e : Edge, 0 < ω e)
    (hne : ∀ (u v : ℤ × ℤ) (p q : grid.Walk u v), p.IsPath → q.IsPath → p ≠ q →
      walkCost ω p ≠ walkCost ω q)
    {H : Set (ℤ × ℤ)} {u v : ℤ × ℤ} {p q : grid.Walk u v} (hp : ∀ z ∈ p.support, z ∈ H)
    (hq : ∀ z ∈ q.support, z ∈ H) (hpm : (walkCost ω p : ℝ≥0∞) = passageTimeIn ω H u v)
    (hqm : (walkCost ω q : ℝ≥0∞) = passageTimeIn ω H u v) : p = q := by
  by_contra hpq
  refine hne u v p q (isPath_of_walkCost_eq_passageTimeIn hpos hp hpm)
    (isPath_of_walkCost_eq_passageTimeIn hpos hq hqm) hpq ?_
  exact_mod_cast hpm.trans hqm.symm

/-- A path with support in `H` and cost at most that of a given walk in `H`. -/
theorem exists_path_of_walk {ω : Config} (hpos : ∀ e : Edge, 0 < ω e) :
    ∀ (m : ℕ) {u v : ℤ × ℤ} (p : grid.Walk u v), p.length = m →
      ∃ q : grid.Walk u v, q.IsPath ∧ (∀ z ∈ q.support, z ∈ p.support) ∧ walkCost ω q ≤ walkCost ω p := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro u v p hp
    by_cases hpath : p.IsPath
    · exact ⟨p, hpath, fun z hz => hz, le_rfl⟩
    · obtain ⟨q, hq1, hq2, hq3⟩ := exists_sub_walk_of_not_isPath ω hpos p hpath
      obtain ⟨q', hq'1, hq'2, hq'3⟩ := ih q.length (hp ▸ hq3) q rfl
      exact ⟨q', hq'1, fun z hz => hq1 z (hq'2 z hz), hq'3.trans hq2.le⟩

/-- Near-minimizing paths inside `H`. -/
theorem exists_path_le_add {ω : Config} (hpos : ∀ e : Edge, 0 < ω e) {H : Set (ℤ × ℤ)}
    {x y : ℤ × ℤ} (h : passageTimeIn ω H x y ≠ ⊤) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ p : grid.Walk x y, p.IsPath ∧ (∀ z ∈ p.support, z ∈ H) ∧
      (walkCost ω p : ℝ≥0∞) ≤ passageTimeIn ω H x y + ε := by
  obtain ⟨p, hp, hc⟩ := exists_walk_le_add h hε
  obtain ⟨q, hq, hqs, hqc⟩ := exists_path_of_walk hpos p.length p rfl
  exact ⟨q, hq, fun z hz => hp z (hqs z hz), (by exact_mod_cast hqc : (walkCost ω q : ℝ≥0∞) ≤ walkCost ω p).trans hc⟩

end AhlbergHoffman.A2.PartD
