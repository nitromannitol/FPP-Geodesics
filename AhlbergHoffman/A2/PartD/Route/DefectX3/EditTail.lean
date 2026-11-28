/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.DefectX3.EditBound
public import AhlbergHoffman.A2.PartB.TransferAux.RayForce
public import AhlbergHoffman.R418.Basic.Geodesic

/-! # A ray remains geodesic after discarding a finite edited prefix (X3 S2) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace AhlbergHoffman.A2.PartD

private theorem defectX3_walkCost_eq_of_avoids {ω ω' : Config} {F : Finset Edge}
    (hF : ∀ e, e ∉ F → ω e = ω' e) {u w : ℤ × ℤ} (p : grid.Walk u w)
    (hav : ∀ e ∈ F, (e : Sym2 (ℤ × ℤ)) ∉ p.edges) : walkCost ω p = walkCost ω' p := by
  unfold walkCost
  apply congrArg List.sum
  apply List.map_congr_left
  intro d hd
  apply hF
  intro he
  exact hav ⟨d.edge, d.edge_mem⟩ he (List.mem_map.mpr ⟨d, hd, rfl⟩)

/-- X3 S2: a tail of a ray in the metric configuration is geodesic in a finite edit. -/
theorem exists_tail_mem_rays_of_eqOn {ω ω' : Config} (F : Finset Edge)
    (hF : ∀ e, e ∉ F → ω e = ω' e) (hω' : IsMetricConfig ω') {x : ℤ × ℤ}
    {g : ℕ → ℤ × ℤ} (hg : g ∈ rays ω' x) :
    ∃ m : ℕ, (fun k => g (m + k)) ∈ rays ω (g m) := by
  classical
  let Δ : ℝ := ∑ e ∈ F, |(ω e : ℝ) - ω' e|
  let V : Finset (ℤ × ℤ) := F.biUnion fun e => (e : Sym2 (ℤ × ℤ)).toFinset
  have hmemV : ∀ e ∈ F, ∀ u ∈ (e : Sym2 (ℤ × ℤ)), u ∈ V := by
    intro e he u hu
    exact Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hu⟩
  have hswap : (∑ e ∈ F, |(ω' e : ℝ) - ω e|) = Δ := by
    apply Finset.sum_congr rfl
    intro e _
    exact abs_sub_comm _ _
  have hcompare (u w : ℤ × ℤ) :
      (passageTime ω' u w : ℝ) - Δ ≤ passageTime ω u w := by
    have hc := passageTime_le_add_of_eqOn ω' ω F (fun e he => (hF e he).symm) u w
    rw [hswap] at hc
    linarith only [hc]
  have hescape : Tendsto g atTop cofinite := by
    have hc := (R418.isRay_injective_of_pos hω'.1 hg.2).tendsto_cofinite
    rwa [Nat.cofinite_eq_atTop] at hc
  have havoid : ∀ᶠ j in atTop, g j ∉ V :=
    hescape.eventually V.finite_toSet.compl_mem_cofinite
  have hfar : ∀ᶠ j in atTop, ∀ u ∈ V,
      (passageTime ω' x u : ℝ) + Δ ≤ passageTime ω' x (g j) := by
    apply (Filter.eventually_all_finset V).mpr
    intro u _
    have hball := (hω'.2.1 x ((passageTime ω' x u : ℝ) + Δ)).compl_mem_cofinite
    filter_upwards [hescape.eventually hball] with j hj
    exact (lt_of_not_ge hj).le
  obtain ⟨m, hm⟩ := eventually_atTop.mp (havoid.and hfar)
  refine ⟨m, R418.Trap.mem_rays_of_approx fun n => ?_⟩
  obtain ⟨p, hp, hlen, hget⟩ := PartB.Transfer.exists_segment_of_ray hg (by omega : m ≤ m + n)
  have hlen' : p.length = n := by omega
  have hget' : ∀ k ≤ n, p.getVert k = g (m + k) := fun k hk => hget k (by omega)
  have hpavoid : ∀ e ∈ F, (e : Sym2 (ℤ × ℤ)) ∉ p.edges := by
    intro e he hmem
    obtain ⟨l, hl, hedge⟩ := R418.Trap.exists_getVert_of_mem_edges p hmem
    have hV : p.getVert l ∈ V := hmemV e he _ (by
      rw [← hedge]
      simp only [Sym2.mem_iff, true_or])
    rw [hget' l (by omega)] at hV
    exact (hm (m + l) (by omega)).1 hV
  have hpcost : walkCost ω p = walkCost ω' p := defectX3_walkCost_eq_of_avoids hF p hpavoid
  have hpnew : IsGeodesic ω p := by
    change walkCost ω p = passageTime ω (g m) (g (m + n))
    refine le_antisymm ?_ (Glue.passageTime_le ω p)
    have : Nonempty (grid.Walk (g m) (g (m + n))) := ⟨p⟩
    refine le_ciInf fun q => ?_
    suffices (walkCost ω p : ℝ) ≤ walkCost ω q by exact_mod_cast this
    rw [hpcost, hp]
    by_cases hav : ∀ e ∈ F, (e : Sym2 (ℤ × ℤ)) ∉ q.edges
    · rw [defectX3_walkCost_eq_of_avoids hF q hav]
      exact_mod_cast Glue.passageTime_le ω' q
    · push Not at hav
      obtain ⟨e, he, hqe⟩ := hav
      obtain ⟨l, _, hedge⟩ := R418.Trap.exists_getVert_of_mem_edges q hqe
      let u := q.getVert l
      have huV : u ∈ V := hmemV e he _ (by
        rw [← hedge]
        exact Sym2.mem_iff.mpr (Or.inl rfl))
      have huq : u ∈ q.support := q.getVert_mem_support l
      have hsplit := q.take_spec huq
      have hc : (walkCost ω q : ℝ) = walkCost ω (q.takeUntil u huq) +
          walkCost ω (q.dropUntil u huq) := by
        conv_lhs => rw [← hsplit, Glue.walkCost_append, NNReal.coe_add]
      have hq1 : (passageTime ω (g m) u : ℝ) ≤ walkCost ω (q.takeUntil u huq) := by
        exact_mod_cast Glue.passageTime_le ω _
      have hq2 : (passageTime ω u (g (m + n)) : ℝ) ≤ walkCost ω (q.dropUntil u huq) := by
        exact_mod_cast Glue.passageTime_le ω _
      have hcmp1 := hcompare (g m) u
      have hcmp2 := hcompare u (g (m + n))
      have ht1 : (passageTime ω' x (g m) : ℝ) ≤ passageTime ω' x u + passageTime ω' (g m) u := by
        have ht := Shape.passageTime_triangle ω' x u (g m)
        rw [Shape.passageTime_symm ω' u (g m)] at ht
        exact_mod_cast ht
      have ht2 : (passageTime ω' x (g (m + n)) : ℝ) ≤ passageTime ω' x u +
          passageTime ω' u (g (m + n)) := by
        exact_mod_cast Shape.passageTime_triangle ω' x u (g (m + n))
      have hadd := R418.passageTime_ray_add hg (Nat.zero_le m) (by omega : m ≤ m + n)
      rw [hg.1] at hadd
      have hfaru := (hm m le_rfl).2 u huV
      linarith only [hc, hq1, hq2, hcmp1, hcmp2, ht1, ht2, hadd, hfaru]
  exact ⟨g (m + n), p, hpnew, hlen'.ge, hget'⟩

end AhlbergHoffman.A2.PartD
