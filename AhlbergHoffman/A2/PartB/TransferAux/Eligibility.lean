/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Heavy

/-!
# Heavy annular edges eventually satisfy every fixed cutoff

Step of the one-sided root transfer. Finite metric balls imply that passage
times along a ray eventually exceed the times of all vertices in any fixed
finite set. Annular last visits eventually follow every fixed prefix. Thus
the heavy edges counted in the annulus meet the eligibility conditions.
-/

@[expose] public section

open Filter Set
open scoped NNReal

namespace AhlbergHoffman.A2.PartB.Transfer

theorem eventually_passageTime_gt {ω : Config} (hω : IsMetricConfig ω)
    {v : ℤ × ℤ} {h : ℕ → ℤ × ℤ} (hh : h ∈ rays ω v) (R : ℝ) :
    ∀ᶠ i in atTop, R < (passageTime ω v (h i) : ℝ) := by
  have ht := R418.Trap.tendsto_cofinite_of_mem_rays hω.1 hh
  filter_upwards [ht.eventually (hω.2.1 v R).compl_mem_cofinite] with i hi
  exact lt_of_not_ge hi

theorem eventually_heavy_eligible_edges {ω : Config} (hω : IsMetricConfig ω)
    {v : ℤ × ℤ} {h : ℕ → ℤ × ℤ} (hh : h ∈ rays ω v)
    (S : Finset (ℤ × ℤ)) (N : ℕ) {t γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ᶠ n : ℕ in atTop,
      (∀ x y : ℤ × ℤ, max |x.1| |x.2| = n → max |y.1| |y.2| = 2 * n →
        ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p →
          γ * p.length < (p.darts.countP fun d => t < (ω ⟨d.edge, d.edge_mem⟩ : ℝ) : ℕ)) →
      ∃ F : Finset Edge,
        (∀ e ∈ F, ¬ IsBoxEdge n e ∧ IsBoxEdge (2 * n) e ∧ t < (ω e : ℝ) ∧
          ∃ i, N ≤ i ∧ s(h i, h (i + 1)) = (e : Sym2 (ℤ × ℤ)) ∧
            ∀ z ∈ S, passageTime ω v z < passageTime ω v (h i)) ∧ γ * n ≤ F.card := by
  classical
  let R : ℝ := ∑ z ∈ S, (passageTime ω v z : ℝ)
  have hcut : ∀ᶠ i in atTop, ∀ z ∈ S, passageTime ω v z < passageTime ω v (h i) := by
    filter_upwards [eventually_passageTime_gt hω hh R] with i hi z hz
    have hzle : (passageTime ω v z : ℝ) ≤ R :=
      Finset.single_le_sum (fun z _ => NNReal.coe_nonneg (passageTime ω v z)) hz
    exact_mod_cast hzle.trans_lt hi
  obtain ⟨K, hK⟩ := eventually_atTop.1 hcut
  filter_upwards [PartA.eventually_le_isLastVisit h (max N K), eventually_ge_atTop 1,
    eventually_ge_atTop (max |v.1| |v.2|).toNat] with n hlast hn hvn
  intro hgood
  have hv : max |v.1| |v.2| ≤ (n : ℤ) :=
    (Int.self_le_toNat _).trans (by exact_mod_cast hvn)
  obtain ⟨i, J, hi, hiJ, hJ, hbox⟩ := exists_annular_ray_segment hω hh (by omega) hv
  have hlarge := hlast i hi
  obtain ⟨p, hp, hlen, hagree⟩ := exists_segment_of_ray hh hiJ.le
  have hpp := Glue.isPath_of_isGeodesic hω.1 hp
  have hadj : ∀ j, Planar.squareLattice.Adj (h j) (h (j + 1)) := by
    simpa only [← Glue.grid_eq_squareLattice] using hh.2.1
  obtain ⟨F, hF, hcard⟩ := heavy_finset_of_annular_geodesic hγ hgood (hi.max_abs_eq hadj) hJ hpp hp
  refine ⟨F, fun e heF => ?_, hcard⟩
  obtain ⟨hemem, hheavy⟩ := (hF e).1 heF
  obtain ⟨l, hl, he⟩ := R418.Trap.exists_getVert_of_mem_edges p hemem
  rw [hagree l (by omega), hagree (l + 1) (by omega)] at he
  have he' : s(h (i + l), h (i + l + 1)) = (e : Sym2 (ℤ × ℤ)) := by
    simpa only [Nat.add_assoc] using he
  obtain ⟨hout, hin⟩ := hbox (i + l) (by omega) (by omega) e he'
  exact ⟨hout, hin, hheavy, i + l, by omega, he', hK (i + l) (by omega)⟩

end AhlbergHoffman.A2.PartB.Transfer
