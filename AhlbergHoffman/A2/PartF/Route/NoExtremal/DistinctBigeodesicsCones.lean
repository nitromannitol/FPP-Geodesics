/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.NoExtremal
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Route.Telescoping.ChainHit
public import AhlbergHoffman.A2.PartF.Route.SmoothReduction.CountableReduction
public import AhlbergHoffman.A2.PartF.Route.NoExtremal.WlogIntPlusRotation

/-!
# Distinct Palm roots avoid the selected bigeodesics

Horizontal lattice separation excludes every other
root from both cones containing the selected line.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace NoExtremalAux

/-- Distinct lattice sites do not lie in either cone rooted at each other. -/
theorem lattice_not_mem_cones {H : ℝ} (hH : 1 ≤ H) {x y : Vertex}
    (hx : x ∈ horizLattice H) (hy : y ∈ horizLattice H) (hne : x ≠ y) :
    y ∉ Qplus x H ∧ y ∉ Qminus x H := by
  have hx0 := TelescopingAux.snd_eq_zero_of_mem_horizLattice hx
  have hy0 := TelescopingAux.snd_eq_zero_of_mem_horizLattice hy
  have hne' : x.1 ≠ y.1 := fun h => hne (Prod.ext h (hx0.trans hy0.symm))
  have hsep : (ell H : ℝ) ≤ |(y.1 : ℝ) - x.1| := by
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hh := TelescopingAux.ell_le_sub_of_lt hx hy hlt
      have hc : (ell H : ℝ) ≤ (y.1 : ℝ) - x.1 := by exact_mod_cast hh
      exact hc.trans (le_abs_self _)
    · have hh := TelescopingAux.ell_le_sub_of_lt hy hx hgt
      have hc : (ell H : ℝ) ≤ (x.1 : ℝ) - y.1 := by exact_mod_cast hh
      rw [abs_sub_comm]
      exact hc.trans (le_abs_self _)
  have hm := mul_le_mul_of_nonneg_left hsep (by norm_num [sJ] : 0 ≤ sJ)
  have hs := TelescopingAux.sJ_mul_ell_ge H
  constructor
  · intro hh
    rw [mem_Qplus, hx0, hy0] at hh
    norm_num only [Int.cast_zero, sub_self] at hh
    linarith
  · intro hh
    rw [mem_Qminus, hx0, hy0] at hh
    norm_num only [Int.cast_zero, sub_self, neg_zero] at hh
    linarith

end NoExtremalAux

/-- Each selected line avoids every other Palm root. -/
theorem Route.F520 (hF508 : Stmt.F508) (hF519 : Stmt.F519) (hF221 : Stmt.F221)
    (hF238 : Stmt.F238) (hF239 : Stmt.F239) : Stmt.F520 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ X hX R hR q₀ hq₀
  filter_upwards [hF508 P hP hμ hQ hC hJ hc H₀ hH₀ hX,
    hF519 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀,
    hF221 P hP hμ hQ hC hJ hO, hF238 P hP hμ hQ hC hJ,
    hF239 P hP hμ hQ hC hJ, SmoothReductionAux.ae_exists_ray_slope P hP]
    with ω he hq hn hp hm hs ρ hz m n hmn
  have hspace := palmExt_subset_palmSpace hz
  have hen := he ρ hspace
  have hsite (i : ℤ) : X ω ρ i ∈ horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ ω :=
    hen.2.2 ▸ mem_range_self i
  have hlat (i : ℤ) : X ω ρ i ∈ horizLattice (H₀ : ℝ) := by
    simpa only [sub_zero] using (hsite i).1
  have hneq : X ω ρ m ≠ X ω ρ n := by
    intro heq
    exact hmn ((strictMono_int_of_lt_succ hen.2.1).injective (congrArg Prod.fst heq))
  have havoid := NoExtremalAux.lattice_not_mem_cones (by exact_mod_cast hH₀) (hlat m) (hlat n) hneq
  have hheight : coneHeight C J ω (X ω ρ m) ≤ ((H₀ : ℝ) : EReal) :=
    (hsite m).2.1.1 _ (by simp [boxK, cubeK])
  have hqm := hq ρ hz m
  have hroot := hqm.1.1
  have hgray : (fun k : ℕ => palmBigeo X R q₀ m (ω, ρ) k) ∈ rays ω (X ω ρ m) :=
    ⟨hroot, by simpa only [zero_add] using hqm.1.2.2.1 0⟩
  obtain ⟨τ, hτ, ht⟩ := hs _ _ hgray
  have hρD : ρ ∈ slopeSet P := (PartA.busemannLinearTo_unique ht hqm.2.1) ▸ hτ
  have hρ : ρ ∈ slopeSet P ∩ J.int μ := ⟨hρD, hspace.1⟩
  obtain ⟨σ, hσ⟩ := hqm.2.2.2
  have hneg : (fun k : ℕ => palmBigeo X R q₀ m (ω, ρ) (-(k : ℤ))) ∈ labelRays ω (X ω ρ m) (-ρ) := by
    cases σ
    · rw [show (fun k : ℕ => palmBigeo X R q₀ m (ω, ρ) (-(k : ℤ))) = O.Gnm ρ ω (X ω ρ m) from hσ]
      exact (hn ρ hρ _).2.1
    · rw [show (fun k : ℕ => palmBigeo X R q₀ m (ω, ρ) (-(k : ℤ))) = O.Gnp ρ ω (X ω ρ m) from hσ]
      exact (hn ρ hρ _).1.1
  rw [(hq ρ hz n).1.1]
  rintro ⟨j, hj⟩
  rcases le_or_gt 0 j with hjp | hjn
  · apply havoid.1
    have hh := hp _ _ hheight _ hgray ρ ⟨hρD, J.int_subset_arc μ hspace.1⟩ hqm.2.1 j.toNat
    rw [Int.toNat_of_nonneg hjp, hj] at hh
    exact hh
  · apply havoid.2
    have hh := hm _ _ hheight _ hneg.1 (-ρ) (NoExtremalAux.slopeSet_neg_mem P hP hρD)
      (by simpa only [neg_neg] using J.int_subset_arc μ hspace.1) hneg.2 (-j).toNat
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -j), neg_neg, hj] at hh
    exact hh

end AhlbergHoffman.A2.PartF
