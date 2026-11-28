/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.JumpDiverge
public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Stmt.ConeMonotone
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.PartF.Route.Telescoping.ChainHit

/-!
# Nonnegative increments and telescoping along the interior sites

Covariance identifies each increment;
additivity telescopes the finite sum. Spacing and heavy-event bounds supply the nonnegativity of the jump lower defect.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpDivergeAux

theorem heavy_slope_mem_bigeo {μ : PlaneNorm} {J : Chart} {t : ℝ}
    {ω : Config} {x : Vertex} {ρ : Slope}
    (h : ρ ∈ heavyBigeoSlopes μ J t ω x) : ρ ∈ bigeoSlopes ω x := by
  obtain ⟨_, _, _, _, q, hq, hl, _⟩ := h
  exact ⟨q, Qbi.injective hq, Qbi.isBigeodesic hq, Qbi.zero hq, hl⟩

theorem heavy_height {μ : PlaneNorm} {C : Canon} {J : Chart} {t H : ℝ}
    {ω : Config} {x : Vertex} (h : ω ∈ heavyEventA μ C J t H x) :
    coneHeight C J ω x ≤ (H : EReal) := by
  apply h.1 x
  simp only [mem_boxK, mem_cubeK, sub_self, Prod.fst_zero, Prod.snd_zero, Int.cast_zero]
  norm_num

theorem iterate_siteShift {Y : Config → Slope → ℤ → Vertex} {ω : Config} {ρ : Slope}
    (h0 : Y ω ρ 0 = 0)
    (hs : ∀ m k : ℤ, Y (latticeShift (Y ω ρ m) ω) ρ k = Y ω ρ (m + k) - Y ω ρ m)
    (M : ℕ) : (siteShift Y)^[M] (ω, ρ) = (latticeShift (Y ω ρ M) ω, ρ) := by
  induction M with
  | zero => simp only [Function.iterate_zero, id_eq, Nat.cast_zero, h0, latticeShift_zero]
  | succ M ih =>
    rw [Function.iterate_succ_apply', ih, siteShift_apply]
    simp only [hs, latticeShift_latticeShift, Nat.cast_add, Nat.cast_one]
    congr 2
    abel

theorem iterate_backShift {Y : Config → Slope → ℤ → Vertex} {ω : Config} {ρ : Slope}
    (h0 : Y ω ρ 0 = 0)
    (hs : ∀ m k : ℤ, Y (latticeShift (Y ω ρ m) ω) ρ k = Y ω ρ (m + k) - Y ω ρ m)
    (M : ℕ) :
    (fun z : Config × Slope => (latticeShift (Y z.1 z.2 (-1)) z.1, z.2))^[M] (ω, ρ) =
      (latticeShift (Y ω ρ (-(M : ℤ))) ω, ρ) := by
  induction M with
  | zero => simp only [Function.iterate_zero, id_eq, Nat.cast_zero, neg_zero, h0, latticeShift_zero]
  | succ M ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [hs, latticeShift_latticeShift, Nat.cast_add, Nat.cast_one,
      neg_add]
    congr 2
    abel

end JumpDivergeAux

theorem Route.F548 (hF502 : Stmt.F502) (hF546 : Stmt.F546) (hF258 : Stmt.F258)
    (hF203 : Stmt.F203) (hF219 : Stmt.F219) : Stmt.F548 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ X hX R hR Y hY φ hφ
  filter_upwards [hF502 P hP hμ hQ hC hJ hO,
    hF546 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hY,
    hF258 P hP hμ hQ hC hJ hO, hF203 P hP hμ hQ,
    hF219 P hP hμ hQ hC hJ hO] with ω hcov henum hdef hsmooth hcal
  intro ρ hz
  obtain ⟨hy, hshift⟩ := henum ρ hz
  have hpalm := palmIntPlus_subset (palmIntPlusRec_subset hz)
  have hρ : ρ ∈ slopeSet P ∩ J.int μ :=
    ⟨smoothSlopes_subset μ (slopeSet P) Q
      (hsmooth 0 (JumpDivergeAux.heavy_slope_mem_bigeo hpalm.2.2)), hpalm.1⟩
  have hbp : IsCocycle (O.Bp ρ ω) := (hcal ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (by simp only [mem_insert_iff, mem_singleton_iff]; tauto)).1
  have hbm : IsCocycle (O.Bm ρ ω) := (hcal ρ hρ (O.Gm ρ ω, O.Bm ρ ω) (by simp only [mem_insert_iff, mem_singleton_iff]; tauto)).1
  have hm (i : ℤ) : Y ω ρ i ∈ horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ ω :=
    (hy.2.2 ▸ mem_range_self i : Y ω ρ i ∈ intHorizontalSet μ C J t₀ (H₀ : ℝ) _ ω ρ).1
  have hl (i : ℤ) : Y ω ρ i ∈ horizLattice (H₀ : ℝ) := by simpa only [sub_zero] using (hm i).1
  have hmono := strictMono_int_of_lt_succ hy.2.1
  have hn : 0 ≤ O.Bp ρ ω (Y ω ρ 0) (Y ω ρ 1) - O.Bm ρ ω (Y ω ρ 0) (Y ω ρ 1) := by
    obtain ⟨_, _, _, _, hb, hn⟩ := hdef (H₀ : ℝ) (by exact_mod_cast hH₀)
      (Y ω ρ 0) (Y ω ρ 1)
      (by rw [TelescopingAux.snd_eq_zero_of_mem_horizLattice (hl 0),
        TelescopingAux.snd_eq_zero_of_mem_horizLattice (hl 1)])
      (TelescopingAux.ell_le_sub_of_lt (hl 0) (hl 1) (hmono (by norm_num)))
      (JumpDivergeAux.heavy_height (hm 0).2.1)
      (JumpDivergeAux.heavy_height (hm 1).2.1) ρ hρ
    exact hn.trans hb
  refine ⟨?_, ?_⟩
  · rw [hφ]; simpa only [hy.1] using hn
  · intro M
    have hi := JumpDivergeAux.iterate_siteShift hy.1 (fun m k => (hshift m).2 k)
    have ht (m : ℕ) : φ ((siteShift Y)^[m] (ω, ρ)) =
        O.Bp ρ ω (Y ω ρ m) (Y ω ρ ((m : ℤ) + 1)) -
          O.Bm ρ ω (Y ω ρ m) (Y ω ρ ((m : ℤ) + 1)) := by
      rw [hi, hφ]
      dsimp only
      rw [(hshift (m : ℤ)).2 1]
      have hh := hcov (Y ω ρ m) ρ hρ 0 (Y ω ρ ((m : ℤ) + 1) - Y ω ρ m)
      rw [hh.2.2.2.2.1, hh.2.2.2.2.2.1]
      simp only [zero_add, sub_add_cancel]
    induction M with
    | zero =>
      have hp := hbp 0 0 0
      have hm := hbm 0 0 0
      simp only [Nat.cast_zero, hy.1, Finset.range_zero, Finset.sum_empty]
      linarith
    | succ M ih =>
      rw [Finset.sum_range_succ, ← ih, ht]
      have hp := hbp 0 (Y ω ρ M) (Y ω ρ ((M : ℤ) + 1))
      have hm := hbm 0 (Y ω ρ M) (Y ω ρ ((M : ℤ) + 1))
      simp only [Nat.cast_add, Nat.cast_one]
      linarith

theorem Route.F872 (hF502 : Stmt.F502) (hF546 : Stmt.F546) (hF258 : Stmt.F258)
    (hF203 : Stmt.F203) (hF219 : Stmt.F219) : Stmt.F872 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ X hX R hR Y hY ψ hψ
  filter_upwards [hF502 P hP hμ hQ hC hJ hO,
    hF546 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hY,
    hF258 P hP hμ hQ hC hJ hO, hF203 P hP hμ hQ,
    hF219 P hP hμ hQ hC hJ hO] with ω hcov henum hdef hsmooth hcal
  intro ρ hz
  obtain ⟨hy, hshift⟩ := henum ρ hz
  have hpalm := palmIntPlus_subset (palmIntPlusRec_subset hz)
  have hρ : ρ ∈ slopeSet P ∩ J.int μ :=
    ⟨smoothSlopes_subset μ (slopeSet P) Q
      (hsmooth 0 (JumpDivergeAux.heavy_slope_mem_bigeo hpalm.2.2)), hpalm.1⟩
  have hbp : IsCocycle (O.Bp ρ ω) := (hcal ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (by simp only [mem_insert_iff, mem_singleton_iff]; tauto)).1
  have hbm : IsCocycle (O.Bm ρ ω) := (hcal ρ hρ (O.Gm ρ ω, O.Bm ρ ω) (by simp only [mem_insert_iff, mem_singleton_iff]; tauto)).1
  have hm (i : ℤ) : Y ω ρ i ∈ horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ ω :=
    (hy.2.2 ▸ mem_range_self i : Y ω ρ i ∈ intHorizontalSet μ C J t₀ (H₀ : ℝ) _ ω ρ).1
  have hl (i : ℤ) : Y ω ρ i ∈ horizLattice (H₀ : ℝ) := by simpa only [sub_zero] using (hm i).1
  have hmono := strictMono_int_of_lt_succ hy.2.1
  have hn : 0 ≤ O.Bp ρ ω (Y ω ρ (-1)) (Y ω ρ 0) - O.Bm ρ ω (Y ω ρ (-1)) (Y ω ρ 0) := by
    obtain ⟨_, _, _, _, hb, hn⟩ := hdef (H₀ : ℝ) (by exact_mod_cast hH₀)
      (Y ω ρ (-1)) (Y ω ρ 0)
      (by rw [TelescopingAux.snd_eq_zero_of_mem_horizLattice (hl (-1)),
        TelescopingAux.snd_eq_zero_of_mem_horizLattice (hl 0)])
      (TelescopingAux.ell_le_sub_of_lt (hl (-1)) (hl 0) (hmono (by norm_num)))
      (JumpDivergeAux.heavy_height (hm (-1)).2.1)
      (JumpDivergeAux.heavy_height (hm 0).2.1) ρ hρ
    exact hn.trans hb
  refine ⟨?_, ?_⟩
  · rw [hψ]; simpa only [hy.1] using hn
  · intro M
    have hi := JumpDivergeAux.iterate_backShift hy.1 (fun m k => (hshift m).2 k)
    have ht (m : ℕ) :
        ψ ((fun z : Config × Slope => (latticeShift (Y z.1 z.2 (-1)) z.1, z.2))^[m] (ω, ρ)) =
        O.Bp ρ ω (Y ω ρ (-(m : ℤ) - 1)) (Y ω ρ (-(m : ℤ))) -
          O.Bm ρ ω (Y ω ρ (-(m : ℤ) - 1)) (Y ω ρ (-(m : ℤ))) := by
      rw [hi, hψ]
      dsimp only
      rw [(hshift (-(m : ℤ))).2 (-1)]
      have hh := hcov (Y ω ρ (-(m : ℤ))) ρ hρ
        (Y ω ρ (-(m : ℤ) - 1) - Y ω ρ (-(m : ℤ))) 0
      simp only [sub_eq_add_neg] at hh ⊢
      rw [hh.2.2.2.2.1, hh.2.2.2.2.2.1]
      simp only [zero_add, ← sub_eq_add_neg, sub_add_cancel]
    induction M with
    | zero =>
      have hp := hbp 0 0 0
      have hm := hbm 0 0 0
      simp only [Nat.cast_zero, neg_zero, hy.1, Finset.range_zero, Finset.sum_empty]
      linarith
    | succ M ih =>
      rw [Finset.sum_range_succ, ← ih, ht]
      have hp := hbp (Y ω ρ (-(M : ℤ) - 1)) (Y ω ρ (-(M : ℤ))) 0
      have hm := hbm (Y ω ρ (-(M : ℤ) - 1)) (Y ω ρ (-(M : ℤ))) 0
      simp only [Nat.cast_add, Nat.cast_one, neg_add, sub_eq_add_neg] at *
      linarith

end AhlbergHoffman.A2.PartF
