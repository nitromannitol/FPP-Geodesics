/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.LimitsExistVariation

/-!
# Variation of canonical cocycles

Reverse the chart ordering to obtain a counterclockwise
list and remove the closing edge from the cyclic variation inequality.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
open OneSidedLimitsAux

theorem Route.F531 (hF210 : Stmt.F210) : Stmt.F531 := by
  intro P _ hP μ hμ Q hQ C hC J hJ
  classical
  have hB : ∀ᵐ ω ∂P, ∀ q ∈ Q, ∀ x, IsBusemann ω (C.G q ω x) (C.B q ω) :=
    (ae_ball_iff hQ.2.1).mpr fun q hq => (hC q (hQ.1 hq)).2
  filter_upwards [ae_isMetricConfig P hP, ae_canon_rays_net_for_limits hQ hC, hB,
    hF210 P hP hμ hQ hC hJ.isChartArc] with ω hω hg hb hc
  intro x y k q hq hlt
  have hmono : StrictMonoOn (fun i => Chart.r (q i)) (Iic k) := by
    intro i hi j hj hij
    exact strictMonoOn_of_lt_add_one (s := Iic k) ordConnected_Iic (by
      intro n _ hn hn1
      exact hlt n (by simp only [mem_Iic] at hn1; omega)) hi hj hij
  let g : Fin (k + 1) → Ray := fun i => C.G (q (k - i.val)) ω 0
  let B : Fin (k + 1) → Cocycle := fun i => C.B (q (k - i.val)) ω
  have hmem (i : Fin (k + 1)) : q (k - i.val) ∈ Q ∩ J.arc μ := hq _ (Nat.sub_le ..)
  have horder (i j : Fin (k + 1)) (hij : i < j) : EndsCCW (C.G J.rStar ω 0) (g i) (g j) := by
    have h := hc 0 _ (hmem j) _ (hmem i) (hmono (by simp) (by simp) (by omega))
    exact endsCCW_of_cut_chain h.1 h.2.1 h.2.2.1
  have hv := sum_abs_sub_le_of_finiteCyclicVariation
    (PartA.sum_abs_busemann_sub_le hω)
    (g := g) (fun i => by
      change C.G (q (k - i.val)) ω 0 ∈ rays ω (C.G (q (k - i.val)) ω 0 0)
      simpa only [(hg _ (hmem i).1 0).1] using hg _ (hmem i).1 0)
    (fun i j l hij hjl => PartB.B10.inner (horder i j hij) (horder j l hjl))
    (B := B) (fun i => hb _ (hmem i).1 0) x y
  have heq : (∑ i : Fin k, |B i.succ x y - B i.castSucc x y|) =
      ∑ i ∈ Finset.range k, |C.B (q (i + 1)) ω x y - C.B (q i) ω x y| := by
    simp only [B, Fin.val_succ, Fin.val_castSucc]
    rw [Fin.sum_univ_eq_sum_range (fun i =>
      |C.B (q (k - (i + 1))) ω x y - C.B (q (k - i)) ω x y|) k]
    rw [← Finset.sum_range_reflect (fun i => |C.B (q (i + 1)) ω x y - C.B (q i) ω x y|)]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have he : k - 1 - i + 1 = k - i := by omega
    have he' : k - (i + 1) = k - 1 - i := by omega
    rw [he, he', abs_sub_comm]
  rwa [heq] at hv

end AhlbergHoffman.A2.PartF
