/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.TransferAux.Trap
public import AhlbergHoffman.A2.PartB.TransferAux.CodeOrder
public import AhlbergHoffman.R418.Basic.Geodesic
public import AhlbergHoffman.R418.Trap.Compact

/-!
# Prefix limits at an endpoint of a rooted interval of rays

Compactness extracts a rooted prefix limit of geodesics to a ray. If that limit is trapped in an
end interval whose boundary rays share a prefix, it shares that prefix too. Its first edge then
forces the Busemann function of the target ray to have the same increment.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartB.CornerAux

open AhlbergHoffman.Planar

/-- Every ray of targets admits a rooted prefix limit of the finite geodesics from `x`. -/
theorem exists_geodesicPrefixLimit {ω : Config} (hω : IsMetricConfig ω) {x v : ℤ × ℤ}
    {r : ℕ → ℤ × ℤ} (hr : r ∈ rays ω v) :
    ∃ k : ℕ → ℤ × ℤ, IsGeodesicPrefixLimit ω x r k := by
  classical
  have hwalk (j : ℕ) : ∃ p : grid.Walk x (r j), IsGeodesic ω p :=
    (hω.2.2 x (r j)).exists
  let p : ∀ j, grid.Walk x (r j) := fun j => Classical.choose (hwalk j)
  have hp (j : ℕ) : IsGeodesic ω (p j) := Classical.choose_spec (hwalk j)
  let path : ℕ → ℕ → ℤ × ℤ := fun j i => (p j).getVert i
  have hpath : ∃ᶠ j in atTop, path j ∈ R418.Trap.pathBox x :=
    Filter.Frequently.of_forall fun j => R418.Trap.getVert_mem_pathBox (p j)
  obtain ⟨k, -, hk⟩ := (R418.Trap.isCompact_pathBox x).exists_mapClusterPt_of_frequently
    (l := atTop) (f := path) hpath
  have hesc := R418.Trap.tendsto_cofinite_of_mem_rays hω.1 hr
  refine ⟨k, fun m => ?_⟩
  have hagree := R418.Trap.frequently_agree_of_mapClusterPt hk (m + 1)
  have hlong := R418.Trap.eventually_le_length hesc p (m + 1)
  exact hagree.and_eventually hlong |>.mono fun j hj => by
    refine ⟨p j, hp j, ?_, fun i hi => hj.1 i (by omega)⟩
    omega

/-- In a strict rooted interval, a ray between two rays with a common prefix has that prefix. -/
theorem agreeUpTo_of_endsCCW {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {E L k H : ℕ → ℤ × ℤ} (hE : E ∈ rays ω x) (hL : L ∈ rays ω x)
    (hk : k ∈ rays ω x) (hH : H ∈ rays ω x) {m : ℕ}
    (hext : EndsCCW E L H) (hLH : AgreeUpTo L H m)
    (hcut : ¬ AgreeUpTo L E m) (hbetween : EndsCCW L k H) : AgreeUpTo L k m := by
  have hcode : rayCode L < rayCode H :=
    (AhlbergHoffman.A2.PartB.Transfer.endsCCW_cylinder_iff_rayCode_lt
      hω hE hL hH hLH hcut).mp hext
  have hdist := hbetween.distinct
  have htree := (AhlbergHoffman.A2.PartC.endsCCW_iff_treeSBtw
    hω hL hk hH hdist.1 hdist.2.1 hdist.2.2).mp hbetween
  have hLK : rayCode L < rayCode k := by
    rcases htree with h | h | h
    · exact h.1
    · exact (False.elim ((not_lt_of_ge hcode.le) h.2))
    · exact (False.elim ((not_lt_of_ge hcode.le) h.1))
  have hkH : rayCode k < rayCode H := by
    rcases htree with h | h | h
    · exact h.2
    · exact h.1
    · exact (False.elim ((not_lt_of_ge hcode.le) h.1))
  have hprefix := eq_of_rayCode_mem_Icc
    (Glue.isRay_planar hω.1 hL.2).adj
    (Glue.isRay_planar hω.1 hk.2).adj
    (hk.1.trans hL.1.symm)
    hLH hLK.le hkH.le
  exact fun i hi => (hprefix i hi).symm

/-- Geodesic limits trapped between rays sharing a prefix calibrate that prefix edge. -/
theorem busemann_calibrates_prefix_of_endOrder {ω : Config} (hω : IsMetricConfig ω)
    {x v : ℤ × ℤ} {E L H r : ℕ → ℤ × ℤ} (hE : E ∈ rays ω x)
    (hL : L ∈ rays ω x) (hH : H ∈ rays ω x) (hr : r ∈ rays ω v)
    {m : ℕ} (hm : 1 ≤ m) (hext : EndsCCW E L H)
    (hprefix : AgreeUpTo L H m) (hcut : ¬ AgreeUpTo L E m)
    (horder : EndsCCW L r H) {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : IsBusemann ω r B) :
    B x (L 1) = (passageTime ω x (L 1) : ℝ) := by
  obtain ⟨k, hk⟩ := exists_geodesicPrefixLimit hω hr
  have htrap := AhlbergHoffman.A2.PartB.Transfer.prefixLimit_in_endInterval
    hω hL hH (hext.rotate.rotate) hr horder hk
  have hkray := AhlbergHoffman.A2.PartB.Transfer.mem_rays_of_prefixLimit hk
  have hfirst : ∀ i ≤ m, k i = L i := by
    rcases htrap with h | h | h
    · have heq := R418.eq_of_coalesce hω.2.2 hkray hL h
      intro i hi
      exact congrFun heq i
    · have heq := R418.eq_of_coalesce hω.2.2 hkray hH h
      intro i hi
      exact (congrFun heq i).trans (hprefix i hi).symm
    · have hpre := agreeUpTo_of_endsCCW hω hE hL hkray hH hext hprefix hcut h
      intro i hi
      exact (hpre i hi).symm
  have hfreq : ∃ᶠ j in atTop,
      (passageTime ω x (r j) : ℝ) - passageTime ω (L 1) (r j) =
        (passageTime ω x (L 1) : ℝ) := by
    have hlimit := hk 1
    refine hlimit.mono fun j hj => ?_
    obtain ⟨p, hp, hlen, hagree⟩ := hj
    have hfirstP : p.getVert 1 = L 1 :=
      (hagree 1 (by omega)).trans (hfirst 1 (by omega))
    have hstep : (p.take 1).getVert (p.take 1).length = L 1 := by
      have hlenTake : (p.take 1).length = 1 := by
        rw [SimpleGraph.Walk.take_length]
        exact min_eq_left (by omega)
      rw [hlenTake]
      rw [SimpleGraph.Walk.take_getVert, min_eq_right (by omega)]
      exact hfirstP
    have htake : (walkCost ω (p.take 1) : ℝ) =
        (passageTime ω x (L 1) : ℝ) := by
      have htakeGeo := R418.Trap.isGeodesic_take hp 1
      rw [IsGeodesic] at htakeGeo
      have htakeP : (walkCost ω (p.take 1) : ℝ) =
          (passageTime ω x (p.getVert 1) : ℝ) := by
        exact_mod_cast htakeGeo
      calc
        _ = (passageTime ω x (p.getVert 1) : ℝ) := htakeP
        _ = (passageTime ω x (L 1) : ℝ) := by rw [hfirstP]
    have htail : (passageTime ω (L 1) (r j) : ℝ) ≤ walkCost ω (p.drop 1) := by
      have htail' : (passageTime ω (p.getVert 1) (r j) : ℝ) ≤ walkCost ω (p.drop 1) := by
        exact_mod_cast Glue.passageTime_le ω (p.drop 1)
      calc
        _ = (passageTime ω (p.getVert 1) (r j) : ℝ) := by rw [hfirstP]
        _ ≤ walkCost ω (p.drop 1) := htail'
    have hsplitNN := R418.Trap.walkCost_take_add_drop ω p 1
    rw [hp] at hsplitNN
    have hsplit : (passageTime ω x (r j) : ℝ) =
        (walkCost ω (p.take 1) : ℝ) + (walkCost ω (p.drop 1) : ℝ) := by
      have hcast : (walkCost ω (p.take 1) : ℝ) + (walkCost ω (p.drop 1) : ℝ) =
          (passageTime ω x (r j) : ℝ) := by exact_mod_cast hsplitNN
      exact hcast.symm
    have htri := AhlbergHoffman.Shape.passageTime_triangle ω x (L 1) (r j)
    have htri' : (passageTime ω x (r j) : ℝ) ≤
        passageTime ω x (L 1) + passageTime ω (L 1) (r j) := by
      exact_mod_cast htri
    have hlow : passageTime ω x (L 1) + passageTime ω (L 1) (r j) ≤
        (passageTime ω x (r j) : ℝ) := by
      calc
        _ ≤ (walkCost ω (p.take 1) : ℝ) + (walkCost ω (p.drop 1) : ℝ) :=
          add_le_add (le_of_eq htake.symm) htail
        _ = (passageTime ω x (r j) : ℝ) := hsplit.symm
    have heq : (passageTime ω x (r j) : ℝ) =
        passageTime ω x (L 1) + passageTime ω (L 1) (r j) := le_antisymm htri' hlow
    rw [heq]
    ring
  exact tendsto_nhds_unique_of_frequently_eq (hB x (L 1)) tendsto_const_nhds hfreq

/-- Eventual calibration of each edge of a rooted coalescing ray identifies the Busemann
coordinates along that ray. -/
theorem eventually_eq_on_ray {ω : Config} {H : ℤ × ℤ → ℕ → ℤ × ℤ}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} {gs : ℕ → ℕ → ℤ × ℤ}
    {Bs : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ}
    (hH : ∀ x, H x ∈ rays ω x) (hB : ∀ x, IsBusemann ω (H x) B)
    (hcompat : ∀ x k j, H (H x k) j = H x (k + j))
    (hBs : ∀ n, IsBusemann ω (gs n) (Bs n))
    (hcal : ∀ x, ∀ᶠ n in atTop,
      Bs n x (H x 1) = (passageTime ω x (H x 1) : ℝ)) :
    ∀ x k, ∀ᶠ n in atTop, Bs n x (H x k) = B x (H x k) := by
  intro x k
  induction k with
  | zero =>
      filter_upwards [] with n
      have hselfN := R418.isBusemann_add (hBs n) x x x
      have hselfB := R418.isBusemann_add (hB x) x x x
      have hN : Bs n x x = 0 := by linarith
      have hC : B x x = 0 := by linarith
      calc
        Bs n x (H x 0) = Bs n x x := by rw [(hH x).1]
        _ = B x x := by rw [hN, hC]
        _ = B x (H x 0) := by rw [(hH x).1]
  | succ k ih =>
      have hcalStep : ∀ᶠ n in atTop,
          Bs n (H x k) (H x (k + 1)) = (passageTime ω (H x k) (H x (k + 1)) : ℝ) := by
        have hstep := hcal (H x k)
        filter_upwards [hstep] with n hn
        simpa only [hcompat x k 1] using hn
      filter_upwards [ih, hcalStep] with n hprev hedge
      have hBedge := R418.isBusemann_calibration (hB x) (hH x).2 (Nat.le_succ k)
      calc
        Bs n x (H x (k + 1)) = Bs n x (H x k) + Bs n (H x k) (H x (k + 1)) :=
          R418.isBusemann_add (hBs n) x (H x k) (H x (k + 1))
        _ = B x (H x k) + B (H x k) (H x (k + 1)) := by rw [hprev, hedge, ← hBedge]
        _ = B x (H x (k + 1)) := (R418.isBusemann_add (hB x) x (H x k) (H x (k + 1))).symm

end AhlbergHoffman.A2.PartB.CornerAux
