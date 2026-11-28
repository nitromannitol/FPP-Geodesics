/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL3.RayShift

/-!
# The restricted Busemann function along a coalescing path (DEFL3)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartD

open AhlbergHoffman.A2 AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

theorem dl3_isSiteBusemann (ω : Config) (n t : Z2) (g : ℕ → Z2)
    (p : ℤ → fwdHalfPlane n t) (hp : ∀ i, (p i : Z2) = bdrySite n t i)
    (R : ℤ → ℕ → fwdHalfPlane n t) (hR0 : ∀ i, R i 0 = p i)
    (hRray : ∀ i, fixedRestrictedRay ω (fwdHalfPlane n t) (R i))
    (hRc : ∀ i, Coalesce (fixedUnderlying (R i)) g)
    {B : fwdHalfPlane n t → fwdHalfPlane n t → ℝ}
    (hlim : fixedRestrictedLimits ω (fwdHalfPlane n t) (R 0) B) :
    IsSiteBusemann ω n t g (fun i j => B (p i) (p j)) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · obtain ⟨a, c, hac⟩ := hRc i
    rw [Filter.eventually_atTop]
    refine ⟨c, fun k hk => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hg : g (c + m) = (R i (a + m) : Z2) := (hac m).symm
    have hfin : fixedRestrictedTime ω (fwdHalfPlane n t) (R i 0) (R i (0 + (a + m))) ≠ ⊤ := by
      obtain ⟨hadj, hcost⟩ := hRray i
      rw [← hcost 0 (a + m)]
      exact ENNReal.coe_ne_top
    rw [zero_add] at hfin
    rw [hg, ← hp i, dl3_passageTimeIn_eq ω _ (p i) (R i (a + m)), ← hR0 i]
    exact hfin
  · obtain ⟨a, c, hac⟩ := hRc 0
    have hv := (hlim (p i) (p j)).comp (tendsto_add_atTop_nat a)
    have hu : Tendsto (fun k => (passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t i) (g (c + k))).toReal -
        (passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) (g (c + k))).toReal) atTop
        (𝓝 (B (p i) (p j))) := by
      refine hv.congr fun k => ?_
      have hg : g (c + k) = (R 0 (a + k) : Z2) := (hac k).symm
      simp only [Function.comp_apply]
      rw [hg, ← hp i, ← hp j, dl3_passageTimeIn_eq ω _ (p i) (R 0 (a + k)),
        dl3_passageTimeIn_eq ω _ (p j) (R 0 (a + k)), Nat.add_comm k a]
    refine (tendsto_add_atTop_iff_nat c).mp ?_
    simpa only [Nat.add_comm c] using hu

end AhlbergHoffman.A2.PartD
