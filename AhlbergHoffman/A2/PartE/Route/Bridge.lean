/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Infra.Excess.Basic
public import AhlbergHoffman.A2.PartE.Infra.FirstReturn.Basic
public import AhlbergHoffman.A2.PartE.Infra.SignedDist
public import AhlbergHoffman.A2.PartE.Infra.EdgeDefect
public import AhlbergHoffman.A2.PartE.Infra.Planar.PocketDefs

/-!
# Bridges between the definitions of `PartE.Core` and the general infrastructure

The definitions of `PartE.Core` are, up to unfolding, objects that the general infrastructure developed under other names; the
theorems below identify them, so that statements made with the `PartE.Core` definitions follow from the infrastructure theorems.

* Excess: `rayBusemann_eq_limBusemann` (the supremum of the monotone sequence is its limit) and
  `excessPsi_eq_iSup_rayExcess`;
* first returns: the return times, induced maps, recurrent parts and two-sided
  return indices of `Core/Return` are those of `Infra/FirstReturn`; `stepDist_eq_signedDist`;
* pockets: `isLeftOf_comp_add_iff` and `isRightOf_comp_add_iff` (the
  two sides of a line do not depend on the origin of its parametrization); the pocket line of `PartE.Core` is the
  line `pocketLineOfRays gp gm` of the planar infrastructure, reindexed by one, provided that the rays
  `gp = g_m^+` and `gm = g_m^-` do not step to a common vertex right after the crossed edge
  (`rightRay D G ξ m 1 ≠ leftRay D G ξ m 0`, which holds when the two rays are disjoint:
  `rightRay_one_ne_leftRay_zero_of_disjoint`). Without this hypothesis the identification fails: if `g_m^+`
  steps from `x̃_m^+` onto `x̃_m^-` and the two rays part later, then `pocketLineOfRays` is cut at a later index
  than the pocket line.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology
open AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartB.CornerFlux

namespace AhlbergHoffman.A2.PartE

/-! ### Excess -/

theorem rayBusemann_eq_limBusemann {ω : Config} {ρ : Ray} {x : Vertex} (z : Vertex)
    (h : ρ ∈ rays ω x) : rayBusemann ω ρ x z h = limBusemann ω ρ x z := by
  have hmono : Monotone fun k : ℕ => (passageTime ω x (ρ k) : ℝ) - passageTime ω z (ρ k) := by
    intro a b hab
    have := antitone_excessSeq h z hab
    simp only at this ⊢
    linarith
  have hlim := isBusemann_limBusemann h.2 x z
  exact tendsto_nhds_unique (tendsto_atTop_ciSup hmono (bddAbove_busemann_seq ω ρ x z)) hlim

theorem excessPsi_eq_iSup_rayExcess (ω : Config) (x : Vertex) (P₁ : List Vertex) (z : Vertex) :
    excessPsi ω x P₁ z = ⨆ (ρ : Ray) (_ : ρ ∈ PartD.cyl ω x P₁), ((rayExcess ω x z ρ : ℝ) : EReal) := by
  unfold excessPsi
  refine iSup_congr fun ρ => iSup_congr fun h => ?_
  rw [rayBusemann_eq_limBusemann z h.1]
  rfl

/-! ### First returns -/

theorem returnTime_eq_firstReturnTime {X : Type*} (T : X → X) (U : Set X) (x : X) :
    returnTime T U x = firstReturnTime T U x := by
  classical
  unfold returnTime firstReturnTime
  by_cases h : ∃ n, 0 < n ∧ T^[n] x ∈ U
  · rw [dite_eq_left h]
    have h' : {k | 1 ≤ k ∧ T^[k] x ∈ U}.Nonempty := h
    rw [Nat.sInf_def h']
    congr
  · rw [dite_eq_right h]
    have h' : {k | 1 ≤ k ∧ T^[k] x ∈ U} = ∅ := by
      ext k; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun hk => h ⟨k, hk⟩
    rw [h']
    exact Nat.sInf_empty

theorem inducedMap_eq_firstReturnMap {X : Type*} (T : X → X) (U : Set X) (x : X) :
    inducedMap T U x = firstReturnMap T U x := by
  unfold inducedMap firstReturnMap
  rw [returnTime_eq_firstReturnTime]

theorem backReturnTime_eq_firstReturnTime {X : Type*} (R : X → X) (U : Set X) (x : X) :
    backReturnTime R U x = firstReturnTime R U x := by
  unfold backReturnTime
  exact returnTime_eq_firstReturnTime R U x

theorem inducedBack_eq_firstReturnMap {X : Type*} (R : X → X) (U : Set X) (x : X) :
    inducedBack R U x = firstReturnMap R U x := by
  unfold inducedBack firstReturnMap
  rw [backReturnTime_eq_firstReturnTime]

theorem returnIndex_natCast {X : Type*} (T R : X → X) (U : Set X) (x : X) (m : ℕ) :
    returnIndex T R U x m = (returnTimeSum T U m x : ℤ) := by
  have h : inducedMap T U = firstReturnMap T U := funext (inducedMap_eq_firstReturnMap T U)
  show ∑ i ∈ Finset.range m, (returnTime T U ((inducedMap T U)^[i] x) : ℤ) = _
  simp only [returnTimeSum, birkhoffSum, h, returnTime_eq_firstReturnTime, Nat.cast_sum]

/-! ### Step distance and edge defect -/

theorem stepDist_eq_signedDist (d : Vertex → Vertex) (x y : Vertex) :
    stepDist d x y = signedDist (fun y => y + d y) x y := by
  classical
  unfold stepDist signedDist arrowPath
  congr!

/-! ### Pockets -/

private theorem range_comp_add (ℓ : ℤ → ℤ × ℤ) (c : ℤ) :
    Set.range (fun k => ℓ (k + c)) = Set.range ℓ := by
  ext y
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k + c, rfl⟩
  · rintro ⟨k, rfl⟩; exact ⟨k - c, by simp⟩

private theorem isLeftNeighbor_comp_add (ℓ : ℤ → ℤ × ℤ) (c n : ℤ) (y : ℤ × ℤ) :
    Planar.IsLeftNeighbor (fun k => ℓ (k + c)) n y ↔ Planar.IsLeftNeighbor ℓ (n + c) y := by
  unfold Planar.IsLeftNeighbor
  rw [range_comp_add]
  have h1 : n + 1 + c = n + c + 1 := by ring
  have h2 : n - 1 + c = n + c - 1 := by ring
  simp only [h1, h2]

private theorem isRightNeighbor_comp_add (ℓ : ℤ → ℤ × ℤ) (c n : ℤ) (y : ℤ × ℤ) :
    Planar.IsRightNeighbor (fun k => ℓ (k + c)) n y ↔ Planar.IsRightNeighbor ℓ (n + c) y := by
  unfold Planar.IsRightNeighbor
  rw [range_comp_add]
  have h1 : n + 1 + c = n + c + 1 := by ring
  have h2 : n - 1 + c = n + c - 1 := by ring
  simp only [h1, h2]

theorem isLeftOf_comp_add_iff (ℓ : ℤ → ℤ × ℤ) (c : ℤ) (z : ℤ × ℤ) :
    Planar.IsLeftOf (fun k => ℓ (k + c)) z ↔ Planar.IsLeftOf ℓ z := by
  unfold Planar.IsLeftOf
  simp only [range_comp_add]
  constructor
  · rintro ⟨n, y, hy, p⟩
    exact ⟨n + c, y, (isLeftNeighbor_comp_add ℓ c n y).1 hy, p⟩
  · rintro ⟨n, y, hy, p⟩
    exact ⟨n - c, y, (isLeftNeighbor_comp_add ℓ c (n - c) y).2 (by rwa [sub_add_cancel]), p⟩

theorem isRightOf_comp_add_iff (ℓ : ℤ → ℤ × ℤ) (c : ℤ) (z : ℤ × ℤ) :
    Planar.IsRightOf (fun k => ℓ (k + c)) z ↔ Planar.IsRightOf ℓ z := by
  unfold Planar.IsRightOf
  simp only [range_comp_add]
  constructor
  · rintro ⟨n, y, hy, p⟩
    exact ⟨n + c, y, (isRightNeighbor_comp_add ℓ c n y).1 hy, p⟩
  · rintro ⟨n, y, hy, p⟩
    exact ⟨n - c, y, (isRightNeighbor_comp_add ℓ c (n - c) y).2 (by rwa [sub_add_cancel]), p⟩

theorem pocketRay_splitIndex_eq_zero_of_ne {gp gm : ℕ → ℤ × ℤ} (hne : gp 1 ≠ gm 0) :
    Planar.splitIndex gp (pocketRay gp gm) = 0 := by
  unfold Planar.splitIndex
  refine Nat.sInf_eq_zero.2 (Or.inl ?_)
  simpa [pocketRay] using hne

theorem pocketLineOfRays_comp_succ_of_ne {gp gm : ℕ → ℤ × ℤ} (hne : gp 1 ≠ gm 0) (k : ℤ) :
    pocketLineOfRays gp gm (k + 1) = if 0 ≤ k then gm k.toNat else gp (-k - 1).toNat := by
  unfold pocketLineOfRays Planar.lineOfRays
  rw [pocketRay_splitIndex_eq_zero_of_ne hne]
  by_cases hk : 0 ≤ k
  · have h1 : 0 ≤ k + 1 := by omega
    have h2 : (k + 1).toNat = k.toNat + 1 := by omega
    simp [hk, h1, h2, pocketRay]
  · by_cases hk1 : k + 1 = 0
    · have : k = -1 := by omega
      subst this
      simp [pocketRay]
    · have h1 : ¬ 0 ≤ k + 1 := by omega
      have h2 : (k + 1).natAbs = (-k - 1).toNat := by omega
      simp [hk, h1, h2]

theorem pocketLine_eq_pocketLineOfRays_of_ne (D : VarData) (G : ContourField) (ξ : CrossState D)
    (m : ℤ) (hne : rightRay D G ξ m 1 ≠ leftRay D G ξ m 0) :
    pocketLine D G ξ m =
      fun k => pocketLineOfRays (rightRay D G ξ m) (leftRay D G ξ m) (k + 1) := by
  funext k
  rw [pocketLineOfRays_comp_succ_of_ne hne k]
  by_cases hk : 0 ≤ k
  · rw [pocketLine_nonneg D G ξ m hk, ite_eq_left hk]
  · rw [pocketLine_neg D G ξ m (not_le.1 hk), ite_eq_right hk]

theorem rightRay_one_ne_leftRay_zero_of_disjoint (D : VarData) (G : ContourField)
    (ξ : CrossState D) (m : ℤ)
    (hd : Disjoint (Set.range (rightRay D G ξ m)) (Set.range (leftRay D G ξ m))) :
    rightRay D G ξ m 1 ≠ leftRay D G ξ m 0 :=
  fun h => Set.disjoint_left.1 hd ⟨1, rfl⟩ ⟨0, h.symm⟩

theorem mem_pocketVertices_iff_of_ne (D : VarData) (G : ContourField) (ξ : CrossState D) (m : ℤ)
    (hne : rightRay D G ξ m 1 ≠ leftRay D G ξ m 0) (z : Vertex) :
    z ∈ pocketVertices D G ξ m ↔
      Planar.IsRightOf (pocketLineOfRays (rightRay D G ξ m) (leftRay D G ξ m)) z := by
  unfold pocketVertices
  rw [mem_ofPred_eq, pocketLine_eq_pocketLineOfRays_of_ne D G ξ m hne]
  exact isRightOf_comp_add_iff _ 1 z

theorem mem_outerVertices_iff_of_ne (D : VarData) (G : ContourField) (ξ : CrossState D) (m : ℤ)
    (hne : rightRay D G ξ m 1 ≠ leftRay D G ξ m 0) (z : Vertex) :
    z ∈ outerVertices D G ξ m ↔
      Planar.IsLeftOf (pocketLineOfRays (rightRay D G ξ m) (leftRay D G ξ m)) z := by
  unfold outerVertices
  rw [mem_ofPred_eq, pocketLine_eq_pocketLineOfRays_of_ne D G ξ m hne]
  exact isLeftOf_comp_add_iff _ 1 z

end AhlbergHoffman.A2.PartE
