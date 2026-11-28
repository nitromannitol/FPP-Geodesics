/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core.Param
public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Maps
public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Measure
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import Mathlib.Probability.ConditionalProbability

/-!
# The contour crossing system (cell form)

Definitions for the crossing system of the contour construction.

The crossing system could step through the triangles of the triangulation `𝒯_tri` (six oriented edges of `𝒯_tri`
at `0`). Here it uses the cell step of the corner-flux construction (`PartB.CornerFlux`): the profile `a_t` is
interpolated affinely on the same triangulation (northeast diagonals), a crossing
state is a directed crossing of a regular level `s` through a lattice edge of the reference square `[0, 1]²`, and the
curve-following map moves to the next crossed lattice edge (it skips the diagonal crossings). The level curve `Γ`
and the sequence of crossed lattice edges are the same as for the triangle form.

A state `ξ : PartB.CornerFlux.CrossingState L b` is `(ω, t, s, q, i)`: `0 < t < 𝔏(ω)`, `s ∉ a_t(ℤ²)`, and the edge
`i` of the square `q` (from `corner q i` to `corner q (i + 1)`) has `a_t(corner q i) > s > a_t(corner q (i + 1))`.
In the notation `e⃗ = (x⁻, x⁺)` we have `x⁻ = corner q i`, `x⁺ = corner q (i + 1)`. The orientation
of `{a_t^aff = s}` has `{a_t^aff > s}` on the left, so the step `S` is the corner-flux
*predecessor* (`crossingPredecessor`, whose direction has the higher phase on the left), and `S⁻¹` is the
successor.

* `crossSet D Ω` — `Σ_cross`: reference states (`q = 0`) with `ω ∈ Ω` and `t ∈ 𝒟(ω)`; `Ω` is the event
  `Ω_**` (a parameter; its specification is `IsContourEvent` in `PartE.Core.Contour`);
* `crossMeasure P D Ω` — `dM = P(dω) 1{0 < t < 𝔏(ω)} dt 1{a_t(x⁺) < s < a_t(x⁻)} ds` on `Σ_cross`, i.e.
  the corner-flux current restricted to `Σ_cross`;
* `crossStep D` — `S`: the predecessor moved back to the reference square by the marked shift
  `Φ_{z₁}(ω, t, s) = (θ_{z₁} ω, r_{z₁}(t), (s - a_t(z₁)) / m_{z₁}(t))` (`translatedPredecessor`); `crossBack D` — its
  inverse on `Σ_cross` (`translatedSuccessor`);
* `crossAt D ξ n` — the `n`-th crossing (`n ∈ ℤ`) of the level curve through `ξ` in the fixed environment `ξ.ω`;
  `zPos D ξ n = z_n(χ)`, `xMinus D ξ n = x̃_n^-(χ)`, `xPlus D ξ n = x̃_n^+(χ)`;
* `HasCrossVelocity D ξ v` — `x̃_n^-(χ)/n → v` as `n → ±∞`; `plusSet D Ω u` — `Σ_cross^+ = {v · u_J > 0}`;
  `plusMeasure P D Ω u` — `P_+ = M(· | Σ_cross^+)`;
* `IsGapDirection μ a b u` — `u = u_J = p_J / |p_J|` for a corner `p_J` with `J ⊆ I_{p_J}`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour

/-- The crossing states of the data `D` (cell form). -/
abbrev CrossState (D : VarData) : Type := CrossingState D.L D.b

/-- `Σ_cross` (cell form): the reference states (`q = 0`) with `ω ∈ Ω` (`Ω = Ω_**`) and
`t ∈ 𝒟(ω)`; the remaining conditions (`s ∉ a_t(ℤ²)`, `a_t(x⁻) > s > a_t(x⁺)`) are fields of the state. -/
def crossSet (D : VarData) (Ω : Set Config) : Set (CrossState D) :=
  {ξ | ξ.q = 0 ∧ ξ.ω ∈ Ω ∧ ξ.t ∈ D.goodTimes ξ.ω}

/-- The measure `M` on `Σ_cross`: `P(dω) 1{0 < t < 𝔏(ω)} dt 1{a_t(x⁺) < s < a_t(x⁻)} ds` on each
edge type, i.e. the corner-flux current (`currentMeasure`) restricted to `Σ_cross`. -/
noncomputable def crossMeasure (P : Measure Config) (D : VarData) (Ω : Set Config) :
    Measure (CrossState D) :=
  (currentMeasure P D.L D.b).restrict (crossSet D Ω)

/-- The curve-following map `S` (cell form): the next crossing along the orientation with
`{a_t^aff > s}` on the left, moved back to the reference square by the marked shift. -/
noncomputable def crossStep (D : VarData) : CrossState D → CrossState D :=
  translatedPredecessor D.L D.b

/-- The inverse `S⁻¹` of the curve-following map on `Σ_cross` (cell form D1). -/
noncomputable def crossBack (D : VarData) : CrossState D → CrossState D :=
  translatedSuccessor D.L D.b

/-- The iterate `S^n` (`n ∈ ℤ`): `S^[n]` for `n ≥ 0` and `(S⁻¹)^[-n]` for `n < 0`. -/
noncomputable def crossIter (D : VarData) (n : ℤ) (ξ : CrossState D) : CrossState D :=
  if 0 ≤ n then (crossStep D)^[n.toNat] ξ else (crossBack D)^[(-n).toNat] ξ

/-- The step to the next crossing in the fixed environment, as a permutation of the states (the printed
direction: the corner-flux predecessor, with inverse the successor). -/
noncomputable def crossingPerm (D : VarData) : Equiv.Perm (CrossState D) where
  toFun := crossingPredecessor D.L D.b
  invFun := crossingSuccessor D.L D.b
  left_inv := crossingSuccessor_crossingPredecessor
  right_inv := crossingPredecessor_crossingSuccessor

/-- The `n`-th crossing (`n ∈ ℤ`) of the level curve `Γ` through `ξ`, in the fixed environment `ξ.ω` at the fixed
time and level (the crossed edges `ẽ_n(χ)` along the `S`-orbit). -/
noncomputable def crossAt (D : VarData) (ξ : CrossState D) (n : ℤ) : CrossState D :=
  (crossingPerm D ^ n) ξ

/-- `z_n(χ)`: the offset of the square of the `n`-th crossing from that of `χ`. -/
noncomputable def zPos (D : VarData) (ξ : CrossState D) (n : ℤ) : Vertex :=
  (crossAt D ξ n).q - ξ.q

/-- `x̃_n^-(χ)`: the higher endpoint of the `n`-th crossed edge `ẽ_n(χ)`. -/
noncomputable def xMinus (D : VarData) (ξ : CrossState D) (n : ℤ) : Vertex :=
  corner (crossAt D ξ n).q (crossAt D ξ n).i

/-- `x̃_n^+(χ)`: the lower endpoint of the `n`-th crossed edge `ẽ_n(χ)`. -/
noncomputable def xPlus (D : VarData) (ξ : CrossState D) (n : ℤ) : Vertex :=
  corner (crossAt D ξ n).q ((crossAt D ξ n).i + 1)

/-- `x̃_n^-(χ)/n → v` as `n → ±∞`: the velocity `v(χ)` of the crossing sequence. -/
def HasCrossVelocity (D : VarData) (ξ : CrossState D) (v : Plane) : Prop :=
  Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ n)) atTop (𝓝 v) ∧
    Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (xMinus D ξ (-(n : ℤ)))) atTop (𝓝 (-v))

/-- `Σ_cross^+ = {v · u_J > 0}`: the states of `Σ_cross` whose crossing sequence has a velocity
`v` with `v · u > 0`. -/
def plusSet (D : VarData) (Ω : Set Config) (u : Plane) : Set (CrossState D) :=
  {ξ | ξ ∈ crossSet D Ω ∧ ∃ v : Plane, HasCrossVelocity D ξ v ∧ 0 < inner ℝ v u}

/-- `P_+ = M(· | Σ_cross^+)`. -/
noncomputable def plusMeasure (P : Measure Config) (D : VarData) (Ω : Set Config) (u : Plane) :
    Measure (CrossState D) :=
  (crossMeasure P D Ω)[|plusSet D Ω u]

/-- `u = u_J = p_J / |p_J|`: `p_J ∈ ∂B` is a point of the unit sphere of the shape norm `μ` at
which every supporting functional strictly counterclockwise between `a` and `b` is exposed (`J ⊆ I_{p_J}`). -/
def IsGapDirection (μ : PlaneNorm) (a b : Plane →L[ℝ] ℝ) (u : Plane) : Prop :=
  ∃ p : Plane, μ.1 p = 1 ∧
    (∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r p = 1) ∧ u = ‖p‖⁻¹ • p

/-! ### Basic API -/

section API

variable {D : VarData}

theorem crossingPerm_apply (ξ : CrossState D) :
    crossingPerm D ξ = crossingPredecessor D.L D.b ξ := rfl

theorem crossingPerm_symm_apply (ξ : CrossState D) :
    (crossingPerm D).symm ξ = crossingSuccessor D.L D.b ξ := rfl

@[simp] theorem crossAt_zero (ξ : CrossState D) : crossAt D ξ 0 = ξ := by
  simp [crossAt]

theorem crossAt_add (ξ : CrossState D) (m n : ℤ) :
    crossAt D ξ (m + n) = crossAt D (crossAt D ξ n) m := by
  simp only [crossAt, zpow_add, Equiv.Perm.mul_apply]

@[simp] theorem crossAt_one (ξ : CrossState D) :
    crossAt D ξ 1 = crossingPredecessor D.L D.b ξ := by
  simp [crossAt, crossingPerm_apply]

@[simp] theorem crossAt_neg_one (ξ : CrossState D) :
    crossAt D ξ (-1) = crossingSuccessor D.L D.b ξ := by
  simp [crossAt, crossingPerm_symm_apply]

/-- The crossings keep the environment, the time and the level. -/
theorem crossAt_ω (ξ : CrossState D) (n : ℤ) : (crossAt D ξ n).ω = ξ.ω := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, crossAt_add, crossAt_one]
    exact ih
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm, crossAt_add, crossAt_neg_one]
    exact ih

theorem crossAt_t (ξ : CrossState D) (n : ℤ) : (crossAt D ξ n).t = ξ.t := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, crossAt_add, crossAt_one]
    exact ih
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm, crossAt_add, crossAt_neg_one]
    exact ih

theorem crossAt_s (ξ : CrossState D) (n : ℤ) : (crossAt D ξ n).s = ξ.s := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, crossAt_add, crossAt_one]
    exact ih
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm, crossAt_add, crossAt_neg_one]
    exact ih

@[simp] theorem zPos_zero (ξ : CrossState D) : zPos D ξ 0 = 0 := by
  simp [zPos]

/-- The printed higher endpoint is above the level and the lower endpoint below it. -/
theorem profile_xPlus_lt_lt_xMinus (ξ : CrossState D) (n : ℤ) :
    Profile D.b ξ.ω ξ.t (xPlus D ξ n) < ξ.s ∧ ξ.s < Profile D.b ξ.ω ξ.t (xMinus D ξ n) := by
  have h := (crossAt D ξ n).outgoing
  rw [crossAt_ω, crossAt_t, crossAt_s] at h
  exact ⟨h.2, h.1⟩

theorem crossIter_zero (ξ : CrossState D) : crossIter D 0 ξ = ξ := by
  simp [crossIter]

theorem crossIter_of_nonneg {n : ℤ} (hn : 0 ≤ n) (ξ : CrossState D) :
    crossIter D n ξ = (crossStep D)^[n.toNat] ξ := by
  simp [crossIter, hn]

theorem crossIter_of_neg {n : ℤ} (hn : n < 0) (ξ : CrossState D) :
    crossIter D n ξ = (crossBack D)^[(-n).toNat] ξ := by
  simp [crossIter, not_le.2 hn]

theorem plusSet_subset_crossSet (Ω : Set Config) (u : Plane) : plusSet D Ω u ⊆ crossSet D Ω :=
  fun _ h => h.1

end API

end AhlbergHoffman.A2.PartE
