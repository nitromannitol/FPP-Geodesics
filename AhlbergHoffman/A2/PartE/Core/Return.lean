/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core.Contour
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Prod.Lex

/-!
# Cross-sections, first returns, the step cocycle and the defect

Definitions for the lemma on induced recurrence and for the last step of the contour bigeodesic theorem.

Generic objects of a map `T : X → X` with inverse `R` (on the sets where they are used):
* `recurrentPart T R A` — the two-sided Poincaré-recurrent part of `A`: the points of `A` that
  return to `A` infinitely often under `T` and under `R = T⁻¹`;
* `returnTime T U x` — `r_U(x) = min {k ≥ 1 : T^k x ∈ U}`; `inducedMap T U` — `T_U(x) =
  T^{r_U(x)} x`; `backReturnTime R U`, `inducedBack R U` — the same for `R`, i.e. `T_U⁻¹`;
* `returnIndex T R U x m` — the two-sided return times `n_0 = 0`, `n_m = ∑_{i<m} r_U(T_U^i x)`,
  `n_{-m} = -∑_{i=1}^{m} r_U(T_U^{-i} x)`.
These agree with the usual formulas wherever the minimum exists (`returnTime_spec`, `returnTime_le`); they are
used only there (on the recurrent cross-section). Where no return exists the minimum is `sInf ∅ = 0`.

Objects of the last step of the theorem (`χ ∈ Σ_σ`, `S = crossStep`, `S⁻¹ = crossBack`):
* `vertexKey`, `firstVertex A` — the first vertex of a nonempty set `A ⊆ ℤ²` in the enumeration of `ℤ²` by
  nondecreasing `‖y‖₁`, ties broken lexicographically by `(y₁, y₂)`; `y0` — `y_0(χ)`, the first vertex of
  `V(L_*(χ)) = Λ_*^σ(χ)`; `wPos` — `w_n(χ) = z_n(χ) + y_0(S^n χ)`;
* `baseSet R₀` — `{χ ∈ Σ_σ : ‖y_0(χ)‖₁ ≤ R₀}`, `crossSection R₀` — its two-sided recurrent part `U`;
* `stepDist d x y` — the signed step distance along the trajectories of an arrow field (the unique `k`
  with `succ^k(x) = y`); `stepCocycle` — `K_U^{(m)}(χ) = dist(w_0(χ), w_{n_m(χ)}(χ))`;
* `recordSet` — `Ũ = {χ ∈ U : K_U^{(m)}(χ) ≥ 1 for all m ≥ 1}`; `recordIndex` — `m_Ũ(χ)`, the number of
  `S_U`-steps to the next visit of `Ũ`; `recordStep` — `K_Ũ(χ) = K_U^{(m_Ũ(χ))}(χ)`;
* `lineVertex` — `ℓ_k(χ) = succ_χ^k(w_0(χ))`, `k ≥ 0`; `edgeDefect` — `Δ_a(x, y; ω) = ω_{x,y} - B_a(x, y)`
  on a lattice edge (`B_a = b_0`); `recordDefect` — `D_Ũ(χ) = ∑_{k < K_Ũ(χ)} Δ_a(ℓ_k, ℓ_{k+1}; ω)`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

section Generic

variable {X : Type*}

/-- The two-sided Poincaré-recurrent part of `A`: the points of `A` that return to `A` for
infinitely many positive times under `T` and under `R` (`R = T⁻¹`). -/
def recurrentPart (T R : X → X) (A : Set X) : Set X :=
  {x | x ∈ A ∧ (∃ᶠ n in atTop, T^[n] x ∈ A) ∧ (∃ᶠ n in atTop, R^[n] x ∈ A)}

/-- The first return time `r_U(x) = min {k ≥ 1 : T^k x ∈ U}`. -/
noncomputable def returnTime (T : X → X) (U : Set X) (x : X) : ℕ :=
  sInf {k | 1 ≤ k ∧ T^[k] x ∈ U}

/-- The first-return map `T_U(x) = T^{r_U(x)} x`. -/
noncomputable def inducedMap (T : X → X) (U : Set X) (x : X) : X :=
  T^[returnTime T U x] x

/-- The first backward return time `min {k ≥ 1 : R^k x ∈ U}` (`R = T⁻¹`). -/
noncomputable def backReturnTime (R : X → X) (U : Set X) (x : X) : ℕ :=
  sInf {k | 1 ≤ k ∧ R^[k] x ∈ U}

/-- The inverse first-return map `T_U⁻¹(x) = R^{min {k ≥ 1 : R^k x ∈ U}} x` (`R = T⁻¹`). -/
noncomputable def inducedBack (R : X → X) (U : Set X) (x : X) : X :=
  R^[backReturnTime R U x] x

/-- The two-sided return times `n_m(x)`: `n_0 = 0`, `n_m = ∑_{i=0}^{m-1} r_U(T_U^i x)` and
`n_{-m} = -∑_{i=1}^{m} r_U(T_U^{-i} x)` for `m ≥ 1`. -/
noncomputable def returnIndex (T R : X → X) (U : Set X) (x : X) : ℤ → ℤ
  | Int.ofNat m => ∑ i ∈ Finset.range m, (returnTime T U ((inducedMap T U)^[i] x) : ℤ)
  | Int.negSucc m => -∑ i ∈ Finset.range (m + 1), (returnTime T U ((inducedBack R U)^[i + 1] x) : ℤ)

end Generic

/-- The enumeration key of `ℤ²`: nondecreasing `‖y‖₁`, ties broken lexicographically by
`(y₁, y₂)`. -/
def vertexKey (y : Vertex) : ℕ ×ₗ ℤ ×ₗ ℤ :=
  toLex ((y.1.natAbs + y.2.natAbs), toLex (y.1, y.2))

open Classical in
/-- The first vertex of a nonempty set `A ⊆ ℤ²` in the enumeration by `vertexKey`: the unique
`y ∈ A` with `vertexKey y ≤ vertexKey y'` for all `y' ∈ A` (`firstVertex_spec`); `0` for the empty set, where
it is not used. -/
noncomputable def firstVertex (A : Set Vertex) : Vertex :=
  if h : ∃ y ∈ A, ∀ y' ∈ A, vertexKey y ≤ vertexKey y' then h.choose else 0

/-- The signed step distance along the trajectories of the arrow field with displacements `d`:
the least `k ≥ 0` with `d`-trajectory step `k` from `x` equal to `y`, else minus the least `k` with step `k` from
`y` equal to `x`; on a doubly infinite simple trajectory this is the unique `k ∈ ℤ` with `succ^k(x) = y`. Off the
common trajectories (where it is not used) it is `0`. -/
noncomputable def stepDist (d : Vertex → Vertex) (x y : Vertex) : ℤ :=
  open Classical in
  if h : ∃ k, arrowPath d x k = y then (Nat.find h : ℤ)
  else if h' : ∃ k, arrowPath d y k = x then -(Nat.find h' : ℤ) else 0

section Step4

variable (D : VarData) (G : ContourField) (Gm Ga Gb : Config → Vertex → Ray) (Ω : Set Config) (u : Plane)
  (σ : Bool)

/-- `y_0(χ)`: the first vertex of `ℤ²` in `V(L_*^σ(χ)) = Λ_*^σ(χ)`. -/
noncomputable def y0 (ξ : CrossState D) : Vertex :=
  firstVertex (hitSet D G ξ σ)

/-- `w_n(χ) = z_n(χ) + y_0(S^n χ)`. -/
noncomputable def wPos (ξ : CrossState D) (n : ℤ) : Vertex :=
  zPos D ξ n + y0 D G σ (crossIter D n ξ)

/-- `{χ ∈ Σ_σ : ‖y_0(χ)‖₁ ≤ R₀}`. -/
def baseSet (R₀ : ℕ) : Set (CrossState D) :=
  {ξ | ξ ∈ sigmaSet D G Gm Ga Gb Ω u σ ∧ (y0 D G σ ξ).1.natAbs + (y0 D G σ ξ).2.natAbs ≤ R₀}

/-- The cross-section `U`: the two-sided Poincaré-recurrent part of `baseSet R₀` under `S`. -/
def crossSection (R₀ : ℕ) : Set (CrossState D) :=
  recurrentPart (crossStep D) (crossBack D) (baseSet D G Gm Ga Gb Ω u σ R₀)

/-- The arrow displacements of `𝒢_{u_σ(ω)}(ω)` at the state `χ` (the successor along `L_*^σ(χ)`). -/
noncomputable def lineField (ξ : CrossState D) : Vertex → Vertex :=
  fun v => unitStep (G ξ.ω (sideTime D ξ σ) v)

/-- The step cocycle `K_U^{(m)}(χ) = dist^{signed}_{L_*(χ)}(w_0(χ), w_{n_m(χ)}(χ))`. -/
noncomputable def stepCocycle (R₀ : ℕ) (ξ : CrossState D) (m : ℤ) : ℤ :=
  stepDist (lineField D G σ ξ) (wPos D G σ ξ 0)
    (wPos D G σ ξ (returnIndex (crossStep D) (crossBack D) (crossSection D G Gm Ga Gb Ω u σ R₀) ξ m))

/-- The record-return set `Ũ = {χ ∈ U : K_U^{(m)}(χ) ≥ 1 for all m ≥ 1}`. -/
def recordSet (R₀ : ℕ) : Set (CrossState D) :=
  {ξ | ξ ∈ crossSection D G Gm Ga Gb Ω u σ R₀ ∧
    ∀ m : ℕ, 1 ≤ m → 1 ≤ stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ m}

/-- `m_Ũ(χ)`: the least `m ≥ 1` with `S_U^m χ ∈ Ũ`, so that `S_Ũ χ = S_U^{m_Ũ(χ)} χ`. -/
noncomputable def recordIndex (R₀ : ℕ) (ξ : CrossState D) : ℕ :=
  returnTime (inducedMap (crossStep D) (crossSection D G Gm Ga Gb Ω u σ R₀))
    (recordSet D G Gm Ga Gb Ω u σ R₀) ξ

/-- `K_Ũ(χ) = K_U^{(m_Ũ(χ))}(χ)`. -/
noncomputable def recordStep (R₀ : ℕ) (ξ : CrossState D) : ℤ :=
  stepCocycle D G Gm Ga Gb Ω u σ R₀ ξ (recordIndex D G Gm Ga Gb Ω u σ R₀ ξ)

/-- `ℓ_k(χ) = succ_χ^k(w_0(χ))` (`k ≥ 0`), the vertices of `L_*(χ)` from `ℓ_0 = w_0`. -/
noncomputable def lineVertex (ξ : CrossState D) (k : ℕ) : Vertex :=
  fieldRay G ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) k

/-- `Δ_a(x, y; ω) = ω_{x,y} - B_a^ω(x, y)` on a lattice edge `{x, y}`, with `B_a = b_0`. -/
noncomputable def edgeDefect (ω : Config) (x y : Vertex) (h : grid.Adj x y) : ℝ :=
  (ω ⟨s(x, y), h⟩ : ℝ) - D.b ω 0 x y

/-- The defect `D_Ũ(χ) = ∑_{k=0}^{K_Ũ(χ) - 1} Δ_a(ℓ_k(χ), ℓ_{k+1}(χ); ω)`. -/
noncomputable def recordDefect (R₀ : ℕ) (ξ : CrossState D) : ℝ :=
  ∑ k ∈ Finset.range (recordStep D G Gm Ga Gb Ω u σ R₀ ξ).toNat,
    edgeDefect D ξ.ω (lineVertex D G σ ξ k) (lineVertex D G σ ξ (k + 1))
      (fieldRay_adj G ξ.ω (sideTime D ξ σ) (wPos D G σ ξ 0) k)

end Step4

/-! ### Basic API -/

section API

variable {X : Type*} {T R : X → X} {U : Set X} {x : X}

/-- On its domain the first return time is the least return time. -/
theorem returnTime_spec (h : ∃ k, 1 ≤ k ∧ T^[k] x ∈ U) :
    1 ≤ returnTime T U x ∧ T^[returnTime T U x] x ∈ U :=
  Nat.sInf_mem h

theorem returnTime_le {k : ℕ} (hk : 1 ≤ k) (hU : T^[k] x ∈ U) : returnTime T U x ≤ k :=
  Nat.sInf_le ⟨hk, hU⟩

theorem inducedMap_mem (h : ∃ k, 1 ≤ k ∧ T^[k] x ∈ U) : inducedMap T U x ∈ U :=
  (returnTime_spec h).2

theorem recurrentPart_subset (A : Set X) : recurrentPart T R A ⊆ A :=
  fun _ h => h.1

@[simp] theorem returnIndex_zero : returnIndex T R U x 0 = 0 := by
  simp [returnIndex]

theorem vertexKey_injective : Function.Injective vertexKey := by
  intro y y' h
  simp only [vertexKey, toLex_inj, Prod.mk.injEq] at h
  exact Prod.ext h.2.1 h.2.2

/-- The first vertex of a set with a key-minimal element is its key-minimum. -/
theorem firstVertex_spec {A : Set Vertex} (h : ∃ y ∈ A, ∀ y' ∈ A, vertexKey y ≤ vertexKey y') :
    firstVertex A ∈ A ∧ ∀ y' ∈ A, vertexKey (firstVertex A) ≤ vertexKey y' := by
  unfold firstVertex
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- The key-minimum is unique. -/
theorem firstVertex_unique {A : Set Vertex} {y : Vertex} (hy : y ∈ A)
    (hmin : ∀ y' ∈ A, vertexKey y ≤ vertexKey y') : firstVertex A = y := by
  have h : ∃ y ∈ A, ∀ y' ∈ A, vertexKey y ≤ vertexKey y' := ⟨y, hy, hmin⟩
  obtain ⟨h1, h2⟩ := firstVertex_spec h
  exact vertexKey_injective (le_antisymm (h2 y hy) (hmin _ h1))

theorem stepDist_of_reach {d : Vertex → Vertex} {x y : Vertex} {k : ℕ} (hk : arrowPath d x k = y)
    (hinj : ∀ j, arrowPath d x j = y → j = k) : stepDist d x y = k := by
  classical
  have h : ∃ k, arrowPath d x k = y := ⟨k, hk⟩
  unfold stepDist
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact_mod_cast hinj _ (Nat.find_spec h)

end API

end AhlbergHoffman.A2.PartE
