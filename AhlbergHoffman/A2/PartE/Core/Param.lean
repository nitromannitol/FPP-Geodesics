/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation

/-!
# The variation parametrization of a nonempty corner gap

Definitions for the parametrization lemma.

The lemma fixes a component `J = (a, b)` of `𝒮 \ D` with `𝒪_J ≠ ∅`, a countable covariant family
`𝒯(ω)` of rays (`G_a(y)`, `G_b(y)` and extremal rays of `𝒪_J`), the variation parameter `V : 𝒯 → [0, 𝔏(ω)]`, the
closed parameter set `K(ω) = cl V(𝒯)`, the cocycles `b_t` (`0 ≤ t ≤ 𝔏`), the good times `𝒟(ω)`, the profiles
`a_t(x) = ∂_t b_t(0, x)`, the speeds `m_z`, the reparametrizations `r_z` and the nearest parameters `t^±`.

The family `𝒯(ω)` is not taken to be the concrete family of cylinder extremes. It is an existentially chosen countable
family with the properties the argument uses: the data `VarData` (`L = 𝔏`, `b`, the parameters `τ ω n = V(σ ω n)` of
the rays `σ ω n` of `𝒯(ω) ∩ 𝒪_J`; the rays `G_a(y)`, `G_b(y)` of `𝒯(ω)` have parameters `0` and `𝔏(ω)`) and the
specification `IsVarParam` (the interface `PartB.CornerFlux.MeasurablePathFamily`, almost surely
`PartB.CornerFlux.VariationPath`, and the covariance of the family as a set). Each clause of the lemma is proved
for data satisfying `IsVarParam`, and such data exist.

* `VarData` — the data `(𝔏, b, τ, σ)`;
* `VarData.nodes D ω` — `K(ω) = cl V(𝒯(ω)) = cl ({0, 𝔏(ω)} ∪ {τ ω n})`;
* `VarData.goodTimes D ω` — `𝒟(ω)`: `t ∈ (0, 𝔏(ω))`, every `b_·(e)` differentiable at `t`,
  `∑_e c_e |∂_t b_t(e)| = 1`, and `r_z'(t) = m_z(t)` for all `z`; `a_t(x)` is `PartB.CornerFlux.Profile D.b ω t x`,
  `m_z(t)` is `PartB.CornerFlux.mShift D.b ω z t`, `r_z(t)` is `PartB.CornerFlux.rParam D.L D.b ω z t`;
* `VarData.tLower`, `VarData.tUpper` — `t^-(ω) = max (K(ω) ∩ [0, t])`, `t^+(ω) = min (K(ω) ∩ [t, 𝔏(ω)])`,
  on their domain `t ∈ [0, 𝔏(ω)]` (a proof argument);
* `gapRays Ga Gb ω x` — the rays `𝒪_J(x)` of the end interval at the root `x`;
* `IsVarParam P Ga Gb D` — the specification of the data.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux

/-- The data of a variation parametrization (the existential form of the variation-parametrization lemma): the length `𝔏 = L`, the cocycles
`b ω t` (`b_t^ω`, `0 ≤ t ≤ 𝔏(ω)`), and the interior rays `σ ω n` of the countable family `𝒯(ω)` with their
parameters `τ ω n = V(σ ω n)`. -/
structure VarData where
  /-- The length `𝔏(ω)`. -/
  L : Config → ℝ
  /-- The cocycles `b_t^ω`. -/
  b : Config → ℝ → Cocycle
  /-- The parameters `V(g)` of the interior rays of `𝒯(ω)`. -/
  τ : Config → ℕ → ℝ
  /-- The interior rays of `𝒯(ω)`. -/
  σ : Config → ℕ → Ray

namespace VarData

variable (D : VarData)

/-- The closed parameter set `K(ω) = cl V(𝒯(ω))`: the closure of the parameters of the interior
rays together with `V(G_a(y)) = 0` and `V(G_b(y)) = 𝔏(ω)`. -/
def nodes (ω : Config) : Set ℝ :=
  closure (insert 0 (insert (D.L ω) (range (D.τ ω))))

/-- The good times `𝒟(ω) ⊆ (0, 𝔏(ω))`: every edge coordinate `t ↦ b_t(e)` is differentiable at
`t`, `∑_e c_e |∂_t b_t(e)| = 1`, and `r_z'(t) = m_z(t)` for every `z ∈ ℤ²`. -/
def goodTimes (ω : Config) : Set ℝ :=
  {t | t ∈ Ioo 0 (D.L ω) ∧
    (∀ e : EdgeIndex, DifferentiableAt ℝ (fun r => edgeValue (D.b ω r) e) t) ∧
    ∑' e : EdgeIndex, edgeCoeff e * |deriv (fun r => edgeValue (D.b ω r) e) t| = 1 ∧
    ∀ z : Vertex, HasDerivAt (fun r => rParam D.L D.b ω z r) (mShift D.b ω z t) t}

/-- The nearest lower parameter `t^-(ω) = max (K(ω) ∩ [0, t])`, for `t ∈ [0, 𝔏(ω)]`. -/
noncomputable def tLower (ω : Config) (t : ℝ) (_ : t ∈ Icc 0 (D.L ω)) : ℝ :=
  sSup (D.nodes ω ∩ Icc 0 t)

/-- The nearest upper parameter `t^+(ω) = min (K(ω) ∩ [t, 𝔏(ω)])`, for `t ∈ [0, 𝔏(ω)]`. -/
noncomputable def tUpper (ω : Config) (t : ℝ) (_ : t ∈ Icc 0 (D.L ω)) : ℝ :=
  sInf (D.nodes ω ∩ Icc t (D.L ω))

end VarData

/-- The rays `𝒪_J(x)` of the end interval of `J = (a, b)` at the root `x`: the rays from `x`
whose end lies strictly counterclockwise between the ends of `G_a(x)` and `G_b(x)`. -/
def gapRays (Ga Gb : Config → Vertex → Ray) (ω : Config) (x : Vertex) : Set Ray :=
  {g | Interior Ga Gb ω x g}

/-- The specification of variation-parametrization data (existential form of the parametrization lemma):
* the measurable and translation covariant interface of the family (`MeasurablePathFamily`: `𝔏`, `b`, the
  parameters, the rays, `b_0 = B_a`, `b_𝔏 = B_b` and the derivatives measurable; `b` and `r_z` covariant);
* almost surely, `VariationPath` (`𝔏 > 0`; parameters in `[0, 𝔏]` with `0` and `𝔏` in their
  closure; `b_t` additive and dominated; `b_0 = B_a`, `b_𝔏 = B_b` Busemann functions of `G_a(0)`, `G_b(0)`; each
  interior ray `σ n` lies in `𝒪_J` at its root with `τ n ∈ (0, 𝔏)` and `b_{τ n} = B_{σ n}`; `τ i < τ j` implies
  `end(σ i) ≺ end(σ j)`; coordinate variation `≤ 4 T`; `c_e⁻¹`-Lipschitz edges; the variation identity; affine
  on the gaps of the parameter set);
* the family of interior rays is covariant as a set: `𝒯(θ_z ω) = 𝒯(ω) - z`. -/
structure IsVarParam (P : Measure Config) (Ga Gb : Config → Vertex → Ray) (D : VarData) : Prop where
  family : MeasurablePathFamily P D.L D.b D.τ D.σ (fun ω => D.b ω 0) (fun ω => D.b ω (D.L ω))
  path : ∀ᵐ ω ∂P, VariationPath ω Ga Gb (D.L ω) (D.b ω) (D.τ ω) (D.σ ω) (D.b ω 0) (D.b ω (D.L ω))
  covariant_rays : ∀ (z : Vertex) (ω : Config),
    range (fun n k => D.σ (latticeShift z ω) n k + z) = range (D.σ ω)

/-! ### Basic API -/

namespace VarData

variable (D : VarData)

theorem isClosed_nodes (ω : Config) : IsClosed (D.nodes ω) :=
  isClosed_closure

theorem zero_mem_nodes (ω : Config) : (0 : ℝ) ∈ D.nodes ω :=
  subset_closure (mem_insert _ _)

theorem L_mem_nodes (ω : Config) : D.L ω ∈ D.nodes ω :=
  subset_closure (mem_insert_of_mem _ (mem_insert _ _))

theorem τ_mem_nodes (ω : Config) (n : ℕ) : D.τ ω n ∈ D.nodes ω :=
  subset_closure (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_range_self n)))

theorem goodTimes_subset (ω : Config) : D.goodTimes ω ⊆ Ioo 0 (D.L ω) :=
  fun _ ht => ht.1

theorem isCompact_nodes_inter_Icc (ω : Config) (s t : ℝ) : IsCompact (D.nodes ω ∩ Icc s t) :=
  isCompact_Icc.inter_left (D.isClosed_nodes ω)

/-- `t^-(ω)` is the maximum of `K(ω) ∩ [0, t]`. -/
theorem tLower_mem (ω : Config) {t : ℝ} (ht : t ∈ Icc 0 (D.L ω)) :
    D.tLower ω t ht ∈ D.nodes ω ∩ Icc 0 t :=
  (D.isCompact_nodes_inter_Icc ω 0 t).sSup_mem ⟨0, D.zero_mem_nodes ω, le_rfl, ht.1⟩

theorem le_tLower (ω : Config) {t : ℝ} (ht : t ∈ Icc 0 (D.L ω)) {s : ℝ}
    (hs : s ∈ D.nodes ω ∩ Icc 0 t) : s ≤ D.tLower ω t ht :=
  le_csSup (D.isCompact_nodes_inter_Icc ω 0 t).bddAbove hs

/-- `t^+(ω)` is the minimum of `K(ω) ∩ [t, 𝔏(ω)]`. -/
theorem tUpper_mem (ω : Config) {t : ℝ} (ht : t ∈ Icc 0 (D.L ω)) :
    D.tUpper ω t ht ∈ D.nodes ω ∩ Icc t (D.L ω) :=
  (D.isCompact_nodes_inter_Icc ω t (D.L ω)).sInf_mem ⟨D.L ω, D.L_mem_nodes ω, ht.2, le_rfl⟩

theorem tUpper_le (ω : Config) {t : ℝ} (ht : t ∈ Icc 0 (D.L ω)) {s : ℝ}
    (hs : s ∈ D.nodes ω ∩ Icc t (D.L ω)) : D.tUpper ω t ht ≤ s :=
  csInf_le (D.isCompact_nodes_inter_Icc ω t (D.L ω)).bddBelow hs

theorem tLower_le_self (ω : Config) {t : ℝ} (ht : t ∈ Icc 0 (D.L ω)) : D.tLower ω t ht ≤ t :=
  (D.tLower_mem ω ht).2.2

theorem self_le_tUpper (ω : Config) {t : ℝ} (ht : t ∈ Icc 0 (D.L ω)) : t ≤ D.tUpper ω t ht :=
  (D.tUpper_mem ω ht).2.1

end VarData

theorem mem_gapRays {Ga Gb : Config → Vertex → Ray} {ω : Config} {x : Vertex} {g : Ray} :
    g ∈ gapRays Ga Gb ω x ↔ g ∈ rays ω x ∧ EndsCCW (Ga ω x) g (Gb ω x) :=
  Iff.rfl

end AhlbergHoffman.A2.PartE
