/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core.Contour
public import AhlbergHoffman.A2.PartF.Core.Anchor

/-!
# The multi-slope variation parametrization

Definitions for the multi-slope variation parametrization. The one-sided
objects `G_{ρ±}`, `B_{ρ±}` are the data `O : OneSided` of `Slopes.lean`, the canonical families `G_r` are `C : Canon`,
the chart is `J : Chart`, and `𝒥_int^+(ω)` is `jumpSetIntPlus P μ J O Ms Xint ω` of `Anchor.lean`. The almost-sure
event `Ω₅` is not part of the definitions (the specifications below say `∀ᵐ ω ∂P, …`).

**Cell form.** The crossing system of the proof of the main theorem is formalized in the cell-step form of
`PartB.CornerFlux.Contour` and `PartE.Core.Cross`, not in the triangulated form `\vec E_tri^0`. This module defines the
data of the variation parametrization on which that crossing system runs (the level function
`a_{ρ,t} = Profile (b_ρ) ω t` and the graphs `𝒢_{ρ,u}`); `Crossing.lean` defines the crossing system. Nothing in this
module depends on the cell form.

The objects are marked by the slope `ρ`. Unlike the stationary case, the family `𝒯_ρ(ω)`, the variation function `V_ρ`,
the length `𝔏_ρ` and the parameter set `K_ρ` are given by explicit formulas and are defined
directly; only what is constructed by a limit or an extension is **data with a specification**
(the pattern of `PartE.VarData`/`IsVarParam`): the cocycles `b_{ρ,t}` and the real length `L = 𝔏_ρ` (`MarkedVarData`,
`IsMarkedVarParam`), and the arrow field of the graphs `𝒢_{ρ,u}` (`MarkedArrows`, `IsMarkedGraph`). The existence of
data satisfying each specification is proved separately (it contains the finiteness of `𝔏_ρ` and the
non-emptiness of the tight rays); every other clause of the variation-parametrization lemma is a statement about such data.

* `rayCocycle ω g h` — the Busemann cocycle `B_g(x, z) = lim_k [T(x, g_k) - T(z, g_k)]` of a geodesic ray `g`
  (`h : g ∈ rays ω (g 0)`, its domain; `isBusemann_rayCocycle`), via `PartE.rayBusemann` rooted at `g 0`;
* `endInterval C J O ω y ρ` — the end interval `𝓘_ρ(y; ω) = [G_{ρ+}(y), G_{ρ-}(y)]`;
* `varFamily C J O ω ρ` — `𝒯_ρ(ω)`;
* `edgeVariation`, `varValue`, `varLength`, `varValues`, `varNodes` — `Var_{𝒯_ρ ∩ [G_{ρ+}, g]} B_·(e)`, `V_ρ(g)`,
  `𝔏_ρ(ω) = V_ρ(G_{ρ-})` and `K_ρ(ω) = cl V_ρ(𝒯_ρ)`, with values in `[0, ∞]`; the weights
  `c_e` are `PartB.CornerFlux.edgeCoeff` (`c_e = 2^{-‖x‖₁}`, `e = (x, x + e_i)`), reused;
* `MarkedVarData`, `IsMarkedVarParam` — the data `(𝔏, b)` of the cocycles `b_{ρ,t}` and its specification;
* `MarkedVarData.goodTimes` — `𝒟_ρ(ω)`, with `a_{ρ,t} = PartB.CornerFlux.Profile`, `m_{ρ,z}` the
  `PartB.CornerFlux.mShift`, `r_{ρ,z}` the `PartB.CornerFlux.rParam` of the slice `b_ρ`;
* `tMinus`, `tPlus` — `t^-`, `t^+`, on their domain (a proof argument);
* `divergesAlong`, `MarkedVarData.divPlus`, `MarkedVarData.divMinus` — `D_±(ω, ρ)`;
* `MarkedArrows`, `markedRay`, `tightRaysFrom`, `IsFirstNeighbour`, `IsMarkedGraph` — the graphs `𝒢_{ρ,u}` and their
  trajectories `γ_{ρ,u}(x; ω)`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-! ### The Busemann cocycle of a ray, the end interval and the family `𝒯_ρ(ω)` (lines 685–688) -/

/-- The Busemann cocycle `B_g(x, z) = lim_k [T(x, g_k) - T(z, g_k)]` of a geodesic ray `g` rooted at `g 0`
(`B_g`), for all `x, z`: `B_g(x, z) = B_g(g 0, z) - B_g(g 0, x)`, each term being
`PartE.rayBusemann` (a supremum of a nondecreasing bounded sequence along the geodesic ray from `g 0`). The domain
`h : g ∈ rays ω (g 0)` is a proof argument; `isBusemann_rayCocycle` shows that this is the Busemann function. -/
noncomputable def rayCocycle (ω : Config) (g : Ray) (h : g ∈ rays ω (g 0)) : Cocycle :=
  fun x z => PartE.rayBusemann ω g (g 0) z h - PartE.rayBusemann ω g (g 0) x h

/-- **The end interval `𝓘_ρ(y; ω) = [G_{ρ+}(y), G_{ρ-}(y)]`**: the rays `g ∈ Tree_y(ω)` whose end
satisfies `end(G_{ρ+}(y)) ⪯ end(g) ⪯ end(G_{ρ-}(y))` in the cut order `⪯` (`cutLE` at the root `y`: the cut end
`Γ⋆ = end(G_{r⋆})` does not depend on the root, and the comparison only involves ends). (The same
symbol `𝓘_ρ(x)` also denotes `labelRays ω x ρ`, the rays labelled `ρ`, of which `G_{ρ±}(x)` are `min_⪯`, `max_⪯`;
the interval is the reading used here.) -/
def endInterval (C : Canon) (J : Chart) (O : OneSided) (ω : Config) (y : Vertex) (ρ : Slope) : Set Ray :=
  {g | g ∈ rays ω y ∧ cutLE C J ω y (O.Gp ρ ω y) g ∧ cutLE C J ω y g (O.Gm ρ ω y)}

/-- **The family `𝒯_ρ(ω)`**: the rays `G_{ρ+}(y)`, `G_{ρ-}(y)` (`y ∈ ℤ²`) together with every ray of
`𝓘_ρ(y; ω)` that is `min_⪯` or `max_⪯` (`IsCutMin`, `IsCutMax`) of a nonempty compact cylinder
`Cyl_y(P; ω) ∩ 𝓘_ρ(y; ω)` (`y ∈ ℤ²`, `P` a finite path from `y`, written by its vertices after the root, with
`P ≠ G_{r⋆}(y)[0, |P|]`). All elements are rays of the tree (`g ∈ rays ω (g 0)`): for the second kind this holds by
`Cyl_y(P; ω) ⊆ Tree_y(ω)`, for `G_{ρ±}(y)` it holds because the geodesic graphs are compatible; the clause is the domain of
the cocycle `B_g` (`rayCocycle`). That `𝒯_ρ(ω)` is countable and covariant (the variation-parametrization lemma) is proved separately. -/
def varFamily (C : Canon) (J : Chart) (O : OneSided) (ω : Config) (ρ : Slope) : Set Ray :=
  {g | g ∈ rays ω (g 0) ∧
    ((∃ y : Vertex, g = O.Gp ρ ω y ∨ g = O.Gm ρ ω y) ∨
      ∃ (y : Vertex) (P : List Vertex),
        P ≠ PartD.pathPrefix (C.G J.rStar ω y) P.length ∧
        IsCompact (PartD.cyl ω y P ∩ endInterval C J O ω y ρ) ∧
        (PartD.cyl ω y P ∩ endInterval C J O ω y ρ).Nonempty ∧
        (IsCutMin C J ω y (PartD.cyl ω y P ∩ endInterval C J O ω y ρ) g ∨
          IsCutMax C J ω y (PartD.cyl ω y P ∩ endInterval C J O ω y ρ) g))}

/-- **The variation `Var_{𝒯_ρ ∩ [G_{ρ+}, g]} B_·(e)`** of the edge coordinate `g' ↦ B_{g'}(e)` of the cocycles of
`𝒯_ρ(ω)` over the elements of `𝒯_ρ(ω)` between `G_{ρ+}` and `g`: the supremum over finite
chains `G_{ρ+}(0) ⪯ g_0 ⪯ ⋯ ⪯ g_N ⪯ g` of elements of `𝒯_ρ(ω)` of `∑ |B_{g_{i+1}}(e) - B_{g_i}(e)|` (the ends are
compared in the cut order `⪯` at the root `0`), in `[0, ∞]`; `e` is a positively oriented edge,
`edgeValue B e = B(x, x + e_i)`. -/
noncomputable def edgeVariation (C : Canon) (J : Chart) (O : OneSided) (ω : Config) (ρ : Slope) (g : Ray)
    (e : EdgeIndex) : ℝ≥0∞ :=
  ⨆ (N : ℕ) (f : Fin (N + 1) → Ray) (hf : ∀ i, f i ∈ varFamily C J O ω ρ)
    (_ : cutLE C J ω 0 (O.Gp ρ ω 0) (f 0) ∧ (∀ i : Fin N, cutLE C J ω 0 (f i.castSucc) (f i.succ)) ∧
      cutLE C J ω 0 (f (Fin.last N)) g),
    ∑ i : Fin N, ENNReal.ofReal
      |edgeValue (rayCocycle ω (f i.succ) (hf i.succ).1) e -
        edgeValue (rayCocycle ω (f i.castSucc) (hf i.castSucc).1) e|

/-- **The variation function `V_ρ(g) = ∑_e c_e Var_{𝒯_ρ ∩ [G_{ρ+}, g]} B_·(e)`**, with values in
`[0, ∞]` (that it is finite and `≤ 4 T`, the variation-parametrization lemma, is proved separately). It is meant for `g ∈ 𝒯_ρ(ω)`; the formula
makes sense for every ray `g`, and is defined so. The weights are `c_e = edgeCoeff e`. -/
noncomputable def varValue (C : Canon) (J : Chart) (O : OneSided) (ω : Config) (ρ : Slope) (g : Ray) : ℝ≥0∞ :=
  ∑' e : EdgeIndex, ENNReal.ofReal (edgeCoeff e) * edgeVariation C J O ω ρ g e

/-- **The length `𝔏_ρ(ω) = V_ρ(G_{ρ-})`**, with `G_{ρ-} = G_{ρ-}(0)`: `V_ρ(G_{ρ-}(y))` does not
depend on `y` (the variation-parametrization lemma, proved separately), and the root `0` is the one used for the cut order. -/
noncomputable def varLength (C : Canon) (J : Chart) (O : OneSided) (ω : Config) (ρ : Slope) : ℝ≥0∞ :=
  varValue C J O ω ρ (O.Gm ρ ω 0)

/-- The finite values `V_ρ(𝒯_ρ) ⊆ [0, ∞)` of the variation function on the family `𝒯_ρ(ω)`: the real numbers
`t ≥ 0` with `V_ρ(g) = t` for some `g ∈ 𝒯_ρ(ω)`. (A value `∞` would not be a parameter; that `V_ρ` is finite is part
of the variation-parametrization lemma.) -/
def varValues (C : Canon) (J : Chart) (O : OneSided) (ω : Config) (ρ : Slope) : Set ℝ :=
  {t | 0 ≤ t ∧ ∃ g ∈ varFamily C J O ω ρ, varValue C J O ω ρ g = ENNReal.ofReal t}

/-- **The parameter set `K_ρ(ω) = cl V_ρ(𝒯_ρ(ω))`**: the closure in `ℝ` of the values
`V_ρ(g)`, `g ∈ 𝒯_ρ(ω)`. That `K_ρ ⊆ [0, 𝔏_ρ]`, `0, 𝔏_ρ ∈ K_ρ` and `K_ρ ∩ (0, 𝔏_ρ) ≠ ∅` is part of the variation-parametrization lemma. -/
def varNodes (C : Canon) (J : Chart) (O : OneSided) (ω : Config) (ρ : Slope) : Set ℝ :=
  closure (varValues C J O ω ρ)

/-! ### The cocycles `b_{ρ,t}`: data and specification -/

/-- The data of the marked variation parametrization: the real length `L ω ρ = 𝔏_ρ(ω)` and the
cocycles `b ω ρ t = b_{ρ,t}^ω` (`0 ≤ t ≤ 𝔏_ρ(ω)`). Only the values for `ρ ∈ 𝒥_int^+(ω)` and `t ∈ [0, 𝔏_ρ(ω)]` are
constrained, almost surely, by `IsMarkedVarParam`. -/
structure MarkedVarData where
  /-- The length `𝔏_ρ(ω)`. -/
  L : Config → Slope → ℝ
  /-- The cocycles `b_{ρ,t}^ω`. -/
  b : Config → Slope → ℝ → Cocycle

namespace MarkedVarData

variable (D : MarkedVarData)

/-- The slice `ω ↦ 𝔏_ρ(ω)` at the slope `ρ`. -/
abbrev lAt (ρ : Slope) : Config → ℝ := fun ω => D.L ω ρ

/-- The slice `(ω, t) ↦ b_{ρ,t}^ω` at the slope `ρ`: the family `B` of the corner-flux definitions
(`PartB.CornerFlux.Profile`, `mShift`, `rParam`, `CrossingState`), with `a_{ρ,t} = Profile (D.bAt ρ) ω t`. -/
abbrev bAt (ρ : Slope) : Config → ℝ → Cocycle := fun ω t => D.b ω ρ t

end MarkedVarData

/-- **Specification of the cocycles `b_{ρ,t}`**: almost
surely, for every `ρ ∈ 𝒥_int^+(ω)`,
* `L ω ρ = 𝔏_ρ(ω)` (`0 ≤ L ω ρ` and `ofReal (L ω ρ) = varLength`: the finiteness of `𝔏_ρ` is part of the existence
  of the data);
* `b_{ρ, V_ρ(g)} = B_g` for every `g ∈ 𝒯_ρ(ω)` with `V_ρ(g) ∈ [0, 𝔏_ρ]` (`at_family`);
* `t ↦ b_{ρ,t}(x, y)` is continuous on `K_ρ(ω)` (the extension by continuity of `V_ρ(g) ↦ B_g`, `continuous_on_nodes`),
  and affine on each gap `(l, r)` of `(0, 𝔏_ρ) \ K_ρ` (a component of this open set, so `l ∈ K_ρ ∪ {0}`,
  `r ∈ K_ρ ∪ {𝔏_ρ}`): `b_{ρ,t} = ((r-t)/(r-l)) b_{ρ,l} + ((t-l)/(r-l)) b_{ρ,r}` (`affine_on_gaps`).
These clauses determine `b_{ρ,·}` on `[0, 𝔏_ρ]`. That `b_{ρ,t}` is additive, dominated by `T`, `c_e⁻¹`-Lipschitz, that
`b_{ρ,0} = B_{ρ+}`, `b_{ρ,𝔏_ρ} = B_{ρ-}` and the variation identity are conclusions of the variation-parametrization lemma, proved separately. -/
structure IsMarkedVarParam (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) : Prop where
  length : ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω,
    0 ≤ D.L ω ρ ∧ ENNReal.ofReal (D.L ω ρ) = varLength C J O ω ρ
  at_family : ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ g (hg : g ∈ varFamily C J O ω ρ) (t : ℝ),
    t ∈ Icc 0 (D.L ω ρ) → varValue C J O ω ρ g = ENNReal.ofReal t → D.b ω ρ t = rayCocycle ω g hg.1
  continuous_on_nodes : ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ x y : Vertex,
    ContinuousOn (fun t => D.b ω ρ t x y) (varNodes C J O ω ρ)
  affine_on_gaps : ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ l r : ℝ,
    (l = 0 ∨ l ∈ varNodes C J O ω ρ) → (r = D.L ω ρ ∨ r ∈ varNodes C J O ω ρ) → l < r →
    Ioo l r ⊆ Ioo 0 (D.L ω ρ) \ varNodes C J O ω ρ →
    ∀ t ∈ Icc l r, ∀ x y : Vertex,
      D.b ω ρ t x y = (r - t) / (r - l) * D.b ω ρ l x y + (t - l) / (r - l) * D.b ω ρ r x y

/-! ### The good times, `t^±` and the endpoint-divergence sets (lines 696, 701–705) -/

namespace MarkedVarData

variable (D : MarkedVarData)

/-- **The good times `𝒟_ρ(ω) ⊆ (0, 𝔏_ρ(ω))`**: the `t` at which every `b_{ρ,·}(e)` is differentiable,
`∑_e c_e |∂_t b_{ρ,t}(e)| = 1`, and `r_{ρ,z}(t) = ∫_0^t m_{ρ,z}` satisfies `r'_{ρ,z}(t) = m_{ρ,z}(t)` for every
`z ∈ ℤ²`, where `m_{ρ,z}(v) = ∑_e c_{e-z} |∂_v b_{ρ,v}(e)|` (`PartB.CornerFlux.mShift`) and `r_{ρ,z}`
(`PartB.CornerFlux.rParam`); the level function is `a_{ρ,t}(x) = ∂_t b_{ρ,t}(0, x) = Profile (D.bAt ρ) ω t x`.
That `𝒟_ρ(ω)` has full Lebesgue measure in `(0, 𝔏_ρ)` is part of the variation-parametrization lemma. On the slice `ρ` this is
`PartE.VarData.goodTimes` (same formula). -/
def goodTimes (ω : Config) (ρ : Slope) : Set ℝ :=
  {t | t ∈ Ioo 0 (D.L ω ρ) ∧
    (∀ e : EdgeIndex, DifferentiableAt ℝ (fun r => edgeValue (D.b ω ρ r) e) t) ∧
    ∑' e : EdgeIndex, edgeCoeff e * |deriv (fun r => edgeValue (D.b ω ρ r) e) t| = 1 ∧
    ∀ z : Vertex, HasDerivAt (fun r => rParam (D.lAt ρ) (D.bAt ρ) ω z r) (mShift (D.bAt ρ) ω z t) t}

end MarkedVarData

/-- **`t^- = max (K_ρ(ω) ∩ [0, t])`**, for `t` with `K_ρ(ω) ∩ [0, t] ≠ ∅` (the proof argument; `K_ρ` is
closed, so the set is compact and the supremum is its maximum, `tMinus_mem`). It is meant for `t ∈ [0, 𝔏_ρ(ω)]`; that
`0 ∈ K_ρ` (so that the domain is all of `[0, 𝔏_ρ]`) is part of the variation-parametrization lemma. -/
noncomputable def tMinus (C : Canon) (J : Chart) (O : OneSided) (ω : Config) (ρ : Slope) (t : ℝ)
    (_ : (varNodes C J O ω ρ ∩ Icc 0 t).Nonempty) : ℝ :=
  sSup (varNodes C J O ω ρ ∩ Icc 0 t)

/-- **`t^+ = min (K_ρ(ω) ∩ [t, 𝔏_ρ(ω)])`**, for `t` with `K_ρ(ω) ∩ [t, 𝔏_ρ(ω)] ≠ ∅` (the proof
argument; `tPlus_mem`), `𝔏_ρ(ω)` being the length `D.L ω ρ` of the data. -/
noncomputable def tPlus (D : MarkedVarData) (C : Canon) (J : Chart) (O : OneSided) (ω : Config) (ρ : Slope)
    (t : ℝ) (_ : (varNodes C J O ω ρ ∩ Icc t (D.L ω ρ)).Nonempty) : ℝ :=
  sInf (varNodes C J O ω ρ ∩ Icc t (D.L ω ρ))

/-- The divergence `f(z) → +∞` as `z → g` along the vertices of the ray `g` (`lim_{z → G(x)}`):
`f(g_m) → +∞` as `m → ∞`. -/
def divergesAlong (g : Ray) (f : Vertex → ℝ) : Prop :=
  Tendsto (fun m : ℕ => f (g m)) atTop atTop

namespace MarkedVarData

variable (D : MarkedVarData)

/-- **`D_+(ω, ρ)`**: the `u ∈ K_ρ(ω)` with
`lim_{z → G_{ρ+}(0)} (B_{ρ+}(0, z) - b_{ρ,u}(0, z)) = +∞` (`divergesAlong`, along the vertices of `G_{ρ+}(0)`). -/
def divPlus (C : Canon) (J : Chart) (O : OneSided) (ω : Config) (ρ : Slope) : Set ℝ :=
  {u | u ∈ varNodes C J O ω ρ ∧
    divergesAlong (O.Gp ρ ω 0) (fun z => O.Bp ρ ω 0 z - D.b ω ρ u 0 z)}

/-- **`D_-(ω, ρ)`**: the `u ∈ K_ρ(ω)` with
`lim_{z → G_{ρ-}(0)} (B_{ρ-}(0, z) - b_{ρ,u}(0, z)) = +∞`. -/
def divMinus (C : Canon) (J : Chart) (O : OneSided) (ω : Config) (ρ : Slope) : Set ℝ :=
  {u | u ∈ varNodes C J O ω ρ ∧
    divergesAlong (O.Gm ρ ω 0) (fun z => O.Bm ρ ω 0 z - D.b ω ρ u 0 z)}

end MarkedVarData

/-! ### The graphs `𝒢_{ρ,u}` and their trajectories (lines 712, 759–760) -/

/-- The arrow fields of the graphs `𝒢_{ρ,u}(ω)`: `G ω ρ u x` is the direction (an index of `Σ₄ = (e₁, e₂, -e₁, -e₂)`,
`PartE.unitStep`) of the arrow of `𝒢_{ρ,u}(ω)` at `x`. -/
abbrev MarkedArrows : Type := Config → Slope → ℝ → Vertex → Fin 4

/-- The trajectory `γ_{ρ,u}(x; ω)` of the graph `𝒢_{ρ,u}(ω)` from `x`: the iterates of the arrow
field (`PartE.fieldRay`; consecutive vertices are adjacent and the trajectory from a vertex of `γ_{ρ,u}(x)` is its tail,
which is the compatibility of the graph). -/
noncomputable def markedRay (G : MarkedArrows) (ω : Config) (ρ : Slope) (u : ℝ) (x : Vertex) : Ray :=
  PartE.fieldRay (fun ω' u' => G ω' ρ u') ω u x

/-- The `B`-tight rays from `x` (the "`b_{ρ,u}`-tight ray from `x`"): the geodesic rays `γ` with `γ 0 = x`
and `B(γ_k, γ_{k+1}) = T_ω(γ_k, γ_{k+1})` for all `k` (`PartB.CornerFlux.TightFor`). -/
def tightRaysFrom (ω : Config) (B : Cocycle) (x : Vertex) : Set Ray :=
  {γ | γ 0 = x ∧ TightFor ω B γ}

/-- `i` is the **first neighbour** of `x` in `Σ₄ = (e₁, e₂, -e₁, -e₂)` starting some ray of `S` (the
"first neighbor `y` of `x` in `Σ₄` starting some `b_{ρ,u}`-tight ray from `x`"): some `γ ∈ S` has `γ 1 = x + e_i`, and no
`γ ∈ S` has `γ 1 = x + e_j` for `j < i` (a relation: no value is chosen when `S` has no ray). -/
def IsFirstNeighbour (S : Set Ray) (x : Vertex) (i : Fin 4) : Prop :=
  (∃ γ ∈ S, γ 1 = x + PartE.unitStep i) ∧ ∀ j < i, ¬ ∃ γ ∈ S, γ 1 = x + PartE.unitStep j

/-- **Specification of the graphs `𝒢_{ρ,u}`**: almost surely, for every `ρ ∈ 𝒥_int^+(ω)` and every
`x`, `𝒢_{ρ,0} = G_{ρ+}` and `𝒢_{ρ,𝔏_ρ} = G_{ρ-}` (the arrow at `x` is the first step of `G_{ρ±}(x)`), and for
`u ∈ K_ρ(ω) ∩ (0, 𝔏_ρ(ω))` the arrow at `x` is the first neighbour of `x` in `Σ₄` that starts some `b_{ρ,u}`-tight
ray from `x`. The existence of the tight rays (so that the first neighbour exists) is part of the existence of the
data. That `𝒢_{ρ,u}` is Borel, `(θ_z, r_{ρ,z})`-covariant, and that its trajectories are `b_{ρ,u}`-tight rays in
`𝓘_ρ(x; ω)` (the variation-parametrization lemma) are proved separately. -/
structure IsMarkedGraph (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) : Prop where
  left_end : ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ x : Vertex,
    x + PartE.unitStep (G ω ρ 0 x) = O.Gp ρ ω x 1
  right_end : ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ x : Vertex,
    x + PartE.unitStep (G ω ρ (D.L ω ρ) x) = O.Gm ρ ω x 1
  interior : ∀ᵐ ω ∂P, ∀ ρ ∈ jumpSetIntPlus P μ J O Ms Xint ω, ∀ u ∈ varNodes C J O ω ρ ∩ Ioo 0 (D.L ω ρ),
    ∀ x : Vertex, IsFirstNeighbour (tightRaysFrom ω (D.b ω ρ u) x) x (G ω ρ u x)

/-! ### Basic API -/

/-- `rayCocycle` is the Busemann function of the ray: `T(x, g_k) - T(z, g_k) → B_g(x, z)`. -/
theorem isBusemann_rayCocycle {ω : Config} {g : Ray} (h : g ∈ rays ω (g 0)) :
    IsBusemann ω g (rayCocycle ω g h) := by
  intro x z
  have hz := PartE.tendsto_rayBusemann (ρ := g) (x := g 0) (z := z) h
  have hx := PartE.tendsto_rayBusemann (ρ := g) (x := g 0) (z := x) h
  exact (hz.sub hx).congr fun k => by ring

theorem mem_varFamily_ray {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope} {g : Ray}
    (h : g ∈ varFamily C J O ω ρ) : g ∈ rays ω (g 0) :=
  h.1

theorem Gp_mem_varFamily {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope} (y : Vertex)
    (h : O.Gp ρ ω y ∈ rays ω (O.Gp ρ ω y 0)) : O.Gp ρ ω y ∈ varFamily C J O ω ρ :=
  ⟨h, Or.inl ⟨y, Or.inl rfl⟩⟩

theorem Gm_mem_varFamily {C : Canon} {J : Chart} {O : OneSided} {ω : Config} {ρ : Slope} (y : Vertex)
    (h : O.Gm ρ ω y ∈ rays ω (O.Gm ρ ω y 0)) : O.Gm ρ ω y ∈ varFamily C J O ω ρ :=
  ⟨h, Or.inl ⟨y, Or.inr rfl⟩⟩

theorem isClosed_varNodes (C : Canon) (J : Chart) (O : OneSided) (ω : Config) (ρ : Slope) :
    IsClosed (varNodes C J O ω ρ) :=
  isClosed_closure

theorem varValues_subset_varNodes (C : Canon) (J : Chart) (O : OneSided) (ω : Config) (ρ : Slope) :
    varValues C J O ω ρ ⊆ varNodes C J O ω ρ :=
  subset_closure

theorem MarkedVarData.goodTimes_subset (D : MarkedVarData) (ω : Config) (ρ : Slope) :
    D.goodTimes ω ρ ⊆ Ioo 0 (D.L ω ρ) :=
  fun _ ht => ht.1

theorem MarkedVarData.divPlus_subset (D : MarkedVarData) (C : Canon) (J : Chart) (O : OneSided) (ω : Config)
    (ρ : Slope) : D.divPlus C J O ω ρ ⊆ varNodes C J O ω ρ :=
  fun _ hu => hu.1

theorem MarkedVarData.divMinus_subset (D : MarkedVarData) (C : Canon) (J : Chart) (O : OneSided) (ω : Config)
    (ρ : Slope) : D.divMinus C J O ω ρ ⊆ varNodes C J O ω ρ :=
  fun _ hu => hu.1

theorem isCompact_varNodes_inter_Icc (C : Canon) (J : Chart) (O : OneSided) (ω : Config) (ρ : Slope)
    (s t : ℝ) : IsCompact (varNodes C J O ω ρ ∩ Icc s t) :=
  isCompact_Icc.inter_left (isClosed_varNodes C J O ω ρ)

/-- `t^-` is the maximum of `K_ρ(ω) ∩ [0, t]`. -/
theorem tMinus_mem (C : Canon) (J : Chart) (O : OneSided) (ω : Config) (ρ : Slope) (t : ℝ)
    (h : (varNodes C J O ω ρ ∩ Icc 0 t).Nonempty) :
    tMinus C J O ω ρ t h ∈ varNodes C J O ω ρ ∩ Icc 0 t :=
  (isCompact_varNodes_inter_Icc C J O ω ρ 0 t).sSup_mem h

theorem le_tMinus (C : Canon) (J : Chart) (O : OneSided) (ω : Config) (ρ : Slope) (t : ℝ)
    (h : (varNodes C J O ω ρ ∩ Icc 0 t).Nonempty) {s : ℝ} (hs : s ∈ varNodes C J O ω ρ ∩ Icc 0 t) :
    s ≤ tMinus C J O ω ρ t h :=
  le_csSup (isCompact_varNodes_inter_Icc C J O ω ρ 0 t).bddAbove hs

/-- `t^+` is the minimum of `K_ρ(ω) ∩ [t, 𝔏_ρ(ω)]`. -/
theorem tPlus_mem (D : MarkedVarData) (C : Canon) (J : Chart) (O : OneSided) (ω : Config) (ρ : Slope) (t : ℝ)
    (h : (varNodes C J O ω ρ ∩ Icc t (D.L ω ρ)).Nonempty) :
    tPlus D C J O ω ρ t h ∈ varNodes C J O ω ρ ∩ Icc t (D.L ω ρ) :=
  (isCompact_varNodes_inter_Icc C J O ω ρ t (D.L ω ρ)).sInf_mem h

theorem tPlus_le (D : MarkedVarData) (C : Canon) (J : Chart) (O : OneSided) (ω : Config) (ρ : Slope) (t : ℝ)
    (h : (varNodes C J O ω ρ ∩ Icc t (D.L ω ρ)).Nonempty) {s : ℝ}
    (hs : s ∈ varNodes C J O ω ρ ∩ Icc t (D.L ω ρ)) : tPlus D C J O ω ρ t h ≤ s :=
  csInf_le (isCompact_varNodes_inter_Icc C J O ω ρ t (D.L ω ρ)).bddBelow hs

theorem markedRay_zero (G : MarkedArrows) (ω : Config) (ρ : Slope) (u : ℝ) (x : Vertex) :
    markedRay G ω ρ u x 0 = x :=
  rfl

/-- Compatibility of `𝒢_{ρ,u}`: the trajectory from a vertex of `γ_{ρ,u}(x)` is the tail of `γ_{ρ,u}(x)`. -/
theorem markedRay_add (G : MarkedArrows) (ω : Config) (ρ : Slope) (u : ℝ) (x : Vertex) (k j : ℕ) :
    markedRay G ω ρ u (markedRay G ω ρ u x k) j = markedRay G ω ρ u x (k + j) :=
  PartE.fieldRay_add _ ω u x k j

theorem mem_tightRaysFrom {ω : Config} {B : Cocycle} {x : Vertex} {γ : Ray} :
    γ ∈ tightRaysFrom ω B x ↔ γ 0 = x ∧ TightFor ω B γ :=
  Iff.rfl

end AhlbergHoffman.A2.PartF
