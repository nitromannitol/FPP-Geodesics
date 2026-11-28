/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Maps
public import AhlbergHoffman.A2.PartB.CornerFlux.Current.Measure
public import AhlbergHoffman.A2.PartF.Core.Variation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Probability.ConditionalProbability

/-!
# The variation-parametrized contour crossing system (proof of the main theorem)

Definitions for the proof of the main theorem. (The analogous crossing system of `OneCorner.lean` is only background.) The data
of the variation parametrization are those of `Variation.lean` (`MarkedVarData`, `IsMarkedVarParam`; the arrow field
`MarkedArrows`, `IsMarkedGraph`); the slopes `ρ ∈ 𝒥_int^+(ω)` are `jumpSetIntPlus P μ J O Ms Xint ω`; the
almost-sure event `Ω₅` is not part of the definitions.

**Cell form.** The written crossing system steps through the triangles of the triangulation `𝒯_tri` (six oriented
edges `\vec E_tri^0` at `0`). As in `PartE.Core.Cross`, the crossing system is formalized in the cell-step form of
`PartB.CornerFlux.Contour`: the level function `a_{ρ,t} = Profile (b_ρ) ω t` is interpolated affinely on the same
triangulation, a state is a directed crossing of a regular level `s ∉ a_{ρ,t}(ℤ²)` through a lattice edge `i` of the
dual cell `q`, with `a_{ρ,t}(x⁻) > s > a_{ρ,t}(x⁺)` for `x⁻ = corner q i`, `x⁺ = corner q (i + 1)` (the edge
`\vec e = (x⁻, x⁺)`), and the curve-following map skips the diagonal crossings. The level curve `Γ` and its crossed
lattice edges are as in the written proof. The orientation of `{a^aff = s}` (`{a^aff > s}` on the left)
makes the written `S` the corner-flux *predecessor* (`crossingPredecessor`) and `S⁻¹` the successor.

**The states are marked by the slope.** `MarkedState D` is the sigma type over `ρ` of the slice states
`PartB.CornerFlux.CrossingState (D.lAt ρ) (D.bAt ρ)` (`D.lAt ρ = 𝔏_ρ`, `D.bAt ρ = b_ρ`): a state is
`(ω, ρ, t, s, q, i)` with the proof fields `0 < t < 𝔏_ρ(ω)`, `s` regular for `a_{ρ,t}` and the outgoing occurrence on
the edge `i` of `q`. As in `PartE.Core.Cross` (`crossSet`), the memberships `ρ ∈ 𝒥_int^+(ω)` and `t ∈ 𝒟_ρ(ω)` are
not fields: the step maps are defined on all states, and the memberships (preserved by `S` by the variation-parametrization lemma, proved
separately) are the conditions of `markedSigma`. On every slice every notion below is the corner-flux
one (`crossingPredecessor`, `translatedPredecessor`, `currentMeasure`, …).

* `MarkedState D`, `MarkedState.ω/t/s/q/i` — the marked state `(ω, ρ, t, s, q, i)`;
* `markedSigma P μ J O Ms Xint D` — `Σ_var`: reference states (`q = 0`) with `ρ ∈ 𝒥_int^+(ω)` and
  `t ∈ 𝒟_ρ(ω)`;
* `markedKernel`, `IsMarkedCurrent`, `markedMeasure` — `M_var`: `P(dω) ∑_{ρ ∈ 𝒥_int^+(ω)}
  1{0 < t < 𝔏_ρ(ω)} dt 1{a_{ρ,t}(x⁺) < s < a_{ρ,t}(x⁻)} ds` on `Σ_var`. The current is data `M` with the specification
  `M(A) = ∫ markedKernel(ω)(A) P(dω)` (no `Measure.bind`, whose value would be a junk Dirac
  measure where the kernel is not measurable); the fibre `markedKernel ω` is the sum over the subtype `𝒥_int^+(ω)` (no
  countability assumed) of `PartB.CornerFlux.currentMeasure` for the environment `δ_ω` and the slice `ρ`; `M_var` is
  `M` restricted to `Σ_var`;
* `markedStep`, `markedBack`, `markedPerm` — `S` and `S⁻¹`: the predecessor moved back to the reference
  cell by the marked shift `(θ_{z₁} ω, ρ, r_{ρ,z₁}(t), (s - a_{ρ,t}(z₁))/m_{ρ,z₁}(t))`
  (`translatedPredecessor`), and the step to the next crossing in the fixed environment;
* `markedIter`, `markedAt`, `markedZ`, `markedXMinus`, `markedXPlus` — `S^n`, the `n`-th crossing, `z_n(χ)`,
  `x̃_n^-(χ)`, `x̃_n^+(χ)` (defined as in the one-corner system);
* `HasMarkedVelocity`, `markedSigmaPlus`, `markedPlusMeasure` — `v(χ)`, `Σ_var^+ = {v(χ)·e₂ > 0}` and
  `P_+ = M_var(· | Σ_var^+)`, for the current `M`;
* `markedLeftRay`, `markedRightRay` — `g_n^- = γ_{ρ,t^+}(x̃_n^-)`, `g_n^+ = γ_{ρ,t^-}(x̃_n^+)`;
* `markedSimLeft`, `markedSimRight`, `markedClassLeft`, `markedClassRight`, `markedAFin` — `m ∼_- n`, `m ∼_+ n`,
  `C(0; χ)` and `A_fin`;
* `markedGood` — `Σ_good^+` (read as the set where the listed conclusions hold, see its docstring);
* `markedSplitPlus`, `markedSplitMinus`, `markedSplit`, `markedSplitMeasure` — `Σ_var^{(±)}` and
  `P_ι = M_var(· | Σ_var^{(ι)})`;
* `refRay`, `refCocycle` — the exterior reference family `(G_ref, B_ref) = (G_{ρι}, B_{ρι})`.

The sign `ι ∈ {+, -}` is a `Bool`: `true` is `+`, `false` is `-`. The objects of the last two steps of the proof
(`f`, `U_M^0`, `u_σ`, `Λ_*^σ`, `Σ_σ`, `L_*^σ`, `y_0`, `w_n`, `U`, `K_U^{(m)}`, `Ũ`, `K_Ũ`, `ℓ_k`, `Δ_ref`, `D_Ũ`) are defined in
`Record.lean`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour

/-! ### Marked crossing states -/

/-- **A marked crossing state** `(ω, ρ, t, s, q, i)` of the data `D` (cell form): the slope `ρ`
and a slice state, i.e. `0 < t < 𝔏_ρ(ω)`, a level `s ∉ a_{ρ,t}(ℤ²)` and the directed occurrence on the edge `i` of the
dual cell `q` with `a_{ρ,t}(corner q i) > s > a_{ρ,t}(corner q (i + 1))`, `a_{ρ,t} = Profile (D.bAt ρ) ω t`. -/
structure MarkedState (D : MarkedVarData) where
  /-- The slope `ρ`. -/
  ρ : Slope
  /-- The slice state `(ω, t, s, q, i)` of `ρ` with its proof fields. -/
  state : CrossingState (D.lAt ρ) (D.bAt ρ)

namespace MarkedState

variable {D : MarkedVarData}

/-- The environment `ω` of a state. -/
def ω (ξ : MarkedState D) : Config := ξ.state.ω

/-- The time `t` of a state. -/
def t (ξ : MarkedState D) : ℝ := ξ.state.t

/-- The level `s` of a state. -/
def s (ξ : MarkedState D) : ℝ := ξ.state.s

/-- The dual cell `q` of a state. -/
def q (ξ : MarkedState D) : Vertex := ξ.state.q

/-- The edge `i` of the dual cell of a state. -/
def i (ξ : MarkedState D) : Fin 4 := ξ.state.i

/-- The coordinates `(ω, ρ, t, s, q, i)` of a state. -/
def coord (ξ : MarkedState D) : Config × Slope × ℝ × ℝ × Vertex × Fin 4 :=
  (ξ.ω, ξ.ρ, ξ.t, ξ.s, ξ.q, ξ.i)

noncomputable instance : MeasurableSpace (MarkedState D) :=
  MeasurableSpace.comap coord inferInstance

theorem time_window (ξ : MarkedState D) : 0 < ξ.t ∧ ξ.t < D.L ξ.ω ξ.ρ :=
  ξ.state.time_window

theorem regular (ξ : MarkedState D) : RegularLevel (D.bAt ξ.ρ) ξ.ω ξ.t ξ.s :=
  ξ.state.regular

theorem outgoing (ξ : MarkedState D) : IsOutgoing (Profile (D.bAt ξ.ρ) ξ.ω ξ.t) ξ.s ξ.q ξ.i :=
  ξ.state.outgoing

end MarkedState

/-! ### `Σ_var`, `M_var` (lines 765–772) -/

/-- **`Σ_var`** (cell form): the reference states (`q = 0`) with `ρ ∈ 𝒥_int^+(ω)` and
`t ∈ 𝒟_ρ(ω)`; the remaining conditions (`0 < t < 𝔏_ρ(ω)`, `s ∉ a_{ρ,t}(ℤ²)`, `a_{ρ,t}(x⁻) > s > a_{ρ,t}(x⁺)`) are
fields of the state. The event `ω ∈ Ω₅` is not part of the definition (statements use `∀ᵐ`). Here `Ms` is `M_*` and `Xint` the Palm
set `𝒳_int^+` (`jumpSetIntPlus`). -/
def markedSigma (P : Measure Config) (μ : PlaneNorm) (J : Chart) (O : OneSided) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) : Set (MarkedState D) :=
  {ξ | ξ.q = 0 ∧ ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xint ξ.ω ∧ ξ.t ∈ D.goodTimes ξ.ω ξ.ρ}

/-- The fibre of `M_var` at `ω`, before the restriction to `Σ_var`: the sum over the slopes
`ρ ∈ 𝒥_int^+(ω)` (`Measure.sum` over the subtype) of the corner-flux current `PartB.CornerFlux.currentMeasure` of the
slice `ρ` in the environment `δ_ω` (the level measure `1{0 < t < 𝔏_ρ(ω)} dt ds` integrated against the directed
occurrences leaving the reference cell, i.e. `1{a_{ρ,t}(x⁺) < s < a_{ρ,t}(x⁻)} ds` on each edge), pushed to the marked
states by `MarkedState.mk ρ` (a measurable map). In cell form, the six oriented edges
`\vec E_tri^0` of the written `Σ_var` become the four outgoing edges of the reference cell; the reference edges of the
eastward and northward crossings are the right and top edges of the reference cell, the translates by `e₁` and `e₂`
of the written `{0, e₂}` and `{0, e₁}`; the reduction from six to four drops only the diagonal types. -/
noncomputable def markedKernel (P : Measure Config) (μ : PlaneNorm) (J : Chart) (O : OneSided) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) (ω : Config) : Measure (MarkedState D) :=
  Measure.sum fun ρ : jumpSetIntPlus P μ J O Ms Xint ω =>
    (currentMeasure (Measure.dirac ω) (D.lAt ρ) (D.bAt ρ)).map (MarkedState.mk (D := D) ρ)

/-- **Specification of the current `P(dω) ∑_{ρ ∈ 𝒥_int^+(ω)} (·)`**, given as data with a
specification (as the Palm measure `𝐐₀`, `IsPalmMeasure`): `M` is a measure on the marked states with
`M(A) = ∫ markedKernel(ω)(A) P(dω)` for every measurable `A` (the integral of a `[0, ∞]`-valued function). No
`Measure.bind` is used. That the kernel agrees `P`-a.e. with a measurable kernel `κ′` (the joint Borel measurability of
the variation-parametrization lemma and of `𝒥_int^+` on `Ω₅`), so that `M := P.bind κ′` satisfies the specification, is proved separately;
the kernel itself need not be measurable, since `D` and `O` are determined only almost surely. -/
def IsMarkedCurrent (P : Measure Config) (μ : PlaneNorm) (J : Chart) (O : OneSided) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) (M : Measure (MarkedState D)) : Prop :=
  ∀ A : Set (MarkedState D), MeasurableSet A → M A = ∫⁻ ω, markedKernel P μ J O Ms Xint D ω A ∂P

/-- **`M_var`**: `dM_var = P(dω) ∑_{ρ ∈ 𝒥_int^+(ω)} 1{0 < t < 𝔏_ρ(ω)} dt
1{a_{ρ,t}(x⁺) < s < a_{ρ,t}(x⁻)} ds` on `Σ_var`, i.e. the current `M` (`IsMarkedCurrent`) restricted to `markedSigma`
(the restriction to the good times `t ∈ 𝒟_ρ(ω)`, a set of full Lebesgue measure, does not change the measure; as in
`PartE.crossMeasure`). That it is finite, `≤ 24 E[W_{K₂}]`, and preserved by `S` is proved separately. -/
noncomputable def markedMeasure (P : Measure Config) (μ : PlaneNorm) (J : Chart) (O : OneSided) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) (M : Measure (MarkedState D)) : Measure (MarkedState D) :=
  M.restrict (markedSigma P μ J O Ms Xint D)

/-! ### The curve-following map `S`, its inverse and the orbit (line 774) -/

/-- **The curve-following map `S`** (cell form):
`S(ω, ρ, t, s, e⃗) = (θ_{z₁} ω, ρ, r_{ρ,z₁}(t), (s - a_{ρ,t}(z₁))/m_{ρ,z₁}(t), e⃗₁)`: the next crossing along the
orientation with `{a_{ρ,t}^aff > s}` on the left, moved back to the reference cell by the marked shift of the slice `ρ`
(`PartB.CornerFlux.translatedPredecessor`, reused as is). That map is the marked shift when the translated profile law
`PartB.CornerFlux.Cur.TransAt` holds at the new cell (`m_{ρ,z₁}(t) > 0`, `0 < r_{ρ,z₁}(t) < 𝔏_ρ(θ_{z₁} ω)`,
`a_{r(t)}^{θ_{z₁} ω}(x) = (a_t(x + z₁) - a_t(z₁))/m_{ρ,z₁}(t)`, i.e. the variation-parametrization lemma) and the identity otherwise. That
the law holds on `Σ_var` almost surely, so that `S` is the map of the written proof there, is proved separately:
`∀ᵐ ω ∂P, ∀ ξ : MarkedState D, ξ.ω = ω → ξ ∈ markedSigma P μ J O Ms Xint D →
Cur.TransAt (D.lAt ξ.ρ) (D.bAt ξ.ρ) (crossingPredecessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state).q ω ξ.t`, and likewise with
`crossingSuccessor` for `S⁻¹`. -/
noncomputable def markedStep (D : MarkedVarData) (ξ : MarkedState D) : MarkedState D :=
  ⟨ξ.ρ, translatedPredecessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state⟩

/-- **The inverse `S⁻¹`** of the curve-following map on `Σ_var` (cell form D1): the translated successor of the slice. -/
noncomputable def markedBack (D : MarkedVarData) (ξ : MarkedState D) : MarkedState D :=
  ⟨ξ.ρ, translatedSuccessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state⟩

/-- The iterate `S^n` (`n ∈ ℤ`): `S^[n]` for `n ≥ 0` and `(S⁻¹)^[-n]` for `n < 0`. -/
noncomputable def markedIter (D : MarkedVarData) (n : ℤ) (ξ : MarkedState D) : MarkedState D :=
  if 0 ≤ n then (markedStep D)^[n.toNat] ξ else (markedBack D)^[(-n).toNat] ξ

/-- The step to the next crossing in the fixed environment, as a permutation of the states (the printed direction: the
corner-flux predecessor of the slice `ρ`, with inverse the successor). The environment, the slope, the time and the
level are kept. -/
noncomputable def markedPerm (D : MarkedVarData) : Equiv.Perm (MarkedState D) where
  toFun ξ := ⟨ξ.ρ, crossingPredecessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state⟩
  invFun ξ := ⟨ξ.ρ, crossingSuccessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state⟩
  left_inv ξ := congrArg (MarkedState.mk ξ.ρ) (crossingSuccessor_crossingPredecessor ξ.state)
  right_inv ξ := congrArg (MarkedState.mk ξ.ρ) (crossingPredecessor_crossingSuccessor ξ.state)

/-- The `n`-th crossing (`n ∈ ℤ`) of the level curve `Γ` through `ξ`, in the fixed environment `ξ.ω` at the fixed slope,
time and level: the crossed edges `ẽ_n(χ)` along the `S`-orbit. -/
noncomputable def markedAt (D : MarkedVarData) (ξ : MarkedState D) (n : ℤ) : MarkedState D :=
  (markedPerm D ^ n) ξ

/-- `z_n(χ)` (as in the one-corner system): the offset of the square of the `n`-th crossing from that of `χ`
(`z₀ = 0`, `z_{n+m} = z_n + z_m ∘ S^n` on `Σ_var`). In cell form the crossings are those of lattice edges (the written sequence
`ẽ_n` without its diagonal crossings), so `z_n` is indexed by the lattice crossings. -/
noncomputable def markedZ (D : MarkedVarData) (ξ : MarkedState D) (n : ℤ) : Vertex :=
  (markedAt D ξ n).q - ξ.q

/-- `x̃_n^-(χ)`: the higher endpoint `corner q i` of the `n`-th crossed edge `ẽ_n(χ)`. -/
noncomputable def markedXMinus (D : MarkedVarData) (ξ : MarkedState D) (n : ℤ) : Vertex :=
  corner (markedAt D ξ n).q (markedAt D ξ n).i

/-- `x̃_n^+(χ)`: the lower endpoint `corner q (i + 1)` of the `n`-th crossed edge `ẽ_n(χ)`. -/
noncomputable def markedXPlus (D : MarkedVarData) (ξ : MarkedState D) (n : ℤ) : Vertex :=
  corner (markedAt D ξ n).q ((markedAt D ξ n).i + 1)

/-! ### Velocity, `Σ_var^+` and `P_+` (lines 774–778) -/

/-- `x̃_n^-(χ)/n → v` as `n → ±∞`: `v` is the velocity `v(χ) = lim_{n → ±∞} x̃_n^±(χ)/n` of the
crossing sequence (`x̃_n^+ - x̃_n^-` is bounded, so the `±` gives the same limit). Existence `M_var`-a.e.
is proved separately. -/
def HasMarkedVelocity (D : MarkedVarData) (ξ : MarkedState D) (v : Plane) : Prop :=
  Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (markedXMinus D ξ n)) atTop (𝓝 v) ∧
    Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (markedXMinus D ξ (-(n : ℤ)))) atTop (𝓝 (-v))

/-- **`Σ_var^+ = {v(χ)·e₂ > 0}`**: the states of `Σ_var` whose crossing sequence has a velocity `v` with
`v · e₂ > 0` (`e₂ = toPlane (0, 1)`). (One has `{v·e₂ > 0} = {v·u_ρ > 0}`, a consequence of `u_ρ·e₂ > 0`.) -/
def markedSigmaPlus (P : Measure Config) (μ : PlaneNorm) (J : Chart) (O : OneSided) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) : Set (MarkedState D) :=
  {ξ | ξ ∈ markedSigma P μ J O Ms Xint D ∧ ∃ v : Plane, HasMarkedVelocity D ξ v ∧ 0 < inner ℝ v (toPlane (0, 1))}

/-- **`P_+ = M_var(· | Σ_var^+)`**: the conditional measure (`ProbabilityTheory.cond`, normalized by
`M_var(Σ_var^+)`, whose positivity and finiteness (`M_var(Σ_var) < ∞`) are proved separately; `cond` is
the zero measure when `M_var(Σ_var^+) ∈ {0, ∞}`). -/
noncomputable def markedPlusMeasure (P : Measure Config) (μ : PlaneNorm) (J : Chart) (O : OneSided) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) (M : Measure (MarkedState D)) : Measure (MarkedState D) :=
  (markedMeasure P μ J O Ms Xint D M)[|markedSigmaPlus P μ J O Ms Xint D]

/-! ### The contour rays `g_n^±`, the classes `∼_±` and `Σ_good^+` (lines 774, 781) -/

/-- **`g_n^- = γ_{ρ,t^+}(x̃_n^-)`**, the trajectory of the graph `𝒢_{ρ,t^+}` from `x̃_n^-(χ)` in the
environment `ω` of the state, for `t^+ = t^+(ω, ρ, t)` (`tPlus`; `h` is its domain `K_ρ(ω) ∩ [t, 𝔏_ρ(ω)] ≠ ∅`).
In cell form `x̃_n^-` is `markedXMinus`, the higher endpoint of the `n`-th crossed lattice edge. -/
noncomputable def markedLeftRay (C : Canon) (J : Chart) (O : OneSided) (D : MarkedVarData) (G : MarkedArrows)
    (ξ : MarkedState D) (n : ℤ) (h : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty) : Ray :=
  markedRay G ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t h) (markedXMinus D ξ n)

/-- **`g_n^+ = γ_{ρ,t^-}(x̃_n^+)`**, the trajectory of `𝒢_{ρ,t^-}` from `x̃_n^+(χ)`, for
`t^- = t^-(ω, ρ, t)` (`tMinus`; `h` is its domain `K_ρ(ω) ∩ [0, t] ≠ ∅`). In cell form `x̃_n^+` is `markedXPlus`. -/
noncomputable def markedRightRay (C : Canon) (J : Chart) (O : OneSided) (D : MarkedVarData) (G : MarkedArrows)
    (ξ : MarkedState D) (n : ℤ) (h : (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty) : Ray :=
  markedRay G ξ.ω ξ.ρ (tMinus C J O ξ.ω ξ.ρ ξ.t h) (markedXPlus D ξ n)

/-- **`m ∼_- n ⟺ end(g_m^-) = end(g_n^-)`**: the two left rays coalesce (`Coalesce`: same ordered
tail, i.e. the same end). -/
def markedSimLeft (C : Canon) (J : Chart) (O : OneSided) (D : MarkedVarData) (G : MarkedArrows)
    (ξ : MarkedState D) (h : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty) (m n : ℤ) : Prop :=
  Coalesce (markedLeftRay C J O D G ξ m h) (markedLeftRay C J O D G ξ n h)

/-- **`m ∼_+ n ⟺ end(g_m^+) = end(g_n^+)`** (the symmetric relation). -/
def markedSimRight (C : Canon) (J : Chart) (O : OneSided) (D : MarkedVarData) (G : MarkedArrows)
    (ξ : MarkedState D) (h : (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty) (m n : ℤ) : Prop :=
  Coalesce (markedRightRay C J O D G ξ m h) (markedRightRay C J O D G ξ n h)

/-- **The class `C(0; χ) = {n ∈ ℤ : 0 ∼_- n}`** of `0` for `∼_-`. -/
def markedClassLeft (C : Canon) (J : Chart) (O : OneSided) (D : MarkedVarData) (G : MarkedArrows)
    (ξ : MarkedState D) (h : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty) : Set ℤ :=
  {n | markedSimLeft C J O D G ξ h 0 n}

/-- **The class of `0` for `∼_+`** (the symmetric class). -/
def markedClassRight (C : Canon) (J : Chart) (O : OneSided) (D : MarkedVarData) (G : MarkedArrows)
    (ξ : MarkedState D) (h : (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty) : Set ℤ :=
  {n | markedSimRight C J O D G ξ h 0 n}

/-- **`A_fin := {χ : |C(0; χ)| < ∞, 0 = min C(0; χ)}`**: the states with a finite class `C(0; χ)` of
`0` for `∼_-` whose minimum is `0` (`t^+` defined). -/
def markedAFin (C : Canon) (J : Chart) (O : OneSided) (D : MarkedVarData) (G : MarkedArrows) :
    Set (MarkedState D) :=
  {ξ | ∃ h : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty,
    (markedClassLeft C J O D G ξ h).Finite ∧ IsLeast (markedClassLeft C J O D G ξ h) 0}

/-- **`Σ_good^+`**: the proof takes "an `S`-invariant Borel full subset `Σ_good^+ ⊆ Σ_var^+`" on which
all `g_n^-` coalesce into one end `e^-(χ)`, all `g_n^+` coalesce into one end `e^+(χ)`, and
`end(G_{ρ+}) ⪯ e^+(χ) ≺ e^-(χ) ⪯ end(G_{ρ-})` (in particular `e^+ ≠ e^-`). It is defined (as `PartE.goodSet`) as the
set of `χ ∈ Σ_var^+` where these conclusions hold (`t^±` defined; the ends of `g_n^±` are those of `g_0^±`, compared
in the cut order `⪯` at the root `0`, `cutLE`, `cutLT`); that it is a full, `S`-invariant, Borel subset of `Σ_var^+`
is proved separately. The topological facts used to derive it (pockets `W₀`, `U₀`, the `∂Q_R` criterion) are not defined
here: in cell form they are replaced by their counterparts in the statements that use them. -/
def markedGood (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) : Set (MarkedState D) :=
  {ξ | ξ ∈ markedSigmaPlus P μ J O Ms Xint D ∧
    ∃ (hl : (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty)
      (hu : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty),
      (∀ m n : ℤ, markedSimLeft C J O D G ξ hu m n) ∧ (∀ m n : ℤ, markedSimRight C J O D G ξ hl m n) ∧
      cutLE C J ξ.ω 0 (O.Gp ξ.ρ ξ.ω 0) (markedRightRay C J O D G ξ 0 hl) ∧
      cutLT C J ξ.ω 0 (markedRightRay C J O D G ξ 0 hl) (markedLeftRay C J O D G ξ 0 hu) ∧
      cutLE C J ξ.ω 0 (markedLeftRay C J O D G ξ 0 hu) (O.Gm ξ.ρ ξ.ω 0)}

/-! ### The divergence split `Σ_var^{(±)}` and the reference family (lines 783–790) -/

/-- **`Σ_var^{(+)} = {χ ∈ Σ_good^+ : {t^-, t^+} ⊆ D_+(ω, ρ)}`**; `t^±` are defined (their domains
are proof arguments, so the condition is stated with `∃`). -/
def markedSplitPlus (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) : Set (MarkedState D) :=
  {ξ | ξ ∈ markedGood P μ C J O Ms Xint D G ∧
    ∃ (hl : (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty)
      (hu : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty),
      tMinus C J O ξ.ω ξ.ρ ξ.t hl ∈ D.divPlus C J O ξ.ω ξ.ρ ∧ tPlus D C J O ξ.ω ξ.ρ ξ.t hu ∈ D.divPlus C J O ξ.ω ξ.ρ}

/-- **`Σ_var^{(-)} = Σ_good^+ \ Σ_var^{(+)}`**. That every state of it has `{t^-, t^+} ⊆ D_-` is the
dichotomy (D) of the variation-parametrization lemma, proved separately. -/
def markedSplitMinus (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) : Set (MarkedState D) :=
  markedGood P μ C J O Ms Xint D G \ markedSplitPlus P μ C J O Ms Xint D G

/-- **`Σ_var^{(ι)}`**, `ι ∈ {+, -}` (`true` is `+`). -/
def markedSplit (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) (ι : Bool) : Set (MarkedState D) :=
  if ι then markedSplitPlus P μ C J O Ms Xint D G else markedSplitMinus P μ C J O Ms Xint D G

/-- **`P_ι = M_var(· | Σ_var^{(ι)})`**. Positivity of `M_var(Σ_var^{(ι)})` is the choice of `ι` in the
proof (a hypothesis of the statements that use `P_ι`). Its finiteness follows from `M_var(Σ_var) < ∞`
(proved separately); `cond` is the zero measure when `M_var(Σ_var^{(ι)}) ∈ {0, ∞}`. -/
noncomputable def markedSplitMeasure (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided)
    (Ms : ℝ) (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) (M : Measure (MarkedState D))
    (ι : Bool) : Measure (MarkedState D) :=
  (markedMeasure P μ J O Ms Xint D M)[|markedSplit P μ C J O Ms Xint D G ι]

/-- **`G_ref = G_{ρι}`**: `G_{ρ+}` for `ι = +` (`true`), `G_{ρ-}` for `ι = -`. -/
def refRay (O : OneSided) (ι : Bool) (ρ : Slope) (ω : Config) (x : Vertex) : Ray :=
  if ι then O.Gp ρ ω x else O.Gm ρ ω x

/-- **`B_ref = B_{ρι}`**: `B_{ρ+}` for `ι = +` (`true`), `B_{ρ-}` for `ι = -`. -/
def refCocycle (O : OneSided) (ι : Bool) (ρ : Slope) (ω : Config) : Vertex → Vertex → ℝ :=
  if ι then O.Bp ρ ω else O.Bm ρ ω

/-! ### Basic API -/

theorem markedPerm_apply {D : MarkedVarData} (ξ : MarkedState D) :
    markedPerm D ξ = ⟨ξ.ρ, crossingPredecessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state⟩ :=
  rfl

theorem markedPerm_symm_apply {D : MarkedVarData} (ξ : MarkedState D) :
    (markedPerm D).symm ξ = ⟨ξ.ρ, crossingSuccessor (D.lAt ξ.ρ) (D.bAt ξ.ρ) ξ.state⟩ :=
  rfl

@[simp] theorem markedAt_zero {D : MarkedVarData} (ξ : MarkedState D) : markedAt D ξ 0 = ξ := by
  simp [markedAt]

theorem markedAt_add {D : MarkedVarData} (ξ : MarkedState D) (m n : ℤ) :
    markedAt D ξ (m + n) = markedAt D (markedAt D ξ n) m := by
  simp only [markedAt, zpow_add, Equiv.Perm.mul_apply]

theorem markedAt_one {D : MarkedVarData} (ξ : MarkedState D) : markedAt D ξ 1 = markedPerm D ξ := by
  simp [markedAt]

theorem markedAt_neg_one {D : MarkedVarData} (ξ : MarkedState D) :
    markedAt D ξ (-1) = (markedPerm D).symm ξ := by
  simp [markedAt]

/-- The crossings keep the slope, the environment, the time and the level: the slope. -/
theorem markedAt_ρ {D : MarkedVarData} (ξ : MarkedState D) (n : ℤ) : (markedAt D ξ n).ρ = ξ.ρ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, markedAt_add, markedAt_one]
    exact ih
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm, markedAt_add, markedAt_neg_one]
    exact ih

theorem markedAt_ω {D : MarkedVarData} (ξ : MarkedState D) (n : ℤ) : (markedAt D ξ n).ω = ξ.ω := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, markedAt_add, markedAt_one]
    exact ih
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm, markedAt_add, markedAt_neg_one]
    exact ih

theorem markedAt_t {D : MarkedVarData} (ξ : MarkedState D) (n : ℤ) : (markedAt D ξ n).t = ξ.t := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, markedAt_add, markedAt_one]
    exact ih
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm, markedAt_add, markedAt_neg_one]
    exact ih

theorem markedAt_s {D : MarkedVarData} (ξ : MarkedState D) (n : ℤ) : (markedAt D ξ n).s = ξ.s := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, markedAt_add, markedAt_one]
    exact ih
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm, markedAt_add, markedAt_neg_one]
    exact ih

@[simp] theorem markedZ_zero {D : MarkedVarData} (ξ : MarkedState D) : markedZ D ξ 0 = 0 := by
  simp [markedZ]

theorem markedIter_zero {D : MarkedVarData} (ξ : MarkedState D) : markedIter D 0 ξ = ξ := by
  simp [markedIter]

theorem markedIter_of_nonneg {D : MarkedVarData} {n : ℤ} (hn : 0 ≤ n) (ξ : MarkedState D) :
    markedIter D n ξ = (markedStep D)^[n.toNat] ξ := by
  simp [markedIter, hn]

theorem markedIter_of_neg {D : MarkedVarData} {n : ℤ} (hn : n < 0) (ξ : MarkedState D) :
    markedIter D n ξ = (markedBack D)^[(-n).toNat] ξ := by
  simp [markedIter, not_le.2 hn]

theorem markedSigmaPlus_subset_markedSigma (P : Measure Config) (μ : PlaneNorm) (J : Chart) (O : OneSided) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) :
    markedSigmaPlus P μ J O Ms Xint D ⊆ markedSigma P μ J O Ms Xint D :=
  fun _ h => h.1

theorem markedGood_subset_markedSigmaPlus (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart)
    (O : OneSided) (Ms : ℝ) (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) :
    markedGood P μ C J O Ms Xint D G ⊆ markedSigmaPlus P μ J O Ms Xint D :=
  fun _ h => h.1

theorem markedSplitPlus_subset_markedGood (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart)
    (O : OneSided) (Ms : ℝ) (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) :
    markedSplitPlus P μ C J O Ms Xint D G ⊆ markedGood P μ C J O Ms Xint D G :=
  fun _ h => h.1

theorem markedSplitMinus_subset_markedGood (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart)
    (O : OneSided) (Ms : ℝ) (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) :
    markedSplitMinus P μ C J O Ms Xint D G ⊆ markedGood P μ C J O Ms Xint D G :=
  sdiff_subset

theorem disjoint_markedSplitPlus_markedSplitMinus (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart)
    (O : OneSided) (Ms : ℝ) (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) :
    Disjoint (markedSplitPlus P μ C J O Ms Xint D G) (markedSplitMinus P μ C J O Ms Xint D G) :=
  disjoint_sdiff_right

theorem markedSplit_true (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) :
    markedSplit P μ C J O Ms Xint D G true = markedSplitPlus P μ C J O Ms Xint D G :=
  rfl

theorem markedSplit_false (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) :
    markedSplit P μ C J O Ms Xint D G false = markedSplitMinus P μ C J O Ms Xint D G :=
  rfl

/-- The printed higher endpoint is above the level and the lower endpoint below it, at every crossing. -/
theorem profile_markedXPlus_lt_lt_markedXMinus {D : MarkedVarData} (ξ : MarkedState D) (n : ℤ) :
    Profile (D.bAt ξ.ρ) ξ.ω ξ.t (markedXPlus D ξ n) < ξ.s ∧
      ξ.s < Profile (D.bAt ξ.ρ) ξ.ω ξ.t (markedXMinus D ξ n) := by
  have h := (markedAt D ξ n).outgoing
  rw [markedAt_ρ, markedAt_ω, markedAt_t, markedAt_s] at h
  exact ⟨h.2, h.1⟩

end AhlbergHoffman.A2.PartF
