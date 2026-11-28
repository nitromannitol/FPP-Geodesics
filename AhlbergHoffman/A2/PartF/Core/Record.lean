/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core.Return
public import AhlbergHoffman.A2.PartF.Core.Crossing

/-!
# Zero-drift recurrence, the contour bigeodesic, record returns and the defect (main theorem, last steps of the proof)

Definitions for the last two steps of the proof of the main theorem (the variation-parametrization lemma and its graph `𝒢_{ρ,u}` are only background).
This module is the instance on `MarkedState D` (the marked crossing states of `Crossing.lean`, with `S = markedStep`,
`S⁻¹ = markedBack`) of the corresponding definitions of the proof of the corresponding theorem of the stationary
case (`PartE/Core/Return.lean` and `PartE/Core/Contour.lean`), which are typed on `PartE.CrossState D` and cannot be
applied to `MarkedState D`.

The sign `ι ∈ {+, -}` (the choice of the exterior reference family `(G_ref, B_ref) = (G_{ρι}, B_{ρι})`) and the
side `σ ∈ {-, +}` are `Bool`s: `true` is `+`, `false` is `-`. The data of the slopes and graphs are those of
`Variation.lean` (`C : Canon`, `J : Chart`, `O : OneSided`, `D : MarkedVarData`, `G : MarkedArrows`, the arrow field of
the graphs `𝒢_{ρ,u}`); `P μ Ms Xint` are the data of `markedSigma`; `M` is the current of `IsMarkedCurrent`.

**Domains (no junk values).** The objects `g_n^σ`, `u_σ`, `f`, `ℓ_k` exist only where `t^±` is defined, i.e. on the
domain `markedSideDomain σ ξ` (`K_ρ(ω) ∩ [t, 𝔏_ρ(ω)] ≠ ∅` for `σ = -`, `K_ρ(ω) ∩ [0, t] ≠ ∅` for `σ = +`; the domain
holds everywhere on `Σ_var` because `0, 𝔏_ρ ∈ K_ρ`, the variation-parametrization lemma, proved separately). Two forms are used:
* a **proof argument** `h : markedSideDomain σ ξ` for functions of one state (`markedSideRay`, `markedSideTime`,
  `markedDrift`, `markedLineSucc`, `markedLineVertex`, `markedStepCocycle`, `markedRecordStep`, `markedRecordDefect`);
* the **existential form** inside the set-builder for the sets and for the objects that evaluate the domain at other
  states (`Λ_*^σ`, hence `y_0(S^n χ)`, `w_n`, `Σ_σ`, `U`, `Ũ`): `markedLimInf` is
  `{v | ∃ h : markedSideDomain σ ξ, ∀ᶠ N in atTop, v ∈ range (g^σ_{-N}(ξ))}`. By proof irrelevance this is the
  set `liminf_N V(g^σ_{-N}(χ))` when the domain holds and `∅` otherwise, and `Σ_σ` requires the domain through the
  nonemptiness of `Λ_*^σ`.

**Reused generic objects, unchanged.** `PartE.recurrentPart` (the two-sided Poincaré-recurrent part), `PartE.returnTime`
(`r_U = min {k ≥ 1 : T^k x ∈ U}`), `PartE.inducedMap` (`S_U = S^{r_U}`), `PartE.backReturnTime`, `PartE.inducedBack`
(`S_U⁻¹`), `PartE.returnIndex` (the two-sided return times `n_m`), `PartE.vertexKey`, `PartE.firstVertex` (the first
vertex in `‖·‖₁` then lexicographic order), `PartE.stepDist` (the signed step distance along an arrow field),
`PartE.fieldRay`/`markedRay` (trajectories of `𝒢_{ρ,u}`). Their conventions are kept: `PartE.firstVertex ∅ = 0`
and `PartE.returnTime T U x = 0` when there is no return (`sInf ∅ = 0`), and `PartE.stepDist d x y = 0` when neither of
`x`, `y` lies on the `d`-trajectory of the other; they are used only where the minimum exists and where `w_0`,
`w_{n_m}` lie on `L_*(χ)` (on the recurrent cross-section). In particular, on `Σ_σ`:
`S_U = PartE.inducedMap (markedStep D) U`, `n_m = PartE.returnIndex (markedStep D) (markedBack D) U ξ m`, `r_Ũ =
PartE.returnTime (markedStep D) Ũ`, `S_Ũ = PartE.inducedMap (markedStep D) Ũ`, with `U = markedCrossSection …` and
`Ũ = markedRecordSet …`.

Definitions:
* `markedSideDomain`, `markedSideTime`, `markedSideRay` — the domain, `u_σ(χ)` and `g_n^σ`;
* `markedDrift` — `f(χ) = (b_{ρ,t^+} - B_ref)(x̃_0^-, x̃_{-1}^-)`;
* `markedBoundedSet` — `U_M^0`;
* `markedLimInf`, `markedSigmaSide`, `markedSideMeasure`, `markedLineSucc` — `Λ_*^σ(χ)`, `Σ_σ`, `P_σ` and the successor
  along the bigeodesic `L_*^σ(χ)`;
* `markedY0`, `markedW`, `markedBase`, `markedCrossSection` — `y_0(χ)`, `w_n(χ)`, `{‖y_0‖₁ ≤ R₀}` and `U`;
* `markedStepCocycle` — `K_U^{(m)}(χ)`;
* `markedRecordSet`, `markedRecordMeasure`, `markedRecordIndex`, `markedRecordStep` — `Ũ`, `P_Ũ`, `m_Ũ`, `K_Ũ`;
* `markedLineVertex`, `refDefect`, `markedRecordDefect` — `ℓ_k(χ)`, `Δ_ref` and `D_Ũ(χ)`.

**Not defined here (witnesses and inline sums).** `M(χ)`, `N_k`, `M₀(χ) = 4M(χ) + 1`, `N_*(χ)`, `w_N`, `z_*`, `N_{k_j}`, `u_N`,
`u_*(v)` are witnesses of existential statements in the proof (the statements say `∃`); `ñ_q` and
`K̃_q` are Birkhoff sums `∑ i ∈ Finset.range q, … ∘ (S_Ũ)^[i]` that the statements write inline. The
almost-sure events (`Ω₅`, the `S`-invariant full subsets) are not defined; the topological facts (pockets, `∂Q_R`
criterion, Jordan separation) are replaced by their counterparts in the statements (cell form, see `Crossing.lean`).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour

/-! ### The sides `σ`: domain, time and rays (lines 774, 802) -/

/-- **The domain of `g_n^σ` and `u_σ`** at a state `ξ` with environment `ω`, slope `ρ` and time `t`:
for `σ = -` (`false`) the domain `K_ρ(ω) ∩ [t, 𝔏_ρ(ω)] ≠ ∅` of `t^+` (`tPlus`), for `σ = +` (`true`) the domain
`K_ρ(ω) ∩ [0, t] ≠ ∅` of `t^-` (`tMinus`). -/
def markedSideDomain (C : Canon) (J : Chart) (O : OneSided) (D : MarkedVarData) (σ : Bool) (ξ : MarkedState D) :
    Prop :=
  match σ with
  | true => (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty
  | false => (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty

/-- **`u_σ(χ)`**: `t^+` if `σ = -` (`false`), `t^-` if `σ = +` (`true`), at the time `t` of the state `χ`
(`tPlus`, `tMinus`; `h` is the domain, `markedSideDomain`). -/
noncomputable def markedSideTime (C : Canon) (J : Chart) (O : OneSided) (D : MarkedVarData) (σ : Bool)
    (ξ : MarkedState D) (h : markedSideDomain C J O D σ ξ) : ℝ :=
  match σ, h with
  | true, h => tMinus C J O ξ.ω ξ.ρ ξ.t h
  | false, h => tPlus D C J O ξ.ω ξ.ρ ξ.t h

/-- **`g_n^σ`**: `g_n^-` for `σ = -` (`false`, `markedLeftRay`, the trajectory of `𝒢_{ρ,t^+}` from
`x̃_n^-`) and `g_n^+` for `σ = +` (`true`, `markedRightRay`, the trajectory of `𝒢_{ρ,t^-}` from `x̃_n^+`); `n ∈ ℤ` and
`h` is the domain (`markedSideDomain`). -/
noncomputable def markedSideRay (C : Canon) (J : Chart) (O : OneSided) (D : MarkedVarData) (G : MarkedArrows)
    (σ : Bool) (ξ : MarkedState D) (n : ℤ) (h : markedSideDomain C J O D σ ξ) : Ray :=
  match σ, h with
  | true, h => markedRightRay C J O D G ξ n h
  | false, h => markedLeftRay C J O D G ξ n h

/-! ### The drift observable and the bounded sets (lines 794–796) -/

/-- **`f(χ) = (b_{ρ,t^+} - B_ref)(x̃_0^-, x̃_{-1}^-)`** on `Σ_var^{(ι)}`, with `B_ref = B_{ρι} =
refCocycle O ι ρ ω` (the exterior reference cocycle) and `b_{ρ,t^+} = D.b ω ρ (t^+)`; `h` is the domain
`K_ρ(ω) ∩ [t, 𝔏_ρ(ω)] ≠ ∅` of `t^+` (`tPlus`). -/
noncomputable def markedDrift (C : Canon) (J : Chart) (O : OneSided) (D : MarkedVarData) (ι : Bool)
    (ξ : MarkedState D) (h : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty) : ℝ :=
  D.b ξ.ω ξ.ρ (tPlus D C J O ξ.ω ξ.ρ ξ.t h) (markedXMinus D ξ 0) (markedXMinus D ξ (-1)) -
    refCocycle O ι ξ.ρ ξ.ω (markedXMinus D ξ 0) (markedXMinus D ξ (-1))

/-- **`U_M^0 = {χ ∈ Σ_var^{(ι)} : T_ω(x̃_0^-, x̃_0^+) ≤ M}`**, `M ∈ ℕ`; `T_ω` is `passageTime`. -/
def markedBoundedSet (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) (ι : Bool) (M : ℕ) :
    Set (MarkedState D) :=
  {ξ | ξ ∈ markedSplit P μ C J O Ms Xint D G ι ∧
    (passageTime ξ.ω (markedXMinus D ξ 0) (markedXPlus D ξ 0) : ℝ) ≤ M}

/-! ### The contour bigeodesic `L_*^σ(χ)`, `Σ_σ` and `P_σ` (lines 802–805) -/

/-- **`Λ_*^σ(χ) = liminf_{N → ∞} V(g_{-N}^σ(χ))`**: the vertices lying on `g_{-N}^σ(χ)` for all large
`N` (`⋃_{N₀} ⋂_{N ≥ N₀}`). Existential form for the domain (see the module docstring): the set is `∅` unless
`markedSideDomain σ ξ` holds. -/
def markedLimInf (C : Canon) (J : Chart) (O : OneSided) (D : MarkedVarData) (G : MarkedArrows) (σ : Bool)
    (ξ : MarkedState D) : Set Vertex :=
  {v | ∃ h : markedSideDomain C J O D σ ξ,
    ∀ᶠ N : ℕ in atTop, v ∈ range (markedSideRay C J O D G σ ξ (-(N : ℤ)) h)}

/-- **`Σ_σ = {χ ∈ Σ_var^{(ι)} : Λ_*^σ(χ) ≠ ∅}`**, `Σ_var^{(ι)} = markedSplit … ι`. -/
def markedSigmaSide (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) (ι σ : Bool) :
    Set (MarkedState D) :=
  {ξ | ξ ∈ markedSplit P μ C J O Ms Xint D G ι ∧ (markedLimInf C J O D G σ ξ).Nonempty}

/-- **`P_σ = P_ι(· | Σ_σ)`**: the conditional measure of `P_ι = markedSplitMeasure …` (normalized by
`P_ι(Σ_σ)`, whose positivity is the choice of `σ` in the proof, a hypothesis of the statements that use `P_σ`). -/
noncomputable def markedSideMeasure (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided)
    (Ms : ℝ) (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) (M : Measure (MarkedState D))
    (ι σ : Bool) : Measure (MarkedState D) :=
  (markedSplitMeasure P μ C J O Ms Xint D G M ι)[|markedSigmaSide P μ C J O Ms Xint D G ι σ]

/-- The trajectory of the graph `𝒢_{ρ,u_σ}` has adjacent consecutive vertices (the trajectory of an arrow field,
`PartE.fieldRay_adj`). -/
theorem markedRay_adj (G : MarkedArrows) (ω : Config) (ρ : Slope) (u : ℝ) (x : Vertex) (k : ℕ) :
    grid.Adj (markedRay G ω ρ u x k) (markedRay G ω ρ u x (k + 1)) :=
  PartE.fieldRay_adj (fun ω' u' => G ω' ρ u') ω u x k

/-- **The successor along `L_*^σ(χ)`** ("the unique `𝒢_{ρ,u_σ}`-successor in `Λ_*^σ(χ)`"): the first step of
the trajectory of `𝒢_{ρ,u_σ}` from `v`, i.e. the arrow of `𝒢_{ρ,u_σ(χ)}(ω)` at `v` (`PartE.lineSucc`); the bigeodesic
`L_*^σ(χ)` is the vertex set `Λ_*^σ(χ)` oriented by this map (that it is a single oriented bigeodesic is proved
separately). `h` is the domain of `u_σ`. -/
noncomputable def markedLineSucc (C : Canon) (J : Chart) (O : OneSided) (D : MarkedVarData) (G : MarkedArrows)
    (σ : Bool) (ξ : MarkedState D) (h : markedSideDomain C J O D σ ξ) (v : Vertex) : Vertex :=
  markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) v 1

/-! ### `y_0`, `w_n`, the cross-section `U` and the step cocycle (line 805) -/

/-- **`y_0(χ)`**: the first vertex of `V(L_*(χ)) = Λ_*^σ(χ)` in the enumeration of `ℤ²` by nondecreasing
`‖y‖₁`, ties broken lexicographically (`PartE.firstVertex`; `0` if `Λ_*^σ(χ) = ∅`, where it is not used). -/
noncomputable def markedY0 (C : Canon) (J : Chart) (O : OneSided) (D : MarkedVarData) (G : MarkedArrows)
    (σ : Bool) (ξ : MarkedState D) : Vertex :=
  PartE.firstVertex (markedLimInf C J O D G σ ξ)

/-- **`w_n(χ) = z_n(χ) + y_0(S^n χ)`**, `n ∈ ℤ`: `z_n = markedZ` and `S^n = markedIter`. -/
noncomputable def markedW (C : Canon) (J : Chart) (O : OneSided) (D : MarkedVarData) (G : MarkedArrows)
    (σ : Bool) (ξ : MarkedState D) (n : ℤ) : Vertex :=
  markedZ D ξ n + markedY0 C J O D G σ (markedIter D n ξ)

/-- **`{χ ∈ Σ_σ : ‖y_0(χ)‖₁ ≤ R₀}`**, `R₀ ∈ ℕ`. -/
def markedBase (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) (ι σ : Bool) (R₀ : ℕ) :
    Set (MarkedState D) :=
  {ξ | ξ ∈ markedSigmaSide P μ C J O Ms Xint D G ι σ ∧
    (markedY0 C J O D G σ ξ).1.natAbs + (markedY0 C J O D G σ ξ).2.natAbs ≤ R₀}

/-- **The cross-section `U`**: the two-sided Poincaré-recurrent part (`PartE.recurrentPart`) under `S`
(with inverse `S⁻¹`) of `{χ ∈ Σ_σ : ‖y_0(χ)‖₁ ≤ R₀}` (`markedBase`). -/
def markedCrossSection (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) (ι σ : Bool) (R₀ : ℕ) :
    Set (MarkedState D) :=
  PartE.recurrentPart (markedStep D) (markedBack D) (markedBase P μ C J O Ms Xint D G ι σ R₀)

/-- **The step cocycle `K_U^{(m)}(χ)`**, `m ∈ ℤ`: the signed step distance (`PartE.stepDist`; `0` off the
common trajectories, where it is not used) along the trajectories of `𝒢_{ρ,u_σ}`, i.e. along `L_*(χ)`, from
`w_0(χ)` to `w_{n_m(χ)}(χ)`, where `n_m(χ)` is the `m`-th two-sided return time to `U` (`PartE.returnIndex`). `h` is the
domain of `u_σ` at `χ` (the line field of `L_*(χ)`). -/
noncomputable def markedStepCocycle (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided)
    (Ms : ℝ) (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) (ι σ : Bool) (R₀ : ℕ)
    (ξ : MarkedState D) (h : markedSideDomain C J O D σ ξ) (m : ℤ) : ℤ :=
  PartE.stepDist (fun v => PartE.unitStep (G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) v))
    (markedW C J O D G σ ξ 0)
    (markedW C J O D G σ ξ
      (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xint D G ι σ R₀) ξ m))

/-! ### The record-return set `Ũ`, `m_Ũ`, `K_Ũ` and the defect `D_Ũ` (lines 807–813) -/

/-- **The record-return set `Ũ = {χ ∈ U : K_U^{(m)}(χ) ≥ 1 for all m ≥ 1}`**. Existential form for the
domain of `u_σ` at `χ` (which holds on `U ⊆ Σ_σ`, so on its natural domain this is the set above). -/
def markedRecordSet (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) (ι σ : Bool) (R₀ : ℕ) :
    Set (MarkedState D) :=
  {ξ | ξ ∈ markedCrossSection P μ C J O Ms Xint D G ι σ R₀ ∧
    ∃ h : markedSideDomain C J O D σ ξ, ∀ m : ℕ, 1 ≤ m → 1 ≤ markedStepCocycle P μ C J O Ms Xint D G ι σ R₀ ξ h m}

/-- **`P_Ũ = P_σ(· ∩ Ũ) / P_σ(Ũ)`**: the conditional measure of `P_σ = markedSideMeasure …` on `Ũ`
(`ProbabilityTheory.cond`, normalized by `P_σ(Ũ)`, whose positivity is proved separately). -/
noncomputable def markedRecordMeasure (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided)
    (Ms : ℝ) (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) (M : Measure (MarkedState D))
    (ι σ : Bool) (R₀ : ℕ) : Measure (MarkedState D) :=
  (markedSideMeasure P μ C J O Ms Xint D G M ι σ)[|markedRecordSet P μ C J O Ms Xint D G ι σ R₀]

/-- **`m_Ũ(χ)`**: the least `m ≥ 1` with `S_U^m χ ∈ Ũ` (`PartE.returnTime` of the first-return map
`S_U = PartE.inducedMap (markedStep D) U` to `Ũ`), so that `S_Ũ χ = S_U^{m_Ũ(χ)} χ`. -/
noncomputable def markedRecordIndex (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided)
    (Ms : ℝ) (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) (ι σ : Bool) (R₀ : ℕ)
    (ξ : MarkedState D) : ℕ :=
  PartE.returnTime
    (PartE.inducedMap (markedStep D) (markedCrossSection P μ C J O Ms Xint D G ι σ R₀))
    (markedRecordSet P μ C J O Ms Xint D G ι σ R₀) ξ

/-- **`K_Ũ(χ) = K_U^{(m_Ũ(χ))}(χ)`**; `h` is the domain of `u_σ` at `χ`. -/
noncomputable def markedRecordStep (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided)
    (Ms : ℝ) (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) (ι σ : Bool) (R₀ : ℕ)
    (ξ : MarkedState D) (h : markedSideDomain C J O D σ ξ) : ℤ :=
  markedStepCocycle P μ C J O Ms Xint D G ι σ R₀ ξ h (markedRecordIndex P μ C J O Ms Xint D G ι σ R₀ ξ)

/-- **`ℓ_k(χ)`**, `k ≥ 0`, `ℓ_0 = w_0`: the vertices of the trajectory of `𝒢_{ρ,u_σ}` from `w_0(χ)`,
i.e. the vertices of `L_*(χ)` from `w_0` (`ℓ_k` is also defined for `k < 0` on paper; only `k ≥ 0` enters `D_Ũ`). `h` is the
domain of `u_σ`. -/
noncomputable def markedLineVertex (C : Canon) (J : Chart) (O : OneSided) (D : MarkedVarData) (G : MarkedArrows)
    (σ : Bool) (ξ : MarkedState D) (h : markedSideDomain C J O D σ ξ) (k : ℕ) : Vertex :=
  markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) (markedW C J O D G σ ξ 0) k

/-- **`Δ_ref(x, y; ω) = ω_{x,y} - B_ref^ω(x, y)`** on a lattice edge `{x, y}`, with
`B_ref = B_{ρι} = refCocycle O ι ρ ω`; `h` is the adjacency of `x` and `y`. -/
noncomputable def refDefect (O : OneSided) (ι : Bool) (ρ : Slope) (ω : Config) (x y : Vertex) (h : grid.Adj x y) :
    ℝ :=
  (ω ⟨s(x, y), h⟩ : ℝ) - refCocycle O ι ρ ω x y

/-- **The defect `D_Ũ(χ) = ∑_{k=0}^{K_Ũ(χ)-1} Δ_ref(ℓ_k, ℓ_{k+1}; ω)`**, the sum over
`k < K_Ũ(χ)` along the vertices of `L_*(χ)` from `w_0(χ)`. It is defined on `Ũ`, where `K_Ũ(χ) ≥ 1`; off `Ũ` the
sum over `Finset.range K_Ũ(χ).toNat` is empty for `K_Ũ(χ) ≤ 0` (it is not used there). `h` is the domain of
`u_σ`. -/
noncomputable def markedRecordDefect (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided)
    (Ms : ℝ) (Xint : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows) (ι σ : Bool) (R₀ : ℕ)
    (ξ : MarkedState D) (h : markedSideDomain C J O D σ ξ) : ℝ :=
  ∑ k ∈ Finset.range (markedRecordStep P μ C J O Ms Xint D G ι σ R₀ ξ h).toNat,
    refDefect O ι ξ.ρ ξ.ω (markedLineVertex C J O D G σ ξ h k) (markedLineVertex C J O D G σ ξ h (k + 1))
      (markedRay_adj G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) (markedW C J O D G σ ξ 0) k)

/-! ### Basic API -/

variable {C : Canon} {J : Chart} {O : OneSided} {D : MarkedVarData} {G : MarkedArrows}

theorem markedSideTime_false (ξ : MarkedState D)
    (h : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty) :
    markedSideTime C J O D false ξ h = tPlus D C J O ξ.ω ξ.ρ ξ.t h :=
  rfl

theorem markedSideTime_true (ξ : MarkedState D) (h : (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty) :
    markedSideTime C J O D true ξ h = tMinus C J O ξ.ω ξ.ρ ξ.t h :=
  rfl

theorem markedSideRay_false (ξ : MarkedState D) (n : ℤ)
    (h : (varNodes C J O ξ.ω ξ.ρ ∩ Icc ξ.t (D.L ξ.ω ξ.ρ)).Nonempty) :
    markedSideRay C J O D G false ξ n h = markedLeftRay C J O D G ξ n h :=
  rfl

theorem markedSideRay_true (ξ : MarkedState D) (n : ℤ) (h : (varNodes C J O ξ.ω ξ.ρ ∩ Icc 0 ξ.t).Nonempty) :
    markedSideRay C J O D G true ξ n h = markedRightRay C J O D G ξ n h :=
  rfl

theorem mem_markedLimInf {σ : Bool} {ξ : MarkedState D} {v : Vertex} :
    v ∈ markedLimInf C J O D G σ ξ ↔ ∃ h : markedSideDomain C J O D σ ξ,
      ∀ᶠ N : ℕ in atTop, v ∈ range (markedSideRay C J O D G σ ξ (-(N : ℤ)) h) :=
  Iff.rfl

theorem markedSigmaSide_subset_markedSplit (P : Measure Config) (μ : PlaneNorm) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (ι σ : Bool) :
    markedSigmaSide P μ C J O Ms Xint D G ι σ ⊆ markedSplit P μ C J O Ms Xint D G ι :=
  fun _ h => h.1

theorem markedBase_subset_markedSigmaSide (P : Measure Config) (μ : PlaneNorm) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (ι σ : Bool) (R₀ : ℕ) :
    markedBase P μ C J O Ms Xint D G ι σ R₀ ⊆ markedSigmaSide P μ C J O Ms Xint D G ι σ :=
  fun _ h => h.1

theorem markedCrossSection_subset_markedBase (P : Measure Config) (μ : PlaneNorm) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (ι σ : Bool) (R₀ : ℕ) :
    markedCrossSection P μ C J O Ms Xint D G ι σ R₀ ⊆ markedBase P μ C J O Ms Xint D G ι σ R₀ :=
  PartE.recurrentPart_subset _

theorem markedRecordSet_subset_markedCrossSection (P : Measure Config) (μ : PlaneNorm) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (ι σ : Bool) (R₀ : ℕ) :
    markedRecordSet P μ C J O Ms Xint D G ι σ R₀ ⊆ markedCrossSection P μ C J O Ms Xint D G ι σ R₀ :=
  fun _ h => h.1

end AhlbergHoffman.A2.PartF
