/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core.Flow
public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.Statements.IsBusemann
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# The conditional empirical cocycle mixtures in the non-affinity argument

Definitions for the proof of non-affinity of Busemann functions in a corner gap, used by
`Obligations/NonAffine.lean`: the space of cocycle/arrow pairs and its shifts, the affine event
`E_aff` and a measurable selection of its constant `Λ`, the mixtures `Q_m^#`, the properties of
their limits, the test functions `Φ_k` and the squeeze terms.

Domains and versions. The Busemann function `B_{h(ω)}` is the relation `IsBusemann ω (H ω 0) B` (it
exists when `h(ω)` is a ray). `busemannVersion` is a measurable version, an auxiliary object: the `limsup` of the
defining sequence, equal to `B_{h(ω)}` wherever that limit exists (`busemannVersion_eq_of_isBusemann`).
`affineLambda` is a measurable selection of `Λ`, defined
for `L_m → ∞` and `Δ_J(w₀) > 0` (its two arguments) with the version in place of `B_{h(ω)}`. `CocycleSpace` is an
ambient space containing the closed subset `𝒞` of cocycle/arrow pairs (see its docstring). `affineEvent` is written for any
`H`, `B`, `L`; it has its intended meaning for an all-root family `H` and `L_m → ∞`, the hypotheses under which the
statements use it.

The conditioning constructions take their domains as arguments. The mixture `empMixture` (`Q_m^#`) needs
a probability measure `P`, Borel `H` and `B` (then the empirical points are Borel, `measurable_empPoint`) and a
Borel conditioning set `S` of positive mass `q = (P ⊗ Unif(K_N))(S) > 0` (finite: `q ≤ 1`,
`prod_uniformBox_apply_le_one`); on this domain it is given by the defining formula on every Borel set (`empMixture_apply`).
`IsMixtureLimit` takes the same domain for every mixture of the sequence. The conditional mean `lamMean` (`λ_m`)
needs a probability measure `P`, a Borel `S` with `q > 0` and a `Λ` integrable on `S` (`Λ` is Borel
with values in `[λ₁, λ₂]` on `S`, which gives integrability: `integrableOn_comp_fst_of_mem_Icc`). The argument has
`q_m ≥ q_* > 0`; the statements pass the positive masses from that bound.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace AhlbergHoffman.A2.PartD

/-- The ambient Polish space `ℝ^{ℤ²×ℤ²} × (ℤ²)^{ℤ²}` of cocycle/arrow pairs `(b, d)`, the arrow field being the
field of displacements `d x` (`arrowPath d x`, `A2/Core/Arrows.lean`). It is not the space
`𝒞 ⊂ ℝ^{ℤ²×ℤ²} × {±e₁, ±e₂}^{ℤ²}` itself: `𝒞` is the closed subset of pairs with `b` additive and
`d x ∈ {±e₁, ±e₂}`. The laws on `Config × CocycleSpace` used here are carried by `Config × 𝒞` (the mixtures
`Q_m^#` almost surely when `H ω` is an all-root family of rays with Busemann cocycle `B ω`; a limit law with
`IsCalibratedGraphLaw`, which includes additivity and nearest-neighbour arrows), and for laws carried by the closed
set `Config × 𝒞` weak convergence and the Portmanteau bounds are the same in `𝒞` and in the ambient space. -/
abbrev CocycleSpace : Type := (ℤ × ℤ → ℤ × ℤ → ℝ) × (ℤ × ℤ → ℤ × ℤ)

/-- The shift of a cocycle/arrow pair: `(θ_z (b, d))(x, y) = b(x + z, y + z)`, `(θ_z d)(x) = d(x + z)`. -/
def cocycleShift (z : ℤ × ℤ) (c : CocycleSpace) : CocycleSpace :=
  (fun x y => c.1 (x + z) (y + z), fun x => c.2 (x + z))

/-- The joint shift `(ω, b, d) ↦ (θ_z ω, θ_z b, θ_z d)` on `Ω × 𝒞`. -/
def jointShift (z : ℤ × ℤ) (p : Config × CocycleSpace) : Config × CocycleSpace :=
  (latticeShift z p.1, cocycleShift z p.2)

/-- A measurable version of the Busemann function `B_{h(ω)}(x, y) = lim_k [T(x, h_k) - T(y, h_k)]` of
`h = H ω 0`, an auxiliary object: the `limsup` of the defining sequence (bounded by `T(x, y)` in
absolute value). It equals the Busemann function wherever the limit exists (`busemannVersion_eq_of_isBusemann`),
in particular when `h` is a ray; the Busemann function itself is the relation `IsBusemann`. -/
noncomputable def busemannVersion (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config) (x y : ℤ × ℤ) : ℝ :=
  limsup (fun k => (passageTime ω x (H ω 0 k) : ℝ) - (passageTime ω y (H ω 0 k) : ℝ)) atTop

/-- A measurable selection of the constant `Λ` of `E_aff`: `Λ(ω) := limsup_m (B_{h(ω)}(0, L_m w₀) - a(L_m w₀)) / (L_m Δ_J(w₀))`
for a fixed `w₀` with `Δ_J(w₀) > 0`, projected to `[0, 1]`, for `L_m → ∞` and `Δ_J(w₀) > 0` (the two arguments), with the
Busemann function replaced by its version `busemannVersion`. The `limsup` is taken in `EReal` and projected to `[0, 1]` there
(`+∞ ↦ 1`, `-∞ ↦ 0`). On `affineEvent` it is the constant of the event. -/
noncomputable def affineLambda (a b : Plane →L[ℝ] ℝ) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (L : ℕ → ℕ)
    (w₀ : ℤ × ℤ) (_ : Tendsto L atTop atTop) (_ : 0 < (b - a) (toPlane w₀)) (ω : Config) : ℝ :=
  (max 0 (min 1 (limsup (fun m => (((busemannVersion H ω 0 (L m • w₀) - a (toPlane (L m • w₀))) /
    ((L m : ℝ) * (b - a) (toPlane w₀)) : ℝ) : EReal)) atTop))).toReal

/-- The affine event `E_aff`, the event in the non-affinity statement: for some `Λ ∈ [0, 1]` the Busemann
function of `H ω 0` (which must exist) satisfies the affine estimate on the boxes `K_{3 L_m}`. It may be taken
inside `Ω_*` for `L_m → ∞`; the two versions differ by a `P`-null set. -/
def affineEvent (a b : Plane →L[ℝ] ℝ) (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (L : ℕ → ℕ) : Set Config :=
  {ω | ∃ Λ ∈ Icc (0 : ℝ) 1, ∃ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω (H ω 0) B ∧
    Tendsto (fun m => (⨆ z : (boxFinset (3 * L m) : Set (ℤ × ℤ)),
      |B 0 z - a (toPlane z) - Λ * (b - a) (toPlane z)|) / (L m : ℝ)) atTop (𝓝 0)}

/-- The point of `Ω × 𝒞` attached to the vertex `u`: `(θ_u ω, b^{(u)}, d^{(u)})` with
`b^{(u)}(x, y) = B(u + x, u + y)` and `d^{(u)}(x) = h(u + x; ω)_1 - (u + x)`, the displacement of the arrow of
`𝒢^{(u)}(x) = h(u + x; ω) - u`. -/
noncomputable def empPoint (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (ω : Config) (u : ℤ × ℤ) : Config × CocycleSpace :=
  (latticeShift u ω, (fun x y => B ω (u + x) (u + y), fun x => H ω (u + x) 1 - (u + x)))

/-- The conditional empirical cocycle mixture `Q_m^#` on its domain: `P` is a probability
measure, `H` and `B` are Borel (so the empirical points `(ω, U) ↦ empPoint H B ω (U + k)` are Borel,
`measurable_empPoint`), and the conditioning set `S ⊆ Ω × K_N` (the event `E_{**,m}` in the variables `(ω, U_N)`)
is Borel with positive mass `q = (P ⊗ Unif(K_N))(S) > 0` (one has `q_m ≥ q_* > 0`; `q ≤ 1`). Then
`Q^#(A) = q⁻¹ E_{P ⊗ Unif(K_N)}[1_S(ω, U) |K_N|⁻¹ ∑_{u ∈ U + K_N} 1_A(empPoint ω u)]` for every Borel `A`
(`empMixture_apply`). -/
noncomputable def empMixture (P : Measure Config) [IsProbabilityMeasure P] (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (_ : ∀ x k, Measurable fun ω => H ω x k) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (_ : ∀ x y, Measurable fun ω => B ω x y) (S : Set (Config × (ℤ × ℤ))) (_ : MeasurableSet S) (N : ℕ)
    (_ : 0 < (P.prod (uniformBox N)) S) : Measure (Config × CocycleSpace) :=
  ((P.prod (uniformBox N)) S)⁻¹ • (((boxFinset N).card : ℝ≥0∞)⁻¹ •
    ∑ k ∈ boxFinset N, ((P.prod (uniformBox N)).restrict S).map fun p => empPoint H B p.1 (p.2 + k))

/-- `Q` is a weak limit along `φ` of the mixtures `Q_{L_{φ m}}^#` for the sets `S_{φ m}` (bounded continuous
test functions), on the domain of the mixtures: `P` is a probability measure, `H`, `B` and every
`S_m` are Borel, and every `S_m` has positive mass for `P ⊗ Unif(K_{L_m})` (one has `q_m ≥ q_* > 0`). -/
def IsMixtureLimit (P : Measure Config) [IsProbabilityMeasure P] (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hHm : ∀ x k, Measurable fun ω => H ω x k) (B : Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hBm : ∀ x y, Measurable fun ω => B ω x y) (S : ℕ → Set (Config × (ℤ × ℤ))) (hS : ∀ m, MeasurableSet (S m))
    (L : ℕ → ℕ) (hq : ∀ m, 0 < (P.prod (uniformBox (L m))) (S m)) (φ : ℕ → ℕ)
    (Q : Measure (Config × CocycleSpace)) : Prop :=
  ∀ f : BoundedContinuousFunction (Config × CocycleSpace) ℝ,
    Tendsto (fun m => ∫ x, f x ∂(empMixture P H hHm B hBm (S (φ m)) (hS (φ m)) (L (φ m)) (hq (φ m)))) atTop
      (𝓝 (∫ x, f x ∂Q))

/-- `Q` is `ℤ²`-stationary under the joint shifts with `Ω`-marginal `P`. -/
def IsStationaryLaw (P : Measure Config) (Q : Measure (Config × CocycleSpace)) : Prop :=
  Q.map Prod.fst = P ∧ ∀ z : ℤ × ℤ, Q.map (jointShift z) = Q

/-- `Q`-almost surely the coordinate cocycle is an additive dominated recovering cocycle, the arrow field
selects tight successors (`b(x, x + d x) = ω_{x, x + d x}`), and every arrow path is a geodesic ray, i.e. the
arrow field is a compatible geodesic graph calibrated by `b`. -/
def IsCalibratedGraphLaw (Q : Measure (Config × CocycleSpace)) : Prop :=
  ∀ᵐ p ∂Q, IsCocycle p.2.1 ∧ IsDominated p.1 p.2.1 ∧ IsRecovering p.1 p.2.1 ∧
    (∀ x, IsTightSuccessor p.1 p.2.1 x (x + p.2.2 x)) ∧ ∀ x, arrowPath p.2.2 x ∈ rays p.1 x

/-- The coordinates `(r(e₁), r(e₂))` of a linear functional, which determine it. -/
noncomputable def slopeCoords (r : Plane →L[ℝ] ℝ) : ℝ × ℝ := (r (toPlane (1, 0)), r (toPlane (0, 1)))

/-- The conditional mean `λ_m = q_m⁻¹ E[1_{S} Λ]` of `Λ` on `S ⊆ Ω × K_N` on its domain: `P` is a
probability measure, `S` is Borel with `q_m = (P ⊗ Unif(K_N))(S) > 0` (one has `q_m ≥ q_* > 0`; `q_m ≤ 1`),
and `Λ` is integrable on `S` (`Λ` is Borel with values in `[λ₁, λ₂]` on `S`,
`integrableOn_comp_fst_of_mem_Icc`). -/
noncomputable def lamMean (P : Measure Config) [IsProbabilityMeasure P] (Lam : Config → ℝ)
    (S : Set (Config × (ℤ × ℤ))) (_ : MeasurableSet S) (N : ℕ) (_ : 0 < (P.prod (uniformBox N)) S)
    (_ : IntegrableOn (fun p => Lam p.1) S (P.prod (uniformBox N))) : ℝ :=
  ((P.prod (uniformBox N)) S).toReal⁻¹ * ∫ p in S, Lam p.1 ∂(P.prod (uniformBox N))

/-- The test function `Φ_k(ξ_k(ω̃), 𝒢̃)` in the variables `(ω̃, b, d)`:
`u_a 1{𝒢̃(0)[0,k] = G_a(0)[0,k]} + u_b 1{𝒢̃(0)[0,k] = G_b(0)[0,k] ≠ G_a(0)[0,k]}` with
`u_a = M_0[Γ⋆, G_a(0)]`, `u_b = M_0[Γ⋆, G_b(0))`. -/
noncomputable def phiK (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (Gm Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (k : ℕ) (x : Config × CocycleSpace) : ℝ :=
  open Classical in
  if pathPrefix (arrowPath x.2.2 0) k = pathPrefix (Ga x.1 0) k then
    cutMass (M x.1 0) x.1 0 (Gm x.1 0) (Ga x.1 0)
  else if pathPrefix (arrowPath x.2.2 0) k = pathPrefix (Gb x.1 0) k then
    cutMassLT (M x.1 0) x.1 0 (Gm x.1 0) (Gb x.1 0)
  else 0

/-- The exceptional set of the squeeze: the `k`-prefixes of `G_{-a}(0), G_a(0), G_b(0)` are
not pairwise distinct, or the `k`-prefix of `𝒢̃(0)` is neither that of `G_a(0)` nor that of `G_b(0)`. -/
def badK (Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (k : ℕ) : Set (Config × CocycleSpace) :=
  {x | ¬ (pathPrefix (Gm x.1 0) k ≠ pathPrefix (Ga x.1 0) k ∧ pathPrefix (Ga x.1 0) k ≠ pathPrefix (Gb x.1 0) k ∧
      pathPrefix (Gm x.1 0) k ≠ pathPrefix (Gb x.1 0) k) ∨
    (pathPrefix (arrowPath x.2.2 0) k ≠ pathPrefix (Ga x.1 0) k ∧
      pathPrefix (arrowPath x.2.2 0) k ≠ pathPrefix (Gb x.1 0) k)}

/-- The mass `η_{s,k}(ω) = M_0^ω(Cyl_0(s[0, k]) \ {s})` of the squeeze, for the ray
`s = G(ω, 0)`. -/
noncomputable def etaStep (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config) (k : ℕ) : ℝ :=
  (((M ω 0) (cyl ω 0 (pathPrefix (G ω 0) k) \ {G ω 0} : Set (ℕ → ℤ × ℤ)) : ℝ≥0) : ℝ)

/-- The version `busemannVersion` is the Busemann function wherever the latter exists. -/
theorem busemannVersion_eq_of_isBusemann {H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {ω : Config}
    {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω (H ω 0) B) (x y : ℤ × ℤ) : busemannVersion H ω x y = B x y :=
  (hB x y).limsup_eq

/-- The shift of cocycle/arrow pairs is Borel (a permutation of coordinates). -/
theorem measurable_cocycleShift (z : ℤ × ℤ) : Measurable (cocycleShift z) := by
  unfold cocycleShift
  exact (Measurable.of_eval fun x => Measurable.of_eval fun y =>
      (measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst)).prodMk
    (Measurable.of_eval fun x => (measurable_pi_apply _).comp measurable_snd)

/-- The joint shift of `Ω × 𝒞` is Borel, so the stationarity of `IsStationaryLaw` is invariance under pushforward
along a Borel map. -/
theorem measurable_jointShift (z : ℤ × ℤ) : Measurable (jointShift z) := by
  unfold jointShift
  exact ((measurable_latticeShift z).comp measurable_fst).prodMk ((measurable_cocycleShift z).comp measurable_snd)

/-! ### The domains of the conditioning constructions -/

/-- The conditioning masses `q = (P ⊗ Unif(K_N))(S)` are at most `1`, in particular finite. -/
theorem prod_uniformBox_apply_le_one (P : Measure Config) [IsProbabilityMeasure P] (N : ℕ)
    (S : Set (Config × (ℤ × ℤ))) : (P.prod (uniformBox N)) S ≤ 1 := by
  have := isProbabilityMeasure_uniformBox N
  exact prob_le_one

/-- For Borel `H` and `B`, the empirical point `(ω, U) ↦ empPoint H B ω (U + k)` is Borel (countably many offsets
`U`; for fixed `U` each coordinate is Borel in `ω`). -/
theorem measurable_empPoint {H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hHm : ∀ x k, Measurable fun ω => H ω x k)
    {B : Config → ℤ × ℤ → ℤ × ℤ → ℝ} (hBm : ∀ x y, Measurable fun ω => B ω x y) (k : ℤ × ℤ) :
    Measurable fun p : Config × (ℤ × ℤ) => empPoint H B p.1 (p.2 + k) := by
  refine measurable_from_prod_countable_left fun U => ?_
  change Measurable fun ω : Config => (latticeShift (U + k) ω, ((fun x y => B ω (U + k + x) (U + k + y)),
    fun x => H ω (U + k + x) 1 - (U + k + x)))
  refine (measurable_latticeShift _).prodMk (Measurable.prodMk ?_ ?_)
  · exact Measurable.of_eval fun x => Measurable.of_eval fun y => hBm _ _
  · exact Measurable.of_eval fun x =>
      (Measurable.of_discrete (f := fun z : ℤ × ℤ => z - (U + k + x))).comp (hHm _ 1)

/-- On its domain `Q^#` is given on every Borel set `A` by
`Q^#(A) = q⁻¹ |K_N|⁻¹ ∑_{k ∈ K_N} (P ⊗ Unif(K_N))({(ω, U) ∈ S : empPoint ω (U + k) ∈ A})`, i.e.
`q⁻¹ E_{P ⊗ Unif(K_N)}[1_S(ω, U) |K_N|⁻¹ ∑_{u ∈ U + K_N} 1_A(empPoint ω u)]`. -/
theorem empMixture_apply (P : Measure Config) [IsProbabilityMeasure P] {H : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hHm : ∀ x k, Measurable fun ω => H ω x k) {B : Config → ℤ × ℤ → ℤ × ℤ → ℝ}
    (hBm : ∀ x y, Measurable fun ω => B ω x y) {S : Set (Config × (ℤ × ℤ))} (hS : MeasurableSet S) {N : ℕ}
    (hq : 0 < (P.prod (uniformBox N)) S) {A : Set (Config × CocycleSpace)} (hA : MeasurableSet A) :
    empMixture P H hHm B hBm S hS N hq A = ((P.prod (uniformBox N)) S)⁻¹ * (((boxFinset N).card : ℝ≥0∞)⁻¹ *
      ∑ k ∈ boxFinset N, (P.prod (uniformBox N)) ((fun p => empPoint H B p.1 (p.2 + k)) ⁻¹' A ∩ S)) := by
  simp only [empMixture, Measure.smul_apply, smul_eq_mul, Measure.coe_finsetSum, Finset.sum_apply]
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.map_apply (measurable_empPoint hHm hBm k) hA,
    Measure.restrict_apply (measurable_empPoint hHm hBm k hA)]

/-- A Borel `Λ` with values in `[λ₁, λ₂]` on a Borel `S` is integrable on `S` (the domain of `lamMean` in the
source's situation). -/
theorem integrableOn_comp_fst_of_mem_Icc (P : Measure Config) [IsProbabilityMeasure P] {Lam : Config → ℝ}
    (hLam : Measurable Lam) {S : Set (Config × (ℤ × ℤ))} (hS : MeasurableSet S) (N : ℕ) {l₁ l₂ : ℝ}
    (h : ∀ p ∈ S, Lam p.1 ∈ Icc l₁ l₂) : IntegrableOn (fun p => Lam p.1) S (P.prod (uniformBox N)) := by
  have := isProbabilityMeasure_uniformBox N
  exact Integrable.of_mem_Icc l₁ l₂ (hLam.comp measurable_fst).aemeasurable (ae_restrict_of_forall_mem hS h)

end AhlbergHoffman.A2.PartD
