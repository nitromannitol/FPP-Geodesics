/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core.Flow
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# The flow label `Ψ`

Definitions for the proof of the flow-label proposition, used by `Obligations/PsiSteps.lean` and
`Obligations/NonAffine.lean`.

Each object below has its natural domain:
* `StabGood Gm p` — the properties that define the event `Σ_good` at the point `p = (ω, φ)`;
* `IsPsiLimit φ u g x` — `ψ_φ(u, g) = x`: `g` is a nearest-neighbour path and the flow values on its
  directed edges converge to `x`. It is a relation because `ψ` is defined only where this limit exists;
* `phiMean κ ω u g h` — `Φ_ω(u, g) = ∫ ψ_φ(u, g) κ(ω, dφ)` for a Markov kernel `κ` (the instance
  argument `[IsMarkovKernel κ]`: `κ` is a regular conditional probability distribution), defined
  when `ψ_φ(u, g)` exists for `κ(ω)`-almost every `φ` (the argument `h`); its value lies in `[0, 1]`
  (`phiMean_nonneg`, `phiMean_le_one`);
* `fIndex`, `fOmega … h` — the index set of `F_ω(h)` and `F_ω(h)`, for a Markov kernel `κ`, defined
  when the index set is nonempty (the argument `h`); it is then the infimum of the index set (`isGLB_fOmega`) and
  lies in `[0, 1]` (`fOmega_mem_Icc`);
* `FlowAgrees` — the first assertion of the clause on rays in a gap in the flow-label statement; `hitSet` — `A_N(k; ω, U_N)`.

The flow value on a directed edge is `φ u e` for `e : DirEdge`; the edge `e⃗_n(g) = (g_{n-1}, g_n)` of a path is
written `e.1 = (g (n - 1), g n)`, which only an actual edge satisfies (no value is assigned to a pair of vertices
that is not an edge).

Version (an auxiliary object): `psiVersion φ u g`, the `limsup` of the flow values along `g`, used only as the
integrand of `phiMean`. It is a Borel function of `φ` with values in `[0, 1]` (`measurable_psiVersion`,
`psiVersion_nonneg`, `psiVersion_le_one`), hence integrable for every finite measure (`integrable_psiVersion`), and
it equals `ψ_φ(u, g)` wherever that limit exists (`psiVersion_eq_of_isPsiLimit`). So on its domain `phiMean` is the
integral of the almost everywhere defined `ψ`, which is integrable for the probability measure `κ(ω)`
(`integrable_of_isPsiLimit`, `phiMean_eq_integral`). On `Σ_good`, `ψ_φ(u, g)` exists for every ccw-isolated `g`
(`isPsiLimit_of_stabGood`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology unitInterval

namespace AhlbergHoffman.A2.PartD

/-- `ψ_φ(u, g) = x`: `g` is a nearest-neighbour path and the flow values `φ(u, e⃗_n(g))` on its
directed edges `e⃗_n(g) = (g_{n-1}, g_n)` converge to `x` (the `n`-th term of the sequence below is
`φ(u, e⃗_{n+1}(g))`; the shift does not change the limit). `ψ_φ(u, g)` is defined only where this limit
exists, so the relation is that domain together with the value; the value is unique. -/
def IsPsiLimit (φ : FlowSpace) (u : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (x : ℝ) : Prop :=
  ∃ hg : ∀ k, grid.Adj (g k) (g (k + 1)),
    Tendsto (fun n => ((φ u ⟨(g n, g (n + 1)), hg n⟩ : I) : ℝ)) atTop (𝓝 x)

open Classical in
/-- A measurable version of `ψ_φ(u, g)`, used only as the integrand of `phiMean`; it is not a source object. It is
the `limsup` of the flow values `φ(u, (g_n, g_{n+1}))`, a step of `g` that is not an edge counting `0`, and it
equals `ψ_φ(u, g)` wherever that limit exists (`psiVersion_eq_of_isPsiLimit`). -/
noncomputable def psiVersion (φ : FlowSpace) (u : ℤ × ℤ) (g : ℕ → ℤ × ℤ) : ℝ :=
  limsup (fun n => if h : grid.Adj (g n) (g (n + 1)) then ((φ u ⟨(g n, g (n + 1)), h⟩ : I) : ℝ) else 0) atTop

/-- `Φ_ω(u, g) = ∫ ψ_φ(u, g) κ(ω, dφ)` on its domain: `κ` is a Markov kernel (it is the regular conditional
probability distribution of `φ` given `ω`, so every `κ(ω)` is a probability
measure) and `ψ_φ(u, g)` exists for `κ(ω)`-almost every `φ` (this holds for `ω ∈ Ω_{**}` and `g` ccw-isolated,
where `κ(ω)(Σ_good) = 1`). The integrand is the version `psiVersion`, a Borel function of `φ` with values in
`[0, 1]`, integrable for `κ(ω)` (`integrable_psiVersion`) and equal to `ψ_φ(u, g)` almost everywhere on this
domain; so the value is the integral of the almost everywhere defined, integrable `ψ` (`integrable_of_isPsiLimit`,
`phiMean_eq_integral`), and it lies in `[0, 1]` (`phiMean_nonneg`, `phiMean_le_one`). -/
noncomputable def phiMean (κ : Kernel Config FlowSpace) [IsMarkovKernel κ] (ω : Config) (u : ℤ × ℤ)
    (g : ℕ → ℤ × ℤ) (_ : ∀ᵐ φ ∂(κ ω), ∃ x, IsPsiLimit φ u g x) : ℝ :=
  ∫ φ, psiVersion φ u g ∂(κ ω)

/-- The properties that define the event `Σ_good` (`Σ_good ⊂ Ω_* × Y` is the set of
`(ω, φ)` with `ω ∈ Ω_*` at which they hold), for the cut family `Gm = G_{-a}`: for every root `u` and every
`k`-good ray `g` (`k ≥ 1`) the flow takes one value on the edges `e⃗_n(g) = (g_{n-1}, g_n)`, `n ≥ k` (so that
`ψ_φ(u, g)` exists and equals `φ(u, e⃗_k(g))`, `isPsiLimit_of_stabGood`), and these values are nondecreasing
across roots in the cut order at `end(Gm(0))`. -/
def StabGood (Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (p : Config × FlowSpace) : Prop :=
  (∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ), 1 ≤ k → IsGoodRay (Gm p.1 u) p.1 u k g →
      ∀ n, k ≤ n → ∀ e e' : DirEdge, e.1 = (g (n - 1), g n) → e'.1 = (g (k - 1), g k) →
        (p.2 u e : ℝ) = p.2 u e') ∧
    ∀ (u v : ℤ × ℤ) (k k' : ℕ) (g g' : ℕ → ℤ × ℤ), 1 ≤ k → 1 ≤ k' → IsGoodRay (Gm p.1 u) p.1 u k g →
      IsGoodRay (Gm p.1 v) p.1 v k' g' → EndsLE (Gm p.1 0) g g' →
        ∀ e e' : DirEdge, e.1 = (g (k - 1), g k) → e'.1 = (g' (k' - 1), g' k') → (p.2 u e : ℝ) ≤ p.2 v e'

/-- The first assertion of the clause on rays in a gap in the flow-label statement: at `p = (ω, φ)`,
every `k`-good ray `g ∈ 𝒪_J(u)` carries the value `Ψ p` on all edges `e⃗_n(g)`, `n ≥ k`. -/
def FlowAgrees (Gm Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (Ψ : Config × FlowSpace → ℝ)
    (p : Config × FlowSpace) : Prop :=
  ∀ (u : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ), IsGoodRay (Gm p.1 u) p.1 u k g →
    EndsCCW (Ga p.1 u) g (Gb p.1 u) → ∀ n, k ≤ n →
      ∀ e : DirEdge, e.1 = (g (n - 1), g n) → (p.2 u e : ℝ) = Ψ p

/-- The index set of `F_ω(h)`, for a Markov kernel `κ` (the domain of `Φ_ω`): the values
`Φ_ω(w, g_{w,Q}(ω))` over the coded ccw-isolated rays `g_{w,Q}(ω) ∈ 𝒪_J(w)` (`|Q| ≥ 1`, `Cyl_w(Q) ≠ ∅`, `Q` not the
prefix of the cut ray `Gm ω w`) with `end(h) ⪯ end(g_{w,Q}(ω))`, at which `Φ_ω` is defined; `gmax w Q ω` is the
Borel cylinder maximum `g_{w,Q}(ω)`. -/
def fIndex (κ : Kernel Config FlowSpace) [IsMarkovKernel κ] (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ)
    (Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config) (h : ℕ → ℤ × ℤ) : Set ℝ :=
  {x | ∃ (w : ℤ × ℤ) (Q : List (ℤ × ℤ)), 1 ≤ Q.length ∧ (cyl ω w Q).Nonempty ∧
    Q ≠ pathPrefix (Gm ω w) Q.length ∧ EndsCCW (Ga ω w) (gmax w Q ω) (Gb ω w) ∧
    EndsLE (Gm ω 0) h (gmax w Q ω) ∧
    ∃ hd : ∀ᵐ φ ∂(κ ω), ∃ y, IsPsiLimit φ w (gmax w Q ω) y, x = phiMean κ ω w (gmax w Q ω) hd}

/-- `F_ω(h)` on its domain: `κ` is a Markov kernel and the index set `fIndex` is nonempty (this holds
for `ω ∈ Ω_{**}` and `h ∈ 𝒪_J(x)`, where strict bracketing makes it nonempty). It is then the infimum of the
index set (`isGLB_fOmega`; the values of `Φ_ω` lie in `[0, 1]`) and lies in `[0, 1]` (`fOmega_mem_Icc`). -/
noncomputable def fOmega (κ : Kernel Config FlowSpace) [IsMarkovKernel κ]
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ) (Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config)
    (h : ℕ → ℤ × ℤ) (_ : (fIndex κ gmax Ga Gb Gm ω h).Nonempty) : ℝ :=
  sInf (fIndex κ gmax Ga Gb Gm ω h)

open Classical in
/-- The set `A_N(k; ω, U_N)`: the roots `v` of the block `V = V_N(0; U)` with
`K_*(v; ω) ≤ k` for which `L_V(end(a_v(ω)))` and `L_V(end(b_v(ω)))` both lie in `(α - ε, α + ε)`, where
`a_v(ω) = a_0(θ_v ω) + v`, `b_v(ω) = b_0(θ_v ω) + v`, `K_*(v; ω) = K_*(0; θ_v ω)` and
`L_V(η) = M_0^N[Γ⋆, η]` is `cellMass`. -/
noncomputable def hitSet (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (a0 b0 : Config → ℕ → ℤ × ℤ) (K0 : Config → ℕ) (k : ℕ)
    (α ε : ℝ) (N : ℕ) (ω : Config) (U : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (cellBlock N U 0).filter fun v =>
    K0 (latticeShift v ω) ≤ k ∧
      cellMass M (Gm ω 0) N ω U 0 (fun i => a0 (latticeShift v ω) i + v) ∈ Ioo (α - ε) (α + ε) ∧
      cellMass M (Gm ω 0) N ω U 0 (fun i => b0 (latticeShift v ω) i + v) ∈ Ioo (α - ε) (α + ε)

/-! ### Agreement of the versions with the objects they extend -/

open Classical in
/-- The version `psiVersion` is `ψ_φ(u, g)` wherever that limit exists. -/
theorem psiVersion_eq_of_isPsiLimit {φ : FlowSpace} {u : ℤ × ℤ} {g : ℕ → ℤ × ℤ} {x : ℝ}
    (h : IsPsiLimit φ u g x) : psiVersion φ u g = x := by
  obtain ⟨hg, ht⟩ := h
  have : (fun n => if h : grid.Adj (g n) (g (n + 1)) then ((φ u ⟨(g n, g (n + 1)), h⟩ : I) : ℝ) else 0) =
      fun n => ((φ u ⟨(g n, g (n + 1)), hg n⟩ : I) : ℝ) := by
    funext n
    rw [dite_eq_left (hg n)]
  rw [psiVersion, this]
  exact ht.limsup_eq

/-- The limit `ψ_φ(u, g)` is unique. -/
theorem IsPsiLimit.unique {φ : FlowSpace} {u : ℤ × ℤ} {g : ℕ → ℤ × ℤ} {x y : ℝ} (hx : IsPsiLimit φ u g x)
    (hy : IsPsiLimit φ u g y) : x = y :=
  (psiVersion_eq_of_isPsiLimit hx).symm.trans (psiVersion_eq_of_isPsiLimit hy)

open Classical in
theorem psiVersion_nonneg (φ : FlowSpace) (u : ℤ × ℤ) (g : ℕ → ℤ × ℤ) : 0 ≤ psiVersion φ u g := by
  have h0 : ∀ n, (0 : ℝ) ≤ if h : grid.Adj (g n) (g (n + 1)) then ((φ u ⟨(g n, g (n + 1)), h⟩ : I) : ℝ) else 0 :=
    fun n => by split_ifs <;> simp [unitInterval.nonneg]
  have h1 : ∀ n, (if h : grid.Adj (g n) (g (n + 1)) then ((φ u ⟨(g n, g (n + 1)), h⟩ : I) : ℝ) else 0) ≤ 1 :=
    fun n => by split_ifs <;> simp [unitInterval.le_one]
  exact le_limsup_of_frequently_le (Frequently.of_forall h0) (isBoundedUnder_of ⟨1, h1⟩)

open Classical in
theorem psiVersion_le_one (φ : FlowSpace) (u : ℤ × ℤ) (g : ℕ → ℤ × ℤ) : psiVersion φ u g ≤ 1 := by
  have h0 : ∀ n, (0 : ℝ) ≤ if h : grid.Adj (g n) (g (n + 1)) then ((φ u ⟨(g n, g (n + 1)), h⟩ : I) : ℝ) else 0 :=
    fun n => by split_ifs <;> simp [unitInterval.nonneg]
  have h1 : ∀ n, (if h : grid.Adj (g n) (g (n + 1)) then ((φ u ⟨(g n, g (n + 1)), h⟩ : I) : ℝ) else 0) ≤ 1 :=
    fun n => by split_ifs <;> simp [unitInterval.le_one]
  exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop h0) (Eventually.of_forall h1)

open Classical in
/-- The version `psiVersion` is a Borel function of the flow `φ` (a `limsup` of coordinates of `φ`). -/
theorem measurable_psiVersion (u : ℤ × ℤ) (g : ℕ → ℤ × ℤ) : Measurable fun φ : FlowSpace => psiVersion φ u g := by
  refine Measurable.limsup fun n => ?_
  by_cases h : grid.Adj (g n) (g (n + 1))
  · simp only [h, dite_true]
    exact measurable_subtype_coe.comp ((measurable_pi_apply _).comp (measurable_pi_apply u))
  · simp only [h, dite_false]
    exact measurable_const

/-- The integrand of `phiMean` is integrable for every finite measure (Borel, with values in `[0, 1]`). -/
theorem integrable_psiVersion (μ : Measure FlowSpace) [IsFiniteMeasure μ] (u : ℤ × ℤ) (g : ℕ → ℤ × ℤ) :
    Integrable (fun φ => psiVersion φ u g) μ :=
  Integrable.of_mem_Icc 0 1 (measurable_psiVersion u g).aemeasurable
    (Eventually.of_forall fun φ => ⟨psiVersion_nonneg φ u g, psiVersion_le_one φ u g⟩)

/-- On the domain of `Φ_ω(u, g)` the almost everywhere defined `ψ_φ(u, g)` is integrable for `κ(ω)`: every
function equal to it `κ(ω)`-almost everywhere is. -/
theorem integrable_of_isPsiLimit {κ : Kernel Config FlowSpace} [IsMarkovKernel κ] {ω : Config} {u : ℤ × ℤ}
    {g : ℕ → ℤ × ℤ} {f : FlowSpace → ℝ} (hf : ∀ᵐ φ ∂(κ ω), IsPsiLimit φ u g (f φ)) : Integrable f (κ ω) :=
  (integrable_psiVersion (κ ω) u g).congr (hf.mono fun _ hφ => psiVersion_eq_of_isPsiLimit hφ)

/-- On its domain `Φ_ω(u, g)` is the integral of any function equal to `ψ_φ(u, g)` for `κ(ω)`-almost every `φ`
(such a function is integrable, `integrable_of_isPsiLimit`). -/
theorem phiMean_eq_integral {κ : Kernel Config FlowSpace} [IsMarkovKernel κ] {ω : Config} {u : ℤ × ℤ}
    {g : ℕ → ℤ × ℤ} (h : ∀ᵐ φ ∂(κ ω), ∃ x, IsPsiLimit φ u g x) {f : FlowSpace → ℝ}
    (hf : ∀ᵐ φ ∂(κ ω), IsPsiLimit φ u g (f φ)) : phiMean κ ω u g h = ∫ φ, f φ ∂(κ ω) :=
  integral_congr_ae (hf.mono fun _ hφ => psiVersion_eq_of_isPsiLimit hφ)

theorem phiMean_nonneg (κ : Kernel Config FlowSpace) [IsMarkovKernel κ] (ω : Config) (u : ℤ × ℤ)
    (g : ℕ → ℤ × ℤ) (h : ∀ᵐ φ ∂(κ ω), ∃ x, IsPsiLimit φ u g x) : 0 ≤ phiMean κ ω u g h :=
  integral_nonneg fun φ => psiVersion_nonneg φ u g

theorem phiMean_le_one (κ : Kernel Config FlowSpace) [IsMarkovKernel κ] (ω : Config) (u : ℤ × ℤ)
    (g : ℕ → ℤ × ℤ) (h : ∀ᵐ φ ∂(κ ω), ∃ x, IsPsiLimit φ u g x) : phiMean κ ω u g h ≤ 1 :=
  calc phiMean κ ω u g h ≤ ∫ _φ, (1 : ℝ) ∂(κ ω) :=
        integral_mono (integrable_psiVersion _ u g) (integrable_const 1) fun φ => psiVersion_le_one φ u g
    _ = 1 := by simp

/-- On its domain `F_ω(h)` is the infimum of its index set. -/
theorem isGLB_fOmega (κ : Kernel Config FlowSpace) [IsMarkovKernel κ]
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ) (Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config)
    (h : ℕ → ℤ × ℤ) (hne : (fIndex κ gmax Ga Gb Gm ω h).Nonempty) :
    IsGLB (fIndex κ gmax Ga Gb Gm ω h) (fOmega κ gmax Ga Gb Gm ω h hne) := by
  refine isGLB_csInf hne ⟨0, ?_⟩
  rintro x ⟨w, Q, -, -, -, -, -, hd, rfl⟩
  exact phiMean_nonneg κ ω w (gmax w Q ω) hd

theorem fOmega_mem_Icc (κ : Kernel Config FlowSpace) [IsMarkovKernel κ]
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ) (Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (ω : Config)
    (h : ℕ → ℤ × ℤ) (hne : (fIndex κ gmax Ga Gb Gm ω h).Nonempty) :
    fOmega κ gmax Ga Gb Gm ω h hne ∈ Icc (0 : ℝ) 1 := by
  have hsub : fIndex κ gmax Ga Gb Gm ω h ⊆ Icc (0 : ℝ) 1 := by
    rintro x ⟨w, Q, -, -, -, -, -, hd, rfl⟩
    exact ⟨phiMean_nonneg κ ω w (gmax w Q ω) hd, phiMean_le_one κ ω w (gmax w Q ω) hd⟩
  obtain ⟨x, hx⟩ := hne
  exact ⟨le_csInf ⟨x, hx⟩ fun y hy => (hsub hy).1, (csInf_le ⟨0, fun y hy => (hsub hy).1⟩ hx).trans (hsub hx).2⟩

/-- On `Σ_good`, `ψ_φ(u, g)` exists for every `k`-good ray `g` (`k ≥ 1`) and is the flow value on `e⃗_k(g)`. -/
theorem isPsiLimit_of_stabGood {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {p : Config × FlowSpace}
    (hp : StabGood Gm p) {u : ℤ × ℤ} {k : ℕ} {g : ℕ → ℤ × ℤ} (hk : 1 ≤ k)
    (hgood : IsGoodRay (Gm p.1 u) p.1 u k g) (e : DirEdge) (he : e.1 = (g (k - 1), g k)) :
    IsPsiLimit p.2 u g (p.2 u e) := by
  obtain ⟨hadj, -⟩ := hgood.1.2
  refine ⟨hadj, tendsto_atTop_of_eventually_const (i₀ := k) fun n hn => ?_⟩
  exact hp.1 u k g hk hgood (n + 1) (by omega) ⟨(g n, g (n + 1)), hadj n⟩ e (by simp) he

end AhlbergHoffman.A2.PartD
