/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core.Cone
public import AhlbergHoffman.Bigeo.Core.Usable
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# The shared-sample widening perturbations

* `TripleConfig`: the configurations `(X_e, U_e, Z_e)_{e ∈ 𝓔}` of the triple space; `tripleFactor P b₀` the law
  of one triple (`ν ⊗ Unif[0,1] ⊗ ν(· | [b₀, ∞))`, `ν = edgeLaw P`); `IsTripleLaw P b₀ Q`: under `Q` the triples
  are independent with this law (`Q` is then the canonical product law `P̃`).
* `PertSetup μ D₀`: the data of the perturbation argument: the data `D` of `Core/Omega` (the event
  `Ω₀` and the partitions `D_{J,j}` of every chart), the chart `J` (its partitions `S.DJ = D.DJ J`), `H₀`, the
  thresholds `a₀ < b₀` of the usable-edge lemma, `η`, `n₀`, and the measurable bigeodesic selector `𝗽₀`
  with its label `𝛒₀`. The conditions on these data are hypotheses of the statements that use them.
* For `S : PertSetup μ D₀` and the law `P` of the environment: `S.pa P = p_a = ν([0, a₀])`,
  `S.pb P = p_b = ν([b₀, ∞))`, `S.height e = h(e) = max(|w₂|, |w'₂|)`, `S.δ h = η / ((h + 2) log(h + 2))`,
  `S.ξ P e` (`X_e ≤ a₀` and `U_e ≤ δ_{h(e)} / p_a`), `S.Xhat P` (`X̂`), `S.region k R`
  (`A_k(R)` for the site `k = (k₁, 0)`, given by `k₁`), `S.env P k R` (`Y^{k,R}`),
  `S.unionEnv P k y R` (`Y^{k,y,R}`), `S.goodEvent P k R` (`E_{k,R} = {Y^{k,R} ∈ B(k) ∩ U_{n₀}(k)}`, with
  `B(k) = bigeoEvent D.Ω₀ J S.DJ H₀ k`),
  `S.selAt v ω = v + 𝗽₀(θ_v ω)` and `S.labAt v ω = 𝛒₀(θ_v ω)` (with
  `θ_v = R418.envAct v`), `S.path P k R = p_k`, `S.label P k R = ρ_k`, the gain conditions `S.nearRaise`,
  `S.gain` and the mark `S.gainMark P R₀ R M k` (`J_M(k)` with `R = R(M)`).
* `tripleShift v`: `τ_v`, `(τ_v ω̃)_e = ω̃_{e+v}`.
* `S.postProb P e t`: the posterior success probability `θ_e(t)`.
* `IsSelector P Ω₀ J DJ H₀ sel lab`: `sel`, `lab` form a measurable bigeodesic selector on
  `B(0) = bigeoEvent Ω₀ J DJ H₀ 0` with its upper label, valid almost surely on `B(0)` (the
  lexicographically least `𝗽₀` and `𝛒₀` are one such selector).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace AhlbergHoffman.Bigeo

/-- The **triple space** (line 1448): a triple `(X_e, U_e, Z_e) ∈ [0, ∞) × ℝ × [0, ∞)` on every edge. -/
abbrev TripleConfig : Type := Edge → ℝ≥0 × ℝ × ℝ≥0

/-- **The law of one triple** (line 1448): `X_e ∼ ν`, `U_e ∼ Unif[0, 1]`, `Z_e ∼ ν(· | [b₀, ∞))`,
independent, with `ν = edgeLaw P`. -/
noncomputable def tripleFactor (P : Measure Config) (b₀ : ℝ≥0) : Measure (ℝ≥0 × ℝ × ℝ≥0) :=
  (edgeLaw P).prod ((volume.restrict (Icc (0 : ℝ) 1)).prod
    (ProbabilityTheory.cond (edgeLaw P) (Ici b₀)))

/-- `Q` is the **law `P̃` of the shared triples** (line 1448): the triples `(X_e, U_e, Z_e)`, `e ∈ 𝓔`, are
independent with law `tripleFactor P b₀`. -/
def IsTripleLaw (P : Measure Config) (b₀ : ℝ≥0) (Q : Measure TripleConfig) : Prop :=
  ProbabilityTheory.iIndepFun (fun (e : Edge) (ω : TripleConfig) => ω e) Q ∧
    ∀ e : Edge, ProbabilityTheory.HasLaw (fun ω : TripleConfig => ω e) (tripleFactor P b₀) Q

/-- The base environment `X = (X_e)_e` of a triple configuration. -/
def baseEnv (ω : TripleConfig) : Config := fun e => (ω e).1

/-- The uniform variable `U_e`. -/
def unifVar (ω : TripleConfig) (e : Edge) : ℝ := (ω e).2.1

/-- The raised value `Z_e`. -/
def raiseVar (ω : TripleConfig) (e : Edge) : ℝ≥0 := (ω e).2.2

/-- The horizontal shift `τ_v` of the triple space: `(τ_v ω)_e = ω_{e+v}`. -/
def tripleShift (v : ℤ × ℤ) (ω : TripleConfig) : TripleConfig := fun e => ω (Bridge.edgeShift v e)

/-- **A measurable bigeodesic selector on `B(0)`**:
`sel : Ω → (ℤ²)^ℤ` and `lab : Ω → (ℝ²)*` are measurable and, for almost every `ω ∈ B(0) = bigeoEvent Ω₀ J DJ H₀ 0`,
`sel ω` is a confined bigeodesic through `0` with arms in `Q^±(0, H₀)` and upper label `lab ω ∈ J \ D_J`. (One
may take for `sel ω` the lexicographically least such bigeodesic and for `lab ω` its label; only these
properties are used.) -/
def IsSelector {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (P : Measure Config) (Ω₀ : Set Config)
    (J : Chart μ D₀) (DJ : ChartPartition J) (H₀ : ℕ) (sel : Config → ℤ → ℤ × ℤ)
    (lab : Config → Plane →L[ℝ] ℝ) : Prop :=
  (∀ n, Measurable fun ω => sel ω n) ∧ Measurable lab ∧
    ∀ᵐ ω ∂P, ω ∈ bigeoEvent Ω₀ J DJ H₀ 0 →
      sel ω ∈ confinedBigeodesics J DJ H₀ ω 0 ∧ BusemannLinearTo ω (upperArm (sel ω)) (lab ω)

/-- **The data of the perturbation argument**: the canonical data `D` (the event `Ω₀` and
the partitions `D_{J,j}` of every chart, `Core/Omega`), the chart `J`, the cone offset `H₀`, the thresholds
`a₀ < b₀`, the constant `η`, the integer `n₀`, and the measurable lexicographic bigeodesic
selector `𝗽₀` on `B(0)` with its upper label `𝛒₀`. -/
structure PertSetup (μ : PlaneNorm) (D₀ : Set (Plane →L[ℝ] ℝ)) where
  /-- the canonical data: `Ω₀` and the partitions of every chart -/
  D : CanonicalData μ D₀
  J : Chart μ D₀
  H₀ : ℕ
  a₀ : ℝ≥0
  b₀ : ℝ≥0
  η : ℝ
  n₀ : ℕ
  /-- the bigeodesic selector `𝗽₀ : Ω → (ℤ²)^ℤ` (line 1491) -/
  sel : Config → ℤ → ℤ × ℤ
  /-- its upper label `𝛒₀ : Ω → J` (line 1491) -/
  lab : Config → Plane →L[ℝ] ℝ

namespace PertSetup

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (S : PertSetup μ D₀) (P : Measure Config)

/-- The partitions `D_{J,j}` of the chart, from the canonical data. -/
def DJ : ChartPartition S.J := S.D.DJ S.J

/-- `p_a = ν([0, a₀])` (line 1448). -/
noncomputable def pa : ℝ := (edgeLaw P (Iic S.a₀)).toReal

/-- `p_b = ν([b₀, ∞))` (line 1448). -/
noncomputable def pb : ℝ := (edgeLaw P (Ici S.b₀)).toReal

/-- The height `h(e) = max(|w₂|, |w'₂|)` of an edge `e = {w, w'}` in chart coordinates (line 1449). -/
def height (e : Edge) : ℕ :=
  Sym2.lift ⟨fun w w' => max (S.J.x2 w).natAbs (S.J.x2 w').natAbs, fun _ _ => max_comm _ _⟩
    (e : Sym2 (ℤ × ℤ))

/-- `δ_h = η / ((h + 2) log(h + 2))` (line 1450). -/
noncomputable def δ (h : ℕ) : ℝ := S.η / (((h : ℝ) + 2) * Real.log ((h : ℝ) + 2))

/-- The raise indicator `ξ_e = 1{X_e ≤ a₀, U_e ≤ δ_{h(e)} / p_a}` (display `eq:hatX`). -/
def ξ (e : Edge) (ω : TripleConfig) : Prop :=
  baseEnv ω e ≤ S.a₀ ∧ unifVar ω e ≤ S.δ (S.height e) / S.pa P

open Classical in
/-- The raised sample `X̂_e = Z_e` if `ξ_e = 1` and `X_e` otherwise (display `eq:hatX`). -/
noncomputable def Xhat (ω : TripleConfig) : Config :=
  fun e => if S.ξ P e ω then raiseVar ω e else baseEnv ω e

/-- The posterior success probability `θ_e(t) = 1_{[b₀, ∞)}(t) δ_{h(e)} / (p_b + δ_{h(e)})` of `ξ_e` given the
environment value `t` on `e` (display `eq:post-prob`). -/
noncomputable def postProb (e : Edge) (t : ℝ≥0) : ℝ :=
  if S.b₀ ≤ t then S.δ (S.height e) / (S.pb P + S.δ (S.height e)) else 0

/-- The widening-cone edge set `A_k(R)` of the site `(k₁, 0)` (display `eq:AkR`): the edges with
`h(e) ≤ R` and `max_{w ∈ e} |w₁ - k₁| ≤ 1 + (h(e) + H₀)/s_J`. -/
def region (k₁ : ℤ) (R : ℕ) : Set Edge :=
  {e | S.height e ≤ R ∧ ∀ w ∈ (e : Sym2 (ℤ × ℤ)),
    |((S.J.x1 w : ℤ) : ℝ) - k₁| ≤ 1 + ((S.height e : ℝ) + S.H₀) / S.J.s}

open Classical in
/-- The individual environment `Y^{k,R}` (line 1460): `X̂_e` on `A_k(R)`, `X_e` off it. -/
noncomputable def env (k₁ : ℤ) (R : ℕ) (ω : TripleConfig) : Config :=
  fun e => if e ∈ S.region k₁ R then S.Xhat P ω e else baseEnv ω e

open Classical in
/-- The union environment `Y^{k,y,R}` (line 1460): `X̂_e` on `A_k(R) ∪ A_y(R)` (one sample on overlaps), `X_e`
off it. -/
noncomputable def unionEnv (k₁ y₁ : ℤ) (R : ℕ) (ω : TripleConfig) : Config :=
  fun e => if e ∈ S.region k₁ R ∪ S.region y₁ R then S.Xhat P ω e else baseEnv ω e

/-- `E_{k,R} = {Y^{k,R} ∈ B(k) ∩ U_{n₀}(k)}`, where `B(k)` is the bigeodesic event for `Ω₀ = D.Ω₀`. -/
def goodEvent (k₁ : ℤ) (R : ℕ) : Set TripleConfig :=
  {ω | S.env P k₁ R ω ∈ bigeoEvent S.D.Ω₀ S.J S.DJ S.H₀ (S.J.site k₁) ∩ usableFrom S.b₀ S.n₀ (S.J.site k₁)}

/-- The covariant selector `𝗽_v(ω) = v + 𝗽₀(θ_v ω)` (display `eq:selector-shift`). -/
noncomputable def selAt (v : ℤ × ℤ) (ω : Config) : ℤ → ℤ × ℤ := fun n => v + S.sel (R418.envAct v ω) n

/-- Its label `𝛒_v(ω) = 𝛒₀(θ_v ω)` (display `eq:selector-shift`). -/
noncomputable def labAt (v : ℤ × ℤ) (ω : Config) : Plane →L[ℝ] ℝ := S.lab (R418.envAct v ω)

/-- The selected bigeodesic `p_k = 𝗽_k(Y^{k,R})` (line 1494). -/
noncomputable def path (k₁ : ℤ) (R : ℕ) (ω : TripleConfig) : ℤ → ℤ × ℤ :=
  S.selAt (S.J.site k₁) (S.env P k₁ R ω)

/-- Its label `ρ_k = 𝛒_k(Y^{k,R})` (line 1494). -/
noncomputable def label (k₁ : ℤ) (R : ℕ) (ω : TripleConfig) : Plane →L[ℝ] ℝ :=
  S.labAt (S.J.site k₁) (S.env P k₁ R ω)

/-- The near-raise condition of `div_gain`: `ξ_e = 1` on one of the first `R₀` edges of the upper arm of
`p_k`. -/
def nearRaise (R₀ : ℕ) (k₁ : ℤ) (R : ℕ) (ω : TripleConfig) : Prop :=
  ∃ e ∈ segEdges (upperArm (S.path P k₁ R ω)) R₀, S.ξ P e ω

/-- The total gain `∑_{j ≤ R} (Y^{k,R}_{e_j} - X_{e_j})` along the first `R` edges of the upper arm of `p_k`. -/
noncomputable def gain (k₁ : ℤ) (R : ℕ) (ω : TripleConfig) : ℝ :=
  ∑ᶠ e ∈ segEdges (upperArm (S.path P k₁ R ω)) R, ((S.env P k₁ R ω e : ℝ) - baseEnv ω e)

/-- **The mark `J_M(k)`** (line 1539) at the site `(k₁, 0)` with `R = R(M)`: `E_{k,R}` holds, the near raise
within `R₀` holds, and the gain within `R` is at least `M`. -/
def gainMark (R₀ R : ℕ) (M : ℝ) (k₁ : ℤ) (ω : TripleConfig) : Prop :=
  ω ∈ S.goodEvent P k₁ R ∧ S.nearRaise P R₀ k₁ R ω ∧ M ≤ S.gain P k₁ R ω

theorem env_of_not_mem {k₁ : ℤ} {R : ℕ} {ω : TripleConfig} {e : Edge} (he : e ∉ S.region k₁ R) :
    S.env P k₁ R ω e = baseEnv ω e := by
  simp [env, he]

theorem env_of_mem {k₁ : ℤ} {R : ℕ} {ω : TripleConfig} {e : Edge} (he : e ∈ S.region k₁ R) :
    S.env P k₁ R ω e = S.Xhat P ω e := by
  simp [env, he]

theorem measurable_baseEnv : Measurable baseEnv :=
  measurable_pi_iff.2 fun e => measurable_fst.comp (measurable_pi_apply e)

theorem measurable_baseEnv_apply (e : Edge) : Measurable fun ω : TripleConfig => baseEnv ω e :=
  (measurable_pi_apply e).comp measurable_baseEnv

theorem measurable_unifVar (e : Edge) : Measurable fun ω : TripleConfig => unifVar ω e := by
  have h : Measurable fun ω : TripleConfig => ω e := measurable_pi_apply e
  exact measurable_fst.comp (measurable_snd.comp h)

theorem measurable_raiseVar (e : Edge) : Measurable fun ω : TripleConfig => raiseVar ω e := by
  have h : Measurable fun ω : TripleConfig => ω e := measurable_pi_apply e
  exact measurable_snd.comp (measurable_snd.comp h)

theorem measurableSet_ξ (e : Edge) : MeasurableSet {ω : TripleConfig | S.ξ P e ω} :=
  (measurableSet_le (measurable_baseEnv_apply e) measurable_const).inter
    (measurableSet_le (measurable_unifVar e) measurable_const)

theorem measurable_Xhat : Measurable (S.Xhat P) := by
  classical
  refine measurable_pi_iff.2 fun e => ?_
  exact Measurable.ite (S.measurableSet_ξ P e) (measurable_raiseVar e) (measurable_baseEnv_apply e)

theorem measurable_env (k₁ : ℤ) (R : ℕ) : Measurable (S.env P k₁ R) := by
  classical
  refine measurable_pi_iff.2 fun e => ?_
  by_cases he : e ∈ S.region k₁ R
  · simp only [env, he, ite_true]
    exact (measurable_pi_apply e).comp (S.measurable_Xhat P)
  · simp only [env, he, ite_false]
    exact (measurable_pi_apply e).comp measurable_baseEnv

theorem measurable_unionEnv (k₁ y₁ : ℤ) (R : ℕ) : Measurable (S.unionEnv P k₁ y₁ R) := by
  classical
  refine measurable_pi_iff.2 fun e => ?_
  by_cases he : e ∈ S.region k₁ R ∪ S.region y₁ R
  · simp only [unionEnv, he, ite_true]
    exact (measurable_pi_apply e).comp (S.measurable_Xhat P)
  · simp only [unionEnv, he, ite_false]
    exact (measurable_pi_apply e).comp measurable_baseEnv

end PertSetup

end AhlbergHoffman.Bigeo
