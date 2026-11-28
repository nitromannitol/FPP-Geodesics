/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core.Return
public import AhlbergHoffman.A2.PartF.Core.Qbi

/-!
# The horizontal Palm system `(𝒳, 𝐐₀, T)` and its first-return map

`H₀` is the fixed parameter of the horizontal system (`H₀ ∈ ℕ`, here the real
parameter of `heavyEventA`, `horizontalSet`), `ℓ = ell H₀`, `Λ = horizLattice H₀`, `S(ρ; ω) = horizontalSet … 0 ρ ω`,
`θ_z = latticeShift z` (`(θ_z ω)_e = ω_{e+z}`, so that `latticeShift z ω e = ω (e + z)`).
The almost-sure events (the clause `ω ∈ Ω₂` of `𝒳`) are not part of the definitions: the statements
say `∀ᵐ ω ∂P, …`. Objects that the proof constructs by a choice or a bijection are **data with a
specification** (the pattern of `Canon`/`IsCanon`): the sites `x_m(ω, ρ)` and `y_m(ω, ρ)`, the inverse `T⁻¹`, the
selection `q₀`, and the measure `𝐐₀` (a measure given by a defining identity, not built with `Measure.map`).
Every statement that uses such data takes the data and its specification as hypotheses; the existence of data
satisfying each specification (and the finiteness, positivity, Borel and bijection claims) is proved separately.
No definition below has a default value outside its natural domain. The data `X`, `R`, `O`, `q₀` are
determined only where, or only almost surely where, the proof defines them, and `Ω₁`, `Ω₂` are dropped. The Borel
and bijection claims therefore hold modulo `P`-null sets of `ω`, hence modulo `𝐐₀`-null sets. The statements express them as
`AEMeasurable (siteShift X) Q₀`, `NullMeasurableSet … Q₀`, `∀ᵐ ω ∂P, …`, or on a shift-invariant Borel full event, never
as `Measurable`/`MeasurableSet` for arbitrary data.

* `palmSpace` — `𝒳`, the horizontal Palm space;
* `IsPalmMeasure` — `𝐐₀(F) = 𝔼[∑_{ρ ∈ Sbi^heavy(0; ω)} 1_F(ω, ρ) 1_{A_{H₀}(0)}(ω)]` as a specification;
* `IsOrderedEnumeration`, `IsSiteEnumeration`, `IsSiteData` — the ordered sites `S(ρ; ω) = {x_m : m ∈ ℤ}`, `x₀ = 0`,
  `(x_m)₁ < (x_{m+1})₁` as a relation and as data with a specification;
* `siteShift` — `(ω, ρ) ↦ (θ_{x₁(ω, ρ)} ω, ρ)`: the Borel bijection `T` (for the sites `x_m`) and the
  first-return map `T_int` (for the sites `y_m` of `S_int`);
* `IsPalmInverse` — `T⁻¹` as data with the specification of an inverse of `T` on `𝒳`;
* `zIter` — the integer powers `T^m` (`m ∈ ℤ`) of a map with inverse; `T⁻ᵐ(A)` is `{z | T^m z ∈ A}`;
* `palmIntPlus`, `palmIntMinus` — `𝒳_int^+`, `𝒳_int^-`;
* `palmExt` — `𝒳_ext = ⋂_{m ∈ ℤ} T⁻ᵐ(𝒳 \ (𝒳_int^+ ∪ 𝒳_int^-))`;
* `IsPalmBigeoSelection`, `palmBigeo` — the selection `q₀(ω, ρ)` and the bigeodesics
  `q_m(ω, ρ) = q₀(T^m(ω, ρ)) + x_m`;
* `oneSidedRay`, `oneSidedNegRay`, `IsSignPlus`, `IsSignMinus` — `G_{ρσ}(x_m)`, `G_{(-ρ)σ}(x_m)` and the sign pair
  `(σ_m^+, σ_m^-)` with `q_m^+ = G_{ρσ_m^+}(x_m)`, `q_m^- = G_{(-ρ)σ_m^-}(x_m)`;
* `globalEnd`, `endSetPlus`, `endSetMinus` — `end(g)` and the global-end sets `ℰ_σ^±(ω, ρ)`;
* `palmExtTwoEnds` — `E_+^+ = {(ω, ρ) ∈ 𝒳_ext : |ℰ_+^+(ω, ρ)| ≥ 2}`;
* `IsJumpSubfamily` — the hypothesis on `𝒥'(ω)` of the jump-set lemma: a `ℤ²`-covariant Borel `𝒥'(ω) ⊆ 𝒥(ω)`;
* `palmIntPlusRec` — the two-sided Poincaré-recurrent subset of `𝒳_int^+` under `T`, reusing
  `PartE.recurrentPart`;
* `intHorizontalSet`, `IsIntSiteEnumeration`, `IsIntSiteData` — `S_int(ρ; ω) = {y ∈ S(ρ; ω) : (θ_y ω, ρ) ∈ 𝒳_int^+}`
  and its ordered sites `y_m(ω, ρ)`, `y₀ = 0`.

Not defined here: the Borel-set description of `𝒳_int^±` (a claim, used to prove their measurability); the
lexicographic rule that makes `q₀` Borel (see `IsPalmBigeoSelection`); the sets
`E₀` and the function `φ` of the proof of the Palm-system proposition (internal to that proof); the sequence `ρ_m` of
the jump-set lemma and its displayed integrals (part of the statements; `𝒥(ω)` is `jumpSet`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-! ### Integer powers of a map with inverse -/

/-- The integer powers `T^m` (`m ∈ ℤ`) of a map `T` with inverse `R = T⁻¹` (where `T⁻ᵐ(A)` for
`m ∈ ℤ` is the preimage `{z | T^m z ∈ A}`): `T^[m]` for `m ≥ 0` and `R^[|m|]` for `m < 0`. That `R` is the inverse of
`T` is a hypothesis (`IsPalmInverse`), not part of the definition. -/
def zIter {X : Type*} (T R : X → X) : ℤ → X → X
  | Int.ofNat n => T^[n]
  | Int.negSucc n => R^[n + 1]

section

variable (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (t₀ H₀ : ℝ) (O : OneSided)

/-! ### The Palm space `𝒳` and the Palm measure `𝐐₀` (lines 436–441) -/

/-- **The horizontal Palm space `𝒳`**:
`{(ω, ρ) ∈ Ω₂ × int(J) : ω ∈ A_{H₀}(0), ρ ∈ Sbi^heavy(0; ω)}`, as a subset of `Config × Slope`. The clause
`ω ∈ Ω₂` is dropped (the statements say `∀ᵐ ω ∂P, …`). -/
def palmSpace : Set (Config × Slope) :=
  {z | z.2 ∈ J.int μ ∧ z.1 ∈ heavyEventA μ C J t₀ H₀ 0 ∧ z.2 ∈ heavyBigeoSlopes μ J t₀ z.1 0}

/-- **Specification of the Palm measure `𝐐₀`**: `Q₀` is a measure on `Config × Slope` with
`𝐐₀(F) = 𝔼[∑_{ρ ∈ Sbi^heavy(0; ω)} 1_F(ω, ρ) 1_{A_{H₀}(0)}(ω)]` for every Borel `F`, the sum being the sum
in `[0, ∞]` over the (a priori arbitrary) set `Sbi^heavy(0; ω)` (`heavyBigeoSlopes`) and `𝔼` the expectation under `P`
(`∫⁻`, the integral of a `[0, ∞]`-valued function). That the integrand is measurable, that `𝐐₀` is finite and positive
(`0 < P(A_{H₀}(0)) ≤ 𝐐₀(𝒳) ≤ ∑_{e₀ ∋ 0} 𝔼[N_{e₀}(H₀)] < ∞`), and `𝐐₀(𝒳ᶜ) = 0` are claims proved separately
(modulo null sets, see the module docstring).
`Slope` carries its Borel `σ`-algebra, so `Measure (Config × Slope)` is the space of Borel measures on
`Ω × 𝒮`. No `Measure.map`/`bind` is used. -/
def IsPalmMeasure (Q₀ : Measure (Config × Slope)) : Prop :=
  ∀ F : Set (Config × Slope), MeasurableSet F →
    Q₀ F = ∫⁻ ω, ∑' ρ : ↥(heavyBigeoSlopes μ J t₀ ω 0),
      F.indicator (fun _ => (1 : ℝ≥0∞)) (ω, (ρ : Slope)) *
        (heavyEventA μ C J t₀ H₀ 0).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P

/-! ### The ordered sites and the maps `T`, `T_int` (lines 443, 512) -/

/-- The ordered enumeration of a set `S ⊆ ℤ²` of vertices by `ℤ`, with `x₀ = 0`: `x` is
increasing in the first coordinate, `(x_m)₁ < (x_{m+1})₁`, and its range is `S`. A relation: it determines `x` uniquely
when it exists (it is used only where `S` is two-sided infinite), so no default is chosen. -/
def IsOrderedEnumeration (S : Set Vertex) (x : ℤ → Vertex) : Prop :=
  x 0 = 0 ∧ (∀ m : ℤ, (x m).1 < (x (m + 1)).1) ∧ range x = S

/-- **The ordered sites `x_m(ω, ρ)`**: `S(ρ; ω) = {x_m : m ∈ ℤ}` with `x₀ = 0` and `(x_m)₁ < (x_{m+1})₁`,
where `S(ρ; ω) = S_{H₀}(0, ρ; ω)` is `horizontalSet … 0 ρ ω`. -/
def IsSiteEnumeration (ω : Config) (ρ : Slope) (x : ℤ → Vertex) : Prop :=
  IsOrderedEnumeration (horizontalSet μ C J t₀ H₀ 0 ρ ω) x

/-- **The sites as data**: `X ω ρ m = x_m(ω, ρ)` wherever `S(ρ; ω)` has an ordered enumeration
`x_m`, i.e. wherever the sites are defined; `X` is arbitrary elsewhere. The existence of such data (and that
`S(ρ; ω)` is two-sided infinite for `(ω, ρ) ∈ 𝒳`) is proved separately. -/
def IsSiteData (X : Config → Slope → ℤ → Vertex) : Prop :=
  ∀ (ω : Config) (ρ : Slope) (x : ℤ → Vertex), IsSiteEnumeration μ C J t₀ H₀ ω ρ x → X ω ρ = x

/-- **The shift to the next site** `(ω, ρ) ↦ (θ_{x₁(ω, ρ)} ω, ρ)`, for sites `X`
(`X ω ρ 1 = x₁(ω, ρ)`): with the sites `x_m` of `S(ρ; ω)` it is the map `T`, and with the sites `y_m` of
`S_int(ρ; ω)` it is the first-return map `T_int`. Here `θ_z = latticeShift z`, `(θ_z ω)_e = ω_{e+z}`. That `T`
is a Borel bijection of `𝒳` preserving `𝐐₀` and that `T_int` is the first-return map `PartE.inducedMap (siteShift X)`
of `T` to `𝒳_int^+` are claims proved separately (modulo null sets, see the module docstring). -/
def siteShift (X : Config → Slope → ℤ → Vertex) : Config × Slope → Config × Slope :=
  fun z => (latticeShift (X z.1 z.2 1) z.1, z.2)

/-- **`R = T⁻¹`** (where `T : 𝒳 → 𝒳` is a Borel bijection): `R` is data with the specification of a
two-sided inverse of `T = siteShift X` at the points of `𝒳`, almost surely in `ω`. The existence of such `R` is the
bijectivity of `T` (proved separately, with `Ω₂` replaced by `∀ᵐ ω ∂P`). -/
def IsPalmInverse (X : Config → Slope → ℤ → Vertex) (R : Config × Slope → Config × Slope) : Prop :=
  ∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmSpace μ C J t₀ H₀ →
    R (siteShift X (ω, ρ)) = (ω, ρ) ∧ siteShift X (R (ω, ρ)) = (ω, ρ)

/-! ### `𝒳_int^±` and `𝒳_ext` (lines 445–449, 456) -/

/-- **`𝒳_int^+`**: `{(ω, ρ) ∈ 𝒳 : ∃ q ∈ Qbi_{0, int(J)}(ω), ρ(q⁺) = ρ, q⁺ ∉ {G_{ρ+}(0), G_{ρ-}(0)}}`,
with `ρ(q⁺) = ρ` read as `q⁺` Busemann-linear to `ρ` (as in `heavyBigeoSlopes`, `q⁺ = (q_j)_{j ≥ 0}`), `Qbi_{0, int(J)}` the
family `Qbi₀ ω 0 (J.int μ)` and `G_{ρ±}` the data `O.Gp`, `O.Gm`. -/
def palmIntPlus : Set (Config × Slope) :=
  {z | z ∈ palmSpace μ C J t₀ H₀ ∧ ∃ q ∈ Qbi₀ z.1 0 (J.int μ),
    BusemannLinearTo z.1 (fun n : ℕ => q n) z.2 ∧
      (fun n : ℕ => q n) ∉ ({O.Gp z.2 z.1 0, O.Gm z.2 z.1 0} : Set Ray)}

/-- **`𝒳_int^-`**: as `𝒳_int^+`, with the backward ray `q⁻ = (q_{-j})_{j ≥ 0}` and the one-sided
objects `G_{(-ρ)±}` of the opposite arc: `∃ q ∈ Qbi_{0, int(J)}(ω)` with `ρ(q⁺) = ρ` and
`q⁻ ∉ {G_{(-ρ)+}(0), G_{(-ρ)-}(0)}` (`O.Gnp`, `O.Gnm`). -/
def palmIntMinus : Set (Config × Slope) :=
  {z | z ∈ palmSpace μ C J t₀ H₀ ∧ ∃ q ∈ Qbi₀ z.1 0 (J.int μ),
    BusemannLinearTo z.1 (fun n : ℕ => q n) z.2 ∧
      (fun n : ℕ => q (-(n : ℤ))) ∉ ({O.Gnp z.2 z.1 0, O.Gnm z.2 z.1 0} : Set Ray)}

/-- **`𝒳_ext`**: `⋂_{m ∈ ℤ} T⁻ᵐ(𝒳 \ (𝒳_int^+ ∪ 𝒳_int^-))` for `T = siteShift X` with inverse `R`
(`zIter`): the points all of whose `T`-iterates, forward and backward, lie in `𝒳 \ (𝒳_int^+ ∪ 𝒳_int^-)`. That it is a
`T`-invariant Borel set of full `𝐐₀`-measure when `𝐐₀(𝒳_int^+ ∪ 𝒳_int^-) = 0` is a claim (modulo null sets, see the
module docstring). -/
def palmExt (X : Config → Slope → ℤ → Vertex) (R : Config × Slope → Config × Slope) :
    Set (Config × Slope) :=
  {z | ∀ m : ℤ, zIter (siteShift X) R m z ∈
    palmSpace μ C J t₀ H₀ \ (palmIntPlus μ C J t₀ H₀ O ∪ palmIntMinus μ C J t₀ H₀ O)}

/-! ### The bigeodesics `q_m`, the signs and the global-end sets (lines 458–463) -/

/-- **The selection `q₀(ω, ρ)`**: for `(ω, ρ) ∈ 𝒳_ext`, `q₀(ω, ρ)` is a bigeodesic of slope `ρ` through `0`,
i.e. a `q ∈ Qbi_{0, int(J)}(ω)` with `ρ(q⁺) = ρ` (`q⁺` Busemann-linear to `ρ`). The written proof chooses it "canonical Borel
(by lexicographically minimizing steps at indices `0, 1, -1, 2, -2, …` on the compact set `{q ∈ Qbi_{0, int(J)}(ω) :
ρ(q⁺) = ρ}`, Borel via Arsenin–Kunugui)". The order on the steps `Σ₄` and the meaning of "steps at indices" are not
specified there, so the rule is not formalized; the argument uses only the membership and the Borel measurability
of the selection (Borel signs `σ_m^±`, the Borel set `E_+^+`), and both are the specification: the
membership clause on `𝒳_ext` for `P`-a.e. `ω` (the data `X`, `R`, `O`
that define `𝒳_ext` are determined only almost surely, and the compactness and Borel-graph facts hold on `Ω₁`)
and `z ↦ q₀ z n` Borel for every `n`. The existence of such a
`q₀` is proved separately. -/
def IsPalmBigeoSelection (X : Config → Slope → ℤ → Vertex) (R : Config × Slope → Config × Slope)
    (q₀ : Config × Slope → ℤ → Vertex) : Prop :=
  (∀ᵐ ω ∂P, ∀ ρ : Slope, (ω, ρ) ∈ palmExt μ C J t₀ H₀ O X R →
    q₀ (ω, ρ) ∈ Qbi₀ ω 0 (J.int μ) ∧ BusemannLinearTo ω (fun n : ℕ => q₀ (ω, ρ) n) ρ) ∧
    ∀ n : ℤ, Measurable fun z : Config × Slope => q₀ z n

/-- **`q_m(ω, ρ) := q₀(T^m(ω, ρ)) + x_m`**: the bigeodesic through `x_m = x_m(ω, ρ)` (`X ω ρ m`) obtained
by translating `q₀(T^m(ω, ρ))` by `x_m`, `q_m(j) = q₀(T^m(ω, ρ))(j) + x_m`, with `T = siteShift X` and inverse `R`. -/
def palmBigeo (X : Config → Slope → ℤ → Vertex) (R : Config × Slope → Config × Slope)
    (q₀ : Config × Slope → ℤ → Vertex) (m : ℤ) (z : Config × Slope) : ℤ → Vertex :=
  fun j => q₀ (zIter (siteShift X) R m z) j + X z.1 z.2 m

/-- `G_{ρσ}(x)` for `σ ∈ {+, -}` (`σ = true` is `+`): `G_{ρ+}(x)` or `G_{ρ-}(x)`
(`O.Gp`, `O.Gm`). -/
def oneSidedRay (σ : Bool) (ρ : Slope) (ω : Config) (x : Vertex) : Ray :=
  cond σ (O.Gp ρ ω x) (O.Gm ρ ω x)

/-- `G_{(-ρ)σ}(x)` for `σ ∈ {+, -}` (`σ = true` is `+`): `G_{(-ρ)+}(x)` or `G_{(-ρ)-}(x)`
(`O.Gnp`, `O.Gnm`). -/
def oneSidedNegRay (σ : Bool) (ρ : Slope) (ω : Config) (x : Vertex) : Ray :=
  cond σ (O.Gnp ρ ω x) (O.Gnm ρ ω x)

/-- **The sign `σ_m^+ = σ`**: `q_m^+ = G_{ρσ}(x_m)`, where `q_m^+ = (q_m(j))_{j ≥ 0}`. A relation: `σ_m^+`
is defined by this equation (on `𝒳_ext` the forward ray `q_m^+` is one of `G_{ρ±}(x_m)`; if the two coincide, both
signs satisfy the equation). -/
def IsSignPlus (X : Config → Slope → ℤ → Vertex) (R : Config × Slope → Config × Slope)
    (q₀ : Config × Slope → ℤ → Vertex) (m : ℤ) (σ : Bool) (z : Config × Slope) : Prop :=
  (fun n : ℕ => palmBigeo X R q₀ m z n) = oneSidedRay O σ z.2 z.1 (X z.1 z.2 m)

/-- **The sign `σ_m^- = σ`**: `q_m^- = G_{(-ρ)σ}(x_m)`, where `q_m^- = (q_m(-j))_{j ≥ 0}`. -/
def IsSignMinus (X : Config → Slope → ℤ → Vertex) (R : Config × Slope → Config × Slope)
    (q₀ : Config × Slope → ℤ → Vertex) (m : ℤ) (σ : Bool) (z : Config × Slope) : Prop :=
  (fun n : ℕ => palmBigeo X R q₀ m z (-(n : ℤ))) = oneSidedNegRay O σ z.2 z.1 (X z.1 z.2 m)

/-- The global end `end(g)` of a ray `g`: its coalescence class, in the quotient of rays by `Coalesce`
(sharing an identical tail; an equivalence relation, so `Quot Coalesce` is the set of coalescence classes). -/
def globalEnd (g : Ray) : Quot Coalesce :=
  Quot.mk Coalesce g

/-- **`ℰ_σ^+(ω, ρ) = {end(G_{ρσ}(x_m)) : m ∈ ℤ, σ_m^+ = σ}`**, for `(ω, ρ) = z`. -/
def endSetPlus (X : Config → Slope → ℤ → Vertex) (R : Config × Slope → Config × Slope)
    (q₀ : Config × Slope → ℤ → Vertex) (σ : Bool) (z : Config × Slope) : Set (Quot Coalesce) :=
  {e | ∃ m : ℤ, IsSignPlus O X R q₀ m σ z ∧ e = globalEnd (oneSidedRay O σ z.2 z.1 (X z.1 z.2 m))}

/-- **`ℰ_σ^-(ω, ρ) = {end(G_{(-ρ)σ}(x_m)) : m ∈ ℤ, σ_m^- = σ}`**, for `(ω, ρ) = z`. -/
def endSetMinus (X : Config → Slope → ℤ → Vertex) (R : Config × Slope → Config × Slope)
    (q₀ : Config × Slope → ℤ → Vertex) (σ : Bool) (z : Config × Slope) : Set (Quot Coalesce) :=
  {e | ∃ m : ℤ, IsSignMinus O X R q₀ m σ z ∧ e = globalEnd (oneSidedNegRay O σ z.2 z.1 (X z.1 z.2 m))}

/-- **`E_+^+`**: `{(ω, ρ) ∈ 𝒳_ext : |ℰ_+^+(ω, ρ)| ≥ 2}`, the cardinality being `Set.encard`
(`2 ≤ |ℰ_+^+|`, so also when the set is infinite). That it is Borel is a claim (modulo null sets, see the
module docstring). -/
def palmExtTwoEnds (X : Config → Slope → ℤ → Vertex) (R : Config × Slope → Config × Slope)
    (q₀ : Config × Slope → ℤ → Vertex) : Set (Config × Slope) :=
  {z | z ∈ palmExt μ C J t₀ H₀ O X R ∧ 2 ≤ (endSetPlus O X R q₀ true z).encard}

/-! ### The jump subfamily `𝒥'` of the jump-set lemma -/

/-- **The hypothesis on `𝒥'(ω)` in the jump-set lemma**: `𝒥'(ω) ⊆ 𝒥(ω)` (`jumpSet`) for every `ω`, `𝒥'` is
`ℤ²`-covariant, `𝒥'(θ_z ω) = 𝒥'(ω)` for all `z ∈ ℤ²`, and `{(ω, ρ) : ρ ∈ 𝒥'(ω)}` is Borel. `𝒥'` is a parameter
of the statement. The clauses hold for every `ω`, as the lemma states them; instances built from `C` and `O` (e.g.
`𝒥_int^+`) satisfy them only after intersection with a shift-invariant Borel full event `Ω'` (`𝒥' := 𝒥_int^+`
on `Ω'` and `∅` off it), which the statements applying the jump-set lemma construct. -/
def IsJumpSubfamily (J' : Config → Set Slope) : Prop :=
  (∀ ω : Config, J' ω ⊆ jumpSet P μ J O ω) ∧ (∀ (z : Vertex) (ω : Config), J' (latticeShift z ω) = J' ω) ∧
    MeasurableSet {p : Config × Slope | p.2 ∈ J' p.1}

/-! ### The recurrent restriction and the first-return map `T_int` (line 512) -/

/-- **The restriction of `𝒳_int^+`**: "its two-sided Poincaré-recurrent full subset under `T`", i.e. the
points of `𝒳_int^+` that return to `𝒳_int^+` for infinitely many positive times under `T = siteShift X` and under its
inverse `R` (`PartE.recurrentPart`). The symbol `𝒳_int^+` is kept for it. That it has full `𝐐₀|_{𝒳_int^+}`
measure is Poincaré recurrence, a claim. -/
def palmIntPlusRec (X : Config → Slope → ℤ → Vertex) (R : Config × Slope → Config × Slope) :
    Set (Config × Slope) :=
  PartE.recurrentPart (siteShift X) R (palmIntPlus μ C J t₀ H₀ O)

/-- **`S_int(ρ; ω)`**: `{y ∈ S(ρ; ω) : (θ_y ω, ρ) ∈ 𝒳_int^+}`, for the (restricted) set `Xint = 𝒳_int^+`
(a parameter, as in `jumpSetIntPlus`). -/
def intHorizontalSet (Xint : Set (Config × Slope)) (ω : Config) (ρ : Slope) : Set Vertex :=
  {y | y ∈ horizontalSet μ C J t₀ H₀ 0 ρ ω ∧ (latticeShift y ω, ρ) ∈ Xint}

/-- **The ordered sites `y_m(ω, ρ)`**: `S_int(ρ; ω) = {y_m : m ∈ ℤ}` with `y₀ = 0` (and, as for the sites `x_m`,
increasing first coordinates, `(y_m)₁ < (y_{m+1})₁`, the ordering of `S_int(ρ; ω) ⊆ Λ` along which `y_m` is indexed). -/
def IsIntSiteEnumeration (Xint : Set (Config × Slope)) (ω : Config) (ρ : Slope) (y : ℤ → Vertex) : Prop :=
  IsOrderedEnumeration (intHorizontalSet μ C J t₀ H₀ Xint ω ρ) y

/-- **The sites `y_m` as data**: `Y ω ρ m = y_m(ω, ρ)` wherever `S_int(ρ; ω)` has an ordered
enumeration, arbitrary elsewhere. `siteShift Y` is the first-return map `T_int(ω, ρ) = (θ_{y₁(ω, ρ)} ω, ρ)`. -/
def IsIntSiteData (Xint : Set (Config × Slope)) (Y : Config → Slope → ℤ → Vertex) : Prop :=
  ∀ (ω : Config) (ρ : Slope) (y : ℤ → Vertex), IsIntSiteEnumeration μ C J t₀ H₀ Xint ω ρ y → Y ω ρ = y

end

/-! ### Basic API -/

section API

variable {μ : PlaneNorm} {C : Canon} {J : Chart} {t₀ H₀ : ℝ} {O : OneSided}

theorem mem_palmSpace {z : Config × Slope} :
    z ∈ palmSpace μ C J t₀ H₀ ↔
      z.2 ∈ J.int μ ∧ z.1 ∈ heavyEventA μ C J t₀ H₀ 0 ∧ z.2 ∈ heavyBigeoSlopes μ J t₀ z.1 0 :=
  Iff.rfl

theorem palmIntPlus_subset : palmIntPlus μ C J t₀ H₀ O ⊆ palmSpace μ C J t₀ H₀ :=
  fun _ h => h.1

theorem palmIntMinus_subset : palmIntMinus μ C J t₀ H₀ O ⊆ palmSpace μ C J t₀ H₀ :=
  fun _ h => h.1

theorem zIter_zero {X : Type*} (T R : X → X) (z : X) : zIter T R 0 z = z :=
  rfl

theorem zIter_natCast {X : Type*} (T R : X → X) (n : ℕ) (z : X) : zIter T R (n : ℤ) z = T^[n] z :=
  rfl

theorem siteShift_apply (X : Config → Slope → ℤ → Vertex) (z : Config × Slope) :
    siteShift X z = (latticeShift (X z.1 z.2 1) z.1, z.2) :=
  rfl

theorem palmExt_subset_palmSpace {X : Config → Slope → ℤ → Vertex} {R : Config × Slope → Config × Slope} :
    palmExt μ C J t₀ H₀ O X R ⊆ palmSpace μ C J t₀ H₀ :=
  fun _ h => (h 0).1

theorem palmIntPlusRec_subset {X : Config → Slope → ℤ → Vertex} {R : Config × Slope → Config × Slope} :
    palmIntPlusRec μ C J t₀ H₀ O X R ⊆ palmIntPlus μ C J t₀ H₀ O :=
  PartE.recurrentPart_subset _

theorem intHorizontalSet_subset {Xint : Set (Config × Slope)} {ω : Config} {ρ : Slope} :
    intHorizontalSet μ C J t₀ H₀ Xint ω ρ ⊆ horizontalSet μ C J t₀ H₀ 0 ρ ω :=
  fun _ h => h.1

end API

end AhlbergHoffman.A2.PartF
