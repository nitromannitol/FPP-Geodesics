/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core.Paths
public import AhlbergHoffman.A2.PartE.Core.Excess
public import AhlbergHoffman.A2.PartF.Core.Slopes
public import AhlbergHoffman.A2.Statements.LatticeShift

/-!
# Anchoring, the slope selector `ρ*`, the canonical excess and `𝒥_int^+`

Definitions shared by the proof that there is no bigeodesic under A2. The one-sided objects
`G_{ρ±}`, `B_{ρ±}` are the data `O : OneSided` of `Slopes.lean`, the canonical families `G_r` are `C : Canon`, and
the almost-sure events `Ω_2, …, Ω_4` are not part of the definitions (the statements say `∀ᵐ ω ∂P, …`). Paths from
`x` are written by their vertices after the root (`PartD.cyl`, `PartD.pathPrefix`). No definition below has a
default value outside its natural domain.

* `Mstar A₀ t₀ γ hγ` — `M_* := max(t₀, 4A₀/γ) + 1` (the domain `γ > 0` of the finite-energy clause of A2 is a proof argument);
* `IsAnchoredLeft`, `IsAnchoredRight`, `IsAnchoredTwoSided` — `ρ ∈ D ∩ int(J)` anchored on the left / on the right /
  two-sided at `x` (with `2 M_*` as the real parameter `2 * Ms`);
* `IsCutMin`, `IsCutMax` — `γ = min_⪯ S`, `γ = max_⪯ S` for a set `S` of rays from `x` in the cut order `⪯`;
* `IsGammaMin` — `γ = γ_min(w₀, P₂; ω) = min_⪯ Cyl_{w₀}(P₂; ω)`;
* `IsRhoStar` — `ρ = ρ*(w₀, P₂; ω) = ρ(γ_min(w₀, P₂; ω))` on its natural domain;
* `rayDefect` — `d_{B_γ}^ω(x, z) = T_ω(x, z) - B_γ(x, z)` (the defect `d_b` for `b = B_γ`);
* `canonExcessPlus`, `canonExcessMinus` — `F_x^±(γ) = sup_{z ∈ V(G_{ρ±}(x))} d_{B_γ}^ω(x, z)` in `[-∞, ∞]`;
* `IsAdmissibleCyl` — the prefix cylinder `Cyl_x(P₁; ω)` is `ρ`-admissible at `x`;
* `GloballyCoalescent` — a family `H` of rays from all vertices is globally coalescent;
* `jumpSetIntPlus` — `𝒥_int^+(ω)`, with the Palm set `𝒳_int^+` as the parameter `Xint`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-! ### The constant `M_*` and anchoring -/

/-- The constant `M_* := max(t₀, 4A₀/γ) + 1` for the deterministic constants `A₀`, `t₀` and the
heavy-edge fraction `γ` of the finite-energy clause of A2. The domain `γ > 0` of that clause is a proof argument, so that the quotient
`4A₀/γ` never takes Lean's value at `γ = 0`. The hypothesis `A₀ > 6 μ(e₁)` is a hypothesis of the
statements that use `M_*`, not part of its definition. -/
noncomputable def Mstar (A₀ t₀ γ : ℝ) (_ : 0 < γ) : ℝ :=
  max t₀ (4 * A₀ / γ) + 1

/-- **`ρ` is anchored on the left at `x`**: `ρ ∈ D ∩ int(J)` and there is `w₀ ∈ ℤ²` with
`G_{ρ+}(w₀) ≠ G_{ρ-}(w₀)` and `B_{ρ+}(w₀, x) - B_{ρ-}(w₀, x) > 2 M_*`. The real parameter `Ms` stands for the
constant `M_*` (`Mstar A₀ t₀ γ hγ`). -/
def IsAnchoredLeft (P : Measure Config) (μ : PlaneNorm) (J : Chart) (O : OneSided) (Ms : ℝ) (ω : Config)
    (x : Vertex) (ρ : Slope) : Prop :=
  ρ ∈ slopeSet P ∧ ρ ∈ J.int μ ∧
    ∃ w₀ : Vertex, O.Gp ρ ω w₀ ≠ O.Gm ρ ω w₀ ∧ 2 * Ms < O.Bp ρ ω w₀ x - O.Bm ρ ω w₀ x

/-- **`ρ` is anchored on the right at `x`**: `ρ ∈ D ∩ int(J)` and there is `w₀ ∈ ℤ²` with
`G_{ρ+}(w₀) ≠ G_{ρ-}(w₀)` and `B_{ρ+}(x, w₀) - B_{ρ-}(x, w₀) > 2 M_*`. -/
def IsAnchoredRight (P : Measure Config) (μ : PlaneNorm) (J : Chart) (O : OneSided) (Ms : ℝ) (ω : Config)
    (x : Vertex) (ρ : Slope) : Prop :=
  ρ ∈ slopeSet P ∧ ρ ∈ J.int μ ∧
    ∃ w₀ : Vertex, O.Gp ρ ω w₀ ≠ O.Gm ρ ω w₀ ∧ 2 * Ms < O.Bp ρ ω x w₀ - O.Bm ρ ω x w₀

/-- **`ρ` is two-sided anchored at `x`**: `ρ` is anchored both on the left and on the right
at `x` (the proof takes `w₀ = y_{-m}` for the left and `w₁ = y_{+m}` for the right anchoring). -/
def IsAnchoredTwoSided (P : Measure Config) (μ : PlaneNorm) (J : Chart) (O : OneSided) (Ms : ℝ) (ω : Config)
    (x : Vertex) (ρ : Slope) : Prop :=
  IsAnchoredLeft P μ J O Ms ω x ρ ∧ IsAnchoredRight P μ J O Ms ω x ρ

/-! ### The cut order: minima and maxima, `γ_min` and `ρ*` (lines 538–542) -/

/-- `γ = min_⪯ S`: `γ ∈ S` and `end(γ) ⪯ end(g)` for every `g ∈ S`, in the cut order `⪯` at
`x` (`cutLE`). Only the end of `γ` is determined. -/
def IsCutMin (C : Canon) (J : Chart) (ω : Config) (x : Vertex) (S : Set Ray) (γ : Ray) : Prop :=
  γ ∈ S ∧ ∀ g ∈ S, cutLE C J ω x γ g

/-- `γ = max_⪯ S`: `γ ∈ S` and `end(g) ⪯ end(γ)` for every `g ∈ S`, in the cut order `⪯` at
`x` (`cutLE`). Only the end of `γ` is determined. -/
def IsCutMax (C : Canon) (J : Chart) (ω : Config) (x : Vertex) (S : Set Ray) (γ : Ray) : Prop :=
  γ ∈ S ∧ ∀ g ∈ S, cutLE C J ω x g γ

/-- `γ = γ_min(w₀, P₂; ω) := min_⪯ Cyl_{w₀}(P₂; ω)`: `γ` is a ray of the prefix cylinder
`Cyl_{w₀}(P₂; ω)` whose end is `⪯`-below that of every ray of the cylinder. The existence of the minimum and
the Borel measurability of `γ_min` are not part of the definition (they hold modulo `P`-null sets, since the
canonical data are determined only almost surely). -/
def IsGammaMin (C : Canon) (J : Chart) (ω : Config) (w₀ : Vertex) (P₂ : List Vertex) (γ : Ray) : Prop :=
  IsCutMin C J ω w₀ (PartD.cyl ω w₀ P₂) γ

/-- `ρ = ρ*(w₀, P₂; ω) := ρ(γ_min(w₀, P₂; ω))`, on the domain
`{P₂ ≠ G_{r⋆}(w₀)[0, m₂], Cyl_{w₀}(P₂; ω) ≠ ∅}` with `m₂ = |P₂| ≥ 1`: some ray `γ = γ_min(w₀, P₂; ω)` is
Busemann-linear to `ρ`. (`Cyl ≠ ∅` forces `P₂` to be a finite simple path from `w₀`; `G_{r⋆}` is
`C.G J.rStar`.) That `ρ* ∈ D` and that `ρ*` is Borel hold modulo `P`-null sets and are not part of the definition. -/
def IsRhoStar (C : Canon) (J : Chart) (ω : Config) (w₀ : Vertex) (P₂ : List Vertex) (ρ : Slope) : Prop :=
  1 ≤ P₂.length ∧ P₂ ≠ PartD.pathPrefix (C.G J.rStar ω w₀) P₂.length ∧ (PartD.cyl ω w₀ P₂).Nonempty ∧
    ∃ γ : Ray, IsGammaMin C J ω w₀ P₂ γ ∧ BusemannLinearTo ω γ ρ

/-! ### The canonical excess `F_x^±` and admissible cylinders (lines 558–563) -/

/-- The defect `d_{B_γ}^ω(x, z) = T_ω(x, z) - B_γ(x, z)` of the Busemann function of the geodesic ray `γ` from `x`
(the defect `d_b(x, y) := T_ω(x, y) - b(x, y)` for `b = B_γ`; `B_γ` is `PartE.rayBusemann`, with the
domain `γ ∈ rays ω x` as a proof argument). -/
noncomputable def rayDefect (ω : Config) (γ : Ray) (x z : Vertex) (h : γ ∈ rays ω x) : ℝ :=
  (passageTime ω x z : ℝ) - PartE.rayBusemann ω γ x z h

/-- **`F_x^+(γ) := sup_{z ∈ V(G_{ρ+}(x))} d_{B_γ}^ω(x, z)`**, the canonical excess along
`G_{ρ+}(x)` (`O.Gp ρ ω x`) of the ray `γ` from `x` (`h : γ ∈ rays ω x`, the domain of `B_γ`; one usually takes
`γ ∈ 𝓘_ρ(x)`, which implies it). The value lies in `EReal`: nonnegativity of `d_{B_γ}` is a property, not part of
the definition, and `ℝ≥0∞` would truncate negative values, whereas `EReal` does not (and matches `PartE.excessPsi`).
The equality of the supremum with the limit `lim_m (B_{ρ+}(x, G_{ρ+}(x)_m) - B_γ(x, G_{ρ+}(x)_m))` is a separate
claim. -/
noncomputable def canonExcessPlus (O : OneSided) (ω : Config) (x : Vertex) (ρ : Slope) (γ : Ray)
    (h : γ ∈ rays ω x) : EReal :=
  ⨆ z ∈ Set.range (O.Gp ρ ω x), ((rayDefect ω γ x z h : ℝ) : EReal)

/-- **`F_x^-(γ) := sup_{z ∈ V(G_{ρ-}(x))} d_{B_γ}^ω(x, z)`**: as `canonExcessPlus`, with the
supremum over the vertices of `G_{ρ-}(x)` (`O.Gm ρ ω x`). -/
noncomputable def canonExcessMinus (O : OneSided) (ω : Config) (x : Vertex) (ρ : Slope) (γ : Ray)
    (h : γ ∈ rays ω x) : EReal :=
  ⨆ z ∈ Set.range (O.Gm ρ ω x), ((rayDefect ω γ x z h : ℝ) : EReal)

/-- **The prefix cylinder `Cyl_x(P₁; ω)` is `ρ`-admissible at `x`**: `P₁` is a path from `x` of
length `m₁ ≥ 1`, `Cyl_x(P₁; ω) ≠ ∅` (so `P₁` is a finite simple path from `x`), `Cyl_x(P₁; ω) ⊆ 𝓘_ρ(x)`
(`labelRays`), and `P₁ ∉ {G_{ρ+}(x)[0, m₁], G_{ρ-}(x)[0, m₁], G_{r⋆}(x)[0, m₁]}`. The slope `ρ ∈ D ∩ int(J)` is the
context in which `O.Gp`, `O.Gm` are `G_{ρ±}`. Here `𝓘_ρ(x)` is the set of rays with label `ρ`;
that it agrees with the interval `[G_{ρ+}(x), G_{ρ-}(x)]` (`endInterval`) is proved separately. -/
def IsAdmissibleCyl (C : Canon) (J : Chart) (O : OneSided) (ω : Config) (x : Vertex) (ρ : Slope)
    (P₁ : List Vertex) : Prop :=
  1 ≤ P₁.length ∧ (PartD.cyl ω x P₁).Nonempty ∧ PartD.cyl ω x P₁ ⊆ labelRays ω x ρ ∧
    P₁ ∉ [PartD.pathPrefix (O.Gp ρ ω x) P₁.length, PartD.pathPrefix (O.Gm ρ ω x) P₁.length,
      PartD.pathPrefix (C.G J.rStar ω x) P₁.length]

/-! ### Global coalescence and `𝒥_int^+` (lines 627–632) -/

/-- A family `H` of rays, one from every vertex, is **globally coalescent**: any two of its rays coalesce
(the rays `H(x)`, `H(y)` share an identical tail). That the rays are geodesic is a
property of `G_{ρ±}` stated separately. -/
def GloballyCoalescent (H : Vertex → Ray) : Prop :=
  ∀ x y : Vertex, Coalesce (H x) (H y)

/-- **`𝒥_int^+(ω)`**: the slopes `ρ ∈ 𝒥(ω)` for which there is `z ∈ ℤ²` with
`(θ_z ω, ρ) ∈ 𝒳_int^+`, `ρ` is two-sided anchored at every `x ∈ ℤ²`, and both `G_{ρ+}(·; ω)` and `G_{ρ-}(·; ω)`
are globally coalescent. The Palm set `𝒳_int^+ ⊆ Ω × int(J)` is the parameter `Xint`, `θ_z` is `latticeShift z`,
and `Ms` stands for `M_*`. -/
def jumpSetIntPlus (P : Measure Config) (μ : PlaneNorm) (J : Chart) (O : OneSided) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (ω : Config) : Set Slope :=
  {ρ | ρ ∈ jumpSet P μ J O ω ∧ (∃ z : Vertex, (latticeShift z ω, ρ) ∈ Xint) ∧
    (∀ x : Vertex, IsAnchoredTwoSided P μ J O Ms ω x ρ) ∧
    GloballyCoalescent (O.Gp ρ ω) ∧ GloballyCoalescent (O.Gm ρ ω)}

/-! ### Basic API -/

theorem jumpSetIntPlus_subset_jumpSet (P : Measure Config) (μ : PlaneNorm) (J : Chart) (O : OneSided) (Ms : ℝ)
    (Xint : Set (Config × Slope)) (ω : Config) : jumpSetIntPlus P μ J O Ms Xint ω ⊆ jumpSet P μ J O ω :=
  fun _ h => h.1

theorem IsAnchoredTwoSided.left {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided} {Ms : ℝ}
    {ω : Config} {x : Vertex} {ρ : Slope} (h : IsAnchoredTwoSided P μ J O Ms ω x ρ) :
    IsAnchoredLeft P μ J O Ms ω x ρ :=
  h.1

theorem IsAnchoredTwoSided.right {P : Measure Config} {μ : PlaneNorm} {J : Chart} {O : OneSided} {Ms : ℝ}
    {ω : Config} {x : Vertex} {ρ : Slope} (h : IsAnchoredTwoSided P μ J O Ms ω x ρ) :
    IsAnchoredRight P μ J O Ms ω x ρ :=
  h.2

theorem IsGammaMin.mem_cyl {C : Canon} {J : Chart} {ω : Config} {w₀ : Vertex} {P₂ : List Vertex} {γ : Ray}
    (h : IsGammaMin C J ω w₀ P₂ γ) : γ ∈ PartD.cyl ω w₀ P₂ :=
  h.1

theorem canonExcessPlus_eq_iSup_nat (O : OneSided) (ω : Config) (x : Vertex) (ρ : Slope) (γ : Ray)
    (h : γ ∈ rays ω x) :
    canonExcessPlus O ω x ρ γ h = ⨆ m : ℕ, ((rayDefect ω γ x (O.Gp ρ ω x m) h : ℝ) : EReal) :=
  iSup_range

theorem canonExcessMinus_eq_iSup_nat (O : OneSided) (ω : Config) (x : Vertex) (ρ : Slope) (γ : Ray)
    (h : γ ∈ rays ω x) :
    canonExcessMinus O ω x ρ γ h = ⨆ m : ℕ, ((rayDefect ω γ x (O.Gm ρ ω x m) h : ℝ) : EReal) :=
  iSup_range

end AhlbergHoffman.A2.PartF
