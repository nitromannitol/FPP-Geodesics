/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Statements.OtherEdges
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartB.Defs
public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.ExactForms.Forms
public import AhlbergHoffman.A2.PartD.Route.ExactForms.Forms3.Defect
public import AhlbergHoffman.A2.PartD.Route.FusionAllRoot
public import AhlbergHoffman.A2.PartD.Route.FusionAllRootSelect
public import AhlbergHoffman.A2.PartD.Route.FusionClass
public import AhlbergHoffman.A2.PartD.Route.FusionClassBorel
public import AhlbergHoffman.A2.PartD.Route.FusionClassSelect
public import AhlbergHoffman.A2.PartD.Route.FusionEdgeCount
public import AhlbergHoffman.A2.PartD.Route.FusionFailureBorel
public import AhlbergHoffman.A2.PartD.Route.FusionForcing
public import AhlbergHoffman.A2.PartD.Route.FusionLowering
public import AhlbergHoffman.A2.PartD.Route.FusionOld.Pieces
public import AhlbergHoffman.A2.PartD.Route.FusionOutput
public import AhlbergHoffman.A2.PartD.Route.HeavyEdges

/-!
# The proof of capped connector fusion

The statements below split the proof of the main statement `exists_fusion_selector`
(`Obligations/Fusion.lean`) into steps.

Scope. Fusion is used only for prefix cylinders inside some `𝒪_J` without caps; the classes in the proof are
`fusionClass ω v Q C = S(ω, v, Q, C)` (cylinder plus finitely many connector conditions). Caps (rational upper
bounds on Busemann values) are not needed and are left out. The divergence part of the finite-edit defect lemma is used as an input (its statement is not restated).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

/-! ### Compact class, Borel nonemptiness test and Borel least member -/

/-- **Compactness of the constrained class**: for every configuration, root, prefix path and finite
list of connector conditions the class `S(ω, v, Q, C)` is compact in the ray space `ℕ → ℤ²` (product of discrete
topologies). Proof: closed subset of the compact `rays ω v` (`isCompact_rays`); the cylinder and the end-point
equation are closed, and `h ↦ connectorRay x π h q` is continuous (each coordinate reads one coordinate of `h`) into
the closed set `rays ω x`. No caps. -/
theorem isCompact_fusionClass (ω : Config) (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) :
    IsCompact (fusionClass ω v Q C) := by
  exact isCompact_fusionClass_proof ω v Q C

/-- **Borel nonemptiness test**: the nonemptiness test of the class is Borel in `ω`.
Proof: by compactness (König) the class is nonempty iff for every depth `m` some finite prefix satisfies all
conditions up to depth `m`; each such condition is measurable in `ω` (measurable passage times), a countable
intersection of finite unions. -/
theorem measurableSet_fusionClass_nonempty (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) :
    MeasurableSet {ω : Config | (fusionClass ω v Q C).Nonempty} := by
  exact measurableSet_fusionClass_nonempty_proof v Q C

/-- **Borel selection of the lexicographically least member**: there is a Borel selection `sel ω` of the
lexicographically least member of the class whenever it is nonempty. Proof: successive coordinates, the least
extendible code at each depth (extendibility is the Borel nonemptiness test for the longer cylinder with the same
connectors), limit of measurable coordinates. Uses compactness of the class and the Borel nonemptiness test. -/
theorem exists_borel_lexLeast_fusionClass (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) :
    ∃ sel : Config → ℕ → ℤ × ℤ, (∀ k, Measurable fun ω => sel ω k) ∧
      ∀ ω, (fusionClass ω v Q C).Nonempty →
        sel ω ∈ fusionClass ω v Q C ∧ ∀ g ∈ fusionClass ω v Q C, LexLE (sel ω) g := by
  exact exists_borel_lexLeast_fusionClass_proof v Q C

/-- **The failure event is Borel**: the failure event `A` (without the `𝒪_J` condition)
is Borel for every `(v, Q, C, x)`. Proof: `{(ω, g, ρ)}` with `g` in the class, `ρ ∈ rays ω x` and equal tails after
shifts `(i, j)` is a Borel set with compact sections, so its projection is Borel; combine with the Borel
nonemptiness test. (This is a Borel-set-with-compact-sections projection, not a mere countable operation.) The
`𝒪_J` condition `∀ g ∈ cyl, EndsCCW …` is not a countable operation and is only treated through outer measure in
the null-failure statement below. -/
theorem measurableSet_fusionFailure (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (x : ℤ × ℤ) :
    MeasurableSet {ω : Config | FusionFailure ω v Q C x} := by
  exact measurableSet_fusionFailure_proof v Q C x

/-! ### Lowering one edge (deterministic) -/

/-- **Lowering an edge, first half**: lowering the weight of an edge `e`
on a ray `h` from `v` (to `s ∈ (0, ω e]`) preserves `h` as a ray, and, if `e` occurs on `h` at an index `j` not
before the end `q` of every connector, preserves membership of `h` in `S(ω, v, Q, C)`. Proof: a lowered walk loses
at most the lowering per use of `e` (loops removed), a segment of `h` or of a connector ray that contains `e` loses
exactly the lowering, and every other segment is a subsegment of a longer one containing `e`. -/
theorem lowerEdge_preserves_fusionClass {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ}
    {Q : List (ℤ × ℤ)} {C : List Connector} {h : ℕ → ℤ × ℤ} (hh : h ∈ fusionClass ω v Q C)
    {e : Edge} {j : ℕ} (hj : s(h j, h (j + 1)) = (e : Sym2 (ℤ × ℤ))) (hq : ∀ c ∈ C, c.2.2 ≤ j)
    {s : ℝ≥0} (_hs0 : 0 < s) (hs : s ≤ ω e) :
    h ∈ fusionClass (lowerEdge ω e s) v Q C := by
  exact lowerEdge_preserves_fusionClass_proof hω hh hj hq hs

/-- **Lowering an edge, second half**: for `ω' = lowerEdge ω e s` with
`s ≤ ω e` and Busemann functions `B` of `h` in `ω`, `B'` in `ω'` (`q_h^v(x) = B v x`): if `h ∈ rays ω v` traverses
`e` then `B v x - (ω e - s) ≤ B' v x ≤ B v x`; and a ray `k ∈ rays ω' v` that avoids `e` is also a ray of `ω`, with
`B_k v x ≤ B'_k v x` for the Busemann functions of `k` in `ω`, `ω'`. Proof: `T_old(v,h_m) - T_new(v,h_m) = d` for
large `m` while `T_old(x,·) - d ≤ T_new(x,·) ≤ T_old(x,·)`; for `k` avoiding `e`, `T(v,k_m)` is unchanged and
`T_old(x,k_m) ≥ T_new(x,k_m)`. -/
theorem lowerEdge_busemann_bounds {ω : Config} {v : ℤ × ℤ} {e : Edge} {s : ℝ≥0} (hs : s ≤ ω e) :
    (∀ h ∈ rays ω v, RayUsesEdge h e → ∀ B B' : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω h B →
      IsBusemann (lowerEdge ω e s) h B' → ∀ x, B v x - ((ω e : ℝ) - s) ≤ B' v x ∧ B' v x ≤ B v x) ∧
    (∀ k ∈ rays (lowerEdge ω e s) v, ¬ RayUsesEdge k e → k ∈ rays ω v ∧
      ∀ B B' : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω k B → IsBusemann (lowerEdge ω e s) k B' →
        ∀ x, B v x ≤ B' v x) := by
  exact lowerEdge_busemann_bounds_proof hs

/-! ### Eligible heavy edges and the defect at the endpoints of `J` -/

/-- **Eligible heavy edges**: under A2 there are constants `t, δ, γ` of
the heavy-edge condition in A2 (which includes `P(ω_e < t - δ | other edges) > δ`), `A0, M, L` with `M > max(t, 4 A0/γ)`, and measurable
events `C n` with `P(C n) → 1` such that on `C n ∩ {metric}`, every ray `h` from `0` has a set `F` of at least
`γ n / 2` edges, each outside `E(K_n)`, traversed by `h` at an index `j ≥ n` (the segment from the last visit of
`K_n` to the first visit of `∂K_{2n}`), with `t < ω_e ≤ M`; and on `C n` geodesic paths between points of `K_{2n}`
have length at most `L · 2n` (the geodesic-length condition in A2). Proof: the heavy-edge condition gives more than `γ n` heavy edges (length at least `n`),
the shape theorem gives total weight at most `A0 n` (`A0 > 4 μ(e₁)`), so fewer than `A0 n / M < γ n / 4` edges
exceed `M`. Roots other than `0` follow by translation. -/
theorem exists_eligible_heavy_edges (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∃ (t δ γ A0 M L : ℝ) (C : ℕ → Set Config), 0 < t ∧ 0 < δ ∧ 0 < γ ∧ 0 < A0 ∧ 0 ≤ L ∧
      max t (4 * A0 / γ) < M ∧
      (∀ e : Edge, ∀ᵐ ω ∂P, δ < condExp (otherEdges e) P
        ({ω' : Config | (ω' e : ℝ) < t - δ}.indicator fun _ => (1 : ℝ)) ω) ∧
      (∀ n, MeasurableSet (C n)) ∧ Tendsto (fun n => P (C n)) atTop (𝓝 1) ∧
      ∀ (n : ℕ) (ω : Config), ω ∈ C n →
        (∀ x y : ℤ × ℤ, max |x.1| |x.2| ≤ ((2 * n : ℕ) : ℤ) → max |y.1| |y.2| ≤ ((2 * n : ℕ) : ℤ) →
          ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ)) ∧
        (IsMetricConfig ω → ∀ h ∈ rays ω 0, ∃ F : Finset Edge, γ * n / 2 ≤ (F.card : ℝ) ∧
          ∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ t < (ω e : ℝ) ∧ (ω e : ℝ) ≤ M ∧
            ∃ j, n ≤ j ∧ s(h j, h (j + 1)) = (e : Sym2 (ℤ × ℤ))) := by
  exact exists_eligible_heavy_edges_proof P hP

/-- **Divergent defects at the endpoints of a gap**: by the divergence part of the finite-edit defect lemma at the endpoints
`a, b` of a gap (used as an input, not restated): almost surely, for every gap `J = (a, b)`, every ray `h` from `0`
strictly between `G_a(0)` and `G_b(0)` (so `h` differs from both, since strict `EndsCCW` excludes equality), and
every `M`, eventually along `h` both defects `T(0, h_j) - B_a(0, h_j)` and `T(0, h_j) - B_b(0, h_j)` exceed `3M`. -/
theorem ae_defect_eventually_large (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) :
    ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      ∀ Ba Bb : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω (G a ω 0) Ba → IsBusemann ω (G b ω 0) Bb →
      ∀ h ∈ rays ω 0, EndsCCW (G a ω 0) h (G b ω 0) → ∀ M : ℝ, ∀ᶠ j in atTop,
        3 * M < (passageTime ω 0 (h j) : ℝ) - Ba 0 (h j) ∧
        3 * M < (passageTime ω 0 (h j) : ℝ) - Bb 0 (h j) := by
  exact ae_defect_eventually_large_proof P hP G hG

/-! ### Preservation of the boundary rays -/

/-- **Lowering preserves boundary rays, first half**: deterministic. If `G` is a ray
from `0` of a metric configuration with Busemann function `B`, the weight of `e = {y, z}` is at most `M`, and both
endpoints have defect `T(0,·) - B(0,·) > 3M`, then lowering `e` (to any `s ∈ (0, ω e]`) leaves `G` a ray. Proof:
a competitor through `e` has excess more than `3M` over `G` (the finite excess decreases to the defect, and the
defect at a vertex relative to `G_i` is at least that relative to `0`), loses at most `M`, and so still loses to
the segment of `G`, whose cost did not increase. -/
theorem lowerEdge_preserves_boundary_ray {ω : Config} (hω : IsMetricConfig ω) {G : ℕ → ℤ × ℤ}
    (hG : G ∈ rays ω 0) {B : ℤ × ℤ → ℤ × ℤ → ℝ} (hB : IsBusemann ω G B) {M : ℝ} {e : Edge} {y z : ℤ × ℤ}
    (he : (e : Sym2 (ℤ × ℤ)) = s(y, z)) (hw : (ω e : ℝ) ≤ M)
    (hy : 3 * M < (passageTime ω 0 y : ℝ) - B 0 y) (_hz : 3 * M < (passageTime ω 0 z : ℝ) - B 0 z)
    {s : ℝ≥0} (hs0 : 0 < s) (hs : s ≤ ω e) : G ∈ rays (lowerEdge ω e s) 0 := by
  exact lowerEdge_preserves_boundary_ray_proof hω hG hB he hw hy hs0 hs

/-- **Lowering preserves boundary rays, slope part**: deterministic. If `g` is a ray from
`0` in both `ω` and `ω' = lowerEdge ω e s` (`s ≤ ω e`) and its Busemann function in `ω` is asymptotically linear to
`a`, then so is its Busemann function in `ω'`. Proof: the limits `T(x,g_k) - T(0,g_k)` exist (monotone, bounded),
and `B'(0,y)` differs from `B(0,y)` by at most `ω e - s`. -/
theorem busemannLinearTo_lowerEdge {ω : Config} {e : Edge} {s : ℝ≥0} (hs : s ≤ ω e) {g : ℕ → ℤ × ℤ}
    {a : Plane →L[ℝ] ℝ} (_hg : g ∈ rays ω 0) (hg' : g ∈ rays (lowerEdge ω e s) 0)
    (hlin : BusemannLinearTo ω g a) : BusemannLinearTo (lowerEdge ω e s) g a := by
  exact busemannLinearTo_lowerEdge_proof hs hg' hlin

/-- **Lowering preserves boundary rays, identification**: for a
canonical family `G` of slope `a`, almost surely in the output configuration `ω'`: every ray `g` from `0` that is a
ray also of a configuration `ω` with `ω' = lowerEdge ω e s` (`s ≤ ω e`) and has Busemann function linear to `a` in
`ω`, equals `G ω' 0`. Proof: the slope part above and `ae_fixed_slope_unique` in `ω'` (a `P`-typical environment; the
quantification over `ω, e, s` is deterministic). The fixed-slope uniqueness applies in the redrawn
environment because this is the almost sure event of the output. -/
theorem ae_lowered_ray_eq_canonical (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {a : Plane →L[ℝ] ℝ} (hG : IsCanonicalFamily P G a) :
    ∀ᵐ ω' ∂P, ∀ (ω : Config) (e : Edge) (s : ℝ≥0), ω' = lowerEdge ω e s → s ≤ ω e →
      ∀ g ∈ rays ω 0, g ∈ rays ω' 0 → BusemannLinearTo ω g a → g = G ω' 0 := by
  exact ae_lowered_ray_eq_canonical_proof P hP hG

/-! ### Forcing -/

/-- **Forcing**: deterministic. Let `h` be a ray from `v` in `ω` and in the
metric configuration `ω' = lowerEdge ω e s`, traversing `e` at index `j`, with `ω e > t`, `s < t - δ`, and let `π`
be a walk from `x` to `h q` (`q ≤ j`) of continuing excess `< δ/4`: for all large `m`,
`cost π + T(h q, h m) < T(x, h m) + δ/4`. Then in `ω'` the geodesics from `x` to late `h m` all traverse `e`
forward and then follow `h`, so there is a geodesic ray from `x` in `ω'` coalescing with `h`. Proof: the connector
path costs less than `T_old(x,h_m) - 3δ/4` after lowering; paths avoiding `e` cost at least `T_old`; backward
traversal of `e` visits `h_{j+1}` twice; uniqueness of geodesics glues the tail. -/
theorem exists_coalescing_ray_after_lowering {ω : Config} {e : Edge} {s : ℝ≥0}
    (hω' : IsMetricConfig (lowerEdge ω e s)) {v x : ℤ × ℤ} {h : ℕ → ℤ × ℤ} (hh : h ∈ rays ω v)
    (hh' : h ∈ rays (lowerEdge ω e s) v) {j q : ℕ} (hj : s(h j, h (j + 1)) = (e : Sym2 (ℤ × ℤ)))
    (hqj : q ≤ j) {t δ : ℝ} (hδ : 0 < δ) (ht : t < ω e) (hs : (s : ℝ) < t - δ) (π : grid.Walk x (h q))
    (hconn : ∃ m0, ∀ m ≥ m0, (walkCost ω π : ℝ) + passageTime ω (h q) (h m) <
      passageTime ω x (h m) + δ / 4) :
    ∃ ρ ∈ rays (lowerEdge ω e s) x, Coalesce ρ h := by
  exact exists_coalescing_ray_after_lowering_proof hω' hh hh' hj hqj hδ ht hs π hconn

/-- **A connector of small continuing excess**: for a ray `h`
from `v`, a source `x` and `ε > 0`, there are an index `q` and a walk `π` from `x` to `h q` whose continuing excess is
`< ε`: for all large `m`, `cost(π) + T(h_q, h_m) < T(x, h_m) + ε`. Proof: take `π` nearly optimal; the excess tends
to `T(x, h_q) - T(h_0, h_q) - B_h(x, h_0)`, which decreases to `0` as `q → ∞` (the Busemann limit of the ray
exists by monotonicity). Used in the null-failure statement below. -/
theorem exists_connector_small_excess {ω : Config} {v : ℤ × ℤ} {h : ℕ → ℤ × ℤ} (hh : h ∈ rays ω v)
    (x : ℤ × ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℕ) (π : grid.Walk x (h q)) (m₀ : ℕ), ∀ m ≥ m₀,
      (walkCost ω π : ℝ) + passageTime ω (h q) (h m) < passageTime ω x (h m) + ε := by
  exact exists_connector_small_excess_proof hh x hε

/-! ### Output rule, pull-back and edge count -/

/-- **The output rule**: for fixed `(v, Q, C, x)` there is a Borel
rule choosing the first connector code `c` for `x` (in the enumeration `Encodable.encode`) whose class
`S(ω, v, Q, c :: C)` is nonempty, together with the lexicographically least ray `sel ω` of that class (whenever such
a code exists). Proof: the Borel nonemptiness test for each of the countably many codes and the Borel selection
of the least member. -/
theorem exists_output_rule (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (C : List Connector) (x : ℤ × ℤ) :
    ∃ (code : Config → Connector) (sel : Config → ℕ → ℤ × ℤ),
      (∀ c, MeasurableSet {ω | code ω = c}) ∧ (∀ k, Measurable fun ω => sel ω k) ∧
      ∀ ω, (∃ c : Connector, c.1 = x ∧ (fusionClass ω v Q (c :: C)).Nonempty) →
        (code ω).1 = x ∧ sel ω ∈ fusionClass ω v Q (code ω :: C) ∧
        (∀ g ∈ fusionClass ω v Q (code ω :: C), LexLE (sel ω) g) ∧
        ∀ c : Connector, c.1 = x → Encodable.encode c < Encodable.encode (code ω) →
          fusionClass ω v Q (c :: C) = ∅ := by
  exact exists_output_rule_proof v Q C x

/-- **Pull-back of the output**: deterministic. Let `ω' = lowerEdge ω e s`
with `s ≤ ω e`, `c` a connector with source `x`, `h'` a member of `S(ω', v, Q, c :: C)`, and suppose `h'` and all
the connector rays `connectorRay c'.1 c'.2.1 h' c'.2.2` (`c' ∈ c :: C`) avoid `e` (these are the `N = 2 + |C|`
source rays). Then `h' ∈ S(ω, v, Q, c :: C) ⊆ S(ω, v, Q, C)` and the ray `connectorRay x c.2.1 h' c.2.2 ∈ rays ω x`
coalesces with `h'`; in particular `FusionFailure ω v Q C x` is false. Proof: rays avoiding `e` that are geodesic after
lowering are geodesic before (`T_old ≥ T_new` and equal along a path avoiding `e`). -/
theorem fusionClass_pullback {ω : Config} {e : Edge} {s : ℝ≥0} (hs : s ≤ ω e) {v : ℤ × ℤ}
    {Q : List (ℤ × ℤ)} {C : List Connector} {c : Connector} {h' : ℕ → ℤ × ℤ}
    (hh' : h' ∈ fusionClass (lowerEdge ω e s) v Q (c :: C)) (havoid : ¬ RayUsesEdge h' e)
    (hconn : ∀ c' ∈ c :: C, ¬ RayUsesEdge (connectorRay c'.1 c'.2.1 h' c'.2.2) e) :
    h' ∈ fusionClass ω v Q (c :: C) ∧ (∃ ρ ∈ rays ω c.1, Coalesce ρ h') ∧ ¬ FusionFailure ω v Q C c.1 := by
  exact fusionClass_pullback_proof hs hh' havoid hconn

/-- **Edge count**: deterministic. If `ω` is metric
and geodesic paths between points of `K_{2n}` have length at most `L · 2n` (`L ≥ 0`), then the edges with both endpoints in `K_{2n}` traversed by `N` rays number at most
`N (4L + 2) n`. Proof: a simple ray visits `K_{2n}` between a first and a last index, a geodesic segment between two
points of the box, so at most `2 L n` of its edges lie in the box. -/
theorem card_edges_of_rays_in_box {ω : Config} (hω : IsMetricConfig ω) {L : ℝ} (hL : 0 ≤ L) {n : ℕ}
    (hlen : ∀ x y : ℤ × ℤ, max |x.1| |x.2| ≤ ((2 * n : ℕ) : ℤ) → max |y.1| |y.2| ≤ ((2 * n : ℕ) : ℤ) →
      ∀ p : grid.Walk x y, p.IsPath → IsGeodesic ω p → (p.length : ℝ) ≤ L * ((2 * n : ℕ) : ℝ))
    {N : ℕ} (g : Fin N → ℕ → ℤ × ℤ) (hg : ∀ i, g i ∈ rays ω (g i 0)) (F : Finset Edge)
    (hF : ∀ e ∈ F, PartB.IsBoxEdge (2 * n) e ∧ ∃ i, RayUsesEdge (g i) e) :
    (F.card : ℝ) ≤ N * (4 * L + 2) * n := by
  exact card_edges_of_rays_in_box_proof hω hL hlen g hg F hF

/-! ### Application of the resampling count, translation, and the null event -/

/-- **The failure event is null at root `0`**: for a gap `J = (a, b)` with canonical
families `Ga, Gb`, a prefix path `Q`, a finite connector list `C` and a source `x`, the failure event at root `0`
is null: `P(gapFailureSet Ga Gb 0 Q C x) = 0`. Proof: apply `measure_eq_zero_of_resampling_count` of `PartB`
(a completion of the event is used for its `MeasurableSet` hypothesis) with `a = γ/2`, `b = N(4L+2)`,
`p = δ`, `elig n e` the eligible edges (eligible heavy edges, divergent defects, lowering preserves boundary rays), `R n e` the event that the output rule
selects a ray traversing `e`; `hcond` from the two lowering statements, the preservation of boundary rays, the identification, the forcing statement and the
connector of small continuing excess (the lowered environment is a redraw with chance `> δ`, the heavy-edge condition in A2) and
`hsum` from the pull-back of the output and the edge count. -/
theorem measure_gapFailureSet_zero_root (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (_hGa : IsCanonicalFamily P Ga a) (_hGb : IsCanonicalFamily P Gb b) (Q : List (ℤ × ℤ))
    (C : List Connector) (x : ℤ × ℤ) : P (gapFailureSet Ga Gb 0 Q C x) = 0 := by
  exact measure_gapFailureSet_zero_root_proof P hP Q C x

/-- **The failure event is null at every root** ("translate the cylinder root to `0`"): the failure event is null at
every root `v`. Proof: translation invariance of `P` (A2 ergodicity), covariance of the families
(`IsCoalescingFamily`), `latticeShift` acting on cylinders, connectors and sources, and the null-failure statement at `0` (the translated
class `S(θ_v ω, 0, Q - v, C - v)`). The `EndsCCW` condition is covariant. -/
theorem measure_gapFailureSet_zero (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (_hab : IsGap (slopeSet P) a b) {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (_hGa : IsCanonicalFamily P Ga a) (_hGb : IsCanonicalFamily P Gb b) (v : ℤ × ℤ)
    (Q : List (ℤ × ℤ)) (C : List Connector) (x : ℤ × ℤ) : P (gapFailureSet Ga Gb v Q C x) = 0 := by
  exact measure_gapFailureSet_zero_proof P hP v Q C x

/-- **No failure simultaneously for all data**: almost surely no failure event occurs, for
all gaps, roots, prefix paths, finite connector lists and sources at once. Proof: the null-failure statement at every root, countability of the gaps
(`countable_isGap`) and of `ℤ²`, lists of vertices and of connectors. -/
theorem ae_no_fusionFailure (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (_hG : ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) :
    ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b → ∀ (v : ℤ × ℤ) (Q : List (ℤ × ℤ))
      (C : List Connector) (x : ℤ × ℤ), ω ∉ gapFailureSet (G a) (G b) v Q C x := by
  exact ae_no_fusionFailure_proof P hP G

/-! ### The all-root family from nested compact classes -/

/-- **Final step of fusion** (deterministic): if for the cylinder `Cyl_v(Q)` no
failure occurs for any connector list and source, and the cylinder is nonempty, then there is an all-root
coalescent family `H` with `H v ∈ Cyl_v(Q)`. Proof: enumerate `ℤ²`; at step `k` the class `S_{k-1}` is nonempty, pick
a member with a coalescing ray from `x_k`, record it as a connector (`π` = the initial segment of the ray up to the
coalescence index, `q` = the tail index); the classes are nested nonempty compact, an element `g_∞` of the
intersection has all connector rays `connectorRay x_k π_k g_∞ q_k ∈ rays ω x_k`, which coalesce with `g_∞`. -/
theorem exists_allRootFamily_of_no_failure {ω : Config} {v : ℤ × ℤ} {Q : List (ℤ × ℤ)}
    (hQ : (cyl ω v Q).Nonempty) (hgood : ∀ (C : List Connector) (x : ℤ × ℤ), ¬ FusionFailure ω v Q C x) :
    ∃ H : ℤ × ℤ → ℕ → ℤ × ℤ, IsAllRootFamily ω H ∧ H v ∈ cyl ω v Q := by
  exact exists_allRootFamily_of_no_failure_proof hQ hgood

/-- **Borel selection of the all-root family**, anchored at the cylinder's root: for fixed `(v, Q)` there is a rule `Hrule`, Borel in `ω` in every coordinate, such that at every
`ω` with nonempty cylinder and no failure (for any connector list and source), `Hrule ω` is an all-root coalescent
family with `Hrule ω v ∈ Cyl_v(Q)`. Proof: the construction of the final step with the choices made by the output rule at each step
(first nonempty code for `x_k`) and `g_∞` the limit of the lexicographically least members of the nested classes
(each coordinate stabilizes); everything is a countable composition of Borel steps. -/
theorem exists_borel_allRootFamily (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) :
    ∃ Hrule : Config → ℤ × ℤ → ℕ → ℤ × ℤ, (∀ x k, Measurable fun ω => Hrule ω x k) ∧
      ∀ ω, (cyl ω v Q).Nonempty → (∀ (C : List Connector) (x : ℤ × ℤ), ¬ FusionFailure ω v Q C x) →
        IsAllRootFamily ω (Hrule ω) ∧ Hrule ω v ∈ cyl ω v Q := by
  exact exists_borel_allRootFamily_proof v Q

end AhlbergHoffman.A2.PartD
