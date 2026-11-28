/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Data.Set.Countable
public import Mathlib.SetTheory.Cardinal.Continuum
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeSet
public import AhlbergHoffman.A2.Surface.IsGap
public import AhlbergHoffman.A2.Surface.IsRetained
public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.AssemblyE2Core
public import AhlbergHoffman.A2.PartD.Route.ContinuumRays
public import AhlbergHoffman.A2.PartD.Route.Wrappers
public import AhlbergHoffman.A2.PartD.Route.AdmissibleTree
public import AhlbergHoffman.A2.PartD.Route.AssemblyCutCylinder
public import AhlbergHoffman.A2.PartD.Route.RetainedCountable
public import AhlbergHoffman.A2.PartD.Route.ExactForms.Forms

/-!
# Constant ray cardinality

Statements for the proof that the cardinality of the set of rays from a root is almost surely
constant. The proof is assembled in `AhlbergHoffman.A2.Extension.Providers.CardRaysConstant`.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartD

/-- **A finite slope set has `4m` elements** (`|D| ∈ 4ℕ`): under A2, a finite slope set `D` has
`4m` elements for some `m ≥ 1`: the quarter-turn rotation `r ↦ r ∘ Rot` maps `D` to itself (by the
`D_4`-symmetry) and acts freely on it (`r ∘ Rot ≠ r` and `r ∘ Rot² = -r ≠ r` for the nonzero supporting
functionals `r ∈ D`), and `D` is nonempty. -/
theorem card_slopeSet_of_finite (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (hfin : (slopeSet P).Finite) :
    ∃ m : ℕ, 1 ≤ m ∧ Cardinal.mk (slopeSet P) = ((4 * m : ℕ) : Cardinal) := by
  exact card_slopeSet_of_finite_proof P hP hfin

/-- **The Cantor–Bendixson dichotomy for rays**: for every configuration and
root, the rays from the root are at most countably many or of the cardinality of the continuum (`ℛ_x(ω)` is
a compact subset of the Polish space of paths, and has at most `2^ℵ₀` elements). -/
theorem card_rays_le_aleph0_or_eq_continuum (ω : Config) (x : ℤ × ℤ) :
    Cardinal.mk (rays ω x) ≤ Cardinal.aleph0 ∨ Cardinal.mk (rays ω x) = Cardinal.continuum := by
  exact card_rays_le_aleph0_or_eq_continuum_proof ω x

/-- **The two cases are exhaustive**: under A2, for canonical
families at the endpoints of every component `J = (a, b)` of `𝒮 \ D`, either almost surely every `𝒪_J` is
empty at every root, or almost surely every root has infinitely many rays. (Each `𝒪_J` is almost surely
empty at every root or almost surely nonempty at every root, by ergodicity and the dichotomy for gaps, and
there are countably many components.) -/
theorem ae_gaps_empty_or_aleph0_le_card_rays (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) :
    (∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
        ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x)) ∨
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Cardinal.aleph0 ≤ Cardinal.mk (rays ω x) := by
  exact ae_gaps_empty_or_aleph0_le_card_rays_proof P hP G hG

/-- **Retained rays are countable**: under A2, if `D` is countable and `G`
gives a canonical family at every slope of `D`, then almost surely at every root the retained rays (outside
every `𝒪_J`) are countably many: each is Busemann-linear to its label `r ∈ D` and then
equals `G_r(x)` (for the countable set `D`). -/
theorem ae_countable_retained (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (hD : (slopeSet P).Countable) (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ r ∈ slopeSet P, IsCanonicalFamily P (G r) r) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, {g | g ∈ rays ω x ∧ IsRetained (slopeSet P) G ω g}.Countable := by
  exact ae_countable_retained_proof P hP hD G hG

/-- **Cross-root transfer, the set `X^*`**: an uncountable set `X` of
paths contains an uncountable subset `Y` every cylinder of which is uncountable: for every `h ∈ Y` and every
depth `m`, uncountably many paths of `Y` agree with `h` up to index `m` (remove from `X` the countably many
countable cylinder pieces). -/
theorem exists_uncountable_cylinder_kernel {X : Set (ℕ → ℤ × ℤ)} (hX : ¬ X.Countable) :
    ∃ Y ⊆ X, ¬ Y.Countable ∧ ∀ h ∈ Y, ∀ m : ℕ, ¬ {g | g ∈ Y ∧ AgreeUpTo g h m}.Countable := by
  exact exists_uncountable_cylinder_kernel_proof hX

/-- **Cross-root transfer, the quaternary prefix tree**: on the metric
event, let `E, L, U` be rays from `v` (in the application `G_{-a}(v), G_a(v), G_b(v)`) whose ends are in strict
counterclockwise order, and `Y` a nonempty set of rays from `v` with ends strictly between those of `L` and
`U` (in `𝒪_J(v)`) all of whose cylinders are uncountable. Then there are finite paths `T σ` from `v`,
indexed by quaternary words, such that every `Cyl_v(T σ)` lies in `𝒪_J(v)` and meets `Y`, every
`T (σ ++ [j])` properly extends `T σ`, and the four child cylinders are strictly ordered in the cut order at
`end(E)`: every ray of the `i`-th lies strictly before every ray of the `j`-th when `i < j` (order-convexity
of cut-avoiding cylinders). -/
theorem exists_quaternary_tree {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ} {E L U : ℕ → ℤ × ℤ}
    (hE : E ∈ rays ω v) (hL : L ∈ rays ω v) (hU : U ∈ rays ω v) (hELU : EndsCCW E L U)
    {Y : Set (ℕ → ℤ × ℤ)} (hY : ∀ g ∈ Y, g ∈ rays ω v ∧ EndsCCW L g U) (hYne : Y.Nonempty)
    (hYk : ∀ h ∈ Y, ∀ m : ℕ, ¬ {g | g ∈ Y ∧ AgreeUpTo g h m}.Countable) :
    ∃ T : List (Fin 4) → List (ℤ × ℤ),
      (∀ σ, ∀ g ∈ cyl ω v (T σ), EndsCCW L g U) ∧ (∀ σ, (cyl ω v (T σ) ∩ Y).Nonempty) ∧
      (∀ σ j, T σ <+: T (σ ++ [j]) ∧ T σ ≠ T (σ ++ [j])) ∧
      ∀ σ (i j : Fin 4), i < j → ∀ g ∈ cyl ω v (T (σ ++ [i])), ∀ g' ∈ cyl ω v (T (σ ++ [j])),
        EndsCCW E g g' := by
  exact exists_quaternary_tree_proof hω hE hL hU hELU hY hYne hYk

/-- **Cross-root transfer, limit rays at another root**: on the metric
event, let `T` be a quaternary tree of finite paths from `v` whose child cylinders are strictly ordered in the
cut order at `end(E)`, and let `H σ` be all-root coalescent families with `H σ v ∈ Cyl_v(T σ)`. If at a
root `u` there are rays `E_u` (with the end of `E`), `L_u`, `U_u` whose ends are in strict counterclockwise
order and every `H σ u` lies strictly between `L_u` and `U_u`, then `u` has at least `2^ℵ₀` rays: prefix
limits at `u` along the branches `α ∈ {0, 3}^ℕ` are pairwise distinct (rooted order induced by the global
order of ends, closed rooted intervals). -/
theorem continuum_le_card_rays_of_tree {ω : Config} (hω : IsMetricConfig ω) {v : ℤ × ℤ}
    {E : ℕ → ℤ × ℤ} (_hE : E ∈ rays ω v) {T : List (Fin 4) → List (ℤ × ℤ)}
    (hT : ∀ σ j, T σ <+: T (σ ++ [j]))
    (hord : ∀ σ (i j : Fin 4), i < j → ∀ g ∈ cyl ω v (T (σ ++ [i])),
      ∀ g' ∈ cyl ω v (T (σ ++ [j])), EndsCCW E g g')
    {H : List (Fin 4) → ℤ × ℤ → ℕ → ℤ × ℤ} (hH : ∀ σ, IsAllRootFamily ω (H σ))
    (hHv : ∀ σ, H σ v ∈ cyl ω v (T σ)) {u : ℤ × ℤ} {Eu Lu Uu : ℕ → ℤ × ℤ} (hEu : Eu ∈ rays ω u)
    (hLu : Lu ∈ rays ω u) (hUu : Uu ∈ rays ω u) (hEEu : Coalesce Eu E) (hEuLU : EndsCCW Eu Lu Uu)
    (hHu : ∀ σ, EndsCCW Lu (H σ u) Uu) :
    Cardinal.continuum ≤ Cardinal.mk (rays ω u) := by
  exact continuum_le_card_rays_of_tree_proof hω hT hord hH hHv hEu hLu hUu hEEu hEuLU hHu

/-- **Cross-root transfer**: under A2, almost surely, if some root
has `2^ℵ₀` rays then every root has `2^ℵ₀` rays. (If `D` is uncountable every root has `2^ℵ₀` rays;
if `D` is countable, an uncountable `𝒪_J(v)` (by countability of the retained rays) yields the quaternary
tree above, the all-root coalescent ends of capped connector fusion in its cylinders and the limit-ray
statement at every root `u`.) -/
theorem ae_card_rays_continuum_transfer (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    ∀ᵐ ω ∂P, ∀ u v : ℤ × ℤ, Cardinal.mk (rays ω v) = Cardinal.continuum →
      Cardinal.mk (rays ω u) = Cardinal.continuum := by
  exact ae_card_rays_continuum_transfer_proof P hP

/-- **Admissible binary trees**: for every configuration, the root `0`
has `2^ℵ₀` rays if and only if there is an admissible binary tree of finite paths from `0` (nested nonempty
compact cylinders along each branch meet in one ray, incomparable children give distinct rays; conversely
a nonempty perfect subset of `ℛ_0(ω)`, Cantor–Bendixson, gives the tree). -/
theorem card_rays_eq_continuum_iff_exists_admissibleTree (ω : Config) :
    Cardinal.mk (rays ω 0) = Cardinal.continuum ↔
      ∃ T : List Bool → List (ℤ × ℤ), IsAdmissibleTree ω T := by
  exact card_rays_eq_continuum_iff_exists_admissibleTree_proof2 ω

/-- **The event of `2^ℵ₀` rays is analytic**: for every finite measure on the
configurations, the event that the root `0` has `2^ℵ₀` rays is null-measurable: by the characterization by
admissible trees it is the projection of the Borel set of admissible pairs `(ω, T)` (ray-extendibility is
Borel), hence analytic and universally measurable (`AhlbergHoffman.nullMeasurableSet_image_fst`,
`Infra/Analytic/NullMeasurable.lean`). -/
theorem nullMeasurableSet_card_rays_eq_continuum (μ : Measure Config) [IsFiniteMeasure μ] :
    NullMeasurableSet {ω | Cardinal.mk (rays ω 0) = Cardinal.continuum} μ := by
  exact nullMeasurableSet_card_rays_eq_continuum_proof μ

/-- **Zero–one law for a null-measurable invariant event**: under A2,
a null-measurable event that is invariant up to null sets under every lattice shift has probability `0` or
`1` (a Borel version `B` and the strictly invariant `B^* = ⋂_z θ_z^{-1} B`, full-group ergodicity). -/
theorem measure_eq_zero_or_one_of_ae_invariant (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {A : Set Config} (hA : NullMeasurableSet A P)
    (hinv : ∀ z : ℤ × ℤ, latticeShift z ⁻¹' A =ᵐ[P] A) : P A = 0 ∨ P A = 1 := by
  exact measure_eq_zero_or_one_of_ae_invariant_proof P hP hA hinv

/-- **The cardinality of the set of rays is deterministic**: under A2, either almost surely the
root `0` has `2^ℵ₀` rays, or almost surely it does not (by the two preceding statements; the event is invariant up to a null set by
the cross-root transfer and `ℛ_0(θ_z ω) = ℛ_z(ω) - z`). -/
theorem ae_card_rays_eq_continuum_or_ae_ne (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) :
    (∀ᵐ ω ∂P, Cardinal.mk (rays ω 0) = Cardinal.continuum) ∨
      ∀ᵐ ω ∂P, Cardinal.mk (rays ω 0) ≠ Cardinal.continuum := by
  exact ae_card_rays_eq_continuum_or_ae_ne_proof P hP

end AhlbergHoffman.A2.PartD
