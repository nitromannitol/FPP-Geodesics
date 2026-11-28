/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core.Paths
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.UnitInterval

/-!
# Equal-splitting measures, cell-averaged flows and their laws

* `childCount ω v P` — the number `d_v^+` of ray-extendible children of the end of the ray-extendible path
  `P` in the rooted geodesic tree `𝒯_v(ω)` (on the metric event the end `w` of `P` is reached
  by `Geo(v, w) = P`, so this is `d_v^+(w)`); `splitMass ω v P h = ∏_{j < |P|} 1 / d_v^+(v_j)` for a ray-extendible
  `P` (the argument `h : Cyl_v(P) ≠ ∅`; then every factor has `1 ≤ d_v^+(v_j) ≤ 4`).
* `IsSplitMeasure ω v m` — `m` is the equal-splitting probability measure `M_v^ω` on `ℛ_v(ω)`: the unique
  Borel probability measure on `ℛ_v(ω)` whose mass on every nonempty cylinder `Cyl_v(P)` is
  `splitMass ω v P h`. The statements below take a family `M` of probability measures as a parameter
  with `IsSplitMeasure ω u (M ω u)` on the metric event, as A2 takes canonical families `G_r` with
  `IsCanonicalFamily`.
* `cutMass m ω u E g = M_u[Γ⋆, end(g)]`, the mass of the rays from `u` whose end is `⪯ end(g)` in the cut
  order at `Γ⋆ = end(E)`; `cutMassLT` is the half-open `M_u[Γ⋆, end(g))`.
* `blockOrigin`, `cellBlock N U v` — the random-offset block `V_N(v; U) = U + (2N + 1) q + K_N` of the
  partition `𝒫_N(U)` containing `v`; `cellMass = M_v^N[Γ⋆, end(g)]`, the average of
  `M_u[Γ⋆, end(g)]` over `u ∈ V_N(v; U)`.
* `IsOmegaStar P Gm Ωs` — `Ωs` is an event `Ω_*` for the cut family `Gm = G_{-a}`: Borel, of
  probability one, invariant under the lattice shifts, inside `Ω_metric`, and on it `Gm` is a covariant all-root
  family of rays (the properties of `Ω_*` that the flow formula and its covariance use).
* `FlowSpace = [0, 1]^{ℤ² × E⃗}` (`Y`), `flowShift` its shift, `flowN … Ωs N ω U = φ_N(ω, U)`
  for the event `Ω_* = Ωs`, `uniformBox N` the uniform law of `U_N` on
  `K_N` (a probability measure, `isProbabilityMeasure_uniformBox`), and `flowLaw P M Gm Ωs N h = ν_N =
  Law(ω, φ_N)` on its domain: `P` is a probability measure and the map `(ω, U) ↦ (ω, φ_N(ω, U))` is
  almost everywhere measurable for `P ⊗ Unif(K_N)` (the argument `h`), so
  that the pushforward is the law (`flowLaw_apply`; Lean's pushforward along a map that is not almost everywhere
  measurable would be an arbitrary point mass).
* `IsGoodRay E ω v k g` — `g` is `k`-good: `g[0, k]` is not the prefix of the cut ray `E` and `g` is the
  `⪯`-maximum of `Cyl_v(g[0, k])` (ccw-isolated means `k`-good for some `k ≥ 1`).

Conventions: `φ_N(v, e⃗)` is given by the formula for `ω ∈ Ω_*`, and is `0` if `ω ∉ Ω_*` or
`ℛ_v(ω; e⃗) = ∅` (`sSup ∅ = 0`); `flowN` takes the event `Ω_*` as the parameter `Ωs`, and the statements
assume `IsOmegaStar P Gm Ωs`. The event `Ω_*` is fixed only up to its listed
properties; two admissible events differ by a `P`-null set, so the law `ν_N` does not depend on the choice.

Domains. A function of an end (`cutMass`, `cutMassLT`, `cellMass`) takes a ray `g` representing it (from any
root; only its end matters); its value is the intended quantity when `g` is a ray and `E` the cut ray, and the
measure is the equal-splitting measure (the parameter `M` with `IsSplitMeasure`, on `Ω_metric`); on other inputs
it is given by the same formula, which has no meaning in the argument, and no statement asserts anything about it.
`childCount` and `childSet` are defined for every path (`d_v^+` of a non-extendible path is `0`); `splitMass`
takes its domain as an argument.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal unitInterval

namespace AhlbergHoffman.A2.PartD

/-- The ray-extendible children of the end of the finite path `P` from `v`: the vertices `y` with
`Cyl_v(P ++ [y]) ≠ ∅`. -/
def childSet (ω : Config) (v : ℤ × ℤ) (P : List (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {y | (cyl ω v (P ++ [y])).Nonempty}

/-- `d_v^+`: the number of ray-extendible children of the end of `P`. -/
noncomputable def childCount (ω : Config) (v : ℤ × ℤ) (P : List (ℤ × ℤ)) : ℕ :=
  (childSet ω v P).ncard

/-- The equal-splitting cylinder mass `∏_{j < |P|} 1 / d_v^+(v_j)` of the ray-extendible path
`P = (v = v₀, v₁, …, v_{|P|})` (it is assigned to ray-extendible paths only, hence
the argument `Cyl_v(P) ≠ ∅`); `P.take j` is the path to `v_j`. -/
noncomputable def splitMass (ω : Config) (v : ℤ × ℤ) (P : List (ℤ × ℤ)) (_ : (cyl ω v P).Nonempty) : ℝ≥0∞ :=
  ∏ j ∈ Finset.range P.length, ((childCount ω v (P.take j) : ℝ≥0∞))⁻¹

/-- `m` is the *equal-splitting measure* `M_v^ω` on `ℛ_v(ω)`: a probability
measure on paths, carried by the rays from `v`, giving every nonempty prefix cylinder `Cyl_v(P)` the mass
`∏_{j < |P|} 1 / d_v^+(v_j)`. -/
def IsSplitMeasure (ω : Config) (v : ℤ × ℤ) (m : Measure (ℕ → ℤ × ℤ)) : Prop :=
  IsProbabilityMeasure m ∧ m (rays ω v)ᶜ = 0 ∧
    ∀ (P : List (ℤ × ℤ)) (hP : (cyl ω v P).Nonempty), m (cyl ω v P) = splitMass ω v P hP

/-- `M_u[Γ⋆, end(g)] = M_u({g' ∈ ℛ_u(ω) : end(g') ⪯ end(g)})`, the cut order taken at `Γ⋆ = end(E)`. -/
noncomputable def cutMass (m : ProbabilityMeasure (ℕ → ℤ × ℤ)) (ω : Config) (u : ℤ × ℤ)
    (E g : ℕ → ℤ × ℤ) : ℝ :=
  (m {g' | g' ∈ rays ω u ∧ EndsLE E g' g} : ℝ)

/-- The half-open `M_u[Γ⋆, end(g)) = M_u({g' ∈ ℛ_u(ω) : end(g') ≺ end(g)})`. -/
noncomputable def cutMassLT (m : ProbabilityMeasure (ℕ → ℤ × ℤ)) (ω : Config) (u : ℤ × ℤ)
    (E g : ℕ → ℤ × ℤ) : ℝ :=
  (m {g' | g' ∈ rays ω u ∧ EndsLT E g' g} : ℝ)

/-- The box `K_N = [-N, N]² ∩ ℤ²` as a finite set. -/
def boxFinset (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N

/-- The corner `U + (2N + 1) q` of the block of the partition `𝒫_N(U)` containing `v`, with
`q_i = ⌊(v_i - U_i + N) / (2N + 1)⌋` (`mem_cellBlock_iff` describes the block as a set). -/
def blockOrigin (N : ℕ) (U v : ℤ × ℤ) : ℤ × ℤ :=
  U + (2 * (N : ℤ) + 1) • ((v.1 - U.1 + N) / (2 * N + 1), (v.2 - U.2 + N) / (2 * N + 1))

/-- The block `V_N(v; U)` of the grid partition `𝒫_N(U) = {U + (2N + 1) q + K_N : q ∈ ℤ²}` containing `v`. -/
def cellBlock (N : ℕ) (U v : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (boxFinset N).image fun k => blockOrigin N U v + k

/-- `M_v^N[Γ⋆, end(g)] = |K_N|⁻¹ ∑_{u ∈ V_N(v; U)} M_u[Γ⋆, end(g)]`, the cut at the ray
`E`. -/
noncomputable def cellMass (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)) (E : ℕ → ℤ × ℤ) (N : ℕ)
    (ω : Config) (U v : ℤ × ℤ) (g : ℕ → ℤ × ℤ) : ℝ :=
  (∑ k ∈ boxFinset N, cutMass (M ω (blockOrigin N U v + k)) ω (blockOrigin N U v + k) E g) /
    ((boxFinset N).card : ℝ)

/-- The flow configuration space `Y = [0, 1]^{ℤ² × E⃗}`. -/
abbrev FlowSpace : Type := ℤ × ℤ → DirEdge → I

/-- The shift `(θ_z φ)(v, e⃗) = φ(v + z, e⃗ + z)` of `Y`. -/
def flowShift (z : ℤ × ℤ) (φ : FlowSpace) : FlowSpace :=
  fun v e => φ (v + z) (e.shift z)

theorem cutMass_nonneg (m : ProbabilityMeasure (ℕ → ℤ × ℤ)) (ω : Config) (u : ℤ × ℤ)
    (E g : ℕ → ℤ × ℤ) : 0 ≤ cutMass m ω u E g :=
  NNReal.coe_nonneg _

theorem cutMass_le_one (m : ProbabilityMeasure (ℕ → ℤ × ℤ)) (ω : Config) (u : ℤ × ℤ)
    (E g : ℕ → ℤ × ℤ) : cutMass m ω u E g ≤ 1 := by
  unfold cutMass
  exact_mod_cast ProbabilityMeasure.apply_le_one m _

theorem card_boxFinset_pos (N : ℕ) : 0 < (boxFinset N).card := by
  refine Finset.card_pos.2 ⟨(0, 0), ?_⟩
  simp [boxFinset]

theorem cellMass_mem_Icc (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)) (E : ℕ → ℤ × ℤ)
    (N : ℕ) (ω : Config) (U v : ℤ × ℤ) (g : ℕ → ℤ × ℤ) : cellMass M E N ω U v g ∈ Icc (0 : ℝ) 1 := by
  have hc : (0 : ℝ) < (boxFinset N).card := by exact_mod_cast card_boxFinset_pos N
  refine ⟨div_nonneg (Finset.sum_nonneg fun k _ => cutMass_nonneg _ _ _ _ _) hc.le, ?_⟩
  rw [cellMass, div_le_one hc]
  calc ∑ k ∈ boxFinset N, cutMass (M ω (blockOrigin N U v + k)) ω (blockOrigin N U v + k) E g
      ≤ ∑ _k ∈ boxFinset N, (1 : ℝ) := Finset.sum_le_sum fun k _ => cutMass_le_one _ _ _ _ _
    _ = (boxFinset N).card := by simp

/-- The supremum in `eq:phi-N` lies in `[0, 1]`. -/
theorem sSup_cellMass_mem_Icc (S : Set ℝ) (hS : S ⊆ Icc (0 : ℝ) 1) : sSup S ∈ Icc (0 : ℝ) 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact ⟨le_trans (hS hne.some_mem).1 (le_csSup ⟨1, fun x hx => (hS hx).2⟩ hne.some_mem),
      csSup_le hne fun x hx => (hS hx).2⟩

/-- `Ωs` is an event `Ω_*` for the cut family `Gm = G_{-a}`: a Borel event of `P`-probability
one, invariant under every lattice shift, contained in `Ω_metric`, on which `Gm` is an all-root family of geodesic
rays (its rays from all roots coalesce, so the cut `Γ⋆ = end(Gm ω 0)` is one end) that is translation covariant.
These are the properties of `Ω_*` that the flow formula and its covariance use; the other properties
hold almost surely and enter the statements as almost-sure hypotheses where they are used. -/
def IsOmegaStar (P : Measure Config) (Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (Ωs : Set Config) : Prop :=
  MeasurableSet Ωs ∧ P Ωsᶜ = 0 ∧ (∀ (z : ℤ × ℤ) (ω : Config), latticeShift z ω ∈ Ωs ↔ ω ∈ Ωs) ∧
    ∀ ω ∈ Ωs, IsMetricConfig ω ∧ IsAllRootFamily ω (Gm ω) ∧
      ∀ x z : ℤ × ℤ, Gm (latticeShift z ω) x = fun k => Gm ω (x + z) k - z

open Classical in
/-- The random-offset cell-averaged cumulative flow `φ_N(ω, U)` for the event
`Ω_* = Ωs`: `φ_N(v, e⃗) = sup {M_v^N[Γ⋆, end(g')] : g' ∈ ℛ_v(ω; e⃗)}` with `Γ⋆ = end(Gm ω 0)` (`Gm = G_{-a}`) for
`ω ∈ Ω_*`, `0` when `ℛ_v(ω; e⃗) = ∅` (`sSup ∅ = 0`) and `0` if `ω ∉ Ω_*`. -/
noncomputable def flowN (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ))
    (Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (Ωs : Set Config) (N : ℕ) (ω : Config) (U : ℤ × ℤ) : FlowSpace :=
  fun v e =>
    if ω ∈ Ωs then
      ⟨sSup {x | ∃ g' ∈ raysThrough ω v e, x = cellMass M (Gm ω 0) N ω U v g'},
        sSup_cellMass_mem_Icc _ (by
          rintro x ⟨g', -, rfl⟩
          exact cellMass_mem_Icc M (Gm ω 0) N ω U v g')⟩
    else 0

/-- The law of the random offset `U_N`: uniform on `K_N`. -/
noncomputable def uniformBox (N : ℕ) : Measure (ℤ × ℤ) :=
  ((boxFinset N).card : ℝ≥0∞)⁻¹ • ∑ k ∈ boxFinset N, Measure.dirac k

/-- The flow law `ν_N = Law(ω, φ_N(ω, U_N))` on `Ω × Y`, with `U_N ∼ Unif(K_N)` independent of `ω ∼ P`,
for the event `Ω_* = Ωs`, on its domain: `P` is a probability measure and the map
`(ω, U) ↦ (ω, φ_N(ω, U))` is almost everywhere measurable for `P ⊗ Unif(K_N)` (`φ_N` is Borel; this is
proved for an equal-splitting family, a canonical cut family and an event `Ω_*`).
Then `ν_N(A) = (P ⊗ Unif(K_N))({(ω, U) : (ω, φ_N(ω, U)) ∈ A})` for every Borel `A` (`flowLaw_apply`), and
`ν_N` is a probability measure. -/
noncomputable def flowLaw (P : Measure Config) [IsProbabilityMeasure P]
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)) (Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (Ωs : Set Config)
    (N : ℕ)
    (_ : AEMeasurable (fun p : Config × (ℤ × ℤ) => (p.1, flowN M Gm Ωs N p.1 p.2)) (P.prod (uniformBox N))) :
    Measure (Config × FlowSpace) :=
  (P.prod (uniformBox N)).map fun p => (p.1, flowN M Gm Ωs N p.1 p.2)

/-- `g` is a `k`-good ray from `v` for the cut ray `E`: `g ∈ ℛ_v(ω)`, its prefix
`g[0, k]` is not the prefix of `E`, and `g` is the `⪯`-maximum of the cylinder `Cyl_v(g[0, k])`. A ray is
*ccw-isolated* when it is `k`-good for some `k ≥ 1`. -/
def IsGoodRay (E : ℕ → ℤ × ℤ) (ω : Config) (v : ℤ × ℤ) (k : ℕ) (g : ℕ → ℤ × ℤ) : Prop :=
  g ∈ rays ω v ∧ pathPrefix g k ≠ pathPrefix E k ∧
    ∀ g' ∈ cyl ω v (pathPrefix g k), EndsLE E g' g

/-! ### Basic API -/

theorem mem_childSet {ω : Config} {v : ℤ × ℤ} {P : List (ℤ × ℤ)} {y : ℤ × ℤ} :
    y ∈ childSet ω v P ↔ (cyl ω v (P ++ [y])).Nonempty :=
  Iff.rfl

@[simp] theorem splitMass_nil (ω : Config) (v : ℤ × ℤ) (h : (cyl ω v []).Nonempty) : splitMass ω v [] h = 1 := by
  simp [splitMass]

theorem card_boxFinset (N : ℕ) : (boxFinset N).card = (2 * N + 1) ^ 2 := by
  have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
  simp only [boxFinset, Finset.card_product, Int.card_Icc, this, sq]

theorem mem_boxFinset {N : ℕ} {k : ℤ × ℤ} : k ∈ boxFinset N ↔ |k.1| ≤ N ∧ |k.2| ≤ N := by
  simp only [boxFinset, Finset.mem_product, Finset.mem_Icc, abs_le]

theorem sub_blockOrigin_mem_boxFinset (N : ℕ) (U v : ℤ × ℤ) :
    v - blockOrigin N U v ∈ boxFinset N := by
  have hb : (0 : ℤ) < 2 * N + 1 := by positivity
  have key : ∀ a : ℤ, -(N : ℤ) ≤ a - (2 * N + 1) * ((a + N) / (2 * N + 1)) ∧
      a - (2 * N + 1) * ((a + N) / (2 * N + 1)) ≤ N := by
    intro a
    have h1 := Int.mul_ediv_add_emod (a + N) (2 * N + 1)
    have h2 := Int.emod_nonneg (a + N) hb.ne'
    have h3 := Int.emod_lt_of_pos (a + N) hb
    constructor <;> linarith
  rw [mem_boxFinset, abs_le, abs_le]
  obtain ⟨h1, h2⟩ := key (v.1 - U.1)
  obtain ⟨h3, h4⟩ := key (v.2 - U.2)
  simp only [blockOrigin, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem mem_cellBlock_self (N : ℕ) (U v : ℤ × ℤ) : v ∈ cellBlock N U v := by
  refine Finset.mem_image.2 ⟨v - blockOrigin N U v, sub_blockOrigin_mem_boxFinset N U v, ?_⟩
  abel

/-- The source's description of `V_N(v; U)`: the block `U + (2N + 1) q + K_N` of `𝒫_N(U)` containing `v`. -/
theorem mem_cellBlock_iff {N : ℕ} {U v u : ℤ × ℤ} :
    u ∈ cellBlock N U v ↔ ∃ q : ℤ × ℤ, v - (U + (2 * (N : ℤ) + 1) • q) ∈ boxFinset N ∧
      u - (U + (2 * (N : ℤ) + 1) • q) ∈ boxFinset N := by
  have hb : (0 : ℤ) < 2 * N + 1 := by positivity
  -- the block index of `v` is unique
  have huniq : ∀ q q' : ℤ × ℤ, v - (U + (2 * (N : ℤ) + 1) • q) ∈ boxFinset N →
      v - (U + (2 * (N : ℤ) + 1) • q') ∈ boxFinset N → q = q' := by
    intro q q' hq hq'
    rw [mem_boxFinset, abs_le, abs_le] at hq hq'
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hq hq'
    have one : ∀ a u b b' : ℤ, -(N : ℤ) ≤ a - (u + (2 * N + 1) * b) → a - (u + (2 * N + 1) * b) ≤ N →
        -(N : ℤ) ≤ a - (u + (2 * N + 1) * b') → a - (u + (2 * N + 1) * b') ≤ N → b = b' := by
      intro a u b b' h1 h2 h3 h4
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : (2 * (N : ℤ) + 1) * (b + 1) ≤ (2 * N + 1) * b' := mul_le_mul_of_nonneg_left (by omega) hb.le
        nlinarith
      · have : (2 * (N : ℤ) + 1) * (b' + 1) ≤ (2 * N + 1) * b := mul_le_mul_of_nonneg_left (by omega) hb.le
        nlinarith
    exact Prod.ext (one _ _ _ _ hq.1.1 hq.1.2 hq'.1.1 hq'.1.2) (one _ _ _ _ hq.2.1 hq.2.2 hq'.2.1 hq'.2.2)
  have hv := sub_blockOrigin_mem_boxFinset N U v
  set q₀ : ℤ × ℤ := ((v.1 - U.1 + N) / (2 * N + 1), (v.2 - U.2 + N) / (2 * N + 1)) with hq₀
  have horig : blockOrigin N U v = U + (2 * (N : ℤ) + 1) • q₀ := rfl
  constructor
  · intro hu
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hu
    refine ⟨q₀, horig ▸ hv, ?_⟩
    rw [← horig]
    simpa using hk
  · rintro ⟨q, hvq, huq⟩
    have : q = q₀ := huniq q q₀ hvq (horig ▸ hv)
    subst this
    refine Finset.mem_image.2 ⟨u - blockOrigin N U v, by rw [horig]; exact huq, ?_⟩
    abel

theorem flowN_of_notMem {M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)}
    {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {Ωs : Set Config} {N : ℕ} {ω : Config} (hω : ω ∉ Ωs) (U : ℤ × ℤ) :
    flowN M Gm Ωs N ω U = 0 := by
  funext v e
  simp [flowN, hω]

theorem coe_flowN_of_mem {M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)}
    {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {Ωs : Set Config} {N : ℕ} {ω : Config} (hω : ω ∈ Ωs) (U v : ℤ × ℤ)
    (e : DirEdge) :
    (flowN M Gm Ωs N ω U v e : ℝ) =
      sSup {x | ∃ g' ∈ raysThrough ω v e, x = cellMass M (Gm ω 0) N ω U v g'} := by
  simp [flowN, hω]

theorem IsOmegaStar.isMetricConfig {P : Measure Config} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {Ωs : Set Config}
    (h : IsOmegaStar P Gm Ωs) {ω : Config} (hω : ω ∈ Ωs) : IsMetricConfig ω :=
  (h.2.2.2 ω hω).1

theorem IsOmegaStar.ae_mem {P : Measure Config} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {Ωs : Set Config}
    (h : IsOmegaStar P Gm Ωs) : ∀ᵐ ω ∂P, ω ∈ Ωs :=
  h.2.1

theorem IsGoodRay.mem_rays {E : ℕ → ℤ × ℤ} {ω : Config} {v : ℤ × ℤ} {k : ℕ} {g : ℕ → ℤ × ℤ}
    (h : IsGoodRay E ω v k g) : g ∈ rays ω v :=
  h.1

/-- The shift `θ_z` of `Y` is Borel (a permutation of coordinates). -/
theorem measurable_flowShift (z : ℤ × ℤ) : Measurable (flowShift z) := by
  unfold flowShift
  exact Measurable.of_eval fun v => Measurable.of_eval fun e =>
    (measurable_pi_apply _).comp (measurable_pi_apply _)

/-- The uniform law of the offset `U_N` on `K_N` is a probability measure. -/
theorem isProbabilityMeasure_uniformBox (N : ℕ) : IsProbabilityMeasure (uniformBox N) := by
  constructor
  have hc : ((boxFinset N).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (card_boxFinset_pos N).ne'
  simp [uniformBox, ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _)]

/-- On its domain `ν_N` is the law of `(ω, φ_N(ω, U_N))`: `ν_N(A) = (P ⊗ Unif(K_N))({(ω, U) : (ω, φ_N(ω, U)) ∈ A})`
for every Borel `A`. -/
theorem flowLaw_apply (P : Measure Config) [IsProbabilityMeasure P]
    {M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {Ωs : Set Config}
    {N : ℕ}
    (h : AEMeasurable (fun p : Config × (ℤ × ℤ) => (p.1, flowN M Gm Ωs N p.1 p.2)) (P.prod (uniformBox N)))
    {A : Set (Config × FlowSpace)} (hA : MeasurableSet A) :
    flowLaw P M Gm Ωs N h A =
      (P.prod (uniformBox N)) ((fun p : Config × (ℤ × ℤ) => (p.1, flowN M Gm Ωs N p.1 p.2)) ⁻¹' A) :=
  Measure.map_apply_of_aemeasurable h hA

/-- On its domain `ν_N` is a probability measure. -/
theorem isProbabilityMeasure_flowLaw (P : Measure Config) [IsProbabilityMeasure P]
    (M : Config → ℤ × ℤ → ProbabilityMeasure (ℕ → ℤ × ℤ)) (Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (Ωs : Set Config)
    (N : ℕ)
    (h : AEMeasurable (fun p : Config × (ℤ × ℤ) => (p.1, flowN M Gm Ωs N p.1 p.2)) (P.prod (uniformBox N))) :
    IsProbabilityMeasure (flowLaw P M Gm Ωs N h) := by
  have := isProbabilityMeasure_uniformBox N
  unfold flowLaw
  infer_instance

end AhlbergHoffman.A2.PartD
