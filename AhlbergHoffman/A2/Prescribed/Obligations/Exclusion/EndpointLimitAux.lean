/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Statements.IsTangent
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.UnitDir
public import AhlbergHoffman.A2.Prescribed.Core.DualBall
public import AhlbergHoffman.A2.Prescribed.Core.Terminal
public import AhlbergHoffman.A2.PartA.SlopeCompactAux
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.CornerApproximation
public import AhlbergHoffman.A2.Prescribed.Obligations.Convex.TangentExtreme
public import AhlbergHoffman.A2.Prescribed.Obligations.Exclusion.Smooth
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Auxiliary lemmas for the endpoint limit family

Elementary ingredients of the assembly of `exists_endpoint_limit_family` (Part III, Section 4.3): a monotone subsequence of slopes, monotonicity of the terminal filter in the
direction set, the identification of the families of two smooth directions with a common supporting form,
the escape sets `endpointLimitSet`, and the choice of the approximating sequence of smooth directions.
-/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Prescribed

/-- A sequence of supporting forms converging to a supporting form `r` has a subsequence satisfying one of
the two monotonicity alternatives of the limit family (a subsequence constant equal to `r` if `r` is attained
infinitely often, and a monotone subsequence in the circular order otherwise). -/
theorem endpointLimit_exists_monotone_subseq {μ : PlaneNorm} {s : ℕ → Plane →L[ℝ] ℝ}
    {r : Plane →L[ℝ] ℝ} (hs : ∀ n, IsSupporting μ (s n)) (hr : IsSupporting μ r)
    (hlim : Tendsto s atTop (𝓝 r)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∀ n, s (φ (n + 1)) = s (φ n) ∨ s (φ (n + 1)) = r ∨
          SlopeCCW (s (φ n)) (s (φ (n + 1))) r) ∨
        ∀ n, s (φ (n + 1)) = s (φ n) ∨ s (φ (n + 1)) = r ∨
          SlopeCCW r (s (φ (n + 1))) (s (φ n))) := by
  by_cases hf : ∃ᶠ n in atTop, s n = r
  · obtain ⟨φ, hφ, hφr⟩ := Filter.extraction_of_frequently_atTop hf
    exact ⟨φ, hφ, Or.inl fun n => Or.inr (Or.inl (hφr (n + 1)))⟩
  · rw [not_frequently] at hf
    obtain ⟨N, hN⟩ := eventually_atTop.1 hf
    obtain ⟨φ, hφ, hm⟩ := PartA.exists_monotone_subseq_of_supporting
      (s := fun n => s (n + N)) (fun n => hs _) hr (fun n => hN _ (Nat.le_add_left _ _))
      (hlim.comp (tendsto_add_atTop_nat N))
    exact ⟨fun n => φ n + N, fun a b h => by simpa using hφ h, hm⟩

/-- The unique supporting form of a smooth direction is supporting. -/
theorem endpointLimit_isSupporting_of_smooth {μ : PlaneNorm} {v : Plane} {s : Plane →L[ℝ] ℝ}
    (hs : supportSet μ ((μ.1 v)⁻¹ • v) = {s}) : IsSupporting μ s := by
  have : s ∈ supportSet μ ((μ.1 v)⁻¹ • v) := by rw [hs]; rfl
  exact this.1

/-- The unique supporting form of a smooth direction is an extreme point of the dual ball. -/
theorem endpointLimit_mem_extremeSlopes_of_smooth {μ : PlaneNorm} {v : Plane}
    {s : Plane →L[ℝ] ℝ} (hv : IsSmoothDirection μ v)
    (hs : supportSet μ ((μ.1 v)⁻¹ • v) = {s}) : s ∈ extremeSlopes μ := by
  refine mem_extremeSlopes_of_isTangent μ s ?_
  have hp1 : μ.1 ((μ.1 v)⁻¹ • v) = 1 := hv.2.1
  have hmem : s ∈ supportSet μ ((μ.1 v)⁻¹ • v) := by rw [hs]; rfl
  obtain ⟨⟨q, -, -, hbd⟩, hsp⟩ := hmem
  refine ⟨(μ.1 v)⁻¹ • v, hp1, hsp, hbd, fun σ ⟨hσp, hσ⟩ => ?_⟩
  have : σ ∈ supportSet μ ((μ.1 v)⁻¹ • v) := ⟨⟨_, hp1, hσp, hσ⟩, hσp⟩
  rw [hs] at this
  exact this

/-- The terminal tails are monotone in the set of directions. -/
theorem endpointLimit_terminalTail_mono {U U' : Set Plane} (h : U ⊆ U') (hne : U.Nonempty)
    (j : ℕ) : terminalTail U j ⊆ terminalTail U' j :=
  fun _ hz => ⟨hz.1, lt_of_le_of_lt (Metric.infDist_le_infDist_of_subset h hne) hz.2⟩

/-- The terminal filter of a smaller nonempty set of directions is finer. -/
theorem endpointLimit_terminalFilter_mono {U U' : Set Plane} (h : U ⊆ U') (hne : U.Nonempty) :
    terminalFilter U ≤ terminalFilter U' :=
  iInf_mono fun j => principal_mono.2 (endpointLimit_terminalTail_mono h hne (j + 1))

/-- A path that is the prefix limit of geodesics to terminals `z k`, with `z → U`, lies in `D_x(U)`. -/
theorem endpointLimit_mem_prefixLimitSet {ω : Config} {x : ℤ × ℤ} {U : Set Plane}
    {z : ℕ → ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hz : Tendsto z atTop (terminalFilter U))
    (h : ∀ m : ℕ, ∀ᶠ k in atTop, ∃ p : grid.Walk x (z k), IsGeodesic ω p ∧ m < p.length ∧
      ∀ l ≤ m, p.getVert l = g l) : g ∈ prefixLimitSet ω x U :=
  fun m => hz.frequently (h m).frequently

/-- Canonical families of two smooth directions with a common supporting form agree almost surely, when each
is the prefix limit of the geodesics to a deterministic sequence of terminals tending to its direction. -/
theorem endpointLimit_families_agree (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {a b : Plane}
    {s : Plane →L[ℝ] ℝ} (ha : IsSmoothDirection μ a) (hsa : supportSet μ ((μ.1 a)⁻¹ • a) = {s})
    (hb : IsSmoothDirection μ b) (hsb : supportSet μ ((μ.1 b)⁻¹ • b) = {s})
    {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {za zb : ℕ → ℤ × ℤ}
    (hza : Tendsto za atTop (terminalFilter {a})) (hzb : Tendsto zb atTop (terminalFilter {b}))
    (hGa : ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop, ∃ p : grid.Walk x (za k),
      IsGeodesic ω p ∧ m < p.length ∧ ∀ l ≤ m, p.getVert l = Ga ω x l)
    (hGb : ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop, ∃ p : grid.Walk x (zb k),
      IsGeodesic ω p ∧ m < p.length ∧ ∀ l ≤ m, p.getVert l = Gb ω x l) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Ga ω x = Gb ω x := by
  obtain ⟨G, -, hG⟩ := exclusion_smooth P hP μ hμ {a, b} (Set.toFinite _).isCompact
    (Set.insert_nonempty _ _) s (by
      intro u hu
      rcases hu with rfl | hu
      · exact ⟨ha, hsa⟩
      · rw [Set.mem_singleton_iff] at hu
        subst hu
        exact ⟨hb, hsb⟩)
  filter_upwards [hG, hGa, hGb] with ω hω h1 h2 x
  have e1 : Ga ω x ∈ prefixLimitSet ω x {a, b} :=
    endpointLimit_mem_prefixLimitSet (hza.mono_right (endpointLimit_terminalFilter_mono
      (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) (Set.singleton_nonempty a))) (h1 x)
  have e2 : Gb ω x ∈ prefixLimitSet ω x {a, b} :=
    endpointLimit_mem_prefixLimitSet (hzb.mono_right (endpointLimit_terminalFilter_mono
      (Set.singleton_subset_iff.2 (Set.mem_insert_of_mem _ rfl)) (Set.singleton_nonempty b)))
      (h2 x)
  rw [(hω.1 x)] at e1 e2
  exact e1.trans e2.symm

/-- The sites `w` of norm larger than `n + 1` whose direction is within `1 / (2 (n + 1))` of `v`. -/
def endpointLimitSet (v : Plane) (n : ℕ) : Set (ℤ × ℤ) :=
  {w | (n : ℤ) + 1 < max |w.1| |w.2| ∧ dist (unitDir w) v < 1 / (2 * ((n : ℝ) + 1))}

/-- The sites of `endpointLimitSet v n` have norm at least `n`. -/
theorem endpointLimit_escape (v : Plane) (n : ℕ) :
    ∀ w ∈ endpointLimitSet v n, (n : ℤ) ≤ max |w.1| |w.2| :=
  fun _ hw => by linarith [hw.1]

/-- A sequence of terminals tending to `{v}` lies eventually in `endpointLimitSet v n`. -/
theorem endpointLimit_eventually_mem {v : Plane} {z : ℕ → ℤ × ℤ}
    (hz : Tendsto z atTop (terminalFilter {v})) (n : ℕ) :
    ∀ᶠ k in atTop, z k ∈ endpointLimitSet v n := by
  refine (hz.eventually (terminalTail_mem_terminalFilter {v} (2 * n + 1))).mono fun k hk => ?_
  obtain ⟨h1, h2⟩ := hk
  rw [Metric.infDist_singleton] at h2
  refine ⟨?_, ?_⟩
  · push_cast at h1
    linarith
  · push_cast at h2
    have e : (2 * (n : ℝ) + 1 + 1) = 2 * ((n : ℝ) + 1) := by ring
    rwa [e] at h2

/-- Terminals in `endpointLimitSet (v n) n`, with `dist (v n) u < 1 / (2 (n + 1))`, tend to `{u}`. -/
theorem endpointLimit_tendsto_terminalFilter {u : Plane} {v : ℕ → Plane} {ζ : ℕ → ℤ × ℤ}
    (hv : ∀ n, dist (v n) u < 1 / (2 * ((n : ℝ) + 1)))
    (hζ : ∀ n, ζ n ∈ endpointLimitSet (v n) n) : Tendsto ζ atTop (terminalFilter {u}) := by
  rw [terminalFilter]
  refine tendsto_iInf.2 fun j => tendsto_principal.2 ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  obtain ⟨h1, h2⟩ := hζ n
  refine ⟨?_, ?_⟩
  · have : (j : ℤ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith
  · rw [Metric.infDist_singleton]
    have h3 := dist_triangle (unitDir (ζ n)) (v n) u
    have h4 : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / (((j + 1 : ℕ) : ℝ)) := by
      have e : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
        field_simp
        ring
      rw [e]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (j : ℝ) ≤ n := by exact_mod_cast hn
      push_cast
      linarith
    linarith [hv n]

/-- Smooth directions `v n → u` with unique supporting forms `s n → r`, with `v n` within
`1 / (2 (n + 1))` of `u`, and `s` satisfying the monotonicity condition of the limit family. -/
theorem endpointLimit_exists_sequence (μ : PlaneNorm) (u : Plane) (hu : IsCornerDirection μ u)
    (r : Plane →L[ℝ] ℝ) (hr : r ∈ (supportSet μ ((μ.1 u)⁻¹ • u)).extremePoints ℝ) :
    ∃ (v : ℕ → Plane) (s : ℕ → Plane →L[ℝ] ℝ), (∀ n, IsSmoothDirection μ (v n)) ∧
      (∀ n, supportSet μ ((μ.1 (v n))⁻¹ • v n) = {s n}) ∧
      (∀ n, dist (v n) u < 1 / (2 * ((n : ℝ) + 1))) ∧ Tendsto s atTop (𝓝 r) ∧
      ((∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW (s n) (s (n + 1)) r) ∨
        ∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW r (s (n + 1)) (s n)) := by
  obtain ⟨v₀, s₀, hv₀, hs₀, hv₀u, hs₀r⟩ := exists_smooth_directions_tendsto_endpoint μ u hu r hr
  obtain ⟨ψ, hψ, hψd⟩ := Filter.extraction_forall_of_eventually
    (P := fun (n k : ℕ) => dist (v₀ k) u < 1 / (2 * ((n : ℝ) + 1)))
    (fun n => Metric.tendsto_nhds.1 hv₀u _ (by positivity))
  have hsupp : ∀ n, IsSupporting μ (s₀ (ψ n)) := fun n =>
    endpointLimit_isSupporting_of_smooth (hs₀ _)
  have hrS : IsSupporting μ r := hr.1.1
  have hlim : Tendsto (fun n => s₀ (ψ n)) atTop (𝓝 r) := hs₀r.comp hψ.tendsto_atTop
  obtain ⟨φ, hφ, hmono⟩ := endpointLimit_exists_monotone_subseq hsupp hrS hlim
  refine ⟨fun n => v₀ (ψ (φ n)), fun n => s₀ (ψ (φ n)), fun n => hv₀ _, fun n => hs₀ _,
    fun n => ?_, hlim.comp hφ.tendsto_atTop, hmono⟩
  refine (hψd (φ n)).trans_le ?_
  have : (n : ℝ) ≤ φ n := by exact_mod_cast hφ.id_le n
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

end AhlbergHoffman.A2.Prescribed
