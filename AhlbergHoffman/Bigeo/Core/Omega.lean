/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core.Chart

/-!
# The full-measure event `Ω₀` and its canonical events

Before the pathwise statements "on `Ω₀`" one fixes chosen objects: the event `Ω_ray` of the ray theorem,
the countable dense set `Q`, the countable chart family, nested partitions of every chart, and for every
deterministic functional `γ` an event `Ω_γ` with a canonical family `G_γ`; then
`Ω₀ := Ω_ray ∩ ⋂_{γ ∈ Q_all} Ω_γ`. Here these data are explicit:

* `IsRayEvent P μ Ωray`: the specification of the ray event `Ωray`, with its shift invariance.
* `IsCanonicalTree P μ ρ Ωρ G`: the specification of the canonical tree for the event `Ωρ` and the covariant
  family `G`, with shift invariance (`Ω₀` is shift-invariant). The local convergence of finite geodesics
  is not used in the proof and is not part of the specification.
* `CanonicalData μ D₀`: the raw data `(Ω_ray, Q, C, (D_J)_J, (Ω_γ)_γ, (G_γ)_γ)` (no proof fields);
  `S.Qall = Q ∪ D₀ ∪ ⋃_{J ∈ C} (D_J ∪ -D_J)` and `S.Ω₀ = Ω_ray ∩ ⋂_{γ ∈ Q_all} Ω_γ`.
* `IsCanonicalData P μ D₀ S`: the specification of the data: `D₀` a chart base, `Q` a countable dense set, `C` a
  countable chart cover of `𝒮 \ D₀` by relative interiors, `IsRayEvent` for
  `Ω_ray`, and `IsCanonicalTree` for `(Ω_γ, G_γ)` at every `γ ∈ Q_all`.

Proved API: `Q_all` is countable and consists of supporting
functionals, `Ω₀` is Borel, has probability one and is shift-invariant.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Bigeo

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- `-ρ` is supporting whenever `ρ` is (`μ` is even). -/
theorem isSupporting_neg {ρ : Plane →L[ℝ] ℝ} (h : IsSupporting μ ρ) : IsSupporting μ (-ρ) := by
  obtain ⟨p, hp1, hp2, hp3⟩ := h
  refine ⟨-p, by rw [map_neg_eq_map]; exact hp1, by simp [hp2], fun q hq => ?_⟩
  have := hp3 (-q) (by rw [map_neg_eq_map]; exact hq)
  simpa using this

theorem isSupporting_neg_iff {ρ : Plane →L[ℝ] ℝ} : IsSupporting μ (-ρ) ↔ IsSupporting μ ρ :=
  ⟨fun h => by simpa using isSupporting_neg h, isSupporting_neg⟩

/-- **The event `Ω_ray` of `busemann_all_rays`**: a shift-invariant Borel event of probability one on
which every pair of vertices has a unique finite geodesic and,
simultaneously for every vertex `x` and every ray `g` from `x`, the Busemann limit exists, there is a unique
`ρ_g ∈ 𝒮` with `B_g(0, z) = ρ_g(z) + o(|z|)`, and `Dir(g) ⊆ S_{ρ_g}` (directions measured from `g₀`); moreover
at every vertex every `ρ ∈ 𝒮` is realized by a ray. -/
def IsRayEvent (P : Measure Config) (μ : PlaneNorm) (Ωray : Set Config) : Prop :=
  MeasurableSet Ωray ∧ P Ωray = 1 ∧ (∀ v : ℤ × ℤ, R418.envAct v ⁻¹' Ωray = Ωray) ∧ ∀ ω ∈ Ωray,
    (∀ u v : ℤ × ℤ, ∃! p : grid.Walk u v, IsGeodesic ω p) ∧
    (∀ (x : ℤ × ℤ), ∀ g ∈ rays ω x, (∃ B, IsBusemann ω g B) ∧
      (∃! ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧ BusemannLinearTo ω g ρ) ∧
      ∀ ρ, IsSupporting μ ρ → BusemannLinearTo ω g ρ → dirFrom g ⊆ contactArc μ ρ) ∧
    ∀ (x : ℤ × ℤ) (ρ : Plane →L[ℝ] ℝ), IsSupporting μ ρ → ∃ g ∈ rays ω x, BusemannLinearTo ω g ρ

/-- **The event `Ω_ρ` and the canonical family `G_ρ` at a fixed functional `ρ`** (`canonical_family`):
`Ωρ` is a shift-invariant Borel event of probability one and `G` a `𝓑(Ω)`-measurable
translation-covariant family (`G_ρ(θ_v ω)(x) = G_ρ(ω)(x + v) - v` for every configuration) such that on `Ωρ`:
at every `x`, `G_ρ(x)` is a ray from `x`, the unique ray from `x` linear to `ρ`, and the unique ray from `x`
with `Dir(g) ∩ S_ρ ≠ ∅`; all `G_ρ(x)` coalesce; and every backward ancestor set `{x : z ∈ G_ρ(x)}` is finite. -/
def IsCanonicalTree (P : Measure Config) (μ : PlaneNorm) (ρ : Plane →L[ℝ] ℝ) (Ωρ : Set Config)
    (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) : Prop :=
  MeasurableSet Ωρ ∧ P Ωρ = 1 ∧ (∀ v : ℤ × ℤ, R418.envAct v ⁻¹' Ωρ = Ωρ) ∧
    (∀ x n, Measurable fun ω => G ω x n) ∧
    (∀ ω v x n, G (R418.envAct v ω) x n = G ω (x + v) n - v) ∧
    ∀ ω ∈ Ωρ,
      (∀ x : ℤ × ℤ, G ω x ∈ rays ω x ∧ BusemannLinearTo ω (G ω x) ρ ∧
        (∀ g ∈ rays ω x, BusemannLinearTo ω g ρ → g = G ω x) ∧
        ∀ g ∈ rays ω x, (dirFrom g ∩ contactArc μ ρ).Nonempty → g = G ω x) ∧
      (∀ x y : ℤ × ℤ, R418.Coalesce (G ω x) (G ω y)) ∧
      ∀ z : ℤ × ℤ, {x : ℤ × ℤ | ∃ n, G ω x n = z}.Finite

/-- **The data fixed before `Ω₀`**: the ray event `Ω_ray`, a countable dense set `Q` of supporting
functionals, a countable family `C` of charts, the nested partitions `D_{J,j}` of every chart, and for every
functional `γ` an event `Ω_γ` with a family `G_γ` (only `γ ∈ Q_all` matter). Raw data; their specification is
`IsCanonicalData`. -/
structure CanonicalData (μ : PlaneNorm) (D₀ : Set (Plane →L[ℝ] ℝ)) where
  /-- the event `Ω_ray` (`IsRayEvent`) -/
  Ωray : Set Config
  /-- the countable dense set `Q ⊆ 𝒮` -/
  Q : Set (Plane →L[ℝ] ℝ)
  /-- the countable chart family (`exists_chart_cover`) -/
  C : Set (Chart μ D₀)
  /-- the nested partitions `D_{J,j}` of every chart (line 1163) -/
  DJ : ∀ J : Chart μ D₀, ChartPartition J
  /-- the events `Ω_γ` (`IsCanonicalTree`) -/
  Ωγ : (Plane →L[ℝ] ℝ) → Set Config
  /-- the canonical covariant families `G_γ` (`IsCanonicalTree`) -/
  G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ

namespace CanonicalData

/-- `Q_all = Q ∪ D₀ ∪ ⋃_{J ∈ C} (D_J ∪ -D_J)` (line 1167). -/
def Qall (S : CanonicalData μ D₀) : Set (Plane →L[ℝ] ℝ) :=
  S.Q ∪ D₀ ∪ ⋃ J ∈ S.C, ((S.DJ J).all ∪ {ρ | -ρ ∈ (S.DJ J).all})

/-- **The event `Ω₀ = Ω_ray ∩ ⋂_{γ ∈ Q_all} Ω_γ`** (display `eq:Omega0`, line 1168). -/
def Ω₀ (S : CanonicalData μ D₀) : Set Config :=
  S.Ωray ∩ ⋂ γ ∈ S.Qall, S.Ωγ γ

theorem mem_Qall_of_mem_D₀ {S : CanonicalData μ D₀} {γ : Plane →L[ℝ] ℝ} (hγ : γ ∈ D₀) : γ ∈ S.Qall :=
  Or.inl (Or.inr hγ)

theorem Ω₀_subset_Ωray (S : CanonicalData μ D₀) : S.Ω₀ ⊆ S.Ωray := inter_subset_left

theorem Ω₀_subset_Ωγ (S : CanonicalData μ D₀) {γ : Plane →L[ℝ] ℝ} (hγ : γ ∈ S.Qall) : S.Ω₀ ⊆ S.Ωγ γ :=
  fun _ h => mem_iInter₂.1 h.2 γ hγ

end CanonicalData

/-- **The data fixed before `Ω₀`**: `D₀` is a chart base; `Q` is a countable dense subset of `𝒮`
containing every `ρ` with a nondegenerate sector; `C` is a countable family of charts whose relative
interiors cover `𝒮 \ D₀`; `Ω_ray` is an event as in `IsRayEvent`; and for every `γ ∈ Q_all`,
`(Ω_γ, G_γ)` is an event with a canonical family as in `IsCanonicalTree`. -/
def IsCanonicalData (P : Measure Config) (μ : PlaneNorm) (D₀ : Set (Plane →L[ℝ] ℝ))
    (S : CanonicalData μ D₀) : Prop :=
  IsChartBase μ D₀ ∧
    (S.Q.Countable ∧ (∀ q ∈ S.Q, IsSupporting μ q) ∧
      (∀ ρ, IsSupporting μ ρ → (contactArc μ ρ).Nontrivial → ρ ∈ S.Q) ∧
      ∀ ρ, IsSupporting μ ρ → ∀ ε > 0, ∃ q ∈ S.Q, ‖q - ρ‖ < ε) ∧
    (S.C.Countable ∧ ∀ ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ → ρ ∉ D₀ → ∃ J ∈ S.C, ρ ∈ J.interior) ∧
    IsRayEvent P μ S.Ωray ∧
    ∀ γ ∈ S.Qall, IsCanonicalTree P μ γ (S.Ωγ γ) (S.G γ)

namespace IsCanonicalData

variable {P : Measure Config} {S : CanonicalData μ D₀}

theorem chartBase (hS : IsCanonicalData P μ D₀ S) : IsChartBase μ D₀ := hS.1

/-- The chart family covers `𝒮 \ D₀` by relative interiors. -/
theorem cover (hS : IsCanonicalData P μ D₀ S) :
    S.C.Countable ∧ ∀ ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ → ρ ∉ D₀ → ∃ J ∈ S.C, ρ ∈ J.interior :=
  hS.2.2.1

theorem rayEvent (hS : IsCanonicalData P μ D₀ S) : IsRayEvent P μ S.Ωray := hS.2.2.2.1

theorem canonicalTree (hS : IsCanonicalData P μ D₀ S) {γ : Plane →L[ℝ] ℝ} (hγ : γ ∈ S.Qall) :
    IsCanonicalTree P μ γ (S.Ωγ γ) (S.G γ) :=
  hS.2.2.2.2 γ hγ

/-- The members of `Q_all` are supporting functionals. -/
theorem isSupporting_of_mem_Qall (hS : IsCanonicalData P μ D₀ S) {γ : Plane →L[ℝ] ℝ}
    (hγ : γ ∈ S.Qall) : IsSupporting μ γ := by
  rcases hγ with (hγ | hγ) | hγ
  · exact hS.2.1.2.1 γ hγ
  · exact hS.1.2.1 γ hγ
  · obtain ⟨J, -, hγJ⟩ := mem_iUnion₂.1 hγ
    rcases hγJ with hγJ | hγJ
    · exact J.isSupporting_of_mem_arc ((S.DJ J).all_subset_arc hγJ)
    · exact isSupporting_neg_iff.1 (J.isSupporting_of_mem_arc ((S.DJ J).all_subset_arc hγJ))

/-- `Q_all` is countable. -/
theorem Qall_countable (hS : IsCanonicalData P μ D₀ S) : S.Qall.Countable := by
  refine (hS.2.1.1.union hS.1.1).union (hS.cover.1.biUnion fun J _ => ?_)
  exact (S.DJ J).all_countable.union ((S.DJ J).all_countable.preimage neg_injective)

/-- `Ω₀` is a Borel event (display `eq:Omega0`). -/
theorem measurableSet_Ω₀ (hS : IsCanonicalData P μ D₀ S) : MeasurableSet S.Ω₀ :=
  hS.rayEvent.1.inter (MeasurableSet.biInter hS.Qall_countable fun _ hγ => (hS.canonicalTree hγ).1)

/-- `Ω₀` has full measure: its complement is null (display `eq:Omega0`). -/
theorem measure_compl_Ω₀ [IsProbabilityMeasure P] (hS : IsCanonicalData P μ D₀ S) : P S.Ω₀ᶜ = 0 := by
  have hray : P S.Ωrayᶜ = 0 := (prob_compl_eq_zero_iff hS.rayEvent.1).2 hS.rayEvent.2.1
  have htree : ∀ γ ∈ S.Qall, P (S.Ωγ γ)ᶜ = 0 := fun γ hγ =>
    (prob_compl_eq_zero_iff (hS.canonicalTree hγ).1).2 (hS.canonicalTree hγ).2.1
  rw [CanonicalData.Ω₀, compl_inter, compl_iInter₂]
  exact measure_union_null hray ((measure_biUnion_null_iff hS.Qall_countable).2 htree)

/-- `Ω₀` has probability one (display `eq:Omega0`). -/
theorem measure_Ω₀ [IsProbabilityMeasure P] (hS : IsCanonicalData P μ D₀ S) : P S.Ω₀ = 1 :=
  (prob_compl_eq_zero_iff hS.measurableSet_Ω₀).1 hS.measure_compl_Ω₀

theorem ae_mem_Ω₀ [IsProbabilityMeasure P] (hS : IsCanonicalData P μ D₀ S) : ∀ᵐ ω ∂P, ω ∈ S.Ω₀ :=
  measure_mono_null (fun _ h => h) hS.measure_compl_Ω₀

/-- `Ω₀` is shift-invariant (display `eq:Omega0`). -/
theorem preimage_envAct_Ω₀ (hS : IsCanonicalData P μ D₀ S) (v : ℤ × ℤ) :
    R418.envAct v ⁻¹' S.Ω₀ = S.Ω₀ := by
  rw [CanonicalData.Ω₀, preimage_inter, preimage_iInter₂, hS.rayEvent.2.2.1 v]
  congr 1
  exact iInter₂_congr fun γ hγ => (hS.canonicalTree hγ).2.2.1 v

end IsCanonicalData

end AhlbergHoffman.Bigeo
