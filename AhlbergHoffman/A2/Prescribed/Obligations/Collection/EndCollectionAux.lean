/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Shape.Basic
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.R418.Rayb.Busemann
public import AhlbergHoffman.R418.Metric.PathEdges
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.EndTranslate
public import AhlbergHoffman.A2.Prescribed.Obligations.Collection.LevelMeasurable

/-!
# Helpers for the measurably enumerated covariant collection

Helpers for `exists_endCollection_of_selector` (Part III, Section 2).

* `endCollMember F H₀ x c ω y k = x + H₀ c' (θ_x ω) (y - x) k`, where `c' = c` if the prefix `c` is
  feasible at `θ_x ω` (cofinally many terminals along `F` carry a geodesic with prefix `c`) and
  `c'` is the trivial prefix otherwise;
* the covariance identities, which hold for every configuration (`θ_{x - z} ∘ θ_z = θ_x`);
* the measurability of the members and of the limsup Busemann functions;
* the validity of a member at a configuration whose `x`-shift is metric and closed.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.A2.Prescribed

/-- A prefix at the origin: a walk from `0` to some site. -/
abbrev EndCollPrefix : Type := Σ a : ℤ × ℤ, grid.Walk 0 a

/-- The prefix `c` is feasible at `ω`: cofinally many terminals along `F` carry a geodesic from `0` with
prefix `c`. -/
def EndCollFeasible (F : Filter (ℤ × ℤ)) (ω : Config) (c : EndCollPrefix) : Prop :=
  ∃ᶠ z in F, ∃ p : grid.Walk 0 z, IsGeodesic ω p ∧ c.2.length < p.length ∧
    ∀ l ≤ c.2.length, p.getVert l = c.2.getVert l

/-- The trivial prefix. -/
def endCollTrivial : EndCollPrefix := ⟨0, SimpleGraph.Walk.nil⟩

open scoped Classical in
/-- The prefix actually used: `c` if it is feasible, the trivial prefix otherwise. -/
noncomputable def endCollUsed (F : Filter (ℤ × ℤ)) (ω : Config) (c : EndCollPrefix) :
    EndCollPrefix :=
  if EndCollFeasible F ω c then c else endCollTrivial

/-- The member of the collection with index `(x, c)`: the translate by `x` of the selector at the
shifted configuration `θ_x ω`. -/
noncomputable def endCollMember (F : Filter (ℤ × ℤ)) (H₀ : EndCollPrefix → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (x : ℤ × ℤ) (c : EndCollPrefix) (ω : Config) (y : ℤ × ℤ) (k : ℕ) : ℤ × ℤ :=
  x + H₀ (endCollUsed F (latticeShift x ω) c) (latticeShift x ω) (y - x) k

/-- Translating the weights by `z` permutes the indices: `(x - z, c)` at `θ_z ω` is `(x, c)` at `ω`. -/
theorem endCollMember_shift_left (F : Filter (ℤ × ℤ))
    (H₀ : EndCollPrefix → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (z x₀ : ℤ × ℤ) (c : EndCollPrefix)
    (ω : Config) (x' : ℤ × ℤ) (k : ℕ) :
    endCollMember F H₀ (x₀ - z) c (latticeShift z ω) x' k =
      endCollMember F H₀ x₀ c ω (x' + z) k - z := by
  have h : latticeShift (x₀ - z) (latticeShift z ω) = latticeShift x₀ ω := by
    rw [latticeShift_latticeShift, add_sub_cancel]
  have h2 : x' - (x₀ - z) = x' + z - x₀ := by abel
  simp only [endCollMember, h, h2]
  abel

/-- The converse direction: `(x₁, c)` at `θ_z ω` is `(x₁ + z, c)` at `ω`. -/
theorem endCollMember_shift_right (F : Filter (ℤ × ℤ))
    (H₀ : EndCollPrefix → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (z x₁ : ℤ × ℤ) (c : EndCollPrefix)
    (ω : Config) (x' : ℤ × ℤ) (k : ℕ) :
    endCollMember F H₀ x₁ c (latticeShift z ω) x' k =
      endCollMember F H₀ (x₁ + z) c ω (x' + z) k - z := by
  have h : latticeShift x₁ (latticeShift z ω) = latticeShift (x₁ + z) ω := by
    rw [latticeShift_latticeShift, add_comm]
  have h2 : x' - x₁ = x' + z - (x₁ + z) := by abel
  simp only [endCollMember, h, h2]
  abel

/-- The feasibility event is Borel. -/
theorem measurableSet_endCollFeasible (F : Filter (ℤ × ℤ)) (T : ℕ → Set (ℤ × ℤ))
    (hT : F.HasBasis (fun _ : ℕ => True) T) (c : EndCollPrefix) :
    MeasurableSet {ω : Config | EndCollFeasible F ω c} := by
  have h := (measurableSet_level F T hT 0 c.1 [⟨0, c.2⟩] 0 _ (fun _ => rfl) 0).2
  convert h using 3
  simp [EndCollFeasible]

/-- Each coordinate of each member is a measurable function of the configuration. -/
theorem measurable_endCollMember (F : Filter (ℤ × ℤ)) (T : ℕ → Set (ℤ × ℤ))
    (hT : F.HasBasis (fun _ : ℕ => True) T) (H₀ : EndCollPrefix → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hH₀m : ∀ c y l, Measurable fun ω => H₀ c ω y l) (x : ℤ × ℤ) (c : EndCollPrefix)
    (y : ℤ × ℤ) (k : ℕ) : Measurable fun ω => endCollMember F H₀ x c ω y k := by
  classical
  have hset : MeasurableSet {ω : Config | EndCollFeasible F (latticeShift x ω) c} :=
    (measurableSet_endCollFeasible F T hT c).preimage (measurable_latticeShift x)
  have h : (fun ω => endCollMember F H₀ x c ω y k) = fun ω =>
      x + if EndCollFeasible F (latticeShift x ω) c then H₀ c (latticeShift x ω) (y - x) k
        else H₀ endCollTrivial (latticeShift x ω) (y - x) k := by
    funext ω
    simp only [endCollMember, endCollUsed]
    split_ifs <;> rfl
  rw [h]
  exact (measurable_of_countable (fun p : ℤ × ℤ => x + p)).comp
    (Measurable.ite hset ((hH₀m c (y - x) k).comp (measurable_latticeShift x))
      ((hH₀m endCollTrivial (y - x) k).comp (measurable_latticeShift x)))

/-- The used prefix is always feasible on a metric configuration. -/
theorem endCollFeasible_used {F : Filter (ℤ × ℤ)} [F.NeBot] (hF : F ≤ cofinite) {ω : Config}
    (hω : IsMetricConfig ω) (c : EndCollPrefix) : EndCollFeasible F ω (endCollUsed F ω c) := by
  unfold endCollUsed
  split_ifs with h
  · exact h
  · have hev : ∀ᶠ z in F, z ≠ 0 := hF (Filter.eventually_cofinite_ne 0)
    refine hev.frequently.mono fun z hz => ?_
    obtain ⟨p, hp, -⟩ := hω.2.2 0 z
    refine ⟨p, hp, ?_, ?_⟩
    · exact Nat.pos_of_ne_zero fun h0 => hz (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
    · intro l hl
      have : l = 0 := Nat.le_zero.1 hl
      subst this
      simp [endCollTrivial]

/-- The validity of the member `(x, c)` at `ω`: if the selector is valid at the metric configuration
`θ_x ω` satisfying the closure hypothesis, then the translate is a represented end for `ω`, a joint
prefix limit along one sequence of terminals tending to `F`, and it follows `c` when `c` is feasible. -/
theorem endCollMember_good {F : Filter (ℤ × ℤ)} [F.NeBot] (hF : F ≤ cofinite)
    (hFshift : ∀ w : ℤ × ℤ, Filter.map (fun z : ℤ × ℤ => z + w) F = F)
    {Cl : Config → Prop} {H₀ : EndCollPrefix → Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hH₀ : ∀ ω : Config, IsMetricConfig ω → Cl ω → ∀ c : Σ a : ℤ × ℤ, grid.Walk 0 a,
      (∃ᶠ z in F, ∃ p : grid.Walk 0 z, IsGeodesic ω p ∧ c.2.length < p.length ∧
        ∀ l ≤ c.2.length, p.getVert l = c.2.getVert l) →
      IsRepresentedEnd ω (H₀ c ω) ∧ (∀ l ≤ c.2.length, H₀ c ω 0 l = c.2.getVert l) ∧
        ∃ ζ : ℕ → ℤ × ℤ, Tendsto ζ atTop F ∧ ∀ (y : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop,
          ∃ p : grid.Walk y (ζ k), IsGeodesic ω p ∧ m < p.length ∧
            ∀ l ≤ m, p.getVert l = H₀ c ω y l)
    {ω : Config} {x : ℤ × ℤ} (hmet : IsMetricConfig (latticeShift x ω)) (hcl : Cl (latticeShift x ω))
    (c : EndCollPrefix) :
    IsRepresentedEnd ω (endCollMember F H₀ x c ω) ∧
      (∃ ζ : ℕ → ℤ × ℤ, Tendsto ζ atTop F ∧ ∀ (y : ℤ × ℤ) (m : ℕ), ∀ᶠ k in atTop,
        ∃ p : grid.Walk y (ζ k), IsGeodesic ω p ∧ m < p.length ∧
          ∀ l ≤ m, p.getVert l = endCollMember F H₀ x c ω y l) ∧
      (EndCollFeasible F (latticeShift x ω) c → ∀ l ≤ c.2.length,
        endCollMember F H₀ x c ω x l = x + c.2.getVert l) := by
  obtain ⟨hrep, hpre, ζ, hζ, hjoint⟩ := hH₀ _ hmet hcl _ (endCollFeasible_used hF hmet c)
  have hT := isRepresentedEnd_translate ω x _ hrep
  refine ⟨hT.1, ?_, ?_⟩
  · obtain ⟨hζ', hjoint'⟩ := hT.2.2 F hFshift ζ hζ hjoint
    exact ⟨fun k => ζ k + x, hζ', hjoint'⟩
  · intro hfe l hl
    have hu : endCollUsed F (latticeShift x ω) c = c := by simp [endCollUsed, hfe]
    rw [hu] at hpre
    unfold endCollMember
    rw [hu, sub_self, hpre l hl]

/-- The limsup Busemann function of the ray `g ω` (all three terms real-valued). -/
noncomputable def endCollBusemann (g : Config → ℕ → ℤ × ℤ) (ω : Config) (x y : ℤ × ℤ) : ℝ :=
  limsup (fun k => (passageTime ω x (g ω k) : ℝ) - passageTime ω y (g ω k)) atTop

/-- The limsup Busemann functions are Borel. -/
theorem measurable_endCollBusemann {g : Config → ℕ → ℤ × ℤ} (hg : Measurable g) (x y : ℤ × ℤ) :
    Measurable fun ω => endCollBusemann g ω x y := by
  unfold endCollBusemann
  refine Measurable.limsup (f := fun k ω => (passageTime ω x (g ω k) : ℝ) -
    passageTime ω y (g ω k)) fun k => ?_
  have hk : Measurable fun ω => g ω k := (measurable_pi_apply k).comp hg
  have hpt : ∀ u : ℤ × ℤ, Measurable fun ω => (passageTime ω u (g ω k) : ℝ) := fun u => by
    have : Measurable fun p : Config × (ℤ × ℤ) => (passageTime p.1 u p.2 : ℝ) :=
      measurable_from_prod_countable_left fun z => Shape.measurable_passageTime_real u z
    exact this.comp (measurable_id.prodMk hk)
  exact (hpt x).sub (hpt y)

/-- On a ray the limsup is the limit: `endCollBusemann` is the Busemann function. -/
theorem isBusemann_endCollBusemann (g : Config → ℕ → ℤ × ℤ) {ω : Config} (hr : IsRay ω (g ω)) :
    IsBusemann ω (g ω) (endCollBusemann g ω) := by
  obtain ⟨B', hB'⟩ := R418.exists_isBusemann ω hr
  have h : endCollBusemann g ω = B' := by
    funext x y
    exact (hB' x y).limsup_eq
  rw [h]
  exact hB'

/-- A property holding almost surely holds almost surely at every lattice shift. -/
theorem ae_forall_latticeShift {P : Measure Config} (hinv : IsTranslationInvariant P)
    {Q : Config → Prop} (hQ : ∀ᵐ ω ∂P, Q ω) : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Q (latticeShift x ω) := by
  rw [ae_all_iff]
  intro x
  exact (hinv x).quasiMeasurePreserving.ae hQ

end AhlbergHoffman.A2.Prescribed
