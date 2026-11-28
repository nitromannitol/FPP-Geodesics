/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartC.Defs
public import AhlbergHoffman.A2.PartE.Infra.Coalescence
public import AhlbergHoffman.A2.PartE.Route.ClassBoundsGeneric
public import AhlbergHoffman.A2.PartE.Route.CrossOrbit
public import AhlbergHoffman.A2.PartE.Route.NearestParams
public import AhlbergHoffman.A2.PartE.Route.PlusMeasure
public import AhlbergHoffman.A2.PartE.Route.SideRayMeasurable

/-!
# Classes of coalescing rays: packing, the mass-transport bound, no half-bounded infinite class

Facts about the classes of coalescing side rays of the crossing system.

* `card_le_rayPacking_of_noncoalescing_route`: the rays `g_j^σ`, `j ∈ J`, are trajectories of the single
  arrow field `𝒢_{u_σ(ω)}(ω)`, so two of them that do not coalesce are vertex disjoint; they are simple geodesic
  rays (`graph_tight`, the metric event), hence at most `K_N^{ray}(ω)` many have roots in `K_N`.
* The covariance of the rays under the backward iterates `S^{-n}` (`classBounds_ae_sideRay_crossBack_iterate`:
  `g_m^σ(S^{-n} χ) = g_{m-n}^σ(χ) - z_{-n}(χ)`, from the orbit bookkeeping `crossOrbit_orbit`, the covariance of the
  nearest parameters `t^±` and of the arrow field); with `S⁻¹ S = id` almost surely it gives the almost sure
  covariance of the relation `m ∼_σ n` under all `S^z`.
* `lintegral_card_class_le_one_route` and `ae_class_not_halfBounded_route`: the invariant mass
  transport principle on `(Σ_cross^+, S^z, P_+)` for the transport to the least (greatest) element of the class
  (`Route/ClassBoundsGeneric`).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-! ### Pairwise non-coalescing rays are disjoint rays -/

section Packing

/-- Pairwise non-coalescing rays of the graph give disjoint rays (`classes-vertex-disjoint-rays`). -/
theorem card_le_rayPacking_of_noncoalescing_route {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray}
    {D : VarData} {G : ContourField} {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ξ : CrossState D} (hξ : ξ ∈ crossSet D Ω) (σ : Bool) (N : ℕ) (J : Finset ℤ)
    (hJ : ∀ j ∈ J, max |(sideRay D G ξ σ j 0).1| |(sideRay D G ξ σ j 0).2| ≤ (N : ℤ))
    (hJd : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → ¬ Coalesce (sideRay D G ξ σ j) (sideRay D G ξ σ j')) :
    J.card ≤ PartC.rayPacking ξ.ω N := by
  obtain ⟨-, hω, ht⟩ := hξ
  obtain ⟨⟨hlow, -⟩, ⟨hup, -⟩⟩ := tLower_tUpper_mem_nodes_route hΩ hω ht
  have key : ∃ (u : ℝ) (x : ℤ → Vertex), u ∈ D.nodes ξ.ω ∩ Ioo 0 (D.L ξ.ω) ∧
      ∀ j, sideRay D G ξ σ j = fieldRay G ξ.ω u (x j) := by
    cases σ
    · exact ⟨_, fun j => xMinus D ξ j, hup, fun j => rfl⟩
    · exact ⟨_, fun j => xPlus D ξ j, hlow, fun j => rfl⟩
  obtain ⟨u, x, hu, hrep⟩ := key
  have hray : ∀ j, sideRay D G ξ σ j ∈ rays ξ.ω (sideRay D G ξ σ j 0) := fun j => by
    rw [hrep j]
    exact (hΩ.graph_tight ξ.ω hω u hu (x j)).1.1
  have hinj : ∀ j, Function.Injective (sideRay D G ξ σ j) := fun j => by
    rw [hrep j]
    exact (AhlbergHoffman.Glue.isRay_planar (hΩ.metric ξ.ω hω).1
      (hΩ.graph_tight ξ.ω hω u hu (x j)).1.1.2).injective
  have hdisj : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' →
      Disjoint (range (sideRay D G ξ σ j)) (range (sideRay D G ξ σ j')) := by
    intro j hj j' hj' hne
    have h := hJd j hj j' hj' hne
    rw [hrep j, hrep j'] at h ⊢
    exact disjoint_range_iterate_of_not_coalesce (nx := fun y => y + unitStep (G ξ.ω u y)) h
  let e : J ≃ Fin J.card := J.equivFin
  refine PartC.le_rayPacking (fun i => sideRay D G ξ σ ((e.symm i : J) : ℤ)) (fun i => ⟨hray _, hinj _, ?_⟩)
    (fun i i' hii' => ?_)
  · exact hJ _ (e.symm i).2
  · exact hdisj _ (e.symm i).2 _ (e.symm i').2
      (Subtype.coe_injective.ne (e.symm.injective.ne hii'))

end Packing

/-! ### Covariance of the rays under the backward iterates of `S` -/

section Covariance

/-- The trajectory of a covariant arrow field from a shifted root is the shifted trajectory. -/
theorem classBounds_fieldRay_shift (G : ContourField) (ω : Config) (u u' : ℝ) (z : Vertex)
    (hG : ∀ y, G (latticeShift z ω) u' y = G ω u (y + z)) (x : Vertex) (k : ℕ) :
    fieldRay G (latticeShift z ω) u' x k = fieldRay G ω u (x + z) k - z := by
  induction k with
  | zero => simp [fieldRay_zero]
  | succ k ih =>
    simp only [fieldRay, arrowPath_succ] at ih ⊢
    rw [ih, hG]
    have : arrowPath (fun y => unitStep (G ω u y)) (x + z) k - z + z =
        arrowPath (fun y => unitStep (G ω u y)) (x + z) k := sub_add_cancel _ _
    rw [this]
    abel

/-- Coalescence is unchanged by translating both paths. -/
theorem classBounds_coalesce_sub {g h : Ray} (c : Vertex) :
    Coalesce (fun j => g j - c) (fun j => h j - c) ↔ Coalesce g h := by
  unfold Coalesce
  simp only [sub_left_inj]

theorem classBounds_tUpper_congr {D : VarData} {ω₁ ω₂ : Config} {t₁ t₂ : ℝ} (h₁ : ω₁ = ω₂) (h₂ : t₁ = t₂)
    (p₁ : t₁ ∈ Icc 0 (D.L ω₁)) (p₂ : t₂ ∈ Icc 0 (D.L ω₂)) : D.tUpper ω₁ t₁ p₁ = D.tUpper ω₂ t₂ p₂ := by
  subst h₁ h₂
  rfl

theorem classBounds_tLower_congr {D : VarData} {ω₁ ω₂ : Config} {t₁ t₂ : ℝ} (h₁ : ω₁ = ω₂) (h₂ : t₁ = t₂)
    (p₁ : t₁ ∈ Icc 0 (D.L ω₁)) (p₂ : t₂ ∈ Icc 0 (D.L ω₂)) : D.tLower ω₁ t₁ p₁ = D.tLower ω₂ t₂ p₂ := by
  subst h₁ h₂
  rfl

section SideShift

variable {P : Measure Config} [IsProbabilityMeasure P] {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
  {G : ContourField} {Ω : Set Config}

/-- The nearest parameter of a state seen from `z` is the image under `r_z` of that of the state, and the arrow
field follows: the trajectories of the field at a state `η` with `η.ω = θ_z ω`, `η.t = r_z(t)` are those of `ξ`
translated by `-z`. -/
theorem classBounds_sideTime_fieldRay_shift
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) {ξ η : CrossState D} (z : Vertex) (hω : ξ.ω ∈ Ω)
    (ht : ξ.t ∈ D.goodTimes ξ.ω) (hωη : η.ω = latticeShift z ξ.ω)
    (htη : η.t = rParam D.L D.b ξ.ω z ξ.t) (σ : Bool) (y : Vertex) (k : ℕ) :
    fieldRay G η.ω (sideTime D η σ) y k = fieldRay G ξ.ω (sideTime D ξ σ) (y + z) k - z := by
  have ht' : rParam D.L D.b ξ.ω z ξ.t ∈ Icc 0 (D.L (latticeShift z ξ.ω)) := by
    rw [← htη, ← hωη]
    exact ⟨η.time_window.1.le, η.time_window.2.le⟩
  obtain ⟨hcl, hcu⟩ := tLower_tUpper_covariant_route hΩ hω ht z ht'
  obtain ⟨⟨hlow, -⟩, ⟨hup, -⟩⟩ := tLower_tUpper_mem_nodes_route hΩ hω ht
  have hst : sideTime D η σ = rParam D.L D.b ξ.ω z (sideTime D ξ σ) ∧
      sideTime D ξ σ ∈ D.nodes ξ.ω ∩ Ioo 0 (D.L ξ.ω) := by
    cases σ
    · refine ⟨?_, hup⟩
      simp only [sideTime, Bool.false_eq_true, ite_false]
      rw [hcu]
      exact classBounds_tUpper_congr hωη htη _ _
    · refine ⟨?_, hlow⟩
      simp only [sideTime, ite_true]
      rw [hcl]
      exact classBounds_tLower_congr hωη htη _ _
  rw [hst.1, hωη]
  exact classBounds_fieldRay_shift G ξ.ω _ _ z
    (fun y => hΩ.graph_covariant ξ.ω hω z _ hst.2 y) y k

/-- The rays of a state `η` with `η.ω = θ_z ω`, `η.t = r_z(t)` whose crossed vertices are those of `ξ` moved by
`-z` are the rays of `ξ` moved by `-z`. -/
theorem classBounds_sideRay_shift (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ξ η : CrossState D} (z : Vertex) (hω : ξ.ω ∈ Ω) (ht : ξ.t ∈ D.goodTimes ξ.ω)
    (hωη : η.ω = latticeShift z ξ.ω) (htη : η.t = rParam D.L D.b ξ.ω z ξ.t) (σ : Bool) (m m' : ℤ)
    (hx : (if σ then xPlus D η m else xMinus D η m) = (if σ then xPlus D ξ m' else xMinus D ξ m') - z)
    (k : ℕ) :
    sideRay D G η σ m k = sideRay D G ξ σ m' k - z := by
  have h1 : sideRay D G η σ m = fieldRay G η.ω (sideTime D η σ) (if σ then xPlus D η m else xMinus D η m) := by
    cases σ <;> rfl
  have h2 : sideRay D G ξ σ m' =
      fieldRay G ξ.ω (sideTime D ξ σ) (if σ then xPlus D ξ m' else xMinus D ξ m') := by
    cases σ <;> rfl
  rw [h1, h2, hx, classBounds_sideTime_fieldRay_shift hΩ z hω ht hωη htη]
  rw [sub_add_cancel]

end SideShift

section Ae

variable {P : Measure Config} [IsProbabilityMeasure P] {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
  {G : ContourField} {Ω : Set Config}

/-- Almost surely for `P_+`, the rays of the backward iterates are the rays of `χ` moved by `-z_{-n}(χ)`:
`g_m^σ(S^{-n} χ) = g_{m-n}^σ(χ) - z_{-n}(χ)`. -/
theorem classBounds_ae_sideRay_crossBack_iterate (hP : AssumptionA2 P) (hD : IsVarParam P Ga Gb D)
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) (u : Plane) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ n : ℕ, ∀ (σ : Bool) (m : ℤ) (k : ℕ),
      sideRay D G ((crossBack D)^[n] ξ) σ m k =
        sideRay D G ξ σ (m - n) k - zPos D ξ (-(n : ℤ)) := by
  have hac : plusMeasure P D Ω u ≪ crossMeasure P D Ω := cond_absolutelyContinuous
  have hmeas := (measurableSet_crossSet_plusSet_route hD hΩ u).1
  have h1 : ∀ᵐ ξ ∂(crossMeasure P D Ω), ∀ n : ℕ,
      Cur.TransAt D.L D.b (crossingSuccessor D.L D.b ((crossBack D)^[n] ξ)).q
        ((crossBack D)^[n] ξ).ω ((crossBack D)^[n] ξ).t :=
    ae_restrict_of_ae (crossOrbit_ae_transAt hP hD)
  have h2 : ∀ᵐ ξ ∂(crossMeasure P D Ω), ξ ∈ crossSet D Ω := ae_restrict_mem hmeas
  filter_upwards [hac.ae_le h1, hac.ae_le h2] with ξ hξ hmem n σ m k
  obtain ⟨-, hωn, htn, hx⟩ := crossOrbit_orbit hD hΩ hmem.1 hmem.2.1 hξ n
  refine classBounds_sideRay_shift hΩ _ hmem.2.1 hmem.2.2 hωn htn σ m (m - n) ?_ k
  cases σ
  · exact (hx m).1
  · exact (hx m).2

/-- Almost surely for `P_+`, the relation `m ∼_σ k` is covariant under the backward iterates. -/
theorem classBounds_ae_coalesce_crossBack_iterate (hP : AssumptionA2 P) (hD : IsVarParam P Ga Gb D)
    (hΩ : IsContourEvent P Gm Ga Gb D G Ω) (u : Plane) (σ : Bool) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ n : ℕ, ∀ m k : ℤ,
      Coalesce (sideRay D G ((crossBack D)^[n] ξ) σ m) (sideRay D G ((crossBack D)^[n] ξ) σ k) ↔
        Coalesce (sideRay D G ξ σ (m - n)) (sideRay D G ξ σ (k - n)) := by
  filter_upwards [classBounds_ae_sideRay_crossBack_iterate hP hD hΩ u] with ξ h n m k
  have e1 : sideRay D G ((crossBack D)^[n] ξ) σ m =
      fun j => sideRay D G ξ σ (m - n) j - zPos D ξ (-(n : ℤ)) := funext fun j => h n σ m j
  have e2 : sideRay D G ((crossBack D)^[n] ξ) σ k =
      fun j => sideRay D G ξ σ (k - n) j - zPos D ξ (-(n : ℤ)) := funext fun j => h n σ k j
  rw [e1, e2]
  exact classBounds_coalesce_sub _

end Ae

end Covariance

/-! ### The mass-transport bound and the classes bounded on one side -/

section Classes

variable {P : Measure Config} [IsProbabilityMeasure P] {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
  {G : ContourField} {Ω : Set Config}

/-- The classes of the relation `m ∼_σ n` satisfy the hypotheses of the generic mass-transport bounds for
`P_+`, the iterates `S^z` and the relation `Coalesce (g_m^σ) (g_n^σ)`. -/
theorem classBounds_hypotheses (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool) :
    IsProbabilityMeasure (plusMeasure P D Ω u) ∧
      (∀ z : ℤ, MeasurePreserving (crossIter D z) (plusMeasure P D Ω u) (plusMeasure P D Ω u)) ∧
      (∀ ξ : CrossState D, Equivalence (fun m n : ℤ =>
        Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n))) ∧
      (∀ z x y : ℤ, ∀ᵐ ξ ∂(plusMeasure P D Ω u),
        Coalesce (sideRay D G (crossIter D z ξ) σ x) (sideRay D G (crossIter D z ξ) σ y) ↔
          Coalesce (sideRay D G ξ σ (x + z)) (sideRay D G ξ σ (y + z))) ∧
      (∀ m n : ℤ, MeasurableSet {ξ : CrossState D |
        Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n)}) := by
  obtain ⟨hS, hR⟩ := measurePreserving_crossStep_plus_route P hP hab hGa hGb hD hΩ hμ hu
  have hinv : ∀ᵐ ξ ∂(plusMeasure P D Ω u), crossBack D (crossStep D ξ) = ξ :=
    (ae_crossBack_crossStep_plus_route P hP hD hΩ).mono fun ξ h => h.1
  have hback := classBounds_ae_coalesce_crossBack_iterate hP hD hΩ u σ
  refine ⟨isProbabilityMeasure_plusMeasure_route P hP hab hGa hGb hD hΩ hμ hu,
    fun z => classBounds_measurePreserving_int hS hR z, fun ξ => ?_, fun z x y => ?_,
    (measurable_sideRay_route hD hG σ).2.2⟩
  · exact coalesce_equivalence.comap (fun m : ℤ => sideRay D G ξ σ m)
  · exact classBounds_ae_cov_int (r := fun (ξ : CrossState D) (m n : ℤ) =>
      Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n)) hS hinv hback z x y

/-- **The mass-transport bound:** `E_{P_+}[ |C(0; χ)| 1{min C(0; χ) = 0} ] ≤ 1`. -/
theorem lintegral_card_class_le_one_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool) :
    ∫⁻ ξ in {ξ : CrossState D |
        IsLeast {n : ℤ | Coalesce (sideRay D G ξ σ 0) (sideRay D G ξ σ n)} 0},
      (({n : ℤ | Coalesce (sideRay D G ξ σ 0) (sideRay D G ξ σ n)}.encard : ℕ∞) : ℝ≥0∞)
        ∂(plusMeasure P D Ω u) ≤ 1 := by
  obtain ⟨hprob, hτ, hr, hcov, hmeas⟩ := classBounds_hypotheses P hP hab hGa hGb hD hG hΩ hμ hu σ
  have h := classBounds_lintegral_card_least_le (P := plusMeasure P D Ω u) (crossIter D) hτ
    (fun ξ m n => Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n)) hr hcov hmeas
  simpa using h

/-- **No half-bounded infinite classes:** `P_+`-almost surely no class of `∼_σ` is infinite and bounded
below, or infinite and bounded above. -/
theorem ae_class_not_halfBounded_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ m : ℤ,
      {n : ℤ | Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n)}.Infinite →
        ¬ BddBelow {n : ℤ | Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n)} ∧
          ¬ BddAbove {n : ℤ | Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n)} := by
  obtain ⟨hprob, hτ, hr, hcov, hmeas⟩ := classBounds_hypotheses P hP hab hGa hGb hD hG hΩ hμ hu σ
  have h1 := classBounds_ae_finite_of_bddBelow (P := plusMeasure P D Ω u) (crossIter D) hτ
    (fun ξ m n => Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n)) hr hcov hmeas
  have h2 := classBounds_ae_finite_of_bddAbove (P := plusMeasure P D Ω u) (crossIter D) hτ
    (fun ξ m n => Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n)) hr hcov hmeas
  filter_upwards [h1, h2] with ξ hb ha m hinf
  exact ⟨fun h => hinf (hb m h), fun h => hinf (ha m h)⟩

end Classes

end AhlbergHoffman.A2.PartE
