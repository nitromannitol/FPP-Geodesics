/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartC.Defs
public import AhlbergHoffman.A2.PartE.Infra.Coalescence
public import AhlbergHoffman.A2.PartE.Infra.VisitDensity
public import AhlbergHoffman.A2.PartE.Route.ClassBounds
public import AhlbergHoffman.A2.PartE.Route.FusionPacking
public import AhlbergHoffman.A2.PartE.Route.PlusMeasure
public import AhlbergHoffman.A2.PartE.Route.ShortFacts
public import AhlbergHoffman.A2.PartE.Route.SideRayMeasurable
public import AhlbergHoffman.A2.PartE.Route.Trap
public import AhlbergHoffman.Infra.Shape.Norm

/-!
# Finite classes are null and all side rays coalesce

Facts about the classes of coalescing side rays of the crossing system.

* `exists_many_finite_classes_route`: if the class of `0` is finite with least element `0` on a set of
  positive `P_+`-measure, the visit-density theorem (`exists_pos_measure_eventually_visit_density`) for the
  measure preserving map `S` gives `δ > 0` and an event of positive measure on which at least `δ M` indices
  `j < M` have this property; they lie in different classes (a class is determined by its least element), and
  their roots grow at most linearly (the velocity of the crossing sequence).
* `plusMeasure_finite_class_eq_zero_route`: those rays are pairwise disjoint (by the packing lemma), so
  `K^{ray}_{(C+1) M} ≥ δ M` on an event of positive probability, contradicting the bound `K_N^{ray} / N → 0` in
  probability, transferred through `π_Ω # P_+ ≪ P`.
* `ae_class_unbounded_route`: a finite class has a least element `j`, hence `S^j χ ∈ A_fin` (null), so
  every class is infinite, and an infinite class is unbounded on both sides (no half-bounded infinite classes).
* `ae_coalesce_sideRays_route` and `ae_coalesce_sideRays_route_of_trap`: by the trapping property
  (`mem_range_sideRay_of_firstCommon_route`) the classes are convex, hence all of `ℤ`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-! ### Generic combinatorics of the classes -/

section Generic

variable {X : Type*} [MeasurableSpace X]

/-- The event `A_fin`: the class of `0` is finite with least element `0`. -/
def classCoalesceFin (r : X → ℤ → ℤ → Prop) : Set X :=
  {ξ | {n : ℤ | r ξ 0 n}.Finite ∧ IsLeast {n : ℤ | r ξ 0 n} 0}

theorem classCoalesceFin_measurableSet {r : X → ℤ → ℤ → Prop} (hr : ∀ ξ, Equivalence (r ξ))
    (hmeas : ∀ m n, MeasurableSet {ξ | r ξ m n}) : MeasurableSet (classCoalesceFin r) := by
  have hset : classCoalesceFin r =
      (⋂ n : ℤ, ⋂ (_ : n < 0), {ξ | r ξ 0 n}ᶜ) ∩
        ⋃ N : ℕ, ⋂ n : ℤ, ⋂ (_ : (N : ℤ) < n), {ξ | r ξ 0 n}ᶜ := by
    ext ξ
    simp only [classCoalesceFin, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, mem_iUnion]
    constructor
    · rintro ⟨hfin, h0, hlow⟩
      refine ⟨fun n hn hrn => absurd (hlow hrn) (not_le.2 hn), ?_⟩
      obtain ⟨N, hN⟩ := hfin.bddAbove
      refine ⟨N.toNat, fun n hn hrn => ?_⟩
      have := hN hrn
      omega
    · rintro ⟨hneg, N, hN⟩
      have hlow : ∀ n, r ξ 0 n → 0 ≤ n := fun n hrn => by
        by_contra hn
        exact hneg n (not_le.1 hn) hrn
      refine ⟨?_, (hr ξ).refl 0, hlow⟩
      refine (Set.finite_Icc (0 : ℤ) N).subset fun n hn => ⟨hlow n hn, ?_⟩
      by_contra hlt
      exact hN n (not_le.1 hlt) hn
  rw [hset]
  refine (MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => (hmeas 0 n).compl).inter ?_
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
    (hmeas 0 n).compl

omit [MeasurableSpace X] in
/-- Two different visit times to `A_fin` are in different classes. -/
theorem classCoalesce_not_rel_of_mem_fin {r : X → ℤ → ℤ → Prop} (hr : ∀ ξ, Equivalence (r ξ))
    {S : X → X} {ξ : X} (hcov : ∀ (j : ℕ) (m n : ℤ), r (S^[j] ξ) m n ↔ r ξ (m + j) (n + j))
    {j j' : ℕ} (hj : S^[j] ξ ∈ classCoalesceFin r) (hj' : S^[j'] ξ ∈ classCoalesceFin r)
    (hne : j ≠ j') : ¬ r ξ j j' := by
  have key : ∀ {a b : ℕ}, a < b → S^[b] ξ ∈ classCoalesceFin r → ¬ r ξ a b := by
    intro a b hab hb hrab
    have h1 : r (S^[b] ξ) 0 ((a : ℤ) - b) := by
      rw [hcov b 0 ((a : ℤ) - b)]
      simpa using (hr ξ).symm hrab
    have := hb.2.2 h1
    have hab' : (a : ℤ) < b := by exact_mod_cast hab
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact key hlt hj'
  · exact fun h => key hgt hj ((hr ξ).symm h)

/-- **Many classes.**  A set of positive measure of states whose class of `0` is finite with least element `0`
gives, on an event of positive measure, `δ M` pairwise non-equivalent indices `j < M` whose roots grow at most
linearly. -/
theorem classCoalesce_exists_many {μ : Measure X} [IsProbabilityMeasure μ] {S : X → X}
    (hS : MeasurePreserving S μ μ) {r : X → ℤ → ℤ → Prop} (hr : ∀ ξ, Equivalence (r ξ))
    (hcov : ∀ᵐ ξ ∂μ, ∀ (j : ℕ) (m n : ℤ), r (S^[j] ξ) m n ↔ r ξ (m + j) (n + j))
    (hA : MeasurableSet (classCoalesceFin r)) (hpos : 0 < μ (classCoalesceFin r))
    {ρ : X → ℕ → ℕ} (hρ : ∀ C : ℕ, MeasurableSet {ξ | ∃ K : ℕ, ∀ n : ℕ, ρ ξ n ≤ K + C * n})
    (hρae : ∀ᵐ ξ ∂μ, ∃ C K : ℕ, ∀ n : ℕ, ρ ξ n ≤ K + C * n) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℕ, ∃ E : Set X, MeasurableSet E ∧ 0 < μ E ∧
      ∀ ξ ∈ E, ∀ᶠ M : ℕ in atTop, ∃ J : Finset ℕ, δ * (M : ℝ) ≤ (J.card : ℝ) ∧
        (∀ j ∈ J, j < M ∧ ρ ξ j ≤ C * M) ∧ ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → ¬ r ξ j j' := by
  classical
  obtain ⟨δ, hδ, hBm, hBpos⟩ := exists_pos_measure_eventually_visit_density hS hA hpos
  set B : Set X := {χ | ∀ᶠ N : ℕ in atTop,
    δ * N ≤ birkhoffSum S ((classCoalesceFin r).indicator fun _ => (1 : ℝ)) N χ} with hB
  -- a measurable null set outside which the almost sure properties hold
  have hgood : ∀ᵐ ξ ∂μ, (∀ (j : ℕ) (m n : ℤ), r (S^[j] ξ) m n ↔ r ξ (m + j) (n + j)) ∧
      ∃ C K : ℕ, ∀ n : ℕ, ρ ξ n ≤ K + C * n := by
    filter_upwards [hcov, hρae] with ξ h1 h2 using ⟨h1, h2⟩
  set Nul : Set X := toMeasurable μ {ξ | ¬ ((∀ (j : ℕ) (m n : ℤ), r (S^[j] ξ) m n ↔
    r ξ (m + j) (n + j)) ∧ ∃ C K : ℕ, ∀ n : ℕ, ρ ξ n ≤ K + C * n)} with hNul
  have hNul0 : μ Nul = 0 := by
    rw [hNul, measure_toMeasurable]
    exact measure_eq_zero_iff_ae_notMem.2 (by
      filter_upwards [hgood] with ξ h hξ using hξ h)
  have hNulm : MeasurableSet Nul := measurableSet_toMeasurable _ _
  have hNulsub : ∀ ξ, ξ ∉ Nul → (∀ (j : ℕ) (m n : ℤ), r (S^[j] ξ) m n ↔ r ξ (m + j) (n + j)) ∧
      ∃ C K : ℕ, ∀ n : ℕ, ρ ξ n ≤ K + C * n := by
    intro ξ hξ
    by_contra h
    exact hξ (subset_toMeasurable μ _ h)
  -- some `C` makes the event of positive measure
  have hC : ∃ C : ℕ, 0 < μ (B ∩ Nulᶜ ∩ {ξ | ∃ K : ℕ, ∀ n : ℕ, ρ ξ n ≤ K + C * n}) := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ C : ℕ, μ (B ∩ Nulᶜ ∩ {ξ | ∃ K : ℕ, ∀ n : ℕ, ρ ξ n ≤ K + C * n}) = 0 := fun C =>
      le_antisymm (hcon C) bot_le
    have hsub : B ∩ Nulᶜ ⊆ ⋃ C : ℕ, B ∩ Nulᶜ ∩ {ξ | ∃ K : ℕ, ∀ n : ℕ, ρ ξ n ≤ K + C * n} := by
      rintro ξ ⟨hξB, hξN⟩
      obtain ⟨-, C, K, hCK⟩ := hNulsub ξ hξN
      exact mem_iUnion.2 ⟨C, ⟨hξB, hξN⟩, K, hCK⟩
    have h1 : μ (B ∩ Nulᶜ) = 0 := measure_mono_null hsub (measure_iUnion_null hall)
    have h2 : μ B = 0 := by
      refine measure_mono_null (t := (B ∩ Nulᶜ) ∪ Nul) (fun ξ hξ => ?_) (measure_union_null h1 hNul0)
      by_cases hN : ξ ∈ Nul
      · exact Or.inr hN
      · exact Or.inl ⟨hξ, hN⟩
    exact hBpos.ne' h2
  obtain ⟨C, hCpos⟩ := hC
  refine ⟨δ, hδ, C + 1, B ∩ Nulᶜ ∩ {ξ | ∃ K : ℕ, ∀ n : ℕ, ρ ξ n ≤ K + C * n},
    (hBm.inter hNulm.compl).inter (hρ C), hCpos, ?_⟩
  rintro ξ ⟨⟨hξB, hξN⟩, K, hK⟩
  obtain ⟨hcovξ, -⟩ := hNulsub ξ hξN
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hξB
  filter_upwards [eventually_ge_atTop (max N₀ K)] with M hM
  have hM0 : N₀ ≤ M := le_trans (le_max_left _ _) hM
  have hMK : K ≤ M := le_trans (le_max_right _ _) hM
  refine ⟨(Finset.range M).filter fun j => S^[j] ξ ∈ classCoalesceFin r, ?_, ?_, ?_⟩
  · have h1 := hN₀ M hM0
    have hsum : birkhoffSum S ((classCoalesceFin r).indicator fun _ => (1 : ℝ)) M ξ =
        (((Finset.range M).filter fun j => S^[j] ξ ∈ classCoalesceFin r).card : ℝ) := by
      simp only [birkhoffSum, Set.indicator_apply]
      rw [Finset.sum_boole]
    rw [← hsum]
    exact h1
  · intro j hj
    obtain ⟨hjM, -⟩ := Finset.mem_filter.1 hj
    have hjM' : j < M := Finset.mem_range.1 hjM
    refine ⟨hjM', ?_⟩
    calc ρ ξ j ≤ K + C * j := hK j
      _ ≤ M + C * M := Nat.add_le_add hMK (Nat.mul_le_mul_left C hjM'.le)
      _ = (C + 1) * M := by ring
  · intro j hj j' hj' hne
    exact classCoalesce_not_rel_of_mem_fin hr hcovξ (Finset.mem_filter.1 hj).2
      (Finset.mem_filter.1 hj').2 hne

omit [MeasurableSpace X] in
/-- A finite class has a least element `j`, and `τ j` carries the state into `A_fin`. -/
theorem classCoalesce_mem_fin_of_finite {r : X → ℤ → ℤ → Prop} (hr : ∀ ξ, Equivalence (r ξ))
    {τ : ℤ → X → X} {ξ : X} (hcov : ∀ z x y, r (τ z ξ) x y ↔ r ξ (x + z) (y + z)) {m : ℤ}
    (hfin : {n : ℤ | r ξ m n}.Finite) : ∃ j : ℤ, τ j ξ ∈ classCoalesceFin r := by
  obtain ⟨j, hjC, hjmin⟩ := Set.exists_min_image {n : ℤ | r ξ m n} id hfin ⟨m, (hr ξ).refl m⟩
  refine ⟨j, ?_, ?_, ?_⟩
  · have hpre : {n : ℤ | r (τ j ξ) 0 n} ⊆ (fun n : ℤ => n + j) ⁻¹' {n : ℤ | r ξ m n} := by
      intro n hn
      have h1 := (hcov j 0 n).1 hn
      rw [zero_add] at h1
      exact (hr ξ).trans hjC h1
    exact (hfin.preimage (fun a _ b _ h => add_right_cancel h)).subset hpre
  · exact (hr (τ j ξ)).refl 0
  · intro n hn
    have h1 := (hcov j 0 n).1 hn
    rw [zero_add] at h1
    have h2 := hjmin (n + j) ((hr ξ).trans hjC h1)
    simp only [id] at h2
    omega

/-- **Classes are two-sided unbounded**, from `P(A_fin) = 0` and the exclusion of infinite classes bounded on
one side. -/
theorem classCoalesce_ae_unbounded {μ : Measure X} {τ : ℤ → X → X}
    (hτ : ∀ z, MeasurePreserving (τ z) μ μ) {r : X → ℤ → ℤ → Prop} (hr : ∀ ξ, Equivalence (r ξ))
    (hcov : ∀ z x y, ∀ᵐ ξ ∂μ, r (τ z ξ) x y ↔ r ξ (x + z) (y + z))
    (hA0 : μ (classCoalesceFin r) = 0)
    (hhalf : ∀ᵐ ξ ∂μ, ∀ m : ℤ, {n : ℤ | r ξ m n}.Infinite →
      ¬ BddBelow {n : ℤ | r ξ m n} ∧ ¬ BddAbove {n : ℤ | r ξ m n}) :
    ∀ᵐ ξ ∂μ, ∀ m N : ℤ, (∃ n : ℤ, N < n ∧ r ξ m n) ∧ ∃ n : ℤ, n < N ∧ r ξ m n := by
  have hz : ∀ z : ℤ, ∀ᵐ ξ ∂μ, τ z ξ ∉ classCoalesceFin r := fun z =>
    (hτ z).quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.1 hA0)
  have hcov' : ∀ᵐ ξ ∂μ, ∀ z x y : ℤ, r (τ z ξ) x y ↔ r ξ (x + z) (y + z) :=
    ae_all_iff.2 fun z => ae_all_iff.2 fun x => ae_all_iff.2 fun y => hcov z x y
  filter_upwards [ae_all_iff.2 hz, hcov', hhalf] with ξ hzξ hcξ hhξ m N
  have hinf : {n : ℤ | r ξ m n}.Infinite := by
    intro hfin
    obtain ⟨j, hj⟩ := classCoalesce_mem_fin_of_finite hr (fun z x y => hcξ z x y) hfin
    exact hzξ j hj
  obtain ⟨hb, ha⟩ := hhξ m hinf
  obtain ⟨n, hn, hlt⟩ := not_bddAbove_iff.1 ha N
  obtain ⟨n', hn', hlt'⟩ := not_bddBelow_iff.1 hb N
  exact ⟨⟨n, hlt, hn⟩, ⟨n', hlt', hn'⟩⟩

end Generic

/-! ### The classes of the side rays -/

section Instance

variable {P : Measure Config} [IsProbabilityMeasure P] {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
  {G : ContourField} {Ω : Set Config}

theorem classCoalesce_crossIter_natCast (j : ℕ) (ξ : CrossState D) :
    crossIter D (j : ℤ) ξ = (crossStep D)^[j] ξ := by
  simp [crossIter]

/-- The data of the classes `m ∼_σ n` used below: `P_+` is a probability measure, `S` preserves it, the relation
is an equivalence, it is almost surely covariant under the iterates `S^j` (`j : ℕ`) and under all `S^z`
(`z : ℤ`), measurable, and `P_+` is carried by `Σ_cross`. -/
theorem classCoalesce_setup (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool) :
    IsProbabilityMeasure (plusMeasure P D Ω u) ∧
      MeasurePreserving (crossStep D) (plusMeasure P D Ω u) (plusMeasure P D Ω u) ∧
      (∀ z : ℤ, MeasurePreserving (crossIter D z) (plusMeasure P D Ω u) (plusMeasure P D Ω u)) ∧
      (∀ ξ : CrossState D, Equivalence (fun m n : ℤ =>
        Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n))) ∧
      (∀ z x y : ℤ, ∀ᵐ ξ ∂(plusMeasure P D Ω u),
        Coalesce (sideRay D G (crossIter D z ξ) σ x) (sideRay D G (crossIter D z ξ) σ y) ↔
          Coalesce (sideRay D G ξ σ (x + z)) (sideRay D G ξ σ (y + z))) ∧
      (∀ m n : ℤ, MeasurableSet {ξ : CrossState D |
        Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n)}) ∧
      (∀ᵐ ξ ∂(plusMeasure P D Ω u), ξ ∈ plusSet D Ω u ∧ ξ ∈ crossSet D Ω) := by
  obtain ⟨hprob, hτ, hr, hcov, hmeas⟩ := classBounds_hypotheses P hP hab hGa hGb hD hG hΩ hμ hu σ
  refine ⟨hprob, (measurePreserving_crossStep_plus_route P hP hab hGa hGb hD hΩ hμ hu).1, hτ,
    hr, hcov, hmeas, ?_⟩
  have hmeasA := (measurableSet_crossSet_plusSet_route hD hΩ u).2.1
  filter_upwards [ae_cond_mem (μ := crossMeasure P D Ω) hmeasA] with ξ hξ
  exact ⟨hξ, hξ.1⟩

/-- Almost sure covariance of the classes under the iterates `S^j`, `j : ℕ`. -/
theorem classCoalesce_ae_cov_iterate {μ : Measure (CrossState D)} (σ : Bool)
    (hcov : ∀ z x y : ℤ, ∀ᵐ ξ ∂μ,
        Coalesce (sideRay D G (crossIter D z ξ) σ x) (sideRay D G (crossIter D z ξ) σ y) ↔
          Coalesce (sideRay D G ξ σ (x + z)) (sideRay D G ξ σ (y + z))) :
    ∀ᵐ ξ ∂μ, ∀ (j : ℕ) (m n : ℤ),
      Coalesce (sideRay D G ((crossStep D)^[j] ξ) σ m) (sideRay D G ((crossStep D)^[j] ξ) σ n) ↔
        Coalesce (sideRay D G ξ σ (m + j)) (sideRay D G ξ σ (n + j)) := by
  refine ae_all_iff.2 fun j => ae_all_iff.2 fun m => ae_all_iff.2 fun n => ?_
  filter_upwards [hcov (j : ℤ) m n] with ξ hξ
  simpa only [classCoalesce_crossIter_natCast] using hξ

/-! #### Linear growth of the roots -/

theorem classCoalesce_corner_succ_sub (q : Vertex) (i : Fin 4) :
    |(corner q (i + 1)).1 - (corner q i).1| ≤ 1 ∧ |(corner q (i + 1)).2 - (corner q i).2| ≤ 1 := by
  fin_cases i <;> simp [corner]

theorem classCoalesce_root_bound (G : ContourField) {ξ : CrossState D} {v : Plane}
    (hv : HasCrossVelocity D ξ v) (σ : Bool) :
    ∃ C K : ℕ, ∀ n : ℕ,
      (max |(sideRay D G ξ σ n 0).1| |(sideRay D G ξ σ n 0).2|).toNat ≤ K + C * n := by
  obtain ⟨C, hC⟩ : ∃ C : ℕ, ‖v‖ + 1 ≤ C := ⟨⌈‖v‖ + 1⌉₊, Nat.le_ceil _⟩
  have h2 : ∀ᶠ n : ℕ in atTop, ‖(n : ℝ)⁻¹ • toPlane (xMinus D ξ n)‖ < ‖v‖ + 1 :=
    hv.1.norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h2.and (eventually_ge_atTop 1))
  have hxm : ∀ n ≥ n₀, |((xMinus D ξ n).1 : ℝ)| ≤ C * n ∧ |((xMinus D ξ n).2 : ℝ)| ≤ C * n := by
    intro n hn
    obtain ⟨hlt, hn1⟩ := hn₀ n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hnpos), inv_mul_lt_iff₀ hnpos] at hlt
    have h3 : ‖toPlane (xMinus D ξ n)‖ ≤ C * n := by nlinarith
    exact ⟨(AhlbergHoffman.Shape.abs_fst_le_norm_toPlane _).trans h3,
      (AhlbergHoffman.Shape.abs_snd_le_norm_toPlane _).trans h3⟩
  have hmax : ∀ n ≥ n₀, max |(sideRay D G ξ σ n 0).1| |(sideRay D G ξ σ n 0).2| ≤
      ((C * n + 1 : ℕ) : ℤ) := by
    intro n hn
    obtain ⟨h1, h2⟩ := hxm n hn
    have h1' : |(xMinus D ξ n).1| ≤ (C * n : ℤ) := by exact_mod_cast h1
    have h2' : |(xMinus D ξ n).2| ≤ (C * n : ℤ) := by exact_mod_cast h2
    obtain ⟨hc1, hc2⟩ := classCoalesce_corner_succ_sub (crossAt D ξ n).q (crossAt D ξ n).i
    have hx1 : |(xPlus D ξ n).1| ≤ |(xMinus D ξ n).1| + 1 := by
      have := abs_sub_abs_le_abs_sub (xPlus D ξ n).1 (xMinus D ξ n).1
      unfold xPlus xMinus at *
      linarith
    have hx2 : |(xPlus D ξ n).2| ≤ |(xMinus D ξ n).2| + 1 := by
      have := abs_sub_abs_le_abs_sub (xPlus D ξ n).2 (xMinus D ξ n).2
      unfold xPlus xMinus at *
      linarith
    cases σ
    · have e : sideRay D G ξ false n 0 = xMinus D ξ n := rfl
      rw [e]
      push_cast
      exact max_le (by linarith) (by linarith)
    · have e : sideRay D G ξ true n 0 = xPlus D ξ n := rfl
      rw [e]
      push_cast
      exact max_le (by linarith) (by linarith)
  refine ⟨C, (Finset.range n₀).sup (fun n => (max |(sideRay D G ξ σ n 0).1|
    |(sideRay D G ξ σ n 0).2|).toNat) + 1, fun n => ?_⟩
  by_cases hn : n₀ ≤ n
  · have := Int.toNat_le.2 (hmax n hn)
    omega
  · have := Finset.le_sup (f := fun n : ℕ => (max |(sideRay D G ξ σ n 0).1|
      |(sideRay D G ξ σ n 0).2|).toNat) (Finset.mem_range.2 (not_le.1 hn))
    omega

theorem classCoalesce_measurableSet_bound {Ga Gb : Config → Vertex → Ray} (hD : IsVarParam P Ga Gb D)
    (hG : IsContourGraph P Ga Gb D G) (σ : Bool) (C : ℕ) :
    MeasurableSet {ξ : CrossState D | ∃ K : ℕ, ∀ n : ℕ,
      (max |(sideRay D G ξ σ n 0).1| |(sideRay D G ξ σ n 0).2|).toNat ≤ K + C * n} := by
  have hset : {ξ : CrossState D | ∃ K : ℕ, ∀ n : ℕ,
      (max |(sideRay D G ξ σ n 0).1| |(sideRay D G ξ σ n 0).2|).toNat ≤ K + C * n} =
      ⋃ K : ℕ, ⋂ n : ℕ, (fun ξ : CrossState D => sideRay D G ξ σ n 0) ⁻¹'
        {x : ℤ × ℤ | (max |x.1| |x.2|).toNat ≤ K + C * n} := by
    ext ξ
    simp
  rw [hset]
  exact MeasurableSet.iUnion fun K => MeasurableSet.iInter fun n =>
    ((measurable_sideRay_route hD hG σ).2.1 n 0) MeasurableSet.of_discrete

/-- **Many finite classes:** if the class of `0` is finite with least element `0` on a set of positive
`P_+`-measure, then on an event of positive measure there are `δ M` pairwise non-coalescing rays `g_j^σ`,
`j < M`, with roots in the box `K_{C M}` (`finite-class-density`). -/
theorem exists_many_finite_classes_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool)
    (hpos : 0 < plusMeasure P D Ω u {ξ : CrossState D |
      {n : ℤ | Coalesce (sideRay D G ξ σ 0) (sideRay D G ξ σ n)}.Finite ∧
        IsLeast {n : ℤ | Coalesce (sideRay D G ξ σ 0) (sideRay D G ξ σ n)} 0}) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℕ, ∃ E : Set (CrossState D), MeasurableSet E ∧
      0 < plusMeasure P D Ω u E ∧ ∀ ξ ∈ E, ∀ᶠ M : ℕ in atTop, ∃ J : Finset ℤ,
        δ * (M : ℝ) ≤ (J.card : ℝ) ∧
          (∀ j ∈ J, 0 ≤ j ∧ j < (M : ℤ) ∧
            max |(sideRay D G ξ σ j 0).1| |(sideRay D G ξ σ j 0).2| ≤ ((C * M : ℕ) : ℤ)) ∧
          ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → ¬ Coalesce (sideRay D G ξ σ j) (sideRay D G ξ σ j') := by
  obtain ⟨hprob, hS, -, hr, hcov, hmeas, hae⟩ :=
    classCoalesce_setup P hP hab hGa hGb hD hG hΩ hμ hu σ
  have hmA := classCoalesceFin_measurableSet
    (r := fun (ξ : CrossState D) (m n : ℤ) => Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n)) hr hmeas
  obtain ⟨δ, hδ, C, E, hE, hEpos, hEprop⟩ := classCoalesce_exists_many
    (μ := plusMeasure P D Ω u) hS
    (r := fun (ξ : CrossState D) (m n : ℤ) => Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n)) hr
    (classCoalesce_ae_cov_iterate σ hcov) hmA hpos
    (ρ := fun (ξ : CrossState D) (n : ℕ) =>
      (max |(sideRay D G ξ σ n 0).1| |(sideRay D G ξ σ n 0).2|).toNat)
    (classCoalesce_measurableSet_bound hD hG σ)
    (by
      filter_upwards [hae] with ξ hξ
      obtain ⟨v, hv, -⟩ := hξ.1.2
      exact classCoalesce_root_bound G hv σ)
  refine ⟨δ, hδ, C, E, hE, hEpos, fun ξ hξ => ?_⟩
  filter_upwards [hEprop ξ hξ] with M hM
  obtain ⟨J, hJcard, hJroot, hJdisj⟩ := hM
  refine ⟨J.map ⟨Nat.cast, Nat.cast_injective⟩, ?_, ?_, ?_⟩
  · rw [Finset.card_map]
    exact hJcard
  · intro j hj
    obtain ⟨j', hj', rfl⟩ := Finset.mem_map.1 hj
    obtain ⟨h1, h2⟩ := hJroot j' hj'
    show 0 ≤ (j' : ℤ) ∧ (j' : ℤ) < (M : ℤ) ∧
      max |(sideRay D G ξ σ (j' : ℤ) 0).1| |(sideRay D G ξ σ (j' : ℤ) 0).2| ≤ ((C * M : ℕ) : ℤ)
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast h1, Int.toNat_le.1 h2⟩
  · intro j hj j' hj' hne
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hj
    obtain ⟨k', hk', rfl⟩ := Finset.mem_map.1 hj'
    exact hJdisj k hk k' hk' (fun h => hne (by simp [h]))

/-- **The packing contradiction:** `P_+(A_fin) = 0` for both signs `σ`. -/
theorem plusMeasure_finite_class_eq_zero_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) (σ : Bool) :
    plusMeasure P D Ω u {ξ : CrossState D |
      {n : ℤ | Coalesce (sideRay D G ξ σ 0) (sideRay D G ξ σ n)}.Finite ∧
        IsLeast {n : ℤ | Coalesce (sideRay D G ξ σ 0) (sideRay D G ξ σ n)} 0} = 0 := by
  by_contra hne
  obtain ⟨δ, hδ, C, E, hE, hEpos, hEprop⟩ := exists_many_finite_classes_route P hP hab hGa hGb hD hG hΩ
    hμ hu σ (pos_iff_ne_zero.2 hne)
  obtain ⟨-, -, -, -, -, -, hae⟩ := classCoalesce_setup P hP hab hGa hGb hD hG hΩ hμ hu σ
  have hac := map_env_plusMeasure_ac_of_varParam (Ω := Ω) (u := u) P hD
  have henv : Measurable (fun ξ : CrossState D => ξ.ω) := measurable_crossingEnvironment
  set ε : ℝ := δ / ((C : ℝ) + 1) with hεdef
  have hε : 0 < ε := by positivity
  have hpack := rayPacking_div_tendsto_zero_in_probability P hP ε hε
  have hlim : Tendsto (fun M : ℕ => P {ω | ε ≤ (PartC.rayPacking ω ((C + 1) * M) : ℝ) /
      (((C + 1) * M : ℕ) : ℝ)}) atTop (𝓝 0) :=
    hpack.comp (tendsto_atTop_atTop.2 fun b => ⟨b, fun M hM =>
      le_trans hM (Nat.le_mul_of_pos_left M (Nat.succ_pos C))⟩)
  set W : Set Config := ⋃ M₀ : ℕ, ⋂ M : ℕ, ⋂ (_ : M₀ ≤ M),
    {ω | ε ≤ (PartC.rayPacking ω ((C + 1) * M) : ℝ) / (((C + 1) * M : ℕ) : ℝ)} with hW
  have hWnull : P W = 0 := by
    refine measure_iUnion_null fun M₀ => ?_
    refine le_antisymm ?_ zero_le
    refine ge_of_tendsto hlim ?_
    exact Filter.eventually_atTop.2 ⟨M₀, fun M hM => measure_mono (iInter₂_subset M hM)⟩
  have hnull : plusMeasure P D Ω u ((fun ξ : CrossState D => ξ.ω) ⁻¹' W) = 0 :=
    le_antisymm ((Measure.le_map_apply henv.aemeasurable W).trans (hac hWnull).le) zero_le
  have hsub : E ⊆ ((fun ξ : CrossState D => ξ.ω) ⁻¹' W) ∪ {ξ | ¬ (ξ ∈ plusSet D Ω u ∧ ξ ∈ crossSet D Ω)} := by
    intro ξ hξ
    by_cases hξc : ξ ∈ plusSet D Ω u ∧ ξ ∈ crossSet D Ω
    · left
      obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 ((hEprop ξ hξ).and (eventually_ge_atTop 1))
      simp only [hW, Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter, mem_ofPred_eq]
      refine ⟨M₀, fun M hM => ?_⟩
      obtain ⟨⟨J, hJcard, hJroot, hJdisj⟩, hM1⟩ := hM₀ M hM
      have hpack' : J.card ≤ PartC.rayPacking ξ.ω ((C + 1) * M) := by
        refine card_le_rayPacking_of_noncoalescing_route hΩ hξc.2 σ ((C + 1) * M) J (fun j hj => ?_) hJdisj
        have h1 := (hJroot j hj).2.2
        refine h1.trans ?_
        exact_mod_cast Nat.mul_le_mul_right M (Nat.le_succ C)
      have hMpos : (0 : ℝ) < (((C + 1) * M : ℕ) : ℝ) := by positivity
      rw [le_div_iff₀ hMpos]
      have h2 : (J.card : ℝ) ≤ (PartC.rayPacking ξ.ω ((C + 1) * M) : ℝ) := by exact_mod_cast hpack'
      have h3 : ε * (((C + 1) * M : ℕ) : ℝ) = δ * M := by
        rw [hεdef]
        push_cast
        field_simp
      linarith
    · right
      exact hξc
  have hbad : plusMeasure P D Ω u {ξ | ¬ (ξ ∈ plusSet D Ω u ∧ ξ ∈ crossSet D Ω)} = 0 := ae_iff.1 hae
  exact hEpos.ne' (measure_mono_null hsub (measure_union_null hnull hbad))

/-- **Classes are two-sided unbounded:** `P_+`-almost surely
every `∼_σ`-class is two-sided unbounded in `ℤ`. -/
theorem ae_class_unbounded_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u), ∀ (σ : Bool) (m N : ℤ),
      (∃ n : ℤ, N < n ∧ Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n)) ∧
        ∃ n : ℤ, n < N ∧ Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n) := by
  refine ae_all_iff.2 fun σ => ?_
  obtain ⟨-, -, hτ, hr, hcov, -, -⟩ := classCoalesce_setup P hP hab hGa hGb hD hG hΩ hμ hu σ
  exact classCoalesce_ae_unbounded (r := fun (ξ : CrossState D) (m n : ℤ) =>
      Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n)) hτ hr hcov
    (plusMeasure_finite_class_eq_zero_route P hP hab hGa hGb hD hG hΩ hμ hu σ)
    (ae_class_not_halfBounded_route P hP hab hGa hGb hD hG hΩ hμ hu σ)

/-! #### All side rays coalesce -/

/-- Two rays of the same side that meet coalesce: they are trajectories of the single arrow field of the side. -/
theorem classCoalesce_of_meet (G : ContourField) (ξ : CrossState D) (σ : Bool) {j j' : ℤ} {i k : ℕ}
    (h : sideRay D G ξ σ j i = sideRay D G ξ σ j' k) :
    Coalesce (sideRay D G ξ σ j) (sideRay D G ξ σ j') := by
  have rep : ∀ j : ℤ, sideRay D G ξ σ j = fun k => (fun y => y + unitStep (G ξ.ω (sideTime D ξ σ) y))^[k]
      (if σ then xPlus D ξ j else xMinus D ξ j) := by
    intro j
    cases σ <;> rfl
  have hmeet := coalesce_iterate_iff.2 ⟨sideRay D G ξ σ j i, ⟨i, (congrFun (rep j) i).symm⟩,
    ⟨k, (congrFun (rep j') k).symm.trans h.symm⟩⟩
  rw [rep j, rep j']
  exact hmeet

/-- If the classes are convex (trapping property) and two-sided unbounded, all rays of a side coalesce. -/
theorem classCoalesce_all_of_trap (G : ContourField) (ξ : CrossState D) (σ : Bool)
    (htrap : ∀ {m₁ n m₂ : ℤ}, m₁ < n → n < m₂ → ∀ {i j : ℕ},
      sideRay D G ξ σ m₁ i = sideRay D G ξ σ m₂ j →
      (∀ i' < i, ∀ j' : ℕ, sideRay D G ξ σ m₁ i' ≠ sideRay D G ξ σ m₂ j') →
        sideRay D G ξ σ m₁ i ∈ Set.range (sideRay D G ξ σ n))
    (hunb : ∀ m N : ℤ, (∃ n : ℤ, N < n ∧ Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n)) ∧
      ∃ n : ℤ, n < N ∧ Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n)) :
    ∀ m n : ℤ, Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n) := by
  classical
  refine rel_eq_univ_of_convex_unbounded
    (r := fun m n : ℤ => Coalesce (sideRay D G ξ σ m) (sideRay D G ξ σ n))
    (coalesce_equivalence.comap (fun m : ℤ => sideRay D G ξ σ m)) ?_ ?_ ?_
  · intro m₁ n m₂ h₁ h₂ hco
    obtain ⟨i, j, hij⟩ := hco
    have hex : ∃ i : ℕ, ∃ j : ℕ, sideRay D G ξ σ m₁ i = sideRay D G ξ σ m₂ j :=
      ⟨i, j, by simpa using hij 0⟩
    obtain ⟨j₀, hj₀⟩ := Nat.find_spec hex
    have hfirst : ∀ i' < Nat.find hex, ∀ j' : ℕ, sideRay D G ξ σ m₁ i' ≠ sideRay D G ξ σ m₂ j' :=
      fun i' hi' j' h => Nat.find_min hex hi' ⟨j', h⟩
    obtain ⟨k, hk⟩ := htrap h₁ h₂ hj₀ hfirst
    exact classCoalesce_of_meet G ξ σ hk.symm
  · exact not_bddBelow_iff.2 fun N => by
      obtain ⟨n, hn, hr⟩ := (hunb 0 N).2
      exact ⟨n, hr, hn⟩
  · exact not_bddAbove_iff.2 fun N => by
      obtain ⟨n, hn, hr⟩ := (hunb 0 N).1
      exact ⟨n, hr, hn⟩

/-- **All side rays coalesce**, in the form with the trapping property
(the statement of `mem_range_sideRay_of_firstCommon_route`) as an explicit hypothesis: `P_+`-almost surely all left rays coalesce into
one end and all right rays coalesce into one end. -/
theorem ae_coalesce_sideRays_route_of_trap (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u)
    (htrap : ∀ {ξ : CrossState D}, ξ ∈ crossSet D Ω → ∀ (σ : Bool) {m₁ n m₂ : ℤ}, m₁ < n → n < m₂ →
      ∀ {i j : ℕ}, sideRay D G ξ σ m₁ i = sideRay D G ξ σ m₂ j →
        (∀ i' < i, ∀ j' : ℕ, sideRay D G ξ σ m₁ i' ≠ sideRay D G ξ σ m₂ j') →
          sideRay D G ξ σ m₁ i ∈ Set.range (sideRay D G ξ σ n)) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u),
      (∀ m n : ℤ, Coalesce (leftRay D G ξ m) (leftRay D G ξ n)) ∧
        ∀ m n : ℤ, Coalesce (rightRay D G ξ m) (rightRay D G ξ n) := by
  obtain ⟨-, -, -, -, -, -, hae⟩ := classCoalesce_setup P hP hab hGa hGb hD hG hΩ hμ hu false
  filter_upwards [ae_class_unbounded_route P hP hab hGa hGb hD hG hΩ hμ hu, hae] with ξ hξ hc
  exact ⟨classCoalesce_all_of_trap G ξ false (fun h₁ h₂ _ _ hij hfirst => htrap hc.2 false h₁ h₂ hij hfirst)
      (fun m N => hξ false m N),
    classCoalesce_all_of_trap G ξ true (fun h₁ h₂ _ _ hij hfirst => htrap hc.2 true h₁ h₂ hij hfirst)
      (fun m N => hξ true m N)⟩

/-- **All side rays coalesce**: `P_+`-almost surely all left rays coalesce into one end and all right rays
coalesce into one end. The trapping property is `mem_range_sideRay_of_firstCommon_route`. -/
theorem ae_coalesce_sideRays_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Gm Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    (hG : IsContourGraph P Ga Gb D G) {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {u : Plane} (hu : IsGapDirection μ a b u) :
    ∀ᵐ ξ ∂(plusMeasure P D Ω u),
      (∀ m n : ℤ, Coalesce (leftRay D G ξ m) (leftRay D G ξ n)) ∧
        ∀ m n : ℤ, Coalesce (rightRay D G ξ m) (rightRay D G ξ n) :=
  ae_coalesce_sideRays_route_of_trap P hP hab hGa hGb hD hG hΩ hμ hu
    (fun {_ξ} hξ σ {_m₁ _n _m₂} h₁ h₂ {_i _j} hij hfirst =>
      mem_range_sideRay_of_firstCommon_route hΩ hξ σ h₁ h₂ hij hfirst)

end Instance

end AhlbergHoffman.A2.PartE
