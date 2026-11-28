/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.RayMeasurability
public import AhlbergHoffman.A2.PartD.Route.InvariantEvents
public import AhlbergHoffman.A2.PartD.Route.CaseThreeSetup
public import AhlbergHoffman.A2.PartD.Infra.BinaryTree
public import AhlbergHoffman.A2.PartA.Obligations.Cardinality
public import AhlbergHoffman.A2.PartA.TheoremC.SublevelAuxShift
public import AhlbergHoffman.A2.Surface.Main.CardRaysUncountable
public import AhlbergHoffman.Infra.Analytic.NullMeasurable

/-!
# The event "continuum many rays at the origin"

The event is null-measurable (a projection of a Borel set of pairs of a configuration and a binary
tree of ray prefixes), it transfers along lattice shifts, it obeys a zero-one law under a transfer
hypothesis, and in the second dichotomy the rays are infinite when the gaps are not empty.
-/

@[expose] public section

open MeasureTheory Filter Set TopologicalSpace

namespace AhlbergHoffman.A2.PartD

open AhlbergHoffman AhlbergHoffman.A2

/-- The space of trees of prefixes: lengths and node labels. -/
private abbrev ContTree : Type := (List Bool → ℕ) × (List Bool × ℕ → ℤ × ℤ)

private instance : BorelSpace ContTree := Prod.borelSpace

private theorem contTree_measurable_len (σ : List Bool) :
    Measurable fun q : ContTree => q.1 σ :=
  (measurable_pi_apply σ).comp measurable_fst

private theorem contTree_measurable_lab (σ : List Bool) (i : ℕ) :
    Measurable fun q : ContTree => q.2 (σ, i) :=
  (measurable_pi_apply (σ, i)).comp measurable_snd

/-- The tree conditions (no configuration involved). -/
private def ContTreeGood (q : ContTree) : Prop :=
  (∀ σ (b : Bool), q.1 σ < q.1 (σ ++ [b])) ∧
  (∀ σ (b : Bool), ∀ i < q.1 σ, q.2 (σ ++ [b], i) = q.2 (σ, i)) ∧
  (∀ σ, ∃ i < min (q.1 (σ ++ [false])) (q.1 (σ ++ [true])),
    q.2 (σ ++ [false], i) ≠ q.2 (σ ++ [true], i))

private theorem measurableSet_contTreeGood : MeasurableSet {q : ContTree | ContTreeGood q} := by
  have h1 : MeasurableSet {q : ContTree | ∀ σ (b : Bool), q.1 σ < q.1 (σ ++ [b])} := by
    have : {q : ContTree | ∀ σ (b : Bool), q.1 σ < q.1 (σ ++ [b])} =
        ⋂ σ : List Bool, ⋂ b : Bool, {q : ContTree | q.1 σ < q.1 (σ ++ [b])} := by
      ext q; simp
    rw [this]
    exact MeasurableSet.iInter fun σ => MeasurableSet.iInter fun b =>
      measurableSet_lt (contTree_measurable_len σ) (contTree_measurable_len _)
  have h2 : MeasurableSet {q : ContTree | ∀ σ (b : Bool), ∀ i < q.1 σ,
      q.2 (σ ++ [b], i) = q.2 (σ, i)} := by
    have : {q : ContTree | ∀ σ (b : Bool), ∀ i < q.1 σ, q.2 (σ ++ [b], i) = q.2 (σ, i)} =
        ⋂ σ : List Bool, ⋂ b : Bool, ⋂ i : ℕ, ({q : ContTree | q.1 σ ≤ i} ∪
          {q : ContTree | q.2 (σ ++ [b], i) = q.2 (σ, i)}) := by
      ext q
      simp only [mem_ofPred_eq, mem_iInter, mem_union]
      refine forall_congr' fun σ => forall_congr' fun b => forall_congr' fun i => ?_
      constructor
      · intro h; by_cases hi : i < q.1 σ
        · exact Or.inr (h hi)
        · exact Or.inl (not_lt.1 hi)
      · rintro (h | h) hi
        · omega
        · exact h
    rw [this]
    exact MeasurableSet.iInter fun σ => MeasurableSet.iInter fun b => MeasurableSet.iInter fun i =>
      (measurableSet_le (contTree_measurable_len σ) measurable_const).union
        (measurableSet_eq_fun (contTree_measurable_lab _ _) (contTree_measurable_lab _ _))
  have h3 : MeasurableSet {q : ContTree | ∀ σ, ∃ i < min (q.1 (σ ++ [false])) (q.1 (σ ++ [true])),
      q.2 (σ ++ [false], i) ≠ q.2 (σ ++ [true], i)} := by
    have : {q : ContTree | ∀ σ, ∃ i < min (q.1 (σ ++ [false])) (q.1 (σ ++ [true])),
        q.2 (σ ++ [false], i) ≠ q.2 (σ ++ [true], i)} =
        ⋂ σ : List Bool, ⋃ i : ℕ, ({q : ContTree | i < q.1 (σ ++ [false])} ∩
          {q : ContTree | i < q.1 (σ ++ [true])} ∩
          {q : ContTree | q.2 (σ ++ [false], i) ≠ q.2 (σ ++ [true], i)}) := by
      ext q
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, mem_inter_iff, lt_min_iff]
    rw [this]
    refine MeasurableSet.iInter fun σ => MeasurableSet.iUnion fun i => ?_
    refine ((measurableSet_lt measurable_const (contTree_measurable_len _)).inter
      (measurableSet_lt measurable_const (contTree_measurable_len _))).inter ?_
    exact (measurableSet_eq_fun (contTree_measurable_lab _ _) (contTree_measurable_lab _ _)).compl
  exact h1.inter (h2.inter h3)

/-- The cylinder of trees whose node `σ` has length `n` and prefix described by `L`. -/
private def ContCyl (σ : List Bool) (n : ℕ) (L : List (ℤ × ℤ)) : Set ContTree :=
  {q | q.1 σ = n ∧ L.length = n - 1 ∧ (n ≠ 0 → q.2 (σ, 0) = 0) ∧
    ∀ i (hi : i < L.length), q.2 (σ, i + 1) = L[i]}

private theorem measurableSet_contCyl (σ : List Bool) (n : ℕ) (L : List (ℤ × ℤ)) :
    MeasurableSet (ContCyl σ n L) := by
  have e : ContCyl σ n L = {q : ContTree | q.1 σ = n} ∩
      ({q : ContTree | L.length = n - 1} ∩ ({q : ContTree | n ≠ 0 → q.2 (σ, 0) = 0} ∩
        ⋂ i : ℕ, ⋂ hi : i < L.length, {q : ContTree | q.2 (σ, i + 1) = L[i]})) := by
    ext q; simp [ContCyl]
  rw [e]
  refine (measurableSet_eq_fun (contTree_measurable_len σ) measurable_const).inter
    (MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.inter ?_ ?_))
  · by_cases h : n = 0
    · simp [h]
    · simp only [ne_eq, h, not_false_eq_true, forall_const]
      exact measurableSet_eq_fun (contTree_measurable_lab _ _) measurable_const
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
      measurableSet_eq_fun (contTree_measurable_lab _ _) measurable_const

private theorem exists_ray_prefix_iff_cyl (ω : Config) (q : ContTree) (σ : List Bool) :
    (∃ g ∈ rays ω 0, ∀ i < q.1 σ, g i = q.2 (σ, i)) ↔
      ∃ n : ℕ, ∃ L : List (ℤ × ℤ), q ∈ ContCyl σ n L ∧
        ω ∈ {ω : Config | ∃ g ∈ rays ω 0, ∀ i (hi : i < L.length), g (i + 1) = L[i]} := by
  constructor
  · rintro ⟨g, hg, h⟩
    refine ⟨q.1 σ, (List.range (q.1 σ - 1)).map fun i => g (i + 1), ⟨rfl, by simp, ?_, ?_⟩,
      ⟨g, hg, ?_⟩⟩
    · intro hn
      rw [← h 0 (Nat.pos_of_ne_zero hn), hg.1]
    · intro i hi
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range]
      exact (h (i + 1) (by omega)).symm
    · intro i hi
      simp
  · rintro ⟨n, L, ⟨hn, hL, h0, hi⟩, g, hg, hgL⟩
    refine ⟨g, hg, fun i hlt => ?_⟩
    rw [hn] at hlt
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hg.1]; exact (h0 (by omega)).symm
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hj : j < L.length := by omega
      rw [hgL j hj, hi j hj]

private def ContEvent : Set (Config × ContTree) :=
  {p | ContTreeGood p.2} ∩ ⋂ σ : List Bool, {p | ∃ g ∈ rays p.1 0, ∀ i < p.2.1 σ, g i = p.2.2 (σ, i)}

private theorem measurableSet_contEvent : MeasurableSet ContEvent := by
  refine (measurableSet_contTreeGood.preimage measurable_snd |>.inter ?_)
  refine MeasurableSet.iInter fun σ => ?_
  have e : {p : Config × ContTree | ∃ g ∈ rays p.1 0, ∀ i < p.2.1 σ, g i = p.2.2 (σ, i)} =
      ⋃ n : ℕ, ⋃ L : List (ℤ × ℤ), (Prod.snd ⁻¹' ContCyl σ n L) ∩
        (Prod.fst ⁻¹' {ω : Config | ∃ g ∈ rays ω 0, ∀ i (hi : i < L.length), g (i + 1) = L[i]}) := by
    ext p
    have := exists_ray_prefix_iff_cyl p.1 p.2 σ
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    exact this
  rw [e]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun L =>
    ((measurableSet_contCyl σ n L).preimage measurable_snd).inter
      ((measurableSet_setOf_exists_ray_prefix 0 L).preimage measurable_fst)

private theorem contEvent_image_eq :
    Prod.fst '' ContEvent = {ω : Config | Cardinal.mk (rays ω 0) = Cardinal.continuum} := by
  ext ω
  constructor
  · rintro ⟨⟨ω', q⟩, ⟨hgood, hrays⟩, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hgood
    have hrays' := mem_iInter.1 hrays
    refine le_antisymm (AhlbergHoffman.A2.PartA.card_rays_le_continuum _ _) ?_
    refine continuum_le_card_of_binary_tree (α := ℤ × ℤ)
      (AhlbergHoffman.A2.PartA.isCompact_rays ω' 0).isClosed (fun σ => q.1 σ)
      (fun σ i => q.2 (σ, i)) (fun σ => hrays' σ) h1 h2 h3
  · intro h
    have hnc : ¬ (rays ω 0).Countable := by
      intro hc
      have := hc.to_subtype
      have h1 : Cardinal.mk (rays ω 0) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
      rw [h] at h1
      exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)
    obtain ⟨len, T, h1, h2, h3, h4⟩ := exists_binary_tree_of_not_countable (α := ℤ × ℤ)
      (AhlbergHoffman.A2.PartA.isCompact_rays ω 0).isClosed hnc
    refine ⟨(ω, (len, fun p => T p.1 p.2)), ⟨⟨h2, h3, h4⟩, ?_⟩, rfl⟩
    exact mem_iInter.2 fun σ => h1 σ

theorem nullMeasurableSet_card_rays_eq_continuum_proof (μ : Measure Config) [IsFiniteMeasure μ] :
    NullMeasurableSet {ω | Cardinal.mk (rays ω 0) = Cardinal.continuum} μ := by
  rw [← contEvent_image_eq]
  exact nullMeasurableSet_image_fst measurableSet_contEvent μ

theorem card_rays_latticeShift (z x : ℤ × ℤ) (ω : Config) :
    Cardinal.mk (rays (latticeShift z ω) x) = Cardinal.mk (rays ω (x + z)) := by
  refine Cardinal.mk_congr
    { toFun := fun g => ⟨fun k => g.1 k + z,
        AhlbergHoffman.A2.PartA.theoremC_mem_rays_latticeShift_iff.1 g.2⟩
      invFun := fun h => ⟨fun k => h.1 k - z, ?_⟩
      left_inv := fun g => Subtype.ext (funext fun k => by simp)
      right_inv := fun h => Subtype.ext (funext fun k => by simp) }
  rw [AhlbergHoffman.A2.PartA.theoremC_mem_rays_latticeShift_iff]
  simp

theorem ae_card_rays_eq_continuum_or_ae_ne_of_transfer (P : Measure Config)
    [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (htr : ∀ᵐ ω ∂P, ∀ u v : ℤ × ℤ, Cardinal.mk (rays ω v) = Cardinal.continuum →
      Cardinal.mk (rays ω u) = Cardinal.continuum) :
    (∀ᵐ ω ∂P, Cardinal.mk (rays ω 0) = Cardinal.continuum) ∨
      ∀ᵐ ω ∂P, Cardinal.mk (rays ω 0) ≠ Cardinal.continuum := by
  have hA := nullMeasurableSet_card_rays_eq_continuum_proof P
  have hinv : ∀ z : ℤ × ℤ, latticeShift z ⁻¹'
      {ω | Cardinal.mk (rays ω 0) = Cardinal.continuum} =ᵐ[P]
      {ω | Cardinal.mk (rays ω 0) = Cardinal.continuum} := by
    intro z
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [htr] with ω hω
    simp only [mem_preimage, mem_ofPred_eq, card_rays_latticeShift, zero_add]
    exact ⟨fun h => hω 0 z h, fun h => hω z 0 h⟩
  rcases measure_eq_zero_or_one_of_nullMeasurableSet hP.ergodic hA hinv with h | h
  · right
    exact (measure_eq_zero_iff_ae_notMem.1 h)
  · left
    rw [ae_iff]
    have := (prob_compl_eq_zero_iff₀ hA).2 h
    exact this

theorem ae_gaps_empty_or_aleph0_le_card_rays_proof (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (G : (Plane →L[ℝ] ℝ) → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hG : ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
      IsCanonicalFamily P (G a) a ∧ IsCanonicalFamily P (G b) b) :
    (∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
        ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x)) ∨
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, Cardinal.aleph0 ≤ Cardinal.mk (rays ω x) := by
  by_cases hD : (slopeSet P).Countable
  · by_cases h : ∀ᵐ ω ∂P, ∀ a b : Plane →L[ℝ] ℝ, IsGap (slopeSet P) a b →
        ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (G a ω x) g (G b ω x)
    · exact Or.inl h
    · right
      filter_upwards [ae_rays_infinite_of_not_ae_gaps_empty P hP hD G hG h] with ω hω x
      have := (Set.infinite_coe_iff.2 (hω x))
      exact Cardinal.infinite_iff.1 this
  · right
    filter_upwards [AhlbergHoffman.A2.card_rays_of_not_countable P hP hD] with ω hω x
    rw [hω x]
    exact Cardinal.aleph0_le_continuum

end AhlbergHoffman.A2.PartD
