/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.FixedSlope.RaysAuxMetric
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily

/-! # Countable measurable choices for restricted finite paths -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartA

local notation "Z2" => (ℤ × ℤ)

/-- A measurable relation with countable nonempty range admits a measurable choice wherever
its sections are nonempty. -/
theorem fixed_exists_measurable_countable_choice
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable β]
    [Nonempty β] (E : α → β → Prop)
    (hE : ∀ b, MeasurableSet {x | E x b}) :
    ∃ f : α → β, Measurable f ∧ ∀ x, (∃ b, E x b) → E x (f x) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat β
  let Q : α → ℕ → Prop := fun x k => E x (e k) ∨ ¬ ∃ b, E x b
  have hQ : ∀ x, ∃ k, Q x k := by
    intro x
    by_cases h : ∃ b, E x b
    · obtain ⟨b, hb⟩ := h
      obtain ⟨k, rfl⟩ := he b
      exact ⟨k, Or.inl hb⟩
    · exact ⟨0, Or.inr h⟩
  have hm : ∀ k, MeasurableSet {x | Q x k} := by
    intro k
    have hex : MeasurableSet {x | ∃ b, E x b} := by
      simp only [Set.ofPred_exists]
      exact MeasurableSet.iUnion hE
    exact (hE (e k)).union hex.compl
  refine ⟨fun x => e (Nat.find (hQ x)),
    (measurable_of_countable e).comp (measurable_find hQ hm), ?_⟩
  intro x hx
  exact (Nat.find_spec (hQ x)).resolve_right (not_not.mpr hx)

theorem measurableSet_fixedMinimizes {H : Set Z2} {x y : H}
    (hT : Measurable (fun ω => fixedRestrictedTime ω H x y))
    (q : grid.Walk (x : Z2) (y : Z2)) :
    MeasurableSet {ω | fixedMinimizes ω H q} := by
  have hm := measurableSet_eq_fun
    (Shape.measurable_walkCost q).coe_nnreal_ennreal hT
  exact (MeasurableSet.const (∀ z ∈ q.support, z ∈ H)).inter hm

/-- Measurably choose a vertex of a minimizing walk, with an arbitrary value if no minimizer
exists. The selected vertex agrees with every minimizer when the minimizer is unique. -/
theorem fixed_exists_measurable_minimizer_vertices {H : Set Z2} [Nonempty H]
    (hT : ∀ x y : H, Measurable (fun ω => fixedRestrictedTime ω H x y)) :
    ∃ V : Config → H → H → ℕ → H,
      (∀ x y k, Measurable (fun ω => V ω x y k)) ∧
      ∀ (ω : Config) (x y : H),
        (∃! q : grid.Walk (x : Z2) (y : Z2), fixedMinimizes ω H q) →
        ∀ q : grid.Walk (x : Z2) (y : Z2), fixedMinimizes ω H q →
          ∀ k, (V ω x y k : Z2) = q.getVert k := by
  classical
  have hc (x y : H) (k : ℕ) := fixed_exists_measurable_countable_choice
    (fun (ω : Config) (z : H) => ∃ q : grid.Walk (x : Z2) (y : Z2),
      fixedMinimizes ω H q ∧ q.getVert k = (z : Z2))
    (fun z => by
      simp only [Set.ofPred_exists, Set.ofPred_and]
      exact MeasurableSet.iUnion fun q =>
      (measurableSet_fixedMinimizes (hT x y) q).inter
        (MeasurableSet.const (q.getVert k = (z : Z2))))
  choose V hVm hV using hc
  refine ⟨fun ω x y k => V x y k ω, hVm, ?_⟩
  intro ω x y huniq q hq k
  have hz := hV x y k ω ⟨⟨q.getVert k, hq.1 _ (q.getVert_mem_support k)⟩, q, hq, rfl⟩
  obtain ⟨q', hq', hz⟩ := hz
  have he := huniq.unique hq' hq
  exact hz.symm.trans (congrArg (fun r => r.getVert k) he)

theorem fixed_exists_measurable_boundary_target
    (P : Measure Config) {G : Config → Z2 → ℕ → Z2} (hG : IsCoalescingFamily P G)
    (n a : Z2) (p : ℤ → fixedHalfPlane n a)
    (hgood : ∀ᵐ ω ∂P, ∃ i : ℤ, fixedGood (G ω) p i) :
    ∃ g : Config → ℕ → fixedHalfPlane n a, Measurable g ∧
      ∀ᵐ ω ∂P, ∃ i : ℤ, fixedGood (G ω) p i ∧ fixedUnderlying (g ω) = G ω (p i : Z2) := by
  classical
  have hm (i : ℤ) : MeasurableSet {ω | fixedGood (G ω) p i} := by
    have hH : MeasurableSet (fixedHalfPlane n a) := (Set.to_countable _).measurableSet
    simp only [fixedGood, Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => hH.preimage
      (measurable_pi_iff.mp (measurable_pi_iff.mp hG.1 (p i : Z2)) k)
  obtain ⟨idx, hidxm, hidx⟩ := fixed_exists_measurable_countable_choice
    (fun ω i => fixedGood (G ω) p i) hm
  let lift : Z2 → fixedHalfPlane n a := fun z =>
    if hz : z ∈ fixedHalfPlane n a then ⟨z, hz⟩ else p 0
  let g : Config → ℕ → fixedHalfPlane n a := fun ω k => lift (G ω (p (idx ω) : Z2) k)
  have hgm : Measurable g := by
    apply measurable_pi_iff.mpr
    intro k
    have hGk : Measurable (fun q : Config × Z2 => G q.1 q.2 k) :=
      measurable_from_prod_countable_left fun x =>
        measurable_pi_iff.mp (measurable_pi_iff.mp hG.1 x) k
    exact (measurable_of_countable lift).comp
      (hGk.comp (measurable_id.prodMk ((measurable_of_countable
        (fun i : ℤ => (p i : Z2))).comp hidxm)))
  refine ⟨g, hgm, ?_⟩
  filter_upwards [hgood] with ω hω
  have hi := hidx ω hω
  refine ⟨idx ω, hi, funext fun k => ?_⟩
  simp only [g, lift, fixedUnderlying, dite_eq_left (hi k)]

theorem fixed_exists_measurable_prefix_limits
    (P : Measure Config) {H : Set Z2} [Nonempty H] (p : ℤ → H)
    (g : Config → ℕ → H) (hgm : Measurable g)
    (hT : ∀ x y : H, Measurable (fun ω => fixedRestrictedTime ω H x y))
    (huniq : ∀ᵐ ω ∂P, ∀ x y : H,
      ∃! q : grid.Walk (x : Z2) (y : Z2), fixedMinimizes ω H q) :
    ∃ R : Config → ℤ → ℕ → H, Measurable R ∧
      ∀ᵐ ω ∂P, ∀ (i : ℤ) (S : ℕ → H), fixedPrefixConverges ω H (p i) S (g ω) →
        R ω i = S := by
  classical
  obtain ⟨V, hVm, hV⟩ := fixed_exists_measurable_minimizer_vertices hT
  have hVk (i : ℤ) (k t : ℕ) : Measurable (fun ω => V ω (p i) (g ω t) k) := by
    have hjoint : Measurable (fun q : Config × H => V q.1 (p i) q.2 k) :=
      measurable_from_prod_countable_left fun y => hVm (p i) y k
    exact hjoint.comp (measurable_id.prodMk (measurable_pi_iff.mp hgm t))
  let E (i : ℤ) (k : ℕ) (ω : Config) (z : H) : Prop :=
    ∃ N : ℕ, ∀ t : ℕ, N ≤ t → V ω (p i) (g ω t) k = z
  have hEm (i : ℤ) (k : ℕ) (z : H) : MeasurableSet {ω | E i k ω z} := by
    simp only [E, Set.ofPred_exists, Set.ofPred_forall]
    apply MeasurableSet.iUnion
    intro N
    apply MeasurableSet.iInter
    intro t
    exact MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun (hVk i k t) (measurable_const (a := z))
  choose R hRm hR using fun i k => fixed_exists_measurable_countable_choice (E i k) (hEm i k)
  refine ⟨fun ω i k => R i k ω,
    measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (hRm i)), ?_⟩
  filter_upwards [huniq] with ω hω
  intro i S hS
  funext k
  have hconst : ∀ᶠ t in atTop, V ω (p i) (g ω t) k = S k := by
    filter_upwards [hS k] with t ht
    obtain ⟨q, hq, _⟩ := hω (p i) (g ω t)
    apply Subtype.ext
    exact (hV ω (p i) (g ω t) (hω _ _) q hq k).trans ((ht q hq).2 k le_rfl)
  have he : E i k ω (S k) := eventually_atTop.mp hconst
  obtain ⟨N, hN⟩ := hR i k ω ⟨S k, he⟩
  obtain ⟨M, hM⟩ := he
  exact (hN (max N M) (le_max_left _ _)).symm.trans (hM (max N M) (le_max_right _ _))

end AhlbergHoffman.A2.PartA
