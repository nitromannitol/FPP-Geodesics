/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Core.CappedFusion
public import AhlbergHoffman.A2.PartE.Route.CappedClassBorel
public import AhlbergHoffman.A2.PartE.Route.CappedFailureFinal
public import AhlbergHoffman.A2.PartD.Route.FusionAllRootBorel

/-!
# Proofs of the Borel connector chain, the all-root family and the selector

These concern the fusion proposition with caps. The proofs are those of
the corresponding results for the uncapped classes in `PartD` (`PartD/Route/FusionAllRootBorel.lean`, `FusionAllRootBorelAux.lean`,
`FusionRoute/Selector.lean`) with the classes `PartD.fusionClass` replaced by the capped classes `cappedClass`:

* `exists_borel_cappedConnectorChain_route`: the first-code rule `capSel_pick` picks, along the enumeration `e`,
  a connector from the new source keeping the capped class nonempty (the step from absence of failure is
  `cappedFailure_iff_route`); the chain is Borel because the nonemptiness of the capped classes is Borel;
* `exists_borel_cappedAllRootFamily_route`: the Borel lexicographically least members of the nested classes
  stabilize coordinatewise (`PartD.fusAll_stabilize`, `PartD.fusAll_measurable_limit`), the limit lies in every
  class (the classes are closed), and `PartD.fusAll_isAllRootFamily` gives the all-root property;
* `exists_cappedFusion_selector_route`: the rules of the previous item for every datum and the nullity of the failure events
  (`measure_cappedFailure_eq_zero_route`) combined by `ae_all_iff` over the countable data.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal NNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

attribute [local instance] PartD.fusAllListMS

/-! ### The first-code rule for the capped classes -/

/-- The nonemptiness test of a capped class is Borel (the prefix events with the empty prefix). -/
private theorem capSel_measurableSet_nonempty (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ))
    (C : List Connector) :
    MeasurableSet {ω : Config | (cappedClass ω v Q caps C).Nonempty} := by
  have h := measurableSet_cappedClass_prefix_route v Q caps C (fun _ => (0, 0)) 0
  simpa only [Set.Nonempty, Nat.not_lt_zero, false_imp_iff, implies_true, and_true] using h

/-- `n` decodes to a connector from `x` keeping the capped class of `C ++ [c]` nonempty. -/
private def capSel_P (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)) (ω : Config)
    (C : List Connector) (x : Vertex) (n : ℕ) : Prop :=
  ∃ c : Connector, (Encodable.decode n : Option Connector) = some c ∧ c.1 = x ∧
    (cappedClass ω v Q caps (C ++ [c])).Nonempty

/-- The first-code rule with a total fallback. -/
private def capSel_Q (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)) (ω : Config)
    (C : List Connector) (x : Vertex) (n : ℕ) : Prop :=
  capSel_P v Q caps ω C x n ∨ (n = 0 ∧ ∀ m, ¬ capSel_P v Q caps ω C x m)

private theorem capSel_Q_ex (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)) (ω : Config)
    (C : List Connector) (x : Vertex) : ∃ n, capSel_Q v Q caps ω C x n := by
  by_cases h : ∃ m, capSel_P v Q caps ω C x m
  · obtain ⟨m, hm⟩ := h
    exact ⟨m, Or.inl hm⟩
  · exact ⟨0, Or.inr ⟨rfl, fun m hm => h ⟨m, hm⟩⟩⟩

open Classical in
/-- The index of the first connector code. -/
private noncomputable def capSel_idx (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)) (ω : Config)
    (C : List Connector) (x : Vertex) : ℕ :=
  Nat.find (capSel_Q_ex v Q caps ω C x)

/-- The chosen connector. -/
private noncomputable def capSel_pick (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)) (ω : Config)
    (C : List Connector) (x : Vertex) : Connector :=
  ((Encodable.decode (capSel_idx v Q caps ω C x) : Option Connector)).getD ((0, 0), [], 0)

/-- The connector chain: step `k` appends the connector chosen for the source `e k`. -/
private noncomputable def capSel_C (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ))
    (e : ℕ → Vertex) (ω : Config) : ℕ → List Connector
  | 0 => []
  | k + 1 => capSel_C v Q caps e ω k ++ [capSel_pick v Q caps ω (capSel_C v Q caps e ω k) (e k)]

private theorem capSel_C_succ (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ))
    (e : ℕ → Vertex) (ω : Config) (k : ℕ) :
    capSel_C v Q caps e ω (k + 1) =
      capSel_C v Q caps e ω k ++ [capSel_pick v Q caps ω (capSel_C v Q caps e ω k) (e k)] :=
  rfl

/-! ### Measurability of the rule -/

private theorem capSel_P_meas (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ))
    (C : List Connector) (x : Vertex) (n : ℕ) :
    MeasurableSet {ω : Config | capSel_P v Q caps ω C x n} := by
  rcases hd : (Encodable.decode n : Option Connector) with _ | c
  · have : {ω : Config | capSel_P v Q caps ω C x n} = ∅ := by
      ext ω
      constructor
      · rintro ⟨c, hc, -⟩
        rw [hd] at hc
        exact absurd hc (by simp)
      · intro h; exact absurd h (Set.notMem_empty _)
    rw [this]; exact MeasurableSet.empty
  · by_cases hc : c.1 = x
    · have : {ω : Config | capSel_P v Q caps ω C x n} =
          {ω | (cappedClass ω v Q caps (C ++ [c])).Nonempty} := by
        ext ω
        constructor
        · rintro ⟨c', hc', -, h⟩
          rw [hd] at hc'
          cases Option.some.inj hc'
          exact h
        · intro h; exact ⟨c, hd, hc, h⟩
      rw [this]; exact capSel_measurableSet_nonempty v Q caps _
    · have : {ω : Config | capSel_P v Q caps ω C x n} = ∅ := by
        ext ω
        constructor
        · rintro ⟨c', hc', h1, -⟩
          rw [hd] at hc'
          cases Option.some.inj hc'
          exact absurd h1 hc
        · intro h; exact absurd h (Set.notMem_empty _)
      rw [this]; exact MeasurableSet.empty

private theorem capSel_Q_meas (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ))
    (C : List Connector) (x : Vertex) (n : ℕ) :
    MeasurableSet {ω : Config | capSel_Q v Q caps ω C x n} := by
  have : {ω : Config | capSel_Q v Q caps ω C x n} = {ω | capSel_P v Q caps ω C x n} ∪
      ({ω | n = 0} ∩ ⋂ m, {ω | capSel_P v Q caps ω C x m}ᶜ) := by
    ext ω; simp [capSel_Q]
  rw [this]
  exact (capSel_P_meas v Q caps C x n).union ((MeasurableSet.const _).inter
    (MeasurableSet.iInter fun m => (capSel_P_meas v Q caps C x m).compl))

private theorem capSel_idx_meas (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ))
    (C : List Connector) (x : Vertex) : Measurable fun ω => capSel_idx v Q caps ω C x := by
  classical
  exact measurable_find (capSel_Q_ex v Q caps · C x) (capSel_Q_meas v Q caps C x)

private theorem capSel_step_meas (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ))
    (C : List Connector) (x : Vertex) :
    Measurable fun ω => C ++ [capSel_pick v Q caps ω C x] := by
  have h1 : Measurable fun n : ℕ => C ++ [((Encodable.decode n : Option Connector)).getD ((0, 0), [], 0)] :=
    measurable_from_nat
  exact h1.comp (capSel_idx_meas v Q caps C x)

private theorem capSel_C_meas (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ))
    (e : ℕ → Vertex) (k : ℕ) : Measurable fun ω => capSel_C v Q caps e ω k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have h1 : Measurable fun p : Config × List Connector =>
        p.2 ++ [capSel_pick v Q caps p.1 p.2 (e k)] :=
      measurable_from_prod_countable_left fun C => capSel_step_meas v Q caps C (e k)
    exact h1.comp (Measurable.prodMk measurable_id ih)

/-! ### The deterministic part of the rule -/

/-- Absence of failure yields a connector from `x` keeping the capped class nonempty. -/
private theorem capSel_step {ω : Config} {v : Vertex} {Q : List Vertex} {caps : List (Vertex × ℚ)}
    {C : List Connector} {x : Vertex} (hne : (cappedClass ω v Q caps C).Nonempty)
    (hgood : ¬ CappedFailure ω v Q caps C x) :
    ∃ c : Connector, c.1 = x ∧ (cappedClass ω v Q caps (C ++ [c])).Nonempty := by
  by_contra hcon
  refine hgood (cappedFailure_iff_route.2 ⟨hne, fun c hcx => ?_⟩)
  refine Set.eq_empty_iff_forall_notMem.2 fun g hg => hcon ⟨c, hcx, g, ?_⟩
  refine ⟨⟨hg.1.1, fun c' hc' => hg.1.2 c' ?_⟩, hg.2⟩
  simp only [List.mem_append, List.mem_cons] at hc' ⊢
  tauto

/-- The first-code rule picks a connector from `x` whenever one exists. -/
private theorem capSel_pick_spec {ω : Config} {v : Vertex} {Q : List Vertex} {caps : List (Vertex × ℚ)}
    {C : List Connector} {x : Vertex} (hne : (cappedClass ω v Q caps C).Nonempty)
    (hgood : ¬ CappedFailure ω v Q caps C x) :
    (capSel_pick v Q caps ω C x).1 = x ∧
      (cappedClass ω v Q caps (C ++ [capSel_pick v Q caps ω C x])).Nonempty := by
  classical
  obtain ⟨c, hc1, hc⟩ := capSel_step hne hgood
  have hP : capSel_P v Q caps ω C x (Encodable.encode c) :=
    ⟨c, Encodable.encodek c, hc1, hc⟩
  have hspec := Nat.find_spec (capSel_Q_ex v Q caps ω C x)
  rcases hspec with ⟨c', hd, h1, h2⟩ | ⟨_, h⟩
  · have : capSel_pick v Q caps ω C x = c' := by
      unfold capSel_pick
      simp only [capSel_idx, hd, Option.getD_some]
    rw [this]
    exact ⟨h1, h2⟩
  · exact absurd hP (h _)

/-- The capped classes are nested along the chain. -/
private theorem capSel_append_subset (ω : Config) (v : Vertex) (Q : List Vertex)
    (caps : List (Vertex × ℚ)) (C : List Connector) (c : Connector) :
    cappedClass ω v Q caps (C ++ [c]) ⊆ cappedClass ω v Q caps C :=
  fun _ hh => ⟨⟨hh.1.1, fun d hd => hh.1.2 d (List.mem_append_left _ hd)⟩, hh.2⟩

/-- Along the chain, at a configuration without failure, every class is nonempty. -/
private theorem capSel_C_nonempty {ω : Config} {v : Vertex} {Q : List Vertex}
    {caps : List (Vertex × ℚ)} (e : ℕ → Vertex) (h0 : (cappedClass ω v Q caps []).Nonempty)
    (hgood : ∀ (C : List Connector) (x : Vertex), ¬ CappedFailure ω v Q caps C x) (k : ℕ) :
    (cappedClass ω v Q caps (capSel_C v Q caps e ω k)).Nonempty := by
  induction k with
  | zero => exact h0
  | succ k ih => exact (capSel_pick_spec ih (hgood _ _)).2

/-! ### The three route theorems -/

theorem exists_borel_cappedConnectorChain_route (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ))
    (e : ℕ → Vertex) :
    ∃ c : Config → ℕ → Connector, (∀ k c₀, MeasurableSet {ω | c ω k = c₀}) ∧
      ∀ ω, (cappedClass ω v Q caps []).Nonempty →
        (∀ (C : List Connector) (x : Vertex), ¬ CappedFailure ω v Q caps C x) →
        ∀ k, (c ω k).1 = e k ∧ (cappedClass ω v Q caps ((List.range (k + 1)).map (c ω))).Nonempty := by
  refine ⟨fun ω k => capSel_pick v Q caps ω (capSel_C v Q caps e ω k) (e k), fun k c₀ => ?_,
    fun ω h0 hgood k => ?_⟩
  · have hset : {ω : Config | capSel_pick v Q caps ω (capSel_C v Q caps e ω k) (e k) = c₀} =
        ⋃ L : List Connector, {ω | capSel_C v Q caps e ω k = L} ∩
          {ω | capSel_pick v Q caps ω L (e k) = c₀} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨L, hL, h⟩ => by rw [hL]; exact h⟩
    rw [hset]
    refine MeasurableSet.iUnion fun L => ?_
    refine ((capSel_C_meas v Q caps e k) (measurableSet_singleton L)).inter ?_
    have hfun : {ω : Config | capSel_pick v Q caps ω L (e k) = c₀} =
        (fun ω => capSel_idx v Q caps ω L (e k)) ⁻¹'
          {n : ℕ | ((Encodable.decode n : Option Connector)).getD ((0, 0), [], 0) = c₀} := rfl
    rw [hfun]
    exact (capSel_idx_meas v Q caps L (e k)) (MeasurableSet.of_discrete)
  · have hmap : ∀ m, (List.range m).map
        (fun k => capSel_pick v Q caps ω (capSel_C v Q caps e ω k) (e k)) = capSel_C v Q caps e ω m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [List.range_succ, List.map_append, ih, List.map_singleton, capSel_C_succ]
    refine ⟨(capSel_pick_spec (capSel_C_nonempty e h0 hgood k) (hgood _ _)).1, ?_⟩
    rw [hmap (k + 1), capSel_C_succ]
    exact (capSel_pick_spec (capSel_C_nonempty e h0 hgood k) (hgood _ _)).2

theorem exists_borel_cappedAllRootFamily_route (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)) :
    ∃ Hrule : Config → Vertex → Ray, (∀ x k, Measurable fun ω => Hrule ω x k) ∧
      ∀ ω, (cappedClass ω v Q caps []).Nonempty →
        (∀ (C : List Connector) (x : Vertex), ¬ CappedFailure ω v Q caps C x) →
        IsAllRootFamily ω (Hrule ω) ∧ Hrule ω v ∈ cappedClass ω v Q caps [] := by
  choose selC hselm hsel using fun C => exists_borel_lexLeast_cappedClass_route v Q caps C
  let e : ℕ ≃ Vertex := (Denumerable.eqv Vertex).symm
  let C : Config → ℕ → List Connector := capSel_C v Q caps e
  let S : Config → ℕ → Ray := fun ω k => selC (C ω k) ω
  have hSm : ∀ k j, Measurable fun ω => S ω k j := by
    intro k j
    have h1 : Measurable fun p : Config × List Connector => selC p.2 p.1 j :=
      measurable_from_prod_countable_left fun L => hselm L j
    exact h1.comp (Measurable.prodMk measurable_id (capSel_C_meas v Q caps e k))
  choose L hLm hLs using fun j => fusAll_measurable_limit (fun ω k => S ω k j) (fun k => hSm k j)
  let G : Config → Ray := fun ω j => L j ω
  have hGm : Measurable G := measurable_pi_iff.mpr hLm
  let d : Connector := ((0, 0), [], 0)
  let c : Config → ℕ → Connector := fun ω k => (C ω (k + 1)).getLastD d
  refine ⟨fun ω => fusAllFam v e (c ω) (G ω), fun x k => ?_, fun ω hQ hgood => ?_⟩
  · by_cases hx : x = v
    · have : (fun ω => fusAllFam v e (c ω) (G ω) x k) = fun ω => G ω k := by
        funext ω; simp [fusAllFam, hx]
      rw [this]
      exact hLm k
    · have : (fun ω => fusAllFam v e (c ω) (G ω) x k) =
          fun ω => (fun p : Ray × List Connector =>
            connectorRay x (p.2.getLastD d).2.1 p.1 (p.2.getLastD d).2.2 k)
            (G ω, C ω (e.symm x + 1)) := by
        funext ω; simp [fusAllFam, hx, c, d]
      rw [this]
      have h1 : Measurable fun p : Ray × List Connector =>
          connectorRay x (p.2.getLastD d).2.1 p.1 (p.2.getLastD d).2.2 k :=
        measurable_from_prod_countable_left fun L =>
          fusAll_measurable_connectorRay x (L.getLastD d).2.1 (L.getLastD d).2.2 k
      exact h1.comp (Measurable.prodMk hGm (capSel_C_meas v Q caps e _))
  · -- the deterministic part at a good configuration
    have hne : ∀ k, (cappedClass ω v Q caps (C ω k)).Nonempty := capSel_C_nonempty e hQ hgood
    have hanti : ∀ k m, k ≤ m → cappedClass ω v Q caps (C ω m) ⊆ cappedClass ω v Q caps (C ω k) := by
      intro k m hkm
      induction hkm with
      | refl => exact subset_rfl
      | step _ ih => exact (capSel_append_subset ω v Q caps _ _).trans ih
    have hSmem : ∀ k, S ω k ∈ cappedClass ω v Q caps (C ω k) := fun k => (hsel _ ω (hne k)).1
    have hmono : ∀ k, LexLE (S ω k) (S ω (k + 1)) := fun k =>
      (hsel _ ω (hne k)).2 _ (hanti k (k + 1) (Nat.le_succ k) (hSmem (k + 1)))
    have hB : ∀ j, ∃ B, ∀ k, Encodable.encode (S ω k j) ≤ B := by
      intro j
      have hfin : ((fun g : Ray => g j) '' rays ω v).Finite :=
        ((AhlbergHoffman.A2.PartA.isCompact_rays ω v).image (continuous_apply j)).finite_of_discrete
      obtain ⟨B, hB⟩ := (hfin.image Encodable.encode).bddAbove
      exact ⟨B, fun k => hB ⟨_, ⟨S ω k, (hSmem k).1.1.1, rfl⟩, rfl⟩⟩
    have hstab := fusAll_stabilize (S ω) hmono hB
    have hlim : Filter.Tendsto (fun m => S ω m) Filter.atTop (nhds (G ω)) := by
      rw [tendsto_pi_nhds]
      intro j
      obtain ⟨N, hN⟩ := hstab (j + 1)
      have hN' : ∀ k ≥ N, S ω k j = S ω N j := fun k hk => hN k hk j (Nat.lt_succ_self j)
      have hGj : G ω j = S ω N j := hLs j ω N hN'
      rw [hGj]
      exact tendsto_const_nhds.congr' (by
        filter_upwards [Filter.eventually_ge_atTop N] with k hk
        exact (hN' k hk).symm)
    have hG : ∀ k, G ω ∈ cappedClass ω v Q caps (C ω k) := by
      intro k
      refine (isCompact_cappedClass_route ω v Q caps _).isClosed.mem_of_tendsto hlim ?_
      filter_upwards [Filter.eventually_ge_atTop k] with m hm
      exact hanti k m hm (hSmem m)
    have hg0 : G ω ∈ cyl ω v Q := (hG 0).1.1
    have hpick : ∀ k, c ω k = capSel_pick v Q caps ω (C ω k) (e k) := by
      intro k
      simp [c, C, capSel_C_succ, d]
    have hc1 : ∀ k, (c ω k).1 = e k := fun k => by
      rw [hpick]; exact (capSel_pick_spec (hne k) (hgood _ _)).1
    have hok : ∀ k, ConnectorOK ω (G ω) (c ω k) := fun k => by
      refine (hG (k + 1)).1.2 _ ?_
      rw [hpick]
      simp [C, capSel_C_succ]
    refine ⟨fusAll_isAllRootFamily e (c ω) hc1 hg0 hok, ?_⟩
    have h0 : G ω ∈ cappedClass ω v Q caps [] := hG 0
    simpa [fusAllFam] using h0

theorem exists_cappedFusion_selector_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P) :
    ∃ Hsel : Vertex → List Vertex → List (Vertex × ℚ) → Config → Vertex → Ray,
      (∀ v Q caps x k, Measurable fun ω => Hsel v Q caps ω x k) ∧
      ∀ᵐ ω ∂P, ∀ (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)),
        (cappedClass ω v Q caps []).Nonempty →
          IsAllRootFamily ω (Hsel v Q caps ω) ∧ Hsel v Q caps ω v ∈ cappedClass ω v Q caps [] := by
  choose H hm hs using exists_borel_cappedAllRootFamily_route
  refine ⟨H, hm, ?_⟩
  have hae : ∀ᵐ ω ∂P, ∀ (v : Vertex) (Q : List Vertex) (caps : List (Vertex × ℚ)) (C : List Connector)
      (x : Vertex), ¬ CappedFailure ω v Q caps C x := by
    refine ae_all_iff.2 fun v => ae_all_iff.2 fun Q => ae_all_iff.2 fun caps =>
      ae_all_iff.2 fun C => ae_all_iff.2 fun x => ?_
    apply ae_iff.2
    simpa only [not_not] using measure_cappedFailure_eq_zero_route P hP v Q caps C x
  filter_upwards [hae] with ω hω
  intro v Q caps hne
  exact hs v Q caps ω hne (hω v Q caps)

end AhlbergHoffman.A2.PartE
