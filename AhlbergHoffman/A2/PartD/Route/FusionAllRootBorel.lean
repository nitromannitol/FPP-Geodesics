/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.FusionAllRootBorelAux

/-!
# Borel selection of the all-root coalescent family

The construction of the final step of fusion with the choices made by a first-code
rule and the limit of lexicographically least members of the nested classes. The Borel inputs for the classes
(the nonemptiness test and the least member) are hypotheses of the theorem
`exists_borel_allRootFamily_of_classes`.
-/

@[expose] public section

open AhlbergHoffman MeasureTheory Set

namespace AhlbergHoffman.A2.PartD

/-- The discrete measurable space on connector lists (local to this file). -/
@[instance_reducible] def fusAllListMS : MeasurableSpace (List Connector) := ⊤

attribute [local instance] fusAllListMS

instance fusAllListMSC : MeasurableSingletonClass (List Connector) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- `n` decodes to a connector from `x` keeping the class of `C ++ [c]` nonempty. -/
def fusAllP (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (ω : Config) (C : List Connector) (x : ℤ × ℤ)
    (n : ℕ) : Prop :=
  ∃ c : Connector, (Encodable.decode n : Option Connector) = some c ∧ c.1 = x ∧
    (fusionClass ω v Q (C ++ [c])).Nonempty

/-- The first-code rule with a total fallback. -/
def fusAllQ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (ω : Config) (C : List Connector) (x : ℤ × ℤ)
    (n : ℕ) : Prop :=
  fusAllP v Q ω C x n ∨ (n = 0 ∧ ∀ m, ¬ fusAllP v Q ω C x m)

theorem fusAllQ_ex (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (ω : Config) (C : List Connector) (x : ℤ × ℤ) :
    ∃ n, fusAllQ v Q ω C x n := by
  by_cases h : ∃ m, fusAllP v Q ω C x m
  · obtain ⟨m, hm⟩ := h
    exact ⟨m, Or.inl hm⟩
  · exact ⟨0, Or.inr ⟨rfl, fun m hm => h ⟨m, hm⟩⟩⟩

open Classical in
/-- The index of the first connector code. -/
noncomputable def fusAllIdx (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (ω : Config) (C : List Connector)
    (x : ℤ × ℤ) : ℕ :=
  Nat.find (fusAllQ_ex v Q ω C x)

/-- The chosen connector. -/
noncomputable def fusAllPick (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (ω : Config) (C : List Connector)
    (x : ℤ × ℤ) : Connector :=
  ((Encodable.decode (fusAllIdx v Q ω C x) : Option Connector)).getD ((0, 0), [], 0)

/-- One step of the connector chain. -/
noncomputable def fusAllStep (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (ω : Config) (C : List Connector)
    (x : ℤ × ℤ) : List Connector :=
  C ++ [fusAllPick v Q ω C x]

/-- The connector chain. -/
noncomputable def fusAllC (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (e : ℕ → ℤ × ℤ) (ω : Config) :
    ℕ → List Connector
  | 0 => []
  | k + 1 => fusAllStep v Q ω (fusAllC v Q e ω k) (e k)

theorem fusAllP_meas (v : ℤ × ℤ) (Q : List (ℤ × ℤ))
    (hD74 : ∀ C : List Connector, MeasurableSet {ω : Config | (fusionClass ω v Q C).Nonempty})
    (C : List Connector) (x : ℤ × ℤ) (n : ℕ) :
    MeasurableSet {ω : Config | fusAllP v Q ω C x n} := by
  rcases hd : (Encodable.decode n : Option Connector) with _ | c
  · have : {ω : Config | fusAllP v Q ω C x n} = ∅ := by
      ext ω
      constructor
      · rintro ⟨c, hc, -⟩
        rw [hd] at hc
        exact absurd hc (by simp)
      · intro h; exact absurd h (Set.notMem_empty _)
    rw [this]; exact MeasurableSet.empty
  · by_cases hc : c.1 = x
    · have : {ω : Config | fusAllP v Q ω C x n} = {ω | (fusionClass ω v Q (C ++ [c])).Nonempty} := by
        ext ω
        constructor
        · rintro ⟨c', hc', -, h⟩
          rw [hd] at hc'
          cases Option.some.inj hc'
          exact h
        · intro h; exact ⟨c, hd, hc, h⟩
      rw [this]; exact hD74 _
    · have : {ω : Config | fusAllP v Q ω C x n} = ∅ := by
        ext ω
        constructor
        · rintro ⟨c', hc', h1, -⟩
          rw [hd] at hc'
          cases Option.some.inj hc'
          exact absurd h1 hc
        · intro h; exact absurd h (Set.notMem_empty _)
      rw [this]; exact MeasurableSet.empty

theorem fusAllQ_meas (v : ℤ × ℤ) (Q : List (ℤ × ℤ))
    (hD74 : ∀ C : List Connector, MeasurableSet {ω : Config | (fusionClass ω v Q C).Nonempty})
    (C : List Connector) (x : ℤ × ℤ) (n : ℕ) :
    MeasurableSet {ω : Config | fusAllQ v Q ω C x n} := by
  have : {ω : Config | fusAllQ v Q ω C x n} = {ω | fusAllP v Q ω C x n} ∪
      ({ω | n = 0} ∩ ⋂ m, {ω | fusAllP v Q ω C x m}ᶜ) := by
    ext ω; simp [fusAllQ]
  rw [this]
  exact (fusAllP_meas v Q hD74 C x n).union ((MeasurableSet.const _).inter
    (MeasurableSet.iInter fun m => (fusAllP_meas v Q hD74 C x m).compl))

theorem fusAllIdx_meas (v : ℤ × ℤ) (Q : List (ℤ × ℤ))
    (hD74 : ∀ C : List Connector, MeasurableSet {ω : Config | (fusionClass ω v Q C).Nonempty})
    (C : List Connector) (x : ℤ × ℤ) : Measurable fun ω => fusAllIdx v Q ω C x := by
  classical
  exact measurable_find (fusAllQ_ex v Q · C x) (fusAllQ_meas v Q hD74 C x)

theorem fusAllStep_meas (v : ℤ × ℤ) (Q : List (ℤ × ℤ))
    (hD74 : ∀ C : List Connector, MeasurableSet {ω : Config | (fusionClass ω v Q C).Nonempty})
    (C : List Connector) (x : ℤ × ℤ) : Measurable fun ω => fusAllStep v Q ω C x := by
  have h1 : Measurable fun n : ℕ => C ++ [((Encodable.decode n : Option Connector)).getD ((0, 0), [], 0)] :=
    measurable_from_nat
  exact h1.comp (fusAllIdx_meas v Q hD74 C x)

theorem fusAllC_meas (v : ℤ × ℤ) (Q : List (ℤ × ℤ))
    (hD74 : ∀ C : List Connector, MeasurableSet {ω : Config | (fusionClass ω v Q C).Nonempty})
    (e : ℕ → ℤ × ℤ) (k : ℕ) : Measurable fun ω => fusAllC v Q e ω k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have h1 : Measurable fun p : Config × List Connector => fusAllStep v Q p.1 p.2 (e k) :=
      measurable_from_prod_countable_left fun C => fusAllStep_meas v Q hD74 C (e k)
    exact h1.comp (Measurable.prodMk measurable_id ih)

/-- The first-code rule picks a connector from `x` whenever one exists. -/
theorem fusAllPick_spec {v : ℤ × ℤ} {Q : List (ℤ × ℤ)} {ω : Config} {C : List Connector}
    {x : ℤ × ℤ} (hne : (fusionClass ω v Q C).Nonempty) (hgood : ¬ FusionFailure ω v Q C x) :
    (fusAllPick v Q ω C x).1 = x ∧
      (fusionClass ω v Q (C ++ [fusAllPick v Q ω C x])).Nonempty := by
  classical
  obtain ⟨c, hc1, hc⟩ := fusAll_step hne hgood
  have hP : fusAllP v Q ω C x (Encodable.encode c) :=
    ⟨c, Encodable.encodek c, hc1, hc⟩
  have hspec := Nat.find_spec (fusAllQ_ex v Q ω C x)
  rcases hspec with ⟨c', hd, h1, h2⟩ | ⟨_, h⟩
  · have : fusAllPick v Q ω C x = c' := by
      unfold fusAllPick
      simp only [fusAllIdx, hd, Option.getD_some]
    rw [this]
    exact ⟨h1, h2⟩
  · exact absurd hP (h _)

theorem fusAllC_succ (v : ℤ × ℤ) (Q : List (ℤ × ℤ)) (e : ℕ → ℤ × ℤ) (ω : Config) (k : ℕ) :
    fusAllC v Q e ω (k + 1) = fusAllC v Q e ω k ++ [fusAllPick v Q ω (fusAllC v Q e ω k) (e k)] :=
  rfl

theorem fusAll_measurable_connectorRay (x : ℤ × ℤ) (π : List (ℤ × ℤ)) (q k : ℕ) :
    Measurable fun g : ℕ → ℤ × ℤ => connectorRay x π g q k := by
  unfold connectorRay
  split_ifs
  · exact measurable_const
  · exact measurable_const
  · exact measurable_pi_apply _

/-- **Borel selection of the all-root family**, conditional on the Borel structure of the classes. -/
theorem exists_borel_allRootFamily_of_classes (v : ℤ × ℤ) (Q : List (ℤ × ℤ))
    (hD74 : ∀ C : List Connector, MeasurableSet {ω : Config | (fusionClass ω v Q C).Nonempty})
    (hD75 : ∀ C : List Connector, ∃ sel : Config → ℕ → ℤ × ℤ,
      (∀ k, Measurable fun ω => sel ω k) ∧
        ∀ ω, (fusionClass ω v Q C).Nonempty →
          sel ω ∈ fusionClass ω v Q C ∧ ∀ g ∈ fusionClass ω v Q C, LexLE (sel ω) g) :
    ∃ Hrule : Config → ℤ × ℤ → ℕ → ℤ × ℤ, (∀ x k, Measurable fun ω => Hrule ω x k) ∧
      ∀ ω, (cyl ω v Q).Nonempty → (∀ (C : List Connector) (x : ℤ × ℤ), ¬ FusionFailure ω v Q C x) →
        IsAllRootFamily ω (Hrule ω) ∧ Hrule ω v ∈ cyl ω v Q := by
  choose selC hselm hsel using hD75
  let e : ℕ ≃ ℤ × ℤ := (Denumerable.eqv (ℤ × ℤ)).symm
  let C : Config → ℕ → List Connector := fusAllC v Q e
  let S : Config → ℕ → ℕ → ℤ × ℤ := fun ω k => selC (C ω k) ω
  have hSm : ∀ k j, Measurable fun ω => S ω k j := by
    intro k j
    have h1 : Measurable fun p : Config × List Connector => selC p.2 p.1 j :=
      measurable_from_prod_countable_left fun L => hselm L j
    exact h1.comp (Measurable.prodMk measurable_id (fusAllC_meas v Q hD74 e k))
  choose L hLm hLs using fun j => fusAll_measurable_limit (fun ω k => S ω k j) (fun k => hSm k j)
  let G : Config → ℕ → ℤ × ℤ := fun ω j => L j ω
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
          fun ω => (fun p : (ℕ → ℤ × ℤ) × List Connector =>
            connectorRay x (p.2.getLastD d).2.1 p.1 (p.2.getLastD d).2.2 k)
            (G ω, C ω (e.symm x + 1)) := by
        funext ω; simp [fusAllFam, hx, c, d]
      rw [this]
      have h1 : Measurable fun p : (ℕ → ℤ × ℤ) × List Connector =>
          connectorRay x (p.2.getLastD d).2.1 p.1 (p.2.getLastD d).2.2 k :=
        measurable_from_prod_countable_left fun L =>
          fusAll_measurable_connectorRay x (L.getLastD d).2.1 (L.getLastD d).2.2 k
      exact h1.comp (Measurable.prodMk hGm (fusAllC_meas v Q hD74 e _))
  · -- the deterministic part at a good configuration
    have hne : ∀ k, (fusionClass ω v Q (C ω k)).Nonempty := by
      intro k
      induction k with
      | zero =>
        obtain ⟨g, hg⟩ := hQ
        exact ⟨g, hg, fun _ h => absurd h (List.not_mem_nil)⟩
      | succ k ih => exact (fusAllPick_spec ih (hgood _ _)).2
    have hanti : ∀ k m, k ≤ m → fusionClass ω v Q (C ω m) ⊆ fusionClass ω v Q (C ω k) := by
      intro k m hkm
      induction hkm with
      | refl => exact subset_rfl
      | step _ ih => exact (fusAll_fusionClass_append_subset ω v Q _ _).trans ih
    have hSmem : ∀ k, S ω k ∈ fusionClass ω v Q (C ω k) := fun k => (hsel _ ω (hne k)).1
    have hmono : ∀ k, LexLE (S ω k) (S ω (k + 1)) := fun k =>
      (hsel _ ω (hne k)).2 _ (hanti k (k + 1) (Nat.le_succ k) (hSmem (k + 1)))
    have hB : ∀ j, ∃ B, ∀ k, Encodable.encode (S ω k j) ≤ B := by
      intro j
      have hfin : ((fun g : ℕ → ℤ × ℤ => g j) '' rays ω v).Finite :=
        ((AhlbergHoffman.A2.PartA.isCompact_rays ω v).image (continuous_apply j)).finite_of_discrete
      obtain ⟨B, hB⟩ := (hfin.image Encodable.encode).bddAbove
      exact ⟨B, fun k => hB ⟨_, ⟨S ω k, (hSmem k).1.1, rfl⟩, rfl⟩⟩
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
    have hG : ∀ k, G ω ∈ fusionClass ω v Q (C ω k) := by
      intro k
      refine (fusAll_isClosed_fusionClass ω v Q _).mem_of_tendsto hlim ?_
      filter_upwards [Filter.eventually_ge_atTop k] with m hm
      exact hanti k m hm (hSmem m)
    have hg0 : G ω ∈ cyl ω v Q := (hG 0).1
    have hpick : ∀ k, c ω k = fusAllPick v Q ω (C ω k) (e k) := by
      intro k
      simp [c, C, fusAllC_succ, d]
    have hc1 : ∀ k, (c ω k).1 = e k := fun k => by
      rw [hpick]; exact (fusAllPick_spec (hne k) (hgood _ _)).1
    have hok : ∀ k, ConnectorOK ω (G ω) (c ω k) := fun k => by
      refine (hG (k + 1)).2 _ ?_
      rw [hpick]
      simp [C, fusAllC_succ]
    refine ⟨fusAll_isAllRootFamily e (c ω) hc1 hg0 hok, ?_⟩
    simpa [fusAllFam] using hg0

end AhlbergHoffman.A2.PartD
