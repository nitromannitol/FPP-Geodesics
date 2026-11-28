/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Route.T2GraphBase
public import AhlbergHoffman.A2.PartE.Route.T2GraphBorel

/-!
# The level events and the Borel measurability of the arrow field

First step of the proof of the interior-graph proposition: the Borel measurability of `(ω, u) ↦ 𝒢_u(ω)(x)`.

* `exists_measurableSet_tightLevel_nonempty_route`: on a Borel event `Ω₁` of probability one inside the event
  `T2GraphGood`, the event "the level `m` is ready at `(ω, u)` and some ray of the level set has first vertex `y`" is
  Borel. It is a countable union over the prefixes `q` of length `m` starting with `y` and over the patterns
  `(Lpat, Upat)` of the applicable indices `≤ m`: the first `m` steps of `q` are `b_u`-tight (finitely many Borel
  equations in `(ω, u)`), the applicability pattern is `(Lpat, Upat)` (applicability is Borel) and the cylinder of `q` meets the order
  interval of the members of the pattern (a Borel event of `ω`). The prefix `q` of a ray of the level set is not
  the prefix of the cut ray `G_a(x)`, since the ray lies between the ready pair.
* `exists_measurable_istarField_route`: on the same event, `𝓘_u^*(x) = ⋂ m, tightLevel m` and the first-neighbour
  rule of the intersection of closed levels is Borel (by the previous lemma, with the levels ready, closed and with Borel
  first-vertex events).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-- A Borel event of probability one on which an almost sure property holds. -/
theorem t2Graph_exists_measurableSet_of_ae {P : Measure Config} {p : Config → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    ∃ Ω₁ : Set Config, MeasurableSet Ω₁ ∧ P Ω₁ᶜ = 0 ∧ ∀ ω ∈ Ω₁, p ω := by
  refine ⟨(toMeasurable P {ω | ¬ p ω})ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, fun ω hω => ?_⟩
  · rw [compl_compl, measure_toMeasurable]
    exact ae_iff.1 h
  · by_contra hc
    exact hω (subset_toMeasurable _ _ hc)

/-- A condition on the indices below `m` is Borel. -/
theorem t2Graph_measurableSet_forall_lt {α : Type*} [MeasurableSpace α] (m : ℕ) {p : ℕ → α → Prop}
    (h : ∀ k < m, MeasurableSet {a | p k a}) : MeasurableSet {a | ∀ k < m, p k a} := by
  have : {a | ∀ k < m, p k a} = ⋂ k : Fin m, {a | p k a} := by
    ext a
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h k => h k k.2, fun h k hk => h ⟨k, hk⟩⟩
  rw [this]
  exact MeasurableSet.iInter fun k => h k k.2

/-- The seed path of a prefix `q` from `x`. -/
def t2GraphSeed (x : Vertex) (q : List Vertex) : Ray :=
  fun k => if k = 0 then x else q.getD (k - 1) x

/-- A ray of the cylinder of `q` follows the seed path on its first `|q| + 1` vertices. -/
theorem t2Graph_eq_seed_of_mem_cyl {ω : Config} {x : Vertex} {q : List Vertex} {γ : Ray}
    (hγ : γ ∈ cyl ω x q) {k : ℕ} (hk : k ≤ q.length) : γ k = t2GraphSeed x q k := by
  rcases k with _ | j
  · simp [t2GraphSeed, hγ.1.1]
  · have hj : j < q.length := by omega
    simp [t2GraphSeed, hγ.2 j hj, hj]

/-- Membership in a mapped index list. -/
theorem t2Graph_forall_mem_map {s : Finset ℕ} {f : ℕ → Config → Ray} {Pr : (Config → Ray) → Prop} :
    (∀ H ∈ s.toList.map f, Pr H) ↔ ∀ i ∈ s, Pr (f i) := by
  constructor
  · intro h i hi
    exact h _ (List.mem_map.2 ⟨i, Finset.mem_toList.2 hi, rfl⟩)
  · intro h H hH
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hH
    exact h i (Finset.mem_toList.1 hi)

/-- A pattern of a family of Borel events on the indices `≤ m` is Borel. -/
theorem t2Graph_measurableSet_pattern {α : Type*} [MeasurableSpace α] (m : ℕ) (s : Finset ℕ)
    {S : ℕ → Set α} (hS : ∀ i, MeasurableSet (S i)) : MeasurableSet {a | ∀ i ≤ m, (a ∈ S i ↔ i ∈ s)} := by
  have : {a | ∀ i ≤ m, (a ∈ S i ↔ i ∈ s)} =
      ⋂ i : Fin (m + 1), (if (i : ℕ) ∈ s then S i else (S i)ᶜ) := by
    ext a
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h i
      have h' := h i (Nat.lt_succ_iff.1 i.2)
      split_ifs with hi
      · exact h'.2 hi
      · exact fun ha => hi (h'.1 ha)
    · intro h i hi
      have h' := h ⟨i, Nat.lt_succ_of_le hi⟩
      split_ifs at h' with hs
      · exact ⟨fun _ => hs, fun _ => h'⟩
      · exact ⟨fun ha => absurd ha h', fun h'' => absurd h'' hs⟩
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  split_ifs
  · exact hS i
  · exact (hS i).compl

/-- The Borel event for the prefix `q` and the index patterns `Lpat`, `Upat` (members at the root `x`). -/
def t2GraphCylEvent (Ga : Config → Vertex → Ray) (F : Config → ℕ → Vertex → Ray) (x : Vertex) (q : List Vertex)
    (Lpat Upat : Finset ℕ) : Set Config :=
  {ω : Config | IsMetricConfig ω ∧ Ga ω x ∈ rays ω x ∧
    (∀ H ∈ Lpat.toList.map (fun i ω => F ω i x), H ω ∈ rays ω x) ∧
    (∀ H ∈ Upat.toList.map (fun i ω => F ω i x), H ω ∈ rays ω x) ∧ q ≠ pathPrefix (Ga ω x) q.length ∧
    (cyl ω x q ∩ {γ | (∀ H ∈ Lpat.toList.map (fun i ω => F ω i x), EndsLE (Ga ω x) (H ω) γ) ∧
      ∀ H ∈ Upat.toList.map (fun i ω => F ω i x), EndsLE (Ga ω x) γ (H ω)}).Nonempty}

/-- One piece of the level event: prefix `q`, applicability pattern `(Lpat, Upat)`. -/
def t2GraphPieceEvent (Ga : Config → Vertex → Ray) (D : VarData) (F : Config → ℕ → Vertex → Ray) (x y : Vertex)
    (m : ℕ) (q : List Vertex) (Lpat Upat : Finset ℕ) : Set (Config × ℝ) :=
  {p | (q.length = m ∧ q[0]? = some y) ∧
    (∀ k < m, D.b p.1 p.2 (t2GraphSeed x q k) (t2GraphSeed x q (k + 1)) =
      (passageTime p.1 (t2GraphSeed x q k) (t2GraphSeed x q (k + 1)) : ℝ)) ∧
    (∀ i ≤ m, (p ∈ {p : Config × ℝ | LowerApplicable Ga D F p.1 p.2 x i} ↔ i ∈ Lpat)) ∧
    (∀ i ≤ m, (p ∈ {p : Config × ℝ | UpperApplicable Ga D F p.1 p.2 x i} ↔ i ∈ Upat)) ∧
    p.1 ∈ t2GraphCylEvent Ga F x q Lpat Upat}

section Pieces

variable {Ga Gb : Config → Vertex → Ray} {D : VarData} {F : Config → ℕ → Vertex → Ray}

/-- The pieces are Borel. -/
theorem t2Graph_measurableSet_piece {P : Measure Config} {a : Plane →L[ℝ] ℝ} (hGa : IsCanonicalFamily P Ga a)
    (hD : IsVarParam P Ga Gb D) (hF : IsFusionCollection P Ga Gb F) (x y : Vertex) (m : ℕ) (q : List Vertex)
    (Lpat Upat : Finset ℕ) : MeasurableSet (t2GraphPieceEvent Ga D F x y m q Lpat Upat) := by
  have hGa' : ∀ (y : Vertex) (k : ℕ), Measurable fun ω => Ga ω y k := fun y k =>
    measurable_pi_iff.1 (measurable_pi_iff.1 hGa.1.1 y) k
  have hmap : ∀ s : Finset ℕ, ∀ H ∈ s.toList.map (fun i ω => F ω i x), ∀ k, Measurable fun ω => H ω k := by
    intro s H hH k
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hH
    exact hF.1 i x k
  have hcyl : MeasurableSet (t2GraphCylEvent Ga F x q Lpat Upat) :=
    measurableSet_cyl_between_route hGa' x q _ _ (hmap Lpat) (hmap Upat)
  have hsteps : MeasurableSet {p : Config × ℝ | ∀ k < m,
      D.b p.1 p.2 (t2GraphSeed x q k) (t2GraphSeed x q (k + 1)) =
        (passageTime p.1 (t2GraphSeed x q k) (t2GraphSeed x q (k + 1)) : ℝ)} :=
    t2Graph_measurableSet_forall_lt m fun k _ => measurableSet_eq_fun (hD.family.coordinate_measurable _ _)
      ((Shape.measurable_passageTime_real _ _).comp measurable_fst)
  exact (MeasurableSet.const (q.length = m ∧ q[0]? = some y)).inter (hsteps.inter
    ((t2Graph_measurableSet_pattern m Lpat fun i => (measurableSet_applicable_route hGa hD hF x i 0).1).inter
      ((t2Graph_measurableSet_pattern m Upat fun i => (measurableSet_applicable_route hGa hD hF x i 0).2.1).inter
        (hcyl.preimage measurable_fst))))

/-- A ray of a ready level set with first vertex `y` gives a piece containing `(ω, u)`. -/
theorem t2Graph_piece_of_mem {p : Config × ℝ} (hω : T2GraphGood Ga Gb D F p.1) {x y : Vertex} {m : ℕ}
    (hready : LevelReady Ga D F p.1 p.2 x m) {γ : Ray} (hγ : γ ∈ tightLevel Ga D F p.1 p.2 x m)
    (hγ1 : γ 1 = y) : ∃ q Lpat Upat, p ∈ t2GraphPieceEvent Ga D F x y m q Lpat Upat := by
  classical
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => not_levelReady_zero (h ▸ hready)
  obtain ⟨i₁, hi₁, i₂, hi₂, hl, hup, hpre1, hpre2⟩ := hready
  obtain ⟨-, hγr, hsteps, hlow, hupc⟩ := hγ
  have hcyl : γ ∈ cyl p.1 x (pathPrefix γ m) := mem_cyl_pathPrefix hγr m
  have hlen : (pathPrefix γ m).length = m := length_pathPrefix γ m
  refine ⟨pathPrefix γ m, (Finset.range (m + 1)).filter (fun i => LowerApplicable Ga D F p.1 p.2 x i),
    (Finset.range (m + 1)).filter (fun i => UpperApplicable Ga D F p.1 p.2 x i), ⟨hlen, ?_⟩, ?_, ?_, ?_,
    hω.metric, hω.Ga_rays x, t2Graph_forall_mem_map.2 fun i _ => hω.F_rays i x,
    t2Graph_forall_mem_map.2 fun i _ => hω.F_rays i x, ?_, γ, hcyl, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem (by rw [hlen]; exact hm0), getElem_pathPrefix]
    exact congrArg some hγ1
  · intro k hk
    rw [← t2Graph_eq_seed_of_mem_cyl hcyl (by omega), ← t2Graph_eq_seed_of_mem_cyl hcyl (by omega)]
    exact hsteps k hk
  · intro i hi
    exact ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩, fun h => (Finset.mem_filter.1 h).2⟩
  · intro i hi
    exact ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩, fun h => (Finset.mem_filter.1 h).2⟩
  · rw [hlen]
    exact pathPrefix_ne_cut_of_endsLE_between_route hω.metric (hω.Ga_rays x) (hω.F_rays i₁ x) (hω.F_rays i₂ x)
      hγr (fun hc => PartB.B10.not_coalesce_left (hω.F_ccw i₁ x) (PartA.coalesce_symmetric hc))
      (hlow i₁ hi₁ hl) (hupc i₂ hi₂ hup) (Ne.symm hpre1) (Ne.symm hpre2)
  · exact t2Graph_forall_mem_map.2 fun i hi =>
      hlow i (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)) (Finset.mem_filter.1 hi).2
  · exact t2Graph_forall_mem_map.2 fun i hi =>
      hupc i (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)) (Finset.mem_filter.1 hi).2

/-- A piece containing `(ω, u)` at a ready level gives a ray of the level set with first vertex `y`. -/
theorem t2Graph_mem_of_piece {p : Config × ℝ} {x y : Vertex} {m : ℕ} {q : List Vertex} {Lpat Upat : Finset ℕ}
    (hready : LevelReady Ga D F p.1 p.2 x m) (hT : p ∈ t2GraphPieceEvent Ga D F x y m q Lpat Upat) :
    (tightLevel Ga D F p.1 p.2 x m ∩ {γ | γ 1 = y}).Nonempty := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => not_levelReady_zero (h ▸ hready)
  obtain ⟨⟨hlen, hq0⟩, hsteps, hLpat, hUpat, -, -, -, -, -, γ, hγc, hlo, hhi⟩ := hT
  have h0 : 0 < q.length := by omega
  have hqy : q[0] = y := Option.some.inj ((List.getElem?_eq_getElem h0).symm.trans hq0)
  refine ⟨γ, ⟨hγc.1.1, hγc.1, fun k hk => ?_, fun i hi hli => ?_, fun i hi hui => ?_⟩, ?_⟩
  · rw [t2Graph_eq_seed_of_mem_cyl hγc (by omega), t2Graph_eq_seed_of_mem_cyl hγc (by omega)]
    exact hsteps k hk
  · exact (t2Graph_forall_mem_map.1 hlo) i ((hLpat i hi).1 hli)
  · exact (t2Graph_forall_mem_map.1 hhi) i ((hUpat i hi).1 hui)
  · exact (show γ 1 = q[0] from hγc.2 0 h0).trans hqy

/-- The level event is Borel on a Borel event of good environments. -/
theorem t2Graph_measurableSet_tightLevel {P : Measure Config} {a : Plane →L[ℝ] ℝ}
    (hGa : IsCanonicalFamily P Ga a) (hD : IsVarParam P Ga Gb D) (hF : IsFusionCollection P Ga Gb F)
    {Ω₁ : Set Config} (hΩm : MeasurableSet Ω₁) (hΩ : ∀ ω ∈ Ω₁, T2GraphGood Ga Gb D F ω) (x y : Vertex)
    (m : ℕ) :
    MeasurableSet {p : Config × ℝ | p.1 ∈ Ω₁ ∧ p.2 ∈ D.nodes p.1 ∩ Ioo 0 (D.L p.1) ∧
      LevelReady Ga D F p.1 p.2 x m ∧ (tightLevel Ga D F p.1 p.2 x m ∩ {γ | γ 1 = y}).Nonempty} := by
  have hdom := measurableSet_graphDomain D hD.family.length_measurable hD.family.param_measurable hΩm
  have hready := (measurableSet_applicable_route hGa hD hF x 0 m).2.2
  have heq : {p : Config × ℝ | p.1 ∈ Ω₁ ∧ p.2 ∈ D.nodes p.1 ∩ Ioo 0 (D.L p.1) ∧
      LevelReady Ga D F p.1 p.2 x m ∧ (tightLevel Ga D F p.1 p.2 x m ∩ {γ | γ 1 = y}).Nonempty} =
      {p : Config × ℝ | p.1 ∈ Ω₁ ∧ p.2 ∈ D.nodes p.1 ∩ Ioo 0 (D.L p.1)} ∩
        {p : Config × ℝ | LevelReady Ga D F p.1 p.2 x m} ∩
        ⋃ q : List Vertex, ⋃ Lpat : Finset ℕ, ⋃ Upat : Finset ℕ,
          t2GraphPieceEvent Ga D F x y m q Lpat Upat := by
    ext p
    constructor
    · rintro ⟨h1, h2, h3, γ, hγ, hγ1⟩
      obtain ⟨q, Lpat, Upat, hT⟩ := t2Graph_piece_of_mem (hΩ p.1 h1) h3 hγ hγ1
      exact ⟨⟨⟨h1, h2⟩, h3⟩, mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨Lpat, mem_iUnion.2 ⟨Upat, hT⟩⟩⟩⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, hU⟩
      obtain ⟨q, hU⟩ := mem_iUnion.1 hU
      obtain ⟨Lpat, hU⟩ := mem_iUnion.1 hU
      obtain ⟨Upat, hT⟩ := mem_iUnion.1 hU
      exact ⟨h1, h2, h3, t2Graph_mem_of_piece h3 hT⟩
  rw [heq]
  exact (hdom.inter hready).inter (MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun Lpat =>
    MeasurableSet.iUnion fun Upat => t2Graph_measurableSet_piece hGa hD hF x y m q Lpat Upat)

/-- The arrow field `istarField` is Borel when `Ω₀` is a Borel event of good environments. -/
theorem t2Graph_measurable_istarField {P : Measure Config} {a : Plane →L[ℝ] ℝ}
    (hGa : IsCanonicalFamily P Ga a) (hD : IsVarParam P Ga Gb D) (hF : IsFusionCollection P Ga Gb F)
    {Ω₀ : Set Config} (hΩm : MeasurableSet Ω₀) (hΩ : ∀ ω ∈ Ω₀, T2GraphGood Ga Gb D F ω) (x : Vertex) :
    Measurable fun p : Config × ℝ => istarField Ga D F Ω₀ p.1 p.2 x := by
  classical
  have hA : MeasurableSet {p : Config × ℝ | p.1 ∈ Ω₀ ∧ p.2 ∈ D.nodes p.1 ∩ Ioo 0 (D.L p.1)} :=
    measurableSet_graphDomain D hD.family.length_measurable hD.family.param_measurable hΩm
  have hfun : (fun p : Config × ℝ => istarField Ga D F Ω₀ p.1 p.2 x) =
      fun p => @ite _ (p ∈ {p : Config × ℝ | p.1 ∈ Ω₀ ∧ p.2 ∈ D.nodes p.1 ∩ Ioo 0 (D.L p.1)})
        (Classical.propDecidable _) (firstNeighbour (⋂ m, tightLevel Ga D F p.1 p.2 x m) x) 0 := by
    funext p
    unfold istarField istarArrow
    by_cases hp : p.1 ∈ Ω₀ ∧ p.2 ∈ D.nodes p.1 ∩ Ioo 0 (D.L p.1)
    · rw [ite_eq_left hp, ite_eq_left (show p ∈ {p : Config × ℝ | p.1 ∈ Ω₀ ∧ p.2 ∈ D.nodes p.1 ∩ Ioo 0 (D.L p.1)}
        from hp), tightInterval_eq_iInter_tightLevel]
    · rw [ite_eq_right hp, ite_eq_right (show p ∉ {p : Config × ℝ | p.1 ∈ Ω₀ ∧ p.2 ∈ D.nodes p.1 ∩ Ioo 0 (D.L p.1)}
        from hp)]
  rw [hfun]
  refine measurable_firstNeighbour_of_levels_route _ hA x (fun p m => tightLevel Ga D F p.1 p.2 x m)
    (fun m => {p : Config × ℝ | LevelReady Ga D F p.1 p.2 x m})
    (fun m => (measurableSet_applicable_route hGa hD hF x 0 m).2.2) (fun m p hp => hp.succ)
    (fun p m => tightLevel_antitone p.1 p.2 x (Nat.le_succ m)) (fun p m γ hγ => ⟨hγ.1, fun k => hγ.2.1.2.1 k⟩)
    (fun p hp => t2Graph_exists_levelReady (hΩ p.1 hp.1) hp.2.2 x)
    (fun p hp m hm => t2Graph_isClosed_tightLevel (hΩ p.1 hp.1) hm) fun m y => ?_
  have h := t2Graph_measurableSet_tightLevel hGa hD hF hΩm hΩ x y m
  convert h using 1
  ext p
  exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩

end Pieces

/-- On a Borel event of probability one, the level events are Borel. -/
theorem exists_measurableSet_tightLevel_nonempty_route (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b)
    {Ga Gb : Config → Vertex → Ray} (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {F : Config → ℕ → Vertex → Ray}
    (hF : IsFusionCollection P Ga Gb F) :
    ∃ Ω₁ : Set Config, MeasurableSet Ω₁ ∧ P Ω₁ᶜ = 0 ∧ ∀ (x y : Vertex) (m : ℕ),
      MeasurableSet {p : Config × ℝ | p.1 ∈ Ω₁ ∧ p.2 ∈ D.nodes p.1 ∩ Ioo 0 (D.L p.1) ∧
        LevelReady Ga D F p.1 p.2 x m ∧
        (tightLevel Ga D F p.1 p.2 x m ∩ {γ | γ 1 = y}).Nonempty} := by
  obtain ⟨Ω₁, hΩm, hΩP, hΩ⟩ := t2Graph_exists_measurableSet_of_ae (ae_t2GraphGood P hP hab hGa hGb hD hF)
  exact ⟨Ω₁, hΩm, hΩP, fun x y m => t2Graph_measurableSet_tightLevel hGa hD hF hΩm hΩ x y m⟩

/-- On a Borel event `Ω₀` of probability one, the arrow field `istarField Ga D F Ω₀` is Borel. -/
theorem exists_measurable_istarField_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} (hab : IsGap (slopeSet P) a b) {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b)
    {D : VarData} (hD : IsVarParam P Ga Gb D) {F : Config → ℕ → Vertex → Ray}
    (hF : IsFusionCollection P Ga Gb F) :
    ∃ Ω₀ : Set Config, MeasurableSet Ω₀ ∧ P Ω₀ᶜ = 0 ∧
      ∀ x : Vertex, Measurable fun p : Config × ℝ => istarField Ga D F Ω₀ p.1 p.2 x := by
  obtain ⟨Ω₀, hΩm, hΩP, hΩ⟩ := t2Graph_exists_measurableSet_of_ae (ae_t2GraphGood P hP hab hGa hGb hD hF)
  exact ⟨Ω₀, hΩm, hΩP, fun x => t2Graph_measurable_istarField hGa hD hF hΩm hΩ x⟩

end AhlbergHoffman.A2.PartE
