/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Route.T2GraphLevels
public import AhlbergHoffman.A2.PartE.Route.GraphMeasurable

/-!
# Borel events of the contour-graph construction

The Borel measurability of the level sets, in the first step of the proof of the interior-graph proposition.

* `measurableSet_cyl_between_route`: on the metric event, with the cut ray `G_a(x)` and finitely many Borel rays
  `Lo`, `Hi` from `x`, and a prefix `q` that is not the prefix of the cut ray, "some ray of the cylinder of `q` lies
  above every `H ∈ Lo` and below every `H ∈ Hi`" is Borel. With the Borel cylinder extrema `e₀ ⪯ e₁` (in the form
  of `PartB.Transfer.exists_measurable_cylinder_extremum`), the event is: the cylinder is nonempty, every `H ∈ Lo` is
  `⪯ e₁`, `e₀ ⪯` every `H ∈ Hi`, and every `H ∈ Lo` is `⪯` every `H' ∈ Hi`. Conversely the largest of `e₀` and the
  members of `Lo` lies between `e₀` and `e₁`, hence in the cylinder (order-convexity of cylinders), and is a witness.
* `measurableSet_applicable_route`: applicability is a countable union of order events and parameter
  events; readiness adds finitely many prefix comparisons.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartD

/-! ### Borel cylinder extrema -/

/-- The path `v, Q₀, Q₁, …` continued by the root, the seed of the cylinder `Cyl_v(Q)`. -/
private def t2Borel_seed (v : Vertex) (Q : List Vertex) : ℕ → Vertex :=
  fun i => if i = 0 then v else Q.getD (i - 1) v

private theorem t2Borel_mem_iff {ω : Config} {v : Vertex} {Q : List Vertex} {g : Ray}
    (hg : g ∈ rays ω v) :
    (∀ i (hi : i < Q.length), g (i + 1) = Q[i]) ↔ AgreeUpTo g (t2Borel_seed v Q) Q.length := by
  constructor
  · intro h i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp [t2Borel_seed, hg.1]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp [t2Borel_seed, h j (by omega), List.getElem?_eq_getElem (show j < Q.length by omega)]
  · intro h i hi
    have := h (i + 1) (by omega)
    simpa [t2Borel_seed, List.getElem?_eq_getElem hi] using this

private theorem t2Borel_not_agree {ω : Config} {v : Vertex} {Q : List Vertex} {E h : Ray}
    (hQ : Q ≠ pathPrefix E Q.length) (hh : h ∈ cyl ω v Q) : ¬ AgreeUpTo h E Q.length := by
  intro hc
  apply hQ
  apply List.ext_getElem
  · simp [pathPrefix]
  · intro i h1 h2
    have := hh.2 i h1
    simp only [pathPrefix, List.getElem_map, List.getElem_range]
    rw [← this]
    exact hc (i + 1) (by omega)

/-- Borel selections of the `⪯`-maximum and `⪯`-minimum of a prefix cylinder, valid at every metric configuration
and for every cut ray from the root that does not follow the prefix. -/
theorem t2Graph_exists_measurable_cylExt (v : Vertex) (Q : List Vertex) :
    ∃ e₁ e₀ : Config → Ray, Measurable e₁ ∧ Measurable e₀ ∧
      ∀ ω : Config, IsMetricConfig ω → (cyl ω v Q).Nonempty → ∀ E ∈ rays ω v,
        Q ≠ pathPrefix E Q.length →
        (e₁ ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE E g (e₁ ω)) ∧
        (e₀ ω ∈ cyl ω v Q ∧ ∀ g ∈ cyl ω v Q, EndsLE E (e₀ ω) g) := by
  classical
  obtain ⟨a₁, ha₁m, ha₁⟩ :=
    PartB.Transfer.exists_measurable_cylinder_extremum true v (t2Borel_seed v Q) Q.length
  obtain ⟨a₀, ha₀m, ha₀⟩ :=
    PartB.Transfer.exists_measurable_cylinder_extremum false v (t2Borel_seed v Q) Q.length
  refine ⟨a₁, a₀, ha₁m, ha₀m, ?_⟩
  intro ω hω ⟨h0, hh0⟩ E hE hQ
  have hseed : ∃ h ∈ rays ω v, AgreeUpTo h (t2Borel_seed v Q) Q.length :=
    ⟨h0, hh0.1, (t2Borel_mem_iff hh0.1).1 hh0.2⟩
  obtain ⟨hmem1, hagree1, hmax⟩ := ha₁ ω hω hseed
  obtain ⟨hmem0, hagree0, hmin⟩ := ha₀ ω hω hseed
  have hcyl1 : a₁ ω ∈ cyl ω v Q := ⟨hmem1, (t2Borel_mem_iff hmem1).2 hagree1⟩
  have hcyl0 : a₀ ω ∈ cyl ω v Q := ⟨hmem0, (t2Borel_mem_iff hmem0).2 hagree0⟩
  refine ⟨⟨hcyl1, fun g hg => ?_⟩, ⟨hcyl0, fun g hg => ?_⟩⟩
  · by_cases hga : g = a₁ ω
    · subst hga
      exact endsLE_of_coalesce ⟨0, 0, fun _ => rfl⟩
    · right; right
      have hgA : AgreeUpTo g (t2Borel_seed v Q) Q.length := (t2Borel_mem_iff hg.1).1 hg.2
      have hab : AgreeUpTo g (a₁ ω) Q.length := fun i hi => (hgA i hi).trans (hagree1 i hi).symm
      rw [PartB.Transfer.endsCCW_cylinder_iff_rayCode_lt hω hE hg.1 hmem1 hab
        (t2Borel_not_agree hQ hg)]
      exact lt_of_le_of_ne (hmax g hg.1 ((t2Borel_mem_iff hg.1).1 hg.2))
        (fun h => hga (PartB.GapSetAux.eq_of_rayCode_eq_of_mem_rays hω hg.1 hmem1 h))
  · by_cases hga : g = a₀ ω
    · subst hga
      exact endsLE_of_coalesce ⟨0, 0, fun _ => rfl⟩
    · right; right
      have hgA : AgreeUpTo g (t2Borel_seed v Q) Q.length := (t2Borel_mem_iff hg.1).1 hg.2
      have hab : AgreeUpTo (a₀ ω) g Q.length := fun i hi => (hagree0 i hi).trans (hgA i hi).symm
      rw [PartB.Transfer.endsCCW_cylinder_iff_rayCode_lt hω hE hmem0 hg.1 hab
        (t2Borel_not_agree hQ hcyl0)]
      exact lt_of_le_of_ne (hmin g hg.1 ((t2Borel_mem_iff hg.1).1 hg.2))
        (fun h => hga (PartB.GapSetAux.eq_of_rayCode_eq_of_mem_rays hω hmem0 hg.1 h).symm)

/-! ### Finite extrema and finite Boolean combinations -/

/-- A largest element of `a` and the values of `f` on a list, for a total transitive relation on a predicate. -/
theorem t2Graph_exists_max_list {β ι : Type*} {R : β → β → Prop} {Pr : β → Prop}
    (htr : ∀ a b c, R a b → R b c → R a c) (htot : ∀ a b, Pr a → Pr b → R a b ∨ R b a) (f : ι → β) :
    ∀ (l : List ι) (a : β), Pr a → (∀ c ∈ l, Pr (f c)) →
      ∃ m, (m = a ∨ ∃ c ∈ l, f c = m) ∧ R a m ∧ ∀ c ∈ l, R (f c) m := by
  intro l
  induction l with
  | nil =>
    intro a ha _
    exact ⟨a, Or.inl rfl, (htot a a ha ha).elim id id, fun c hc => by simp at hc⟩
  | cons c l ih =>
    intro a ha hl
    obtain ⟨m, hm, ham, hlm⟩ := ih a ha fun b hb => hl b (List.mem_cons_of_mem _ hb)
    have hPc : Pr (f c) := hl c List.mem_cons_self
    have hPm : Pr m := by
      rcases hm with h | ⟨b, hb, rfl⟩
      · rw [h]; exact ha
      · exact hl b (List.mem_cons_of_mem _ hb)
    rcases htot (f c) m hPc hPm with h | h
    · refine ⟨m, ?_, ham, fun b hb => ?_⟩
      · rcases hm with h' | ⟨b, hb, hbm⟩
        · exact Or.inl h'
        · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hbm⟩
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact h
        · exact hlm b hb
    · refine ⟨f c, Or.inr ⟨c, List.mem_cons_self, rfl⟩, htr _ _ _ ham h, fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact (htot (f b) (f b) hPc hPc).elim id id
      · exact htr _ _ _ (hlm b hb) h

/-- A condition quantified over a list of Borel conditions is Borel. -/
theorem t2Graph_measurableSet_forall_list {α β : Type*} [MeasurableSpace α] (l : List β) {p : β → α → Prop}
    (h : ∀ b ∈ l, MeasurableSet {a | p b a}) : MeasurableSet {a | ∀ b ∈ l, p b a} := by
  induction l with
  | nil =>
    have : {a | ∀ b ∈ ([] : List β), p b a} = univ := by
      ext a
      simp
    rw [this]
    exact MeasurableSet.univ
  | cons b l ih =>
    have : {a | ∀ c ∈ b :: l, p c a} = {a | p b a} ∩ {a | ∀ c ∈ l, p c a} := by
      ext a
      simp only [mem_ofPred_eq, List.mem_cons, forall_eq_or_imp, mem_inter_iff]
    rw [this]
    exact (h b List.mem_cons_self).inter (ih fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- Equality of two Borel prefixes is Borel. -/
theorem t2Graph_measurableSet_pathPrefix_eq {α : Type*} [MeasurableSpace α] {f g : α → Ray}
    (hf : ∀ k, Measurable fun a => f a k) (hg : ∀ k, Measurable fun a => g a k) (m : ℕ) :
    MeasurableSet {a | pathPrefix (f a) m = pathPrefix (g a) m} := by
  have : {a | pathPrefix (f a) m = pathPrefix (g a) m} = ⋂ j : Fin m, {a | f a (j + 1) = g a (j + 1)} := by
    ext a
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h j
      have := congrArg (fun l => l[(j : ℕ)]?) h
      simpa [pathPrefix] using this
    · intro h
      refine List.ext_getElem (by simp) fun j h1 h2 => ?_
      rw [getElem_pathPrefix, getElem_pathPrefix]
      exact h ⟨j, by simpa using h1⟩
  rw [this]
  exact MeasurableSet.iInter fun j => measurableSet_eq_fun (hf _) (hg _)

/-- A Borel prefix equal to a fixed list is Borel. -/
theorem t2Graph_measurableSet_eq_pathPrefix {G : Config → Ray} (hG : ∀ k, Measurable fun ω => G ω k)
    (Q : List Vertex) : MeasurableSet {ω : Config | Q = pathPrefix (G ω) Q.length} := by
  have hset : {ω : Config | Q = pathPrefix (G ω) Q.length} =
      ⋂ i : Fin Q.length, {ω : Config | G ω (i + 1) = Q[i]} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h i
      have := congrArg (fun l => l[(i : ℕ)]?) h
      simp [pathPrefix] at this
      simpa using this.symm
    · intro h
      exact List.ext_getElem (by simp [pathPrefix]) fun i hi _ => by
        simpa [getElem_pathPrefix] using (h ⟨i, hi⟩).symm
  rw [hset]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun (hG _) measurable_const

/-! ### Cylinders between Borel rays -/

/-- The cylinder of `q` meets the order interval cut out by the Borel rays `Lo`, `Hi`, on a Borel event. -/
theorem measurableSet_cyl_between_route {Ga : Config → Vertex → Ray}
    (hGa : ∀ (y : Vertex) (k : ℕ), Measurable fun ω => Ga ω y k) (x : Vertex) (q : List Vertex)
    (Lo Hi : List (Config → Ray)) (hLo : ∀ H ∈ Lo, ∀ k, Measurable fun ω => H ω k)
    (hHi : ∀ H ∈ Hi, ∀ k, Measurable fun ω => H ω k) :
    MeasurableSet {ω : Config | IsMetricConfig ω ∧ Ga ω x ∈ rays ω x ∧ (∀ H ∈ Lo, H ω ∈ rays ω x) ∧
      (∀ H ∈ Hi, H ω ∈ rays ω x) ∧ q ≠ pathPrefix (Ga ω x) q.length ∧
      (cyl ω x q ∩ {γ | (∀ H ∈ Lo, EndsLE (Ga ω x) (H ω) γ) ∧
        ∀ H ∈ Hi, EndsLE (Ga ω x) γ (H ω)}).Nonempty} := by
  obtain ⟨e₁, e₀, he₁, he₀, hext⟩ := t2Graph_exists_measurable_cylExt x q
  have hGx : Measurable fun ω => Ga ω x := measurable_pi_iff.2 (hGa x)
  have hLo' : ∀ H ∈ Lo, Measurable H := fun H hH => measurable_pi_iff.2 (hLo H hH)
  have hHi' : ∀ H ∈ Hi, Measurable H := fun H hH => measurable_pi_iff.2 (hHi H hH)
  have hrays : ∀ {G : Config → Ray}, Measurable G → MeasurableSet {ω : Config | G ω ∈ rays ω x} :=
    fun hG => (measurableSet_setOf_mem_rays x).preimage (measurable_id.prodMk hG)
  have hB : MeasurableSet {ω : Config | IsMetricConfig ω ∧ Ga ω x ∈ rays ω x ∧ (∀ H ∈ Lo, H ω ∈ rays ω x) ∧
      (∀ H ∈ Hi, H ω ∈ rays ω x) ∧ q ≠ pathPrefix (Ga ω x) q.length} :=
    measurableSet_isMetricConfig.inter ((hrays hGx).inter
      ((t2Graph_measurableSet_forall_list Lo fun H hH => hrays (hLo' H hH)).inter
        ((t2Graph_measurableSet_forall_list Hi fun H hH => hrays (hHi' H hH)).inter
          (t2Graph_measurableSet_eq_pathPrefix (hGa x) q).compl)))
  have hR : MeasurableSet {ω : Config | (cyl ω x q).Nonempty ∧
      (∀ H ∈ Lo, EndsLE (Ga ω x) (H ω) (e₁ ω)) ∧ (∀ H ∈ Hi, EndsLE (Ga ω x) (e₀ ω) (H ω)) ∧
      ∀ H ∈ Lo, ∀ H' ∈ Hi, EndsLE (Ga ω x) (H ω) (H' ω)} :=
    (measurableSet_cyl_nonempty x q).inter
      ((t2Graph_measurableSet_forall_list Lo fun H hH => measurableSet_endsLE_comp hGx (hLo' H hH) he₁).inter
        ((t2Graph_measurableSet_forall_list Hi fun H hH =>
          measurableSet_endsLE_comp hGx he₀ (hHi' H hH)).inter
          (t2Graph_measurableSet_forall_list Lo fun H hH => t2Graph_measurableSet_forall_list Hi fun H' hH' =>
            measurableSet_endsLE_comp hGx (hLo' H hH) (hHi' H' hH'))))
  have key : ∀ ω : Config, IsMetricConfig ω → Ga ω x ∈ rays ω x → (∀ H ∈ Lo, H ω ∈ rays ω x) →
      (∀ H ∈ Hi, H ω ∈ rays ω x) → q ≠ pathPrefix (Ga ω x) q.length →
      ((cyl ω x q ∩ {γ | (∀ H ∈ Lo, EndsLE (Ga ω x) (H ω) γ) ∧ ∀ H ∈ Hi, EndsLE (Ga ω x) γ (H ω)}).Nonempty ↔
        (cyl ω x q).Nonempty ∧ (∀ H ∈ Lo, EndsLE (Ga ω x) (H ω) (e₁ ω)) ∧
          (∀ H ∈ Hi, EndsLE (Ga ω x) (e₀ ω) (H ω)) ∧ ∀ H ∈ Lo, ∀ H' ∈ Hi, EndsLE (Ga ω x) (H ω) (H' ω)) := by
    intro ω hω hE hLr hHr hq
    constructor
    · rintro ⟨γ, hγ, hlo, hhi⟩
      have hne : (cyl ω x q).Nonempty := ⟨γ, hγ⟩
      obtain ⟨⟨-, hmax⟩, ⟨-, hmin⟩⟩ := hext ω hω hne (Ga ω x) hE hq
      exact ⟨hne, fun H hH => (hlo H hH).trans (hmax γ hγ), fun H hH => (hmin γ hγ).trans (hhi H hH),
        fun H hH H' hH' => (hlo H hH).trans (hhi H' hH')⟩
    · rintro ⟨hne, hlo, hhi, hlh⟩
      obtain ⟨⟨h1c, hmax⟩, ⟨h0c, hmin⟩⟩ := hext ω hω hne (Ga ω x) hE hq
      have hEself : Ga ω x ∈ rays ω (Ga ω x 0) := rayArcs_mem_rays_self hE
      have htot : ∀ a b : Ray, a ∈ rays ω x → b ∈ rays ω x →
          EndsLE (Ga ω x) a b ∨ EndsLE (Ga ω x) b a := fun a b ha hb =>
        (endsLE_or_endsLT hω hEself (rayArcs_mem_rays_self ha) (rayArcs_mem_rays_self hb)).imp_right
          EndsLT.endsLE
      obtain ⟨ℓ, hℓ, he₀ℓ, hLoℓ⟩ := t2Graph_exists_max_list (R := EndsLE (Ga ω x))
        (Pr := fun g => g ∈ rays ω x) (fun _ _ _ h1 h2 => h1.trans h2) htot (fun H => H ω) Lo (e₀ ω)
        h0c.1 hLr
      have hℓr : ℓ ∈ rays ω x := by
        rcases hℓ with h | ⟨H, hH, rfl⟩
        · rw [h]; exact h0c.1
        · exact hLr H hH
      have hℓe₁ : EndsLE (Ga ω x) ℓ (e₁ ω) := by
        rcases hℓ with h | ⟨H, hH, rfl⟩
        · rw [h]; exact hmax _ h0c
        · exact hlo H hH
      refine ⟨ℓ, mem_cyl_of_endsLE hω hE hq h0c h1c hℓr he₀ℓ hℓe₁, hLoℓ, fun H' hH' => ?_⟩
      rcases hℓ with h | ⟨H, hH, rfl⟩
      · rw [h]; exact hhi H' hH'
      · exact hlh H hH H' hH'
  have heq : {ω : Config | IsMetricConfig ω ∧ Ga ω x ∈ rays ω x ∧ (∀ H ∈ Lo, H ω ∈ rays ω x) ∧
      (∀ H ∈ Hi, H ω ∈ rays ω x) ∧ q ≠ pathPrefix (Ga ω x) q.length ∧
      (cyl ω x q ∩ {γ | (∀ H ∈ Lo, EndsLE (Ga ω x) (H ω) γ) ∧
        ∀ H ∈ Hi, EndsLE (Ga ω x) γ (H ω)}).Nonempty} =
      {ω : Config | IsMetricConfig ω ∧ Ga ω x ∈ rays ω x ∧ (∀ H ∈ Lo, H ω ∈ rays ω x) ∧
        (∀ H ∈ Hi, H ω ∈ rays ω x) ∧ q ≠ pathPrefix (Ga ω x) q.length} ∩
      {ω : Config | (cyl ω x q).Nonempty ∧
        (∀ H ∈ Lo, EndsLE (Ga ω x) (H ω) (e₁ ω)) ∧ (∀ H ∈ Hi, EndsLE (Ga ω x) (e₀ ω) (H ω)) ∧
        ∀ H ∈ Lo, ∀ H' ∈ Hi, EndsLE (Ga ω x) (H ω) (H' ω)} := by
    ext ω
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨⟨h1, h2, h3, h4, h5⟩, (key ω h1 h2 h3 h4 h5).1 h6⟩
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
      exact ⟨h1, h2, h3, h4, h5, (key ω h1 h2 h3 h4 h5).2 h6⟩
  rw [heq]
  exact hB.inter hR

/-! ### Applicability -/

/-- Applicability and readiness are Borel in `(ω, u)`. -/
theorem measurableSet_applicable_route {P : Measure Config} {a : Plane →L[ℝ] ℝ} {Ga Gb : Config → Vertex → Ray}
    (hGa : IsCanonicalFamily P Ga a) {D : VarData} (hD : IsVarParam P Ga Gb D)
    {F : Config → ℕ → Vertex → Ray} (hF : IsFusionCollection P Ga Gb F) (x : Vertex) (i m : ℕ) :
    MeasurableSet {p : Config × ℝ | LowerApplicable Ga D F p.1 p.2 x i} ∧
      MeasurableSet {p : Config × ℝ | UpperApplicable Ga D F p.1 p.2 x i} ∧
      MeasurableSet {p : Config × ℝ | LevelReady Ga D F p.1 p.2 x m} := by
  have hGx : Measurable fun ω => Ga ω x := measurable_pi_iff.1 hGa.1.1 x
  have hFm : ∀ j, Measurable fun ω => F ω j x := fun j => measurable_pi_iff.2 (hF.1 j x)
  have hσ : ∀ n, Measurable fun ω => D.σ ω n := fun n => measurable_pi_iff.2 (hD.family.ray_measurable n)
  have hτ : ∀ n, Measurable fun p : Config × ℝ => D.τ p.1 n := fun n =>
    (hD.family.param_measurable n).comp measurable_fst
  have hlow : ∀ j, MeasurableSet {p : Config × ℝ | LowerApplicable Ga D F p.1 p.2 x j} := by
    intro j
    have : {p : Config × ℝ | LowerApplicable Ga D F p.1 p.2 x j} = ⋃ n, ({p : Config × ℝ | D.τ p.1 n < p.2} ∩
        {p : Config × ℝ | EndsLE (Ga p.1 x) (F p.1 j x) (D.σ p.1 n)}) := by
      ext p
      simp only [LowerApplicable, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    rw [this]
    exact MeasurableSet.iUnion fun n => (measurableSet_lt (hτ n) measurable_snd).inter
      (measurableSet_endsLE_comp (hGx.comp measurable_fst) ((hFm j).comp measurable_fst)
        ((hσ n).comp measurable_fst))
  have hup : ∀ j, MeasurableSet {p : Config × ℝ | UpperApplicable Ga D F p.1 p.2 x j} := by
    intro j
    have : {p : Config × ℝ | UpperApplicable Ga D F p.1 p.2 x j} = ⋃ n, ({p : Config × ℝ | p.2 < D.τ p.1 n} ∩
        {p : Config × ℝ | EndsLE (Ga p.1 x) (D.σ p.1 n) (F p.1 j x)}) := by
      ext p
      simp only [UpperApplicable, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    rw [this]
    exact MeasurableSet.iUnion fun n => (measurableSet_lt measurable_snd (hτ n)).inter
      (measurableSet_endsLE_comp (hGx.comp measurable_fst) ((hσ n).comp measurable_fst)
        ((hFm j).comp measurable_fst))
  have hpre : ∀ j, MeasurableSet {p : Config × ℝ | pathPrefix (Ga p.1 x) m ≠ pathPrefix (F p.1 j x) m} :=
    fun j => (t2Graph_measurableSet_pathPrefix_eq (f := fun p : Config × ℝ => Ga p.1 x)
      (g := fun p : Config × ℝ => F p.1 j x) (fun k => (measurable_pi_iff.1 hGx k).comp measurable_fst)
      (fun k => (hF.1 j x k).comp measurable_fst) m).compl
  refine ⟨hlow i, hup i, ?_⟩
  have : {p : Config × ℝ | LevelReady Ga D F p.1 p.2 x m} = ⋃ i₁ : ℕ, ⋃ i₂ : ℕ,
      ({p : Config × ℝ | i₁ ≤ m ∧ i₂ ≤ m} ∩ {p : Config × ℝ | LowerApplicable Ga D F p.1 p.2 x i₁} ∩
        {p : Config × ℝ | UpperApplicable Ga D F p.1 p.2 x i₂} ∩
        {p : Config × ℝ | pathPrefix (Ga p.1 x) m ≠ pathPrefix (F p.1 i₁ x) m} ∩
        {p : Config × ℝ | pathPrefix (Ga p.1 x) m ≠ pathPrefix (F p.1 i₂ x) m}) := by
    ext p
    simp only [LevelReady, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨i₁, hi₁, i₂, hi₂, h1, h2, h3, h4⟩
      exact ⟨i₁, i₂, ⟨⟨⟨⟨hi₁, hi₂⟩, h1⟩, h2⟩, h3⟩, h4⟩
    · rintro ⟨i₁, i₂, ⟨⟨⟨⟨hi₁, hi₂⟩, h1⟩, h2⟩, h3⟩, h4⟩
      exact ⟨i₁, hi₁, i₂, hi₂, h1, h2, h3, h4⟩
  rw [this]
  exact MeasurableSet.iUnion fun i₁ => MeasurableSet.iUnion fun i₂ =>
    ((((MeasurableSet.const _).inter (hlow i₁)).inter (hup i₂)).inter (hpre i₁)).inter (hpre i₂)

end AhlbergHoffman.A2.PartE
