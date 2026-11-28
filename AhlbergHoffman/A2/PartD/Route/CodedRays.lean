/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.PartD.Route.CylinderMax
public import AhlbergHoffman.A2.PartD.Route.EndOrderMeasurable
public import AhlbergHoffman.A2.PartD.Route.RayMeasurability

/-!
# Recovering cocycles of all-root families

Pathwise on the metric event, the Busemann function of an
all-root coalescent family is a dominated additive recovering cocycle whose tight successors are the
first steps of the family; the arrows are compatible and generate the family.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace AhlbergHoffman.A2.PartD

open AhlbergHoffman AhlbergHoffman.A2

/-- **The recovering cocycle of an all-root coalescent family.** -/
theorem isRecovering_of_isAllRootFamily_proof {ω : Config} (hω : IsMetricConfig ω)
    {H : ℤ × ℤ → ℕ → ℤ × ℤ} (hH : IsAllRootFamily ω H) {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : IsBusemann ω (H 0) B) :
    IsCocycle B ∧ IsDominated ω B ∧ IsRecovering ω B ∧ (∀ x, IsTightSuccessor ω B x (H x 1)) ∧
      (∀ x k, H (H x 1) k = H x (k + 1)) ∧
      ∀ x, arrowPath (fun y => H y 1 - y) x = H x := by
  obtain ⟨hmem, hcoal⟩ := hH
  obtain ⟨hBus, hcomp, htight⟩ := PartA.coalescing_family_busemann hω hmem hcoal hB
  have hcomp1 : ∀ x k, H (H x 1) k = H x (k + 1) := fun x k => by
    simpa [Nat.add_comm] using hcomp x 1 k
  have hts : ∀ x, IsTightSuccessor ω B x (H x 1) := fun x => (htight x _).2 rfl
  refine ⟨isCocycle_of_isBusemann hB, isDominated_of_isBusemann hB,
    PartA.isRecovering_of_isBusemann hω (hmem 0) hB, hts, hcomp1, fun x => ?_⟩
  funext k
  induction k with
  | zero => simp [arrowPath_zero, (hmem x).1]
  | succ k ih =>
      rw [arrowPath_succ, ih]
      simp only [add_sub_cancel]
      have h2 := hcomp x k 1
      rw [add_comm k 1] at h2
      simpa [Nat.add_comm] using h2

/-! ### Coded isolated rays -/

theorem codedRays_pathPrefix_take {g h : ℕ → ℤ × ℤ} {k j : ℕ} (hjk : j ≤ k)
    (hgh : pathPrefix g k = pathPrefix h k) : pathPrefix g j = pathPrefix h j := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < k := by rw [length_pathPrefix] at h1; omega
  have := List.getElem_of_eq hgh (by rw [length_pathPrefix]; exact hi)
  simpa [getElem_pathPrefix] using this

theorem codedRays_mem_cyl_of_pathPrefix {ω : Config} {v : ℤ × ℤ} {g g' : ℕ → ℤ × ℤ} {Q : List (ℤ × ℤ)}
    {k : ℕ} (hg : g ∈ cyl ω v Q) (hk : Q.length ≤ k) (hg' : g' ∈ cyl ω v (pathPrefix g k)) :
    g' ∈ cyl ω v Q := by
  refine ⟨hg'.1, fun i hi => ?_⟩
  have h1 := hg'.2 i (by rw [length_pathPrefix]; omega)
  rw [h1, getElem_pathPrefix, hg.2 i hi]

theorem codedRays_pathPrefix_of_mem_cyl {ω : Config} {v : ℤ × ℤ} {g : ℕ → ℤ × ℤ} {Q : List (ℤ × ℤ)}
    (hg : g ∈ cyl ω v Q) : pathPrefix g Q.length = Q := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [getElem_pathPrefix, hg.2 i h2]

/-- A `k`-good ray equals the coded cylinder maximum of its prefix. -/
theorem codedRays_eq_of_isGoodRay {ω : Config} (hω : IsMetricConfig ω) {E g G : ℕ → ℤ × ℤ} {k : ℕ}
    (hE : E ∈ rays ω 0) (hg : IsGoodRay E ω 0 k g) (hGc : G ∈ cyl ω 0 (pathPrefix g k))
    (h1 : EndsLE E g G) : g = G := by
  have h2 : EndsLE E G g := hg.2.2 G hGc
  have hG : G ∈ rays ω 0 := hGc.1
  rcases h1 with hc | hc | hc
  · exact eq_of_coalesce_of_mem_rays hω hg.1 hG hc
  · exfalso
    exact hg.2.1 (by rw [eq_of_coalesce_of_mem_rays hω hg.1 hE hc])
  · obtain ⟨-, -, hEG⟩ := PartA.endsCCW_pairwise_ne hc
    rcases h2 with hc2 | hc2 | hc2
    · exact (eq_of_coalesce_of_mem_rays hω hG hg.1 hc2).symm
    · exact absurd (eq_of_coalesce_of_mem_rays hω hG hE hc2) (Ne.symm hEG)
    · exact absurd hc2 (EndsCCW.not_swap hc)

/-- The part of the cut order used: a coded ray's `k`-goodness is monotone in `k`. -/
theorem codedRays_isGoodRay_of_le {ω : Config} {E G : ℕ → ℤ × ℤ} {Q : List (ℤ × ℤ)} {k : ℕ}
    (hGc : G ∈ cyl ω 0 Q) (hne : Q ≠ pathPrefix E Q.length)
    (hmax : ∀ g ∈ cyl ω 0 Q, EndsLE E g G) (hk : Q.length ≤ k) : IsGoodRay E ω 0 k G := by
  refine ⟨hGc.1, fun h => hne ?_, fun g' hg' => hmax g' (codedRays_mem_cyl_of_pathPrefix hGc hk hg')⟩
  have h' := codedRays_pathPrefix_take hk h
  rwa [codedRays_pathPrefix_of_mem_cyl hGc] at h'

theorem codedRays_measurableSet_pathPrefix_eq {α : Type*} [MeasurableSpace α] {f : α → ℕ → ℤ × ℤ}
    (hf : ∀ k, Measurable fun a => f a k) (Q : List (ℤ × ℤ)) :
    MeasurableSet {a | pathPrefix (f a) Q.length = Q} := by
  have : {a | pathPrefix (f a) Q.length = Q} =
      ⋂ i : Fin Q.length, {a | f a (i + 1) = Q[i]} := by
    ext a
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h i
      have := List.getElem_of_eq h (by rw [length_pathPrefix]; exact i.2)
      simpa [getElem_pathPrefix] using this
    · intro h
      apply List.ext_getElem (by simp)
      intro i h1 h2
      rw [getElem_pathPrefix]
      exact h ⟨i, h2⟩
  rw [this]
  exact MeasurableSet.iInter fun i => (hf _) (measurableSet_singleton Q[(i : ℕ)])

open Classical in
/-- Borel selection of a pair of coded ccw-isolated rays satisfying a Borel relation `R`. -/
theorem codedRays_select (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {r : Plane →L[ℝ] ℝ} {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hGm : IsCanonicalFamily P Gm r)
    (R : Config → (ℕ → ℤ × ℤ) → (ℕ → ℤ × ℤ) → Prop)
    (hR : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) | R p.1 p.2.1 p.2.2})
    (hiso : ∀ᵐ ω ∂P, ∃ (g₁ g₂ : ℕ → ℤ × ℤ) (k₁ k₂ : ℕ), IsGoodRay (Gm ω 0) ω 0 k₁ g₁ ∧
      IsGoodRay (Gm ω 0) ω 0 k₂ g₂ ∧ R ω g₁ g₂) :
    ∃ (a0 b0 : Config → ℕ → ℤ × ℤ) (K0 : Config → ℕ),
      (∀ i, Measurable fun ω => a0 ω i) ∧ (∀ i, Measurable fun ω => b0 ω i) ∧ Measurable K0 ∧
      ∀ᵐ ω ∂P, R ω (a0 ω) (b0 ω) ∧ ∀ k : ℕ, 1 ≤ k → K0 ω ≤ k →
        IsGoodRay (Gm ω 0) ω 0 k (a0 ω) ∧ IsGoodRay (Gm ω 0) ω 0 k (b0 ω) := by
  obtain ⟨gmax, hgm, hgmax⟩ := exists_measurable_cylMax_proof P hP hGm
  obtain ⟨pr, hpr⟩ := exists_surjective_nat (List (ℤ × ℤ) × List (ℤ × ℤ))
  have hG0 : Measurable fun ω => Gm ω 0 := (measurable_pi_apply 0).comp hGm.1.1
  have hG0k : ∀ k, Measurable fun ω => Gm ω 0 k := fun k => (measurable_pi_apply k).comp hG0
  let Valid : List (ℤ × ℤ) → Config → Prop := fun Q ω =>
    (cyl ω 0 Q).Nonempty ∧ Q ≠ pathPrefix (Gm ω 0) Q.length
  have hvalid : ∀ Q, MeasurableSet {ω | Valid Q ω} := by
    intro Q
    have h1 := measurableSet_setOf_exists_ray_prefix 0 Q
    have h2 := (codedRays_measurableSet_pathPrefix_eq hG0k Q).compl
    refine (h1.inter h2).congr ?_
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_compl_iff, Valid]
    constructor
    · rintro ⟨⟨g, hg, h⟩, h'⟩
      exact ⟨⟨g, hg, h⟩, fun h'' => h' h''.symm⟩
    · rintro ⟨⟨g, hg, h⟩, h'⟩
      exact ⟨⟨g, hg, h⟩, fun h'' => h' h''.symm⟩
  let W : ℕ → Config → Prop := fun n ω => Valid (pr n).1 ω ∧ Valid (pr n).2 ω ∧
    R ω (gmax 0 (pr n).1 ω) (gmax 0 (pr n).2 ω)
  have hgm' : ∀ Q, Measurable fun ω => gmax 0 Q ω := fun Q => measurable_pi_iff.2 (hgm 0 Q)
  have hW : ∀ n, MeasurableSet {ω | W n ω} := by
    intro n
    have hm : Measurable fun ω => (ω, gmax 0 (pr n).1 ω, gmax 0 (pr n).2 ω) :=
      measurable_id.prodMk ((hgm' _).prodMk (hgm' _))
    exact ((hvalid _).inter (hvalid _)).inter (hm hR) |>.congr (by
      ext ω; simp only [mem_inter_iff, mem_ofPred_eq, W, and_assoc]; rfl)
  let E : Set Config := ⋃ n, {ω | W n ω}
  have hE : MeasurableSet E := MeasurableSet.iUnion hW
  let p : ℕ → Config → Prop := fun n ω => W n ω ∨ (ω ∉ E ∧ n = 0)
  have hp : ∀ n, MeasurableSet {ω | p n ω} := fun n => by
    refine (hW n).union ?_
    by_cases hn : n = 0
    · have : {ω | ω ∉ E ∧ n = 0} = Eᶜ := by ext ω; simp [hn]
      have h2 : MeasurableSet {ω | ω ∉ E ∧ n = 0} := by rw [this]; exact hE.compl
      exact h2
    · have : {ω | ω ∉ E ∧ n = 0} = ∅ := by ext ω; simp [hn]
      have h2 : MeasurableSet {ω | ω ∉ E ∧ n = 0} := by rw [this]; exact MeasurableSet.empty
      exact h2
  have htot : ∀ ω, ∃ n, p n ω := by
    intro ω
    by_cases hω : ω ∈ E
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hω
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr ⟨hω, rfl⟩⟩
  let idx : Config → ℕ := fun ω => Nat.find (htot ω)
  have ha : Measurable fun ω => gmax 0 (pr (idx ω)).1 ω :=
    Measurable.find (f := fun n ω => gmax 0 (pr n).1 ω) (fun n => hgm' _) hp htot
  have hb : Measurable fun ω => gmax 0 (pr (idx ω)).2 ω :=
    Measurable.find (f := fun n ω => gmax 0 (pr n).2 ω) (fun n => hgm' _) hp htot
  have hK : Measurable fun ω => max (pr (idx ω)).1.length (pr (idx ω)).2.length :=
    Measurable.find (f := fun n (_ : Config) => max (pr n).1.length (pr n).2.length)
      (fun n => measurable_const) hp htot
  refine ⟨fun ω => gmax 0 (pr (idx ω)).1 ω, fun ω => gmax 0 (pr (idx ω)).2 ω,
    fun ω => max (pr (idx ω)).1.length (pr (idx ω)).2.length,
    fun i => (measurable_pi_apply i).comp ha, fun i => (measurable_pi_apply i).comp hb, hK, ?_⟩
  filter_upwards [hiso, ae_isMetricConfig P hP, hgmax, hGm.1.2.1] with ω hiso' hω hmax hrays
  obtain ⟨g₁, g₂, k₁, k₂, hg₁, hg₂, hRg⟩ := hiso'
  have hv : ∀ {g : ℕ → ℤ × ℤ} {k : ℕ}, IsGoodRay (Gm ω 0) ω 0 k g →
      Valid (pathPrefix g k) ω ∧ g = gmax 0 (pathPrefix g k) ω := by
    intro g k hg
    have hV : Valid (pathPrefix g k) ω :=
      ⟨⟨g, mem_cyl_pathPrefix hg.1 k⟩, by rw [length_pathPrefix]; exact hg.2.1⟩
    obtain ⟨hmem, hle⟩ := hmax 0 _ hV.1 hV.2
    exact ⟨hV, codedRays_eq_of_isGoodRay hω (hrays 0) hg hmem
      (hle g (mem_cyl_pathPrefix hg.1 k))⟩
  obtain ⟨hV₁, e₁⟩ := hv hg₁
  obtain ⟨hV₂, e₂⟩ := hv hg₂
  obtain ⟨n, hn⟩ := hpr (pathPrefix g₁ k₁, pathPrefix g₂ k₂)
  have hWn : W n ω := by
    simp only [W, hn]
    refine ⟨hV₁, hV₂, ?_⟩
    rw [← e₁, ← e₂]
    exact hRg
  have hωE : ω ∈ E := mem_iUnion.2 ⟨n, hWn⟩
  have hpidx : p (idx ω) ω := Nat.find_spec (htot ω)
  have hWi : W (idx ω) ω := by
    rcases hpidx with h | ⟨h, -⟩
    · exact h
    · exact absurd hωE h
  obtain ⟨hVa, hVb, hRab⟩ := hWi
  refine ⟨hRab, fun k hk hKk => ?_⟩
  obtain ⟨hmema, hlea⟩ := hmax 0 _ hVa.1 hVa.2
  obtain ⟨hmemb, hleb⟩ := hmax 0 _ hVb.1 hVb.2
  exact ⟨codedRays_isGoodRay_of_le hmema hVa.2 hlea (le_trans (le_max_left _ _) hKk),
    codedRays_isGoodRay_of_le hmemb hVb.2 hleb (le_trans (le_max_right _ _) hKk)⟩

/-! ### The first two coded rays and the bracketing rays -/

private theorem codedRays_ccw_set {X : Type*} [MeasurableSpace X] {f₁ f₂ f₃ : X → ℕ → ℤ × ℤ}
    (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃) :
    MeasurableSet {x | EndsCCW (f₁ x) (f₂ x) (f₃ x)} :=
  (h₁.prodMk (h₂.prodMk h₃)) measurableSet_endsCCW

private theorem codedRays_coalesce_set {X : Type*} [MeasurableSpace X] {f₁ f₂ : X → ℕ → ℤ × ℤ}
    (h₁ : Measurable f₁) (h₂ : Measurable f₂) :
    MeasurableSet {x | Coalesce (f₁ x) (f₂ x)} :=
  (h₁.prodMk h₂) measurableSet_coalesce

/-- **The first two coded ccw-isolated rays**, conditional form: the existence of two ccw-isolated rays of
`𝒪_J(0)` with distinct ends (the strict bracketing of `F_ω`, together with the comparison of the cut order with the
order of `𝒪_J`) is taken as the hypothesis `hiso`; the Borel selection of the first two coded such rays is proved. -/
theorem exists_firstTwoCodedRays_of (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (hiso : ∀ᵐ ω ∂P, ∃ (g₁ g₂ : ℕ → ℤ × ℤ) (k₁ k₂ : ℕ), IsGoodRay (Gm ω 0) ω 0 k₁ g₁ ∧
      IsGoodRay (Gm ω 0) ω 0 k₂ g₂ ∧ EndsCCW (Ga ω 0) g₁ (Gb ω 0) ∧ EndsCCW (Ga ω 0) g₂ (Gb ω 0) ∧
        EndsLT (Gm ω 0) g₁ g₂) :
    ∃ (a0 b0 : Config → ℕ → ℤ × ℤ) (K0 : Config → ℕ),
      (∀ i, Measurable fun ω => a0 ω i) ∧ (∀ i, Measurable fun ω => b0 ω i) ∧ Measurable K0 ∧
      ∀ᵐ ω ∂P, EndsCCW (Ga ω 0) (a0 ω) (Gb ω 0) ∧ EndsCCW (Ga ω 0) (b0 ω) (Gb ω 0) ∧
        EndsLT (Gm ω 0) (a0 ω) (b0 ω) ∧
        ∀ k : ℕ, 1 ≤ k → K0 ω ≤ k →
          IsGoodRay (Gm ω 0) ω 0 k (a0 ω) ∧ IsGoodRay (Gm ω 0) ω 0 k (b0 ω) := by
  have hA : Measurable fun ω => Ga ω 0 := (measurable_pi_apply 0).comp hGa.1.1
  have hB : Measurable fun ω => Gb ω 0 := (measurable_pi_apply 0).comp hGb.1.1
  have hM : Measurable fun ω => Gm ω 0 := (measurable_pi_apply 0).comp hGm.1.1
  have hf1 : Measurable fun p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) => p.2.1 :=
    measurable_fst.comp measurable_snd
  have hf2 : Measurable fun p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) => p.2.2 :=
    measurable_snd.comp measurable_snd
  have hAp : Measurable fun p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) => Ga p.1 0 := hA.comp measurable_fst
  have hBp : Measurable fun p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) => Gb p.1 0 := hB.comp measurable_fst
  have hMp : Measurable fun p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) => Gm p.1 0 := hM.comp measurable_fst
  obtain ⟨a0, b0, K0, ha, hb, hK, hae⟩ := codedRays_select P hP hGm
    (fun ω g₁ g₂ => EndsCCW (Ga ω 0) g₁ (Gb ω 0) ∧ EndsCCW (Ga ω 0) g₂ (Gb ω 0) ∧
      EndsLT (Gm ω 0) g₁ g₂)
    (by
      have : {p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) | EndsLT (Gm p.1 0) p.2.1 p.2.2} =
          ({p | Coalesce p.2.1 (Gm p.1 0)} ∩ {p | Coalesce p.2.2 (Gm p.1 0)}ᶜ) ∪
            {p | EndsCCW (Gm p.1 0) p.2.1 p.2.2} := by
        ext p; simp [EndsLT]
      have h2 : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) | EndsLT (Gm p.1 0) p.2.1 p.2.2} := by
        rw [this]
        exact ((codedRays_coalesce_set hf1 hMp).inter (codedRays_coalesce_set hf2 hMp).compl).union
          (codedRays_ccw_set hMp hf1 hf2)
      exact (codedRays_ccw_set hAp hf1 hBp).inter ((codedRays_ccw_set hAp hf2 hBp).inter h2))
    (by
      filter_upwards [hiso] with ω ⟨g₁, g₂, k₁, k₂, h1, h2, h3, h4, h5⟩
      exact ⟨g₁, g₂, k₁, k₂, h1, h2, h3, h4, h5⟩)
  refine ⟨a0, b0, K0, ha, hb, hK, ?_⟩
  filter_upwards [hae] with ω ⟨⟨h1, h2, h3⟩, h4⟩
  exact ⟨h1, h2, h3, h4⟩

/-- **Bracketing rays**, conditional form: the existence of ccw-isolated rays of `𝒪_J(0)` strictly on both sides of
`H 0` (density of isolated rays on both sides) is taken as the hypothesis `hiso`. -/
theorem exists_borel_bracketing_rays_of (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {a b : Plane →L[ℝ] ℝ} {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : IsCanonicalFamily P Ga a) (hGb : IsCanonicalFamily P Gb b) (hGm : IsCanonicalFamily P Gm (-a))
    (H : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hHm : ∀ x k, Measurable fun ω => H ω x k)
    (hiso : ∀ᵐ ω ∂P, ∃ (g₁ g₂ : ℕ → ℤ × ℤ) (k₁ k₂ : ℕ), IsGoodRay (Gm ω 0) ω 0 k₁ g₁ ∧
      IsGoodRay (Gm ω 0) ω 0 k₂ g₂ ∧ EndsCCW (Ga ω 0) g₁ (H ω 0) ∧ EndsCCW (H ω 0) g₂ (Gb ω 0)) :
    ∃ (gm gp : Config → ℕ → ℤ × ℤ) (Kh : Config → ℕ), (∀ k, Measurable fun ω => gm ω k) ∧
      (∀ k, Measurable fun ω => gp ω k) ∧ Measurable Kh ∧
      ∀ᵐ ω ∂P, EndsCCW (Ga ω 0) (gm ω) (H ω 0) ∧ EndsCCW (H ω 0) (gp ω) (Gb ω 0) ∧
        IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gm ω) ∧ IsGoodRay (Gm ω 0) ω 0 (Kh ω) (gp ω) := by
  have hA : Measurable fun ω => Ga ω 0 := (measurable_pi_apply 0).comp hGa.1.1
  have hB : Measurable fun ω => Gb ω 0 := (measurable_pi_apply 0).comp hGb.1.1
  have hH : Measurable fun ω => H ω 0 := measurable_pi_iff.2 (hHm 0)
  have hf1 : Measurable fun p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) => p.2.1 :=
    measurable_fst.comp measurable_snd
  have hf2 : Measurable fun p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) => p.2.2 :=
    measurable_snd.comp measurable_snd
  have hAp : Measurable fun p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) => Ga p.1 0 := hA.comp measurable_fst
  have hBp : Measurable fun p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) => Gb p.1 0 := hB.comp measurable_fst
  have hHp : Measurable fun p : Config × (ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) => H p.1 0 := hH.comp measurable_fst
  obtain ⟨a0, b0, K0, ha, hb, hK, hae⟩ := codedRays_select P hP hGm
    (fun ω g₁ g₂ => EndsCCW (Ga ω 0) g₁ (H ω 0) ∧ EndsCCW (H ω 0) g₂ (Gb ω 0))
    ((codedRays_ccw_set hAp hf1 hHp).inter (codedRays_ccw_set hHp hf2 hBp)
      |>.congr (by ext; simp only [mem_inter_iff, mem_ofPred_eq]))
    (by
      filter_upwards [hiso] with ω ⟨g₁, g₂, k₁, k₂, h1, h2, h3, h4⟩
      exact ⟨g₁, g₂, k₁, k₂, h1, h2, h3, h4⟩)
  refine ⟨a0, b0, fun ω => max 1 (K0 ω), ha, hb, measurable_const.max hK, ?_⟩
  filter_upwards [hae] with ω ⟨⟨h1, h2⟩, h4⟩
  obtain ⟨h5, h6⟩ := h4 (max 1 (K0 ω)) (le_max_left _ _) (le_max_right _ _)
  exact ⟨h1, h2, h5, h6⟩

end AhlbergHoffman.A2.PartD
