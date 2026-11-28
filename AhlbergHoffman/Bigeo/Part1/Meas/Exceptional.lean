/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part1.Meas.Busemann
public import AhlbergHoffman.Bigeo.Part1.BigeoEventMeasAux
public import AhlbergHoffman.Infra.Analytic.NullMeasurable

/-!
# Null-measurability of the exceptional non-coalescence event

The bad event of `ae_prod_coalesce_of_exceptional` is the projection of a Borel subset of a product of
Polish spaces, hence analytic, hence null-measurable for `P ⊗ P`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace AhlbergHoffman.Bigeo.Part1

open AhlbergHoffman AhlbergHoffman.Bigeo

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- Measurable-set criterion for membership of a path in `rays`. -/
theorem measurableSet_mem_rays {Y : Type*} [MeasurableSpace Y] {φ : Y → Config}
    {G : Y → ℕ → ℤ × ℤ} (hφ : Measurable φ) (hG : Measurable G) (x : ℤ × ℤ) :
    MeasurableSet {y | G y ∈ rays (φ y) x} := by
  have h0 : MeasurableSet {y | G y 0 = x} :=
    ((measurable_pi_apply 0).comp hG) (MeasurableSet.of_discrete (s := {x}))
  have h1 : MeasurableSet {y | IsRay (φ y) (G y)} := (hφ.prodMk hG) measurableSet_isRay
  exact h0.inter h1

theorem measurableSet_linear {Y : Type*} [MeasurableSpace Y] {φ : Y → Config}
    {G : Y → ℕ → ℤ × ℤ} {R : Y → Plane →L[ℝ] ℝ} (hφ : Measurable φ) (hG : Measurable G)
    (hR : Measurable R) : MeasurableSet {y | BusemannLinearTo (φ y) (G y) (R y)} :=
  (hφ.prodMk (hG.prodMk hR)) measurableSet_busemannLinearTo

theorem measurable_busDiff {Y : Type*} [MeasurableSpace Y] {φ : Y → Config}
    {G : Y → ℕ → ℤ × ℤ} (hφ : Measurable φ) (hG : Measurable G) (a b : ℤ × ℤ) (k : ℕ) :
    Measurable fun y => (passageTime (φ y) a (G y k) : ℝ) - passageTime (φ y) b (G y k) := by
  have h : ∀ z : ℤ × ℤ, Measurable fun y => (passageTime (φ y) z (G y k) : ℝ) :=
    fun z => measurable_two_coords (fun ω a b => (passageTime ω a b : ℝ))
      (fun a b => Shape.measurable_passageTime_real a b) hφ measurable_const
      ((measurable_pi_apply k).comp hG)
  exact (h a).sub (h b)

theorem not_tendsto_zero_iff (u : ℕ → ℝ) :
    ¬ Tendsto u atTop (𝓝 0) ↔ ∃ m : ℕ, ∀ N : ℕ, ∃ k, N ≤ k ∧ 1 / ((m : ℝ) + 1) ≤ |u k| := by
  rw [Metric.tendsto_atTop]
  push Not
  constructor
  · rintro ⟨ε, hε, H⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ⟨m, fun N => ?_⟩
    obtain ⟨k, hk, hk2⟩ := H N
    exact ⟨k, hk, by rw [Real.dist_eq, sub_zero] at hk2; exact hm.le.trans hk2⟩
  · rintro ⟨m, H⟩
    refine ⟨1 / ((m : ℝ) + 1), by positivity, fun N => ?_⟩
    obtain ⟨k, hk, hk2⟩ := H N
    exact ⟨k, hk, by rw [Real.dist_eq, sub_zero]; exact hk2⟩

/-- Two rays with distinct Busemann functions: the difference of some increment sequences does not
tend to `0`. -/
theorem busemann_ne_iff {ω : Config} {g h : ℕ → ℤ × ℤ} {ρ : Plane →L[ℝ] ℝ}
    (hg : BusemannLinearTo ω g ρ) (hh : BusemannLinearTo ω h ρ) :
    (∃ Bg Bh : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g Bg ∧ IsBusemann ω h Bh ∧ Bg ≠ Bh) ↔
      ∃ a b : ℤ × ℤ, ¬ Tendsto (fun k => ((passageTime ω a (g k) : ℝ) - passageTime ω b (g k)) -
        ((passageTime ω a (h k) : ℝ) - passageTime ω b (h k))) atTop (𝓝 0) := by
  obtain ⟨Bg, hBg, -⟩ := hg
  obtain ⟨Bh, hBh, -⟩ := hh
  constructor
  · rintro ⟨Cg, Ch, hCg, hCh, hne⟩
    by_contra hcon
    push Not at hcon
    apply hne
    funext a b
    have h1 := (hCg a b).sub (hCh a b)
    have h2 := hcon a b
    have := tendsto_nhds_unique h1 h2
    linarith
  · rintro ⟨a, b, hn⟩
    refine ⟨Bg, Bh, hBg, hBh, fun heq => hn ?_⟩
    have h1 := (hBg a b).sub (hBh a b)
    rw [heq, sub_self] at h1
    exact h1

/-- The forking condition on `(ω, g, h, ρ)`. -/
def ForkCond (ω : Config) (g h : ℕ → ℤ × ℤ) (ρ : Plane →L[ℝ] ℝ) : Prop :=
  (∃ x : ℤ × ℤ, g ∈ rays ω x ∧ h ∈ rays ω x ∧ g ≠ h ∧
        BusemannLinearTo ω g ρ ∧ BusemannLinearTo ω h ρ) ∨
      ∃ x y : ℤ × ℤ, g ∈ rays ω x ∧ h ∈ rays ω y ∧
        BusemannLinearTo ω g ρ ∧ BusemannLinearTo ω h ρ ∧
          ∃ Bg Bh : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g Bg ∧ IsBusemann ω h Bh ∧ Bg ≠ Bh

/-- The non-coalescence condition on `(ω, g, h, ρ)`. -/
def NonCoalCond (ω : Config) (g h : ℕ → ℤ × ℤ) (ρ : Plane →L[ℝ] ℝ) : Prop :=
  ∃ x y : ℤ × ℤ, g ∈ rays ω x ∧ h ∈ rays ω y ∧
    BusemannLinearTo ω g ρ ∧ BusemannLinearTo ω h ρ ∧ ¬ R418.Coalesce g h

/-- The ambient space `(ω, g, h, ρ)`. -/
abbrev ExcQ : Type := Config × ((ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ) × (Plane →L[ℝ] ℝ))

theorem measurableSet_forkCond :
    MeasurableSet {q : ExcQ | ForkCond q.1 q.2.1 q.2.2.1 q.2.2.2} := by
  have hφ : Measurable fun q : ExcQ => q.1 := measurable_fst
  have hg : Measurable fun q : ExcQ => q.2.1 := measurable_fst.comp measurable_snd
  have hh : Measurable fun q : ExcQ => q.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hρ : Measurable fun q : ExcQ => q.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hlg := measurableSet_linear hφ hg hρ
  have hlh := measurableSet_linear hφ hh hρ
  have hne : MeasurableSet {q : ExcQ | q.2.1 ≠ q.2.2.1} := by
    have : {q : ExcQ | q.2.1 ≠ q.2.2.1} = ⋃ n : ℕ, {q : ExcQ | q.2.1 n ≠ q.2.2.1 n} := by
      ext q; simp [Function.ne_iff]
    rw [this]
    refine MeasurableSet.iUnion fun n => ?_
    exact (((measurable_pi_apply n).comp hg).prodMk ((measurable_pi_apply n).comp hh))
      (MeasurableSet.of_discrete (s := {p : (ℤ × ℤ) × (ℤ × ℤ) | p.1 ≠ p.2}))
  have hi : MeasurableSet {q : ExcQ | ∃ x : ℤ × ℤ, q.2.1 ∈ rays q.1 x ∧ q.2.2.1 ∈ rays q.1 x ∧
      q.2.1 ≠ q.2.2.1 ∧ BusemannLinearTo q.1 q.2.1 q.2.2.2 ∧
        BusemannLinearTo q.1 q.2.2.1 q.2.2.2} := by
    have : {q : ExcQ | ∃ x : ℤ × ℤ, q.2.1 ∈ rays q.1 x ∧ q.2.2.1 ∈ rays q.1 x ∧
      q.2.1 ≠ q.2.2.1 ∧ BusemannLinearTo q.1 q.2.1 q.2.2.2 ∧
        BusemannLinearTo q.1 q.2.2.1 q.2.2.2} = ⋃ x : ℤ × ℤ,
        ({q : ExcQ | q.2.1 ∈ rays q.1 x} ∩ {q : ExcQ | q.2.2.1 ∈ rays q.1 x} ∩
          {q : ExcQ | q.2.1 ≠ q.2.2.1} ∩ {q : ExcQ | BusemannLinearTo q.1 q.2.1 q.2.2.2} ∩
          {q : ExcQ | BusemannLinearTo q.1 q.2.2.1 q.2.2.2}) := by
      ext q; simp [and_assoc]
    rw [this]
    exact MeasurableSet.iUnion fun x =>
      ((((measurableSet_mem_rays hφ hg x).inter (measurableSet_mem_rays hφ hh x)).inter hne).inter
        hlg).inter hlh
  have hii : MeasurableSet {q : ExcQ | ∃ x y : ℤ × ℤ, q.2.1 ∈ rays q.1 x ∧ q.2.2.1 ∈ rays q.1 y ∧
      BusemannLinearTo q.1 q.2.1 q.2.2.2 ∧ BusemannLinearTo q.1 q.2.2.1 q.2.2.2 ∧
        ∃ Bg Bh : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann q.1 q.2.1 Bg ∧ IsBusemann q.1 q.2.2.1 Bh ∧
          Bg ≠ Bh} := by
    let N : Set ExcQ := ⋃ a : ℤ × ℤ, ⋃ b : ℤ × ℤ, ⋃ m : ℕ, ⋂ N : ℕ, ⋃ k : ℕ, ⋃ _ : N ≤ k,
      {q : ExcQ | 1 / ((m : ℝ) + 1) ≤ |((passageTime q.1 a (q.2.1 k) : ℝ) -
        passageTime q.1 b (q.2.1 k)) - ((passageTime q.1 a (q.2.2.1 k) : ℝ) -
        passageTime q.1 b (q.2.2.1 k))|}
    have hN : MeasurableSet N := by
      refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
        MeasurableSet.iUnion fun m => MeasurableSet.iInter fun N =>
          MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => ?_
      exact measurableSet_le measurable_const
        (continuous_abs.measurable.comp ((measurable_busDiff hφ hg a b k).sub
          (measurable_busDiff hφ hh a b k)))
    have : {q : ExcQ | ∃ x y : ℤ × ℤ, q.2.1 ∈ rays q.1 x ∧ q.2.2.1 ∈ rays q.1 y ∧
      BusemannLinearTo q.1 q.2.1 q.2.2.2 ∧ BusemannLinearTo q.1 q.2.2.1 q.2.2.2 ∧
        ∃ Bg Bh : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann q.1 q.2.1 Bg ∧ IsBusemann q.1 q.2.2.1 Bh ∧
          Bg ≠ Bh} = ⋃ x : ℤ × ℤ, ⋃ y : ℤ × ℤ,
        ({q : ExcQ | q.2.1 ∈ rays q.1 x} ∩ {q : ExcQ | q.2.2.1 ∈ rays q.1 y} ∩
          {q : ExcQ | BusemannLinearTo q.1 q.2.1 q.2.2.2} ∩
          {q : ExcQ | BusemannLinearTo q.1 q.2.2.1 q.2.2.2} ∩ N) := by
      ext q
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, N, mem_iInter]
      constructor
      · rintro ⟨x, y, h1, h2, h3, h4, h5⟩
        refine ⟨x, y, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩
        obtain ⟨a, b, hn⟩ := (busemann_ne_iff h3 h4).1 h5
        obtain ⟨m, hm⟩ := (not_tendsto_zero_iff _).1 hn
        refine ⟨a, b, m, fun N => ?_⟩
        obtain ⟨k, hk, hk2⟩ := hm N
        exact ⟨k, hk, hk2⟩
      · rintro ⟨x, y, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, a, b, m, H⟩
        refine ⟨x, y, h1, h2, h3, h4, (busemann_ne_iff h3 h4).2 ⟨a, b, ?_⟩⟩
        rw [not_tendsto_zero_iff]
        exact ⟨m, fun N => by obtain ⟨k, hk, hk2⟩ := H N; exact ⟨k, hk, hk2⟩⟩
    rw [this]
    exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y =>
      ((((measurableSet_mem_rays hφ hg x).inter (measurableSet_mem_rays hφ hh y)).inter
        hlg).inter hlh).inter hN
  exact hi.union hii

theorem measurableSet_nonCoalCond :
    MeasurableSet {q : ExcQ | NonCoalCond q.1 q.2.1 q.2.2.1 q.2.2.2} := by
  have hφ : Measurable fun q : ExcQ => q.1 := measurable_fst
  have hg : Measurable fun q : ExcQ => q.2.1 := measurable_fst.comp measurable_snd
  have hh : Measurable fun q : ExcQ => q.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hρ : Measurable fun q : ExcQ => q.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hc : MeasurableSet {q : ExcQ | ¬ R418.Coalesce q.2.1 q.2.2.1} :=
    ((hg.prodMk hh) measurableSet_coalesce).compl
  have : {q : ExcQ | NonCoalCond q.1 q.2.1 q.2.2.1 q.2.2.2} = ⋃ x : ℤ × ℤ, ⋃ y : ℤ × ℤ,
      ({q : ExcQ | q.2.1 ∈ rays q.1 x} ∩ {q : ExcQ | q.2.2.1 ∈ rays q.1 y} ∩
        {q : ExcQ | BusemannLinearTo q.1 q.2.1 q.2.2.2} ∩
        {q : ExcQ | BusemannLinearTo q.1 q.2.2.1 q.2.2.2} ∩
        {q : ExcQ | ¬ R418.Coalesce q.2.1 q.2.2.1}) := by
    ext q; simp [NonCoalCond, and_assoc]
  rw [this]
  exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun y =>
    ((((measurableSet_mem_rays hφ hg x).inter (measurableSet_mem_rays hφ hh y)).inter
      (measurableSet_linear hφ hg hρ)).inter (measurableSet_linear hφ hh hρ)).inter hc

/-- The witness space `(ρ, g₁, h₁, g₂, h₂)`. -/
abbrev ExcZ : Type :=
  (Plane →L[ℝ] ℝ) × (((ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ)) × ((ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ)))

instance : PolishSpace ((ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ)) :=
  haveI : TopologicalSpace.SeparableSpace ((ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ)) := inferInstance
  haveI : TopologicalSpace.IsCompletelyMetrizableSpace ((ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ)) := inferInstance
  inferInstance

instance : BorelSpace ((ℕ → ℤ × ℤ) × (ℕ → ℤ × ℤ)) := Prod.borelSpace

instance : PolishSpace ExcZ :=
  haveI : TopologicalSpace.SeparableSpace ExcZ := inferInstance
  haveI : TopologicalSpace.IsCompletelyMetrizableSpace ExcZ :=
    TopologicalSpace.IsCompletelyMetrizableSpace.prod
  inferInstance

instance : BorelSpace ExcZ := Prod.borelSpace

/-- The Borel graph of the bad event. -/
def excGraph (J : Chart μ D₀) : Set ((Config × Config) × ExcZ) :=
  {e | e.2.1 ∈ J.arc ∧ ForkCond e.1.1 e.2.2.1.1 e.2.2.1.2 e.2.1 ∧
    NonCoalCond e.1.2 e.2.2.2.1 e.2.2.2.2 (-e.2.1)}

theorem measurableSet_excGraph (J : Chart μ D₀) : MeasurableSet (excGraph J) := by
  have hρ : Measurable fun e : (Config × Config) × ExcZ => e.2.1 :=
    measurable_fst.comp measurable_snd
  have h1 : Measurable fun e : (Config × Config) × ExcZ => ((e.1.1, e.2.2.1.1, e.2.2.1.2, e.2.1) : ExcQ) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
        ((measurable_snd.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk hρ))
  have h2 : Measurable fun e : (Config × Config) × ExcZ => ((e.1.2, e.2.2.2.1, e.2.2.2.2, -e.2.1) : ExcQ) :=
    (measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
        ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
          (continuous_neg.measurable.comp hρ)))
  exact (hρ (isClosed_chart_arc J).measurableSet).inter
    ((h1 measurableSet_forkCond).inter (h2 measurableSet_nonCoalCond))

theorem nullMeasurableSet_nonCoal_exceptional (P : Measure Config) [IsProbabilityMeasure P]
    {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀) :
    NullMeasurableSet {vw : Config × Config | ∃ ρ ∈ exceptional J vw.1, ∃ x y : ℤ × ℤ,
      ∃ g ∈ rays vw.2 x, ∃ h ∈ rays vw.2 y, BusemannLinearTo vw.2 g (-ρ) ∧
        BusemannLinearTo vw.2 h (-ρ) ∧ ¬ R418.Coalesce g h} (P.prod P) := by
  have : {vw : Config × Config | ∃ ρ ∈ exceptional J vw.1, ∃ x y : ℤ × ℤ,
      ∃ g ∈ rays vw.2 x, ∃ h ∈ rays vw.2 y, BusemannLinearTo vw.2 g (-ρ) ∧
        BusemannLinearTo vw.2 h (-ρ) ∧ ¬ R418.Coalesce g h} = Prod.fst '' excGraph J := by
    ext vw
    constructor
    · rintro ⟨ρ, ⟨hρ, hf⟩, x, y, g, hg, h, hh, hlg, hlh, hc⟩
      have hF : ∃ g1 h1 : ℕ → ℤ × ℤ, ForkCond vw.1 g1 h1 ρ := by
        rcases hf with ⟨x, g1, hg1, h1, hh1, hne, l1, l2⟩ | ⟨x, y, g1, hg1, h1, hh1, l1, l2, hB⟩
        · exact ⟨g1, h1, Or.inl ⟨x, hg1, hh1, hne, l1, l2⟩⟩
        · exact ⟨g1, h1, Or.inr ⟨x, y, hg1, hh1, l1, l2, hB⟩⟩
      obtain ⟨g1, h1, hF⟩ := hF
      exact ⟨(vw, ρ, (g1, h1), (g, h)), ⟨hρ, hF, x, y, hg, hh, hlg, hlh, hc⟩, rfl⟩
    · rintro ⟨⟨vw', ρ, ⟨g1, h1⟩, ⟨g, h⟩⟩, ⟨hρ, hF, x, y, hg, hh, hlg, hlh, hc⟩, rfl⟩
      refine ⟨ρ, ⟨hρ, ?_⟩, x, y, g, hg, h, hh, hlg, hlh, hc⟩
      rcases hF with ⟨x, hg1, hh1, hne, l1, l2⟩ | ⟨x, y, hg1, hh1, l1, l2, hB⟩
      · exact Or.inl ⟨x, g1, hg1, h1, hh1, hne, l1, l2⟩
      · exact Or.inr ⟨x, y, g1, hg1, h1, hh1, l1, l2, hB⟩
  rw [this]
  exact nullMeasurableSet_image_fst (measurableSet_excGraph J) (P.prod P)

end AhlbergHoffman.Bigeo.Part1
