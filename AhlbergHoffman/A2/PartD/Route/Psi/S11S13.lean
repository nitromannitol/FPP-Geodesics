/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Infra.LabelVersion

public import AhlbergHoffman.A2.PartD.Infra.FlowValue

public import AhlbergHoffman.A2.PartD.Core
public import AhlbergHoffman.A2.PartD.Route.Psi.Measurability

/-!
# Ranges, measurability and covariance of `ψ`, `Φ`, `F_ω`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped unitInterval Topology

namespace AhlbergHoffman.A2.PartD

theorem flowValue_mem_Icc (φ : FlowSpace) (u : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (n : ℕ) :
    (step1FlowAt φ u (g (n - 1), g n)) ∈ Icc (0 : ℝ) 1 := by
  unfold step1FlowAt
  split_ifs with h
  · exact (φ u ⟨(g (n - 1), g n), h⟩).2
  · exact ⟨le_rfl, zero_le_one⟩

theorem psiVersion_mem_Icc (φ : FlowSpace) (u : ℤ × ℤ) (g : ℕ → ℤ × ℤ) :
    psiVersion φ u g ∈ Icc (0 : ℝ) 1 := by
  refine ⟨psiVersion_nonneg φ u g, ?_⟩
  exact limsup_le_of_le (isBoundedUnder_of ⟨0, fun n =>
    (flowValue_mem_Icc φ u g (n + 1)).1⟩).isCoboundedUnder_le
    (Eventually.of_forall fun n => (flowValue_mem_Icc φ u g (n + 1)).2)

theorem phiMeanVersion_mem_Icc (κ : Kernel Config FlowSpace) [IsMarkovKernel κ] (ω : Config)
    (u : ℤ × ℤ) (g : ℕ → ℤ × ℤ) : phiMeanVersion κ ω u g ∈ Icc (0 : ℝ) 1 := by
  unfold phiMeanVersion
  refine ⟨integral_nonneg fun φ => (psiVersion_mem_Icc φ u g).1, ?_⟩
  calc ∫ φ, psiVersion φ u g ∂(κ ω) ≤ ∫ _φ, (1 : ℝ) ∂(κ ω) :=
        integral_mono_of_nonneg (Eventually.of_forall fun φ => (psiVersion_mem_Icc φ u g).1)
          (integrable_const _) (Eventually.of_forall fun φ => (psiVersion_mem_Icc φ u g).2)
    _ = 1 := by simp

private theorem s11_sInf_mem {S : Set ℝ} (h : ∀ x ∈ S, x ∈ Icc (0 : ℝ) 1) :
    sInf S ∈ Icc (0 : ℝ) 1 := by
  by_cases hS : S.Nonempty
  · obtain ⟨x, hx⟩ := hS
    exact ⟨le_csInf ⟨x, hx⟩ fun y hy => (h y hy).1,
      (csInf_le ⟨0, fun y hy => (h y hy).1⟩ hx).trans (h x hx).2⟩
  · rw [Set.not_nonempty_iff_eq_empty.1 hS, Real.sInf_empty]
    exact ⟨le_rfl, zero_le_one⟩

theorem fOmegaVersion_mem_Icc (κ : Kernel Config FlowSpace) [IsMarkovKernel κ]
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ) (Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (ω : Config) (h : ℕ → ℤ × ℤ) : fOmegaVersion κ gmax Ga Gb Gm ω h ∈ Icc (0 : ℝ) 1 := by
  unfold fOmegaVersion
  refine s11_sInf_mem ?_
  rintro x ⟨w, Q, -, -, -, -, -, rfl⟩
  exact phiMeanVersion_mem_Icc κ ω w _

private theorem s11_measurable_ray {α : Type*} [MeasurableSpace α] {f : α → ℕ → ℤ × ℤ}
    (hf : ∀ k, Measurable fun a => f a k) : Measurable f :=
  measurable_pi_iff.2 hf

open Classical in
private theorem s11_measurable_edgeVal (u : ℤ × ℤ) :
    Measurable fun q : ((ℤ × ℤ) × (ℤ × ℤ)) × FlowSpace =>
      (if h : grid.Adj q.1.1 q.1.2 then ((q.2 u ⟨q.1, h⟩ : unitInterval) : ℝ) else 0) := by
  refine measurable_from_prod_countable_right fun ab => ?_
  by_cases h : grid.Adj ab.1 ab.2
  · simp only [h, dite_true]
    have : Measurable fun y : FlowSpace => y u ⟨ab, h⟩ :=
      (measurable_pi_apply (⟨ab, h⟩ : DirEdge)).comp (measurable_pi_apply u)
    exact continuous_subtype_val.measurable.comp this
  · simp only [h, dite_false]
    exact measurable_const

theorem s11_measurable_flowValue_comp {α : Type*} [MeasurableSpace α] {F : α → FlowSpace}
    (hF : Measurable F) {G : α → ℕ → ℤ × ℤ} (hG : ∀ k, Measurable fun a => G a k) (u : ℤ × ℤ)
    (n : ℕ) : Measurable fun a => (step1FlowAt (F a) u ((G a) (n - 1), (G a) n)) := by
  exact (s11_measurable_edgeVal u).comp (((hG (n - 1)).prodMk (hG n)).prodMk hF)

theorem measurable_psiVersion_comp {α : Type*} [MeasurableSpace α] {F : α → FlowSpace}
    (hF : Measurable F) {G : α → ℕ → ℤ × ℤ} (hG : ∀ k, Measurable fun a => G a k) (u : ℤ × ℤ) :
    Measurable fun a => psiVersion (F a) u (G a) :=
  Measurable.limsup fun n => s11_measurable_flowValue_comp hF hG u (n + 1)

theorem measurable_phiMeanVersion_comp (κ : Kernel Config FlowSpace) [IsMarkovKernel κ]
    {G : Config → ℕ → ℤ × ℤ} (hG : ∀ k, Measurable fun ω => G ω k) (u : ℤ × ℤ) :
    Measurable fun ω => phiMeanVersion κ ω u (G ω) := by
  have hf : Measurable fun q : Config × FlowSpace => psiVersion q.2 u (G q.1) :=
    measurable_psiVersion_comp measurable_snd (fun k => (hG k).comp measurable_fst) u
  exact (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

private theorem s11_sInf_eq_iInf {ι : Type*} [Nonempty ι] (c : ι → Prop) [∀ i, Decidable (c i)] (Φ : ι → ℝ)
    (hΦ : ∀ i, Φ i ∈ Icc (0 : ℝ) 1) (hc : ∃ i, c i) :
    sInf {x | ∃ i, c i ∧ x = Φ i} = ⨅ i, (if c i then Φ i else 1) := by
  obtain ⟨i₀, hi₀⟩ := hc
  have hbdd : BddBelow {x | ∃ i, c i ∧ x = Φ i} := ⟨0, by rintro x ⟨i, -, rfl⟩; exact (hΦ i).1⟩
  have hne : ({x | ∃ i, c i ∧ x = Φ i} : Set ℝ).Nonempty := ⟨Φ i₀, i₀, hi₀, rfl⟩
  have hnn : ∀ i, 0 ≤ (if c i then Φ i else 1) := fun i => by
    split_ifs
    · exact (hΦ i).1
    · exact zero_le_one
  apply le_antisymm
  · refine le_ciInf fun i => ?_
    by_cases hi : c i
    · simp only [hi, ite_true]
      exact csInf_le hbdd ⟨i, hi, rfl⟩
    · simp only [hi, ite_false]
      exact (csInf_le hbdd ⟨i₀, hi₀, rfl⟩).trans (hΦ i₀).2
  · refine le_csInf hne ?_
    rintro x ⟨i, hi, rfl⟩
    have := ciInf_le (f := fun i => if c i then Φ i else 1) ⟨0, by rintro _ ⟨j, rfl⟩; exact hnn j⟩ i
    simpa [hi] using this

theorem measurable_fOmegaVersion (κ : Kernel Config FlowSpace) [IsMarkovKernel κ]
    (gmax : ℤ × ℤ → List (ℤ × ℤ) → Config → ℕ → ℤ × ℤ)
    (hgm : ∀ v Q k, Measurable fun ω => gmax v Q ω k) {Ga Gb Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hGa : ∀ x k, Measurable fun ω => Ga ω x k) (hGb : ∀ x k, Measurable fun ω => Gb ω x k)
    (hGm : ∀ x k, Measurable fun ω => Gm ω x k) :
    Measurable (fun p : Config × (ℕ → ℤ × ℤ) => fOmegaVersion κ gmax Ga Gb Gm p.1 p.2) := by
  classical
  let ι := (ℤ × ℤ) × List (ℤ × ℤ)
  let c : ι → Config × (ℕ → ℤ × ℤ) → Prop := fun i p =>
    1 ≤ i.2.length ∧ (cyl p.1 i.1 i.2).Nonempty ∧ i.2 ≠ pathPrefix (Gm p.1 i.1) i.2.length ∧
      EndsCCW (Ga p.1 i.1) (gmax i.1 i.2 p.1) (Gb p.1 i.1) ∧
      EndsLE (Gm p.1 0) p.2 (gmax i.1 i.2 p.1)
  let Φ : ι → Config × (ℕ → ℤ × ℤ) → ℝ := fun i p => phiMeanVersion κ p.1 i.1 (gmax i.1 i.2 p.1)
  have hcm : ∀ i, MeasurableSet {p | c i p} := by
    intro i
    have h1 : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) | 1 ≤ i.2.length ∧ (cyl p.1 i.1 i.2).Nonempty ∧
        i.2 ≠ pathPrefix (Gm p.1 i.1) i.2.length} :=
      (measurableSet_code Gm hGm i.1 i.2).preimage measurable_fst
    have h2 : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) |
        EndsCCW (Ga p.1 i.1) (gmax i.1 i.2 p.1) (Gb p.1 i.1)} :=
      PartA.measurableSet_endsCCW
        (s11_measurable_ray fun k => (hGa i.1 k).comp measurable_fst)
        (s11_measurable_ray fun k => (hgm i.1 i.2 k).comp measurable_fst)
        (s11_measurable_ray fun k => (hGb i.1 k).comp measurable_fst)
    have h3 : MeasurableSet {p : Config × (ℕ → ℤ × ℤ) |
        EndsLE (Gm p.1 0) p.2 (gmax i.1 i.2 p.1)} :=
      measurableSet_endsLE_comp
        (s11_measurable_ray fun k => (hGm 0 k).comp measurable_fst)
        measurable_snd
        (s11_measurable_ray fun k => (hgm i.1 i.2 k).comp measurable_fst)
    have := h1.inter (h2.inter h3)
    convert this using 1
    ext p
    simp only [c, mem_ofPred_eq, mem_inter_iff, and_assoc]
  have hΦm : ∀ i, Measurable (Φ i) := fun i =>
    measurable_phiMeanVersion_comp κ (G := fun ω => gmax i.1 i.2 ω) (fun k => hgm i.1 i.2 k) i.1
      |>.comp measurable_fst
  have hex : MeasurableSet {p | ∃ i, c i p} := by
    have : {p | ∃ i, c i p} = ⋃ i, {p | c i p} := by ext; simp
    rw [this]
    exact MeasurableSet.iUnion hcm
  have heq : (fun p : Config × (ℕ → ℤ × ℤ) => fOmegaVersion κ gmax Ga Gb Gm p.1 p.2) =
      fun p => if ∃ i, c i p then ⨅ i, (if c i p then Φ i p else 1) else 0 := by
    funext p
    unfold fOmegaVersion
    by_cases hp : ∃ i, c i p
    · rw [ite_eq_left hp]
      refine Eq.trans ?_ (s11_sInf_eq_iInf (fun i => c i p) (fun i => Φ i p)
        (fun i => phiMeanVersion_mem_Icc κ _ _ _) hp)
      congr 1
      ext x
      simp only [mem_ofPred_eq, c, Φ]
      constructor
      · rintro ⟨w, Q, h1, h2, h3, h4, h5, h6⟩
        exact ⟨(w, Q), ⟨h1, h2, h3, h4, h5⟩, h6⟩
      · rintro ⟨⟨w, Q⟩, ⟨h1, h2, h3, h4, h5⟩, h6⟩
        exact ⟨w, Q, h1, h2, h3, h4, h5, h6⟩
    · rw [ite_eq_right hp]
      have : {x | ∃ (w : ℤ × ℤ) (Q : List (ℤ × ℤ)), 1 ≤ Q.length ∧ (cyl p.1 w Q).Nonempty ∧
          Q ≠ pathPrefix (Gm p.1 w) Q.length ∧ EndsCCW (Ga p.1 w) (gmax w Q p.1) (Gb p.1 w) ∧
          EndsLE (Gm p.1 0) p.2 (gmax w Q p.1) ∧ x = phiMeanVersion κ p.1 w (gmax w Q p.1)} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨w, Q, h1, h2, h3, h4, h5, -⟩
        exact hp ⟨(w, Q), h1, h2, h3, h4, h5⟩
      rw [this, Real.sInf_empty]
  rw [heq]
  exact Measurable.ite hex (Measurable.iInf fun i => Measurable.ite (hcm i) (hΦm i) measurable_const)
    measurable_const

theorem flowValue_flowShift (z : ℤ × ℤ) (φ : FlowSpace) (u : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (n : ℕ) :
    (step1FlowAt (flowShift z φ) u (g (n - 1), g n)) = (step1FlowAt φ (u + z) ((fun k => g k + z) (n - 1), (fun k => g k + z) n)) := by
  unfold step1FlowAt
  by_cases h : grid.Adj (g (n - 1)) (g n)
  · have h' : grid.Adj (g (n - 1) + z) (g n + z) := (gridTranslate z).map_adj_iff.2 h
    rw [dite_eq_left h, dite_eq_left h']
    rfl
  · have h' : ¬ grid.Adj (g (n - 1) + z) (g n + z) := fun h'' => h ((gridTranslate z).map_adj_iff.1 h'')
    rw [dite_eq_right h, dite_eq_right h']

theorem psiVersion_flowShift (z : ℤ × ℤ) (φ : FlowSpace) (u : ℤ × ℤ) (g : ℕ → ℤ × ℤ) :
    psiVersion (flowShift z φ) u g = psiVersion φ (u + z) (fun k => g k + z) := by
  change limsup (fun n => step1FlowAt (flowShift z φ) u (g n, g (n + 1))) atTop =
    limsup (fun n => step1FlowAt φ (u + z) (g n + z, g (n + 1) + z)) atTop
  congr 1
  funext n
  simpa using flowValue_flowShift z φ u g (n + 1)

private theorem s13_integrable_psiVersion (μ : Measure FlowSpace) [IsFiniteMeasure μ] (u : ℤ × ℤ)
    (g : ℕ → ℤ × ℤ) : Integrable (fun φ => psiVersion φ u g) μ :=
  Integrable.of_bound (measurable_psiVersion u g).aestronglyMeasurable 1 (Eventually.of_forall fun φ => by
    have := psiVersion_mem_Icc φ u g
    rw [Real.norm_eq_abs, abs_of_nonneg this.1]
    exact this.2)

theorem phiMeanVersion_latticeShift {κ : Kernel Config FlowSpace} [IsMarkovKernel κ] {ω : Config}
    {z : ℤ × ℤ} (hcov : κ (latticeShift z ω) = (κ ω).map (flowShift z)) (u : ℤ × ℤ)
    (g : ℕ → ℤ × ℤ) :
    phiMeanVersion κ (latticeShift z ω) u g = phiMeanVersion κ ω (u + z) (fun k => g k + z) := by
  unfold phiMeanVersion
  rw [hcov, integral_map (measurable_flowShift z).aemeasurable
    (measurable_psiVersion u g).aestronglyMeasurable]
  simp only [psiVersion_flowShift]

theorem psiVersion_eq_flowValue_of_stabGood {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {p : Config × FlowSpace} (hp : StabGood Gm p) {u : ℤ × ℤ} {k : ℕ} {g : ℕ → ℤ × ℤ}
    (hk : 1 ≤ k) (hg : IsGoodRay (Gm p.1 u) p.1 u k g) :
    psiVersion p.2 u g = step1FlowAt p.2 u (g (k - 1), g k) := by
  have hadj : grid.Adj (g (k - 1)) (g k) := by
    simpa [Nat.sub_add_cancel hk] using hg.1.2.1 (k - 1)
  rw [step1FlowAt, dite_eq_left hadj]
  exact psiVersion_eq_of_isPsiLimit (isPsiLimit_of_stabGood hp hk hg ⟨_, hadj⟩ rfl)

theorem phiMeanVersion_mono_of_stabGood {κ : Kernel Config FlowSpace} [IsMarkovKernel κ]
    {Gm : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {ω : Config} (hgood : ∀ᵐ φ ∂(κ ω), StabGood Gm (ω, φ))
    {u v : ℤ × ℤ} {k k' : ℕ} {g g' : ℕ → ℤ × ℤ} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (hg : IsGoodRay (Gm ω u) ω u k g) (hg' : IsGoodRay (Gm ω v) ω v k' g')
    (hle : EndsLE (Gm ω 0) g g') : phiMeanVersion κ ω u g ≤ phiMeanVersion κ ω v g' := by
  unfold phiMeanVersion
  refine integral_mono_ae (s13_integrable_psiVersion _ u g) (s13_integrable_psiVersion _ v g') ?_
  filter_upwards [hgood] with φ hφ
  rw [psiVersion_eq_flowValue_of_stabGood hφ hk hg, psiVersion_eq_flowValue_of_stabGood hφ hk' hg']
  have ha : grid.Adj (g (k - 1)) (g k) := by
    simpa [Nat.sub_add_cancel hk] using hg.1.2.1 (k - 1)
  have hb : grid.Adj (g' (k' - 1)) (g' k') := by
    simpa [Nat.sub_add_cancel hk'] using hg'.1.2.1 (k' - 1)
  simpa [step1FlowAt, ha, hb] using
    hφ.2 u v k k' g g' hk hk' hg hg' hle ⟨_, ha⟩ ⟨_, hb⟩ rfl rfl

end AhlbergHoffman.A2.PartD
