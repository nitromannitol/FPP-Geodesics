/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Measurable suprema over random windows

A supremum of a function that is continuous in two real parameters, over a product of two random
compact intervals intersected with the zero set of a continuous nonnegative defect, is measurable
(`measurable_iSup_window`). Proof: on the compact rectangle the supremum over the zero set is the
infimum over `n` of the suprema over the open sets `{defect < 1/(n+1)}` (`iInf_iSup_defect`, by
extracting a convergent subsequence); after the clamped affine parametrization of the rectangle by
`ℝ × ℝ` each of these is a supremum of a lower semicontinuous function, hence a supremum over
rational points (`iSup_rat_eq_of_lsc`), whose terms are measurable. The envelopes are suprema over
windows of finitely many labels.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess

/-! ### The clamped parametrization of an interval -/

/-- Clamp to the unit interval. -/
def clamp01 (s : ℝ) : ℝ := max 0 (min 1 s)

theorem clamp01_mem (s : ℝ) : clamp01 s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clamp01_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : clamp01 s = s := by
  unfold clamp01
  rw [min_eq_right hs.2, max_eq_right hs.1]

theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The point of `[a, b]` of clamped parameter `s`. -/
def segPt (a b s : ℝ) : ℝ := a + clamp01 s * (b - a)

theorem segPt_mem {a b : ℝ} (hab : a ≤ b) (s : ℝ) : segPt a b s ∈ Icc a b := by
  have h := clamp01_mem s
  have h1 : 0 ≤ clamp01 s * (b - a) := mul_nonneg h.1 (sub_nonneg.mpr hab)
  have h2 : clamp01 s * (b - a) ≤ 1 * (b - a) := mul_le_mul_of_nonneg_right h.2 (sub_nonneg.mpr hab)
  unfold segPt
  constructor <;> linarith

theorem exists_segPt {a b u : ℝ} (hu : u ∈ Icc a b) : ∃ s, segPt a b s = u := by
  rcases eq_or_lt_of_le (hu.1.trans hu.2) with hab | hab
  · refine ⟨0, ?_⟩
    subst hab
    have : u = a := le_antisymm hu.2 hu.1
    simp [segPt, this]
  · have hpos : 0 < b - a := sub_pos.mpr hab
    have hs : (u - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hu.1) hpos.le, (div_le_one hpos).mpr (by linarith [hu.2])⟩
    refine ⟨(u - a) / (b - a), ?_⟩
    unfold segPt
    rw [clamp01_of_mem hs]
    field_simp
    ring

theorem continuous_segPt (a b : ℝ) : Continuous (segPt a b) :=
  continuous_const.add (continuous_clamp01.mul continuous_const)

theorem measurable_segPt {Ω : Type*} [MeasurableSpace Ω] {a b : Ω → ℝ} (ha : Measurable a)
    (hb : Measurable b) (s : ℝ) : Measurable (fun ω => segPt (a ω) (b ω) s) :=
  ha.add (measurable_const.mul (hb.sub ha))

/-! ### Rational points, lower semicontinuity, compactness -/

theorem lsc_ite {X : Type*} [TopologicalSpace X] {d : X → ℝ} {G : X → ℝ≥0∞} (hd : Continuous d)
    (hG : Continuous G) (r : ℝ) : LowerSemicontinuous (fun x => if d x < r then G x else 0) := by
  intro x y hy
  by_cases hx : d x < r
  · simp only [hx, ite_true] at hy
    have h1 : ∀ᶠ x' in 𝓝 x, d x' < r := hd.continuousAt.eventually (gt_mem_nhds hx)
    have h2 : ∀ᶠ x' in 𝓝 x, y < G x' := hG.continuousAt.eventually (lt_mem_nhds hy)
    filter_upwards [h1, h2] with x' h1 h2
    simp only [h1, ite_true]
    exact h2
  · simp only [hx, ite_false] at hy
    exact absurd hy (not_lt_zero)

/-- A lower semicontinuous function on the plane has the same supremum over rational points. -/
theorem iSup_rat_eq_of_lsc {g : ℝ × ℝ → ℝ≥0∞} (hg : LowerSemicontinuous g) :
    ⨆ q : ℚ × ℚ, g ((q.1 : ℝ), (q.2 : ℝ)) = ⨆ x : ℝ × ℝ, g x := by
  apply le_antisymm
  · exact iSup_le fun q => le_iSup g _
  · refine iSup_le fun x => le_of_forall_lt fun c hc => ?_
    have hU : IsOpen (g ⁻¹' Ioi c) := hg.isOpen_preimage c
    have hd : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    obtain ⟨_, hy, q, rfl⟩ := hd.inter_open_nonempty _ hU ⟨x, hc⟩
    exact lt_of_lt_of_le hy (le_iSup (fun q : ℚ × ℚ => g ((q.1 : ℝ), (q.2 : ℝ))) q)

/-- On a compact set, the supremum over the zero set of a continuous nonnegative defect is the
limit of the suprema over the open sets `{defect < 1/(n+1)}`. -/
theorem iInf_iSup_defect {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {K : Set X}
    (hK : IsCompact K) {d : X → ℝ} (hd : Continuous d) (hd0 : ∀ x, 0 ≤ d x) {G : X → ℝ≥0∞}
    (hG : Continuous G) :
    ⨅ n : ℕ, ⨆ (x : X) (_ : x ∈ K ∧ d x < 1 / ((n : ℝ) + 1)), G x ≤
      ⨆ (x : X) (_ : x ∈ K ∧ d x = 0), G x := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc1, hc2⟩ := exists_between hlt
  have hx : ∀ n : ℕ, ∃ x, (x ∈ K ∧ d x < 1 / ((n : ℝ) + 1)) ∧ c < G x := by
    intro n
    have h := lt_of_lt_of_le hc2 (iInf_le _ n)
    obtain ⟨x, hx⟩ := lt_iSup_iff.mp h
    obtain ⟨hP, hGx⟩ := lt_iSup_iff.mp hx
    exact ⟨x, hP, hGx⟩
  choose x hxK hxc using hx
  obtain ⟨a, haK, φ, hφ, hlim⟩ := hK.tendsto_subseq (fun n => (hxK n).1)
  have hda : d a = 0 := by
    have h1 : Tendsto (fun n => d (x (φ n))) atTop (𝓝 (d a)) := (hd.tendsto a).comp hlim
    have h2 : Tendsto (fun n => d (x (φ n))) atTop (𝓝 0) :=
      squeeze_zero (fun n => hd0 _) (fun n => ((hxK (φ n)).2).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  have hGa : c ≤ G a :=
    ge_of_tendsto ((hG.tendsto a).comp hlim) (Eventually.of_forall fun n => (hxc (φ n)).le)
  have hle : G a ≤ ⨆ (x : X) (_ : x ∈ K ∧ d x = 0), G x := le_iSup₂_of_le a ⟨haK, hda⟩ le_rfl
  exact absurd (lt_of_lt_of_le hc1 (hGa.trans hle)) (lt_irrefl _)

/-! ### The measurable windowed supremum -/

/-- **A supremum over a product of random windows, restricted to the zero set of a continuous
defect, is measurable.** -/
theorem measurable_iSup_window {Ω : Type*} [MeasurableSpace Ω] {α β α' β' : Ω → ℝ}
    (hα : Measurable α) (hβ : Measurable β) (hα' : Measurable α') (hβ' : Measurable β')
    (hab : ∀ ω, α ω ≤ β ω) (hab' : ∀ ω, α' ω ≤ β' ω)
    {G : Ω → ℝ → ℝ → ℝ≥0∞} (hGc : ∀ ω, Continuous (fun x : ℝ × ℝ => G ω x.1 x.2))
    (hGm : ∀ {u v : Ω → ℝ}, Measurable u → Measurable v → Measurable (fun ω => G ω (u ω) (v ω)))
    {d : Ω → ℝ → ℝ → ℝ} (hd0 : ∀ ω u v, 0 ≤ d ω u v)
    (hdc : ∀ ω, Continuous (fun x : ℝ × ℝ => d ω x.1 x.2))
    (hdm : ∀ {u v : Ω → ℝ}, Measurable u → Measurable v → Measurable (fun ω => d ω (u ω) (v ω))) :
    Measurable (fun ω => ⨆ (u : ℝ) (v : ℝ)
      (_ : u ∈ Icc (α ω) (β ω) ∧ v ∈ Icc (α' ω) (β' ω) ∧ d ω u v = 0), G ω u v) := by
  -- the clamped parametrization of the rectangle
  let Φ : Ω → ℝ × ℝ → ℝ × ℝ := fun ω x => (segPt (α ω) (β ω) x.1, segPt (α' ω) (β' ω) x.2)
  have hΦc : ∀ ω, Continuous (Φ ω) := fun ω =>
    ((continuous_segPt _ _).comp continuous_fst).prodMk ((continuous_segPt _ _).comp continuous_snd)
  let K : Ω → Set (ℝ × ℝ) := fun ω => Icc (α ω) (β ω) ×ˢ Icc (α' ω) (β' ω)
  let M : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ⨆ q : ℚ × ℚ, (if d ω (Φ ω ((q.1 : ℝ), (q.2 : ℝ))).1 (Φ ω ((q.1 : ℝ), (q.2 : ℝ))).2 <
      1 / ((n : ℝ) + 1) then G ω (Φ ω ((q.1 : ℝ), (q.2 : ℝ))).1 (Φ ω ((q.1 : ℝ), (q.2 : ℝ))).2
      else 0)
  have hM : ∀ n, Measurable (M n) := by
    intro n
    refine Measurable.iSup fun q => ?_
    have hu : Measurable (fun ω => segPt (α ω) (β ω) (q.1 : ℝ)) := measurable_segPt hα hβ _
    have hv : Measurable (fun ω => segPt (α' ω) (β' ω) (q.2 : ℝ)) := measurable_segPt hα' hβ' _
    exact Measurable.ite (measurableSet_lt (hdm hu hv) measurable_const) (hGm hu hv)
      measurable_const
  -- the value as an infimum of the `M n`
  have heq : ∀ ω, (⨆ (u : ℝ) (v : ℝ)
      (_ : u ∈ Icc (α ω) (β ω) ∧ v ∈ Icc (α' ω) (β' ω) ∧ d ω u v = 0), G ω u v) = ⨅ n, M n ω := by
    intro ω
    have hpair : (⨆ (u : ℝ) (v : ℝ)
        (_ : u ∈ Icc (α ω) (β ω) ∧ v ∈ Icc (α' ω) (β' ω) ∧ d ω u v = 0), G ω u v) =
        ⨆ (p : ℝ × ℝ) (_ : p ∈ K ω ∧ d ω p.1 p.2 = 0), G ω p.1 p.2 := by
      rw [iSup_prod]
      simp only [K, Set.mem_prod, and_assoc]
    have hMn : ∀ n : ℕ, M n ω =
        ⨆ (p : ℝ × ℝ) (_ : p ∈ K ω ∧ d ω p.1 p.2 < 1 / ((n : ℝ) + 1)), G ω p.1 p.2 := by
      intro n
      have hl := iSup_rat_eq_of_lsc (lsc_ite (d := fun x => d ω (Φ ω x).1 (Φ ω x).2)
        (G := fun x => G ω (Φ ω x).1 (Φ ω x).2) ((hdc ω).comp (hΦc ω)) ((hGc ω).comp (hΦc ω))
        (1 / ((n : ℝ) + 1)))
      change (⨆ q : ℚ × ℚ, _) = _
      rw [hl]
      apply le_antisymm
      · refine iSup_le fun x => ?_
        split_ifs with hx
        · exact le_iSup₂_of_le (Φ ω x)
            ⟨⟨segPt_mem (hab ω) _, segPt_mem (hab' ω) _⟩, hx⟩ le_rfl
        · exact zero_le
      · refine iSup₂_le fun p hp => ?_
        obtain ⟨s, hs⟩ := exists_segPt hp.1.1
        obtain ⟨s', hs'⟩ := exists_segPt hp.1.2
        have hΦ : Φ ω (s, s') = p := Prod.ext hs hs'
        refine le_iSup_of_le (s, s') ?_
        simp only [hΦ, hp.2, ite_true, le_refl]
    rw [hpair]
    simp only [hMn]
    apply le_antisymm
    · refine le_iInf fun n => iSup₂_le fun p hp => le_iSup₂_of_le p ⟨hp.1, ?_⟩ le_rfl
      rw [hp.2]
      positivity
    · exact iInf_iSup_defect ((isCompact_Icc).prod isCompact_Icc) (hdc ω)
        (fun p => hd0 ω p.1 p.2) (hGc ω)
  simp only [heq]
  exact Measurable.iInf hM

/-- The supremum over one random window (`d = 0`, the same window twice). -/
theorem measurable_iSup_window₂ {Ω : Type*} [MeasurableSpace Ω] {α β : Ω → ℝ}
    (hα : Measurable α) (hβ : Measurable β) (hab : ∀ ω, α ω ≤ β ω)
    {G : Ω → ℝ → ℝ → ℝ≥0∞} (hGc : ∀ ω, Continuous (fun x : ℝ × ℝ => G ω x.1 x.2))
    (hGm : ∀ {u v : Ω → ℝ}, Measurable u → Measurable v → Measurable (fun ω => G ω (u ω) (v ω))) :
    Measurable (fun ω => ⨆ (u : ℝ) (v : ℝ)
      (_ : u ∈ Icc (α ω) (β ω) ∧ v ∈ Icc (α ω) (β ω)), G ω u v) := by
  have h := measurable_iSup_window hα hβ hα hβ hab hab hGc hGm (d := fun _ _ _ => 0)
    (fun _ _ _ => le_rfl) (fun _ => continuous_const) (fun _ _ => measurable_const)
  simpa only [and_true] using h

/-- The supremum of a continuous function over one random window. -/
theorem measurable_iSup_window₁ {Ω : Type*} [MeasurableSpace Ω] {α β : Ω → ℝ}
    (hα : Measurable α) (hβ : Measurable β) (hab : ∀ ω, α ω ≤ β ω)
    {G : Ω → ℝ → ℝ≥0∞} (hGc : ∀ ω, Continuous (G ω))
    (hGm : ∀ {u : Ω → ℝ}, Measurable u → Measurable (fun ω => G ω (u ω))) :
    Measurable (fun ω => ⨆ (u : ℝ) (_ : u ∈ Icc (α ω) (β ω)), G ω u) := by
  have h := measurable_iSup_window₂ hα hβ hab (G := fun ω u _ => G ω u)
    (fun ω => (hGc ω).comp continuous_fst) (fun hu _ => hGm hu)
  have heq : ∀ ω, (⨆ (u : ℝ) (v : ℝ) (_ : u ∈ Icc (α ω) (β ω) ∧ v ∈ Icc (α ω) (β ω)), G ω u) =
      ⨆ (u : ℝ) (_ : u ∈ Icc (α ω) (β ω)), G ω u := by
    intro ω
    apply le_antisymm
    · exact iSup_le fun u => iSup_le fun v => iSup_le fun huv => le_iSup₂_of_le u huv.1 le_rfl
    · exact iSup₂_le fun u hu => le_iSup_of_le u (le_iSup_of_le (α ω)
        (le_iSup_of_le ⟨hu, left_mem_Icc.mpr (hab ω)⟩ le_rfl))
  simp only [heq] at h
  exact h

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotAccess
