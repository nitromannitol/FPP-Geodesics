/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.FinalMarksAux
public import AhlbergHoffman.Bigeo.Part2.BinSepAux

/-!
# The refinement limit of the thinned marks

The existence and uniqueness of supporting functionals (`h16`), `h23`, `h19` and the label part of the
arc statement (`harc`) enter as hypotheses.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- Pointwise: on the base mark the thinning eventually keeps the site. -/
theorem eventually_mem_thinMark (S : PertSetup μ D₀) (P : Measure Config)
    (h16 : ∀ p : Plane, μ.1 p = 1 → ∃! ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧ ρ p = 1)
    (h23 : Set.InjOn (fun ρ : Plane →L[ℝ] ℝ => ρ S.J.F.e₁) (upperDual μ S.J.F))
    (R₀ R : ℕ) (hR : R₀ ≤ R) (M : ℕ) (K : ℝ) (l : ℕ) (hl : 1 ≤ l) (Smax : ℝ) (m : ℤ) (ω : TripleConfig)
    (h19 : ∀ (R M : ℕ) (m m' : ℤ), m ≠ m' → R₀ ≤ R →
      S.gainMark P R₀ R M (m * l) ω → S.gainMark P R₀ R M (m' * l) ω →
        S.label P (m * l) R ω ≠ S.label P (m' * l) R ω)
    (harc : ∀ (k : ℤ) (R : ℕ), 1 ≤ R → ω ∈ S.goodEvent P k R → S.label P k R ω ∈ S.J.arc \ S.DJ.all)
    (hb : ω ∈ baseMark S P R₀ R (M : ℝ) K (m * l)) :
    ∀ᶠ j in atTop, ω ∈ thinMark S P R₀ R (M : ℝ) K l Smax j m := by
  have hR1 : 1 ≤ R := by
    obtain ⟨e, ⟨n, hn, -⟩, -⟩ := hb.1.2.1
    omega
  set F : Set ℤ := {m' | m' ≠ m ∧ |(((m' - m) * l : ℤ) : ℝ)| ≤ Smax ∧
    ω ∈ baseMark S P R₀ R (M : ℝ) K (m' * l)} with hF
  have hfin : F.Finite := by
    refine (Set.finite_Icc (m - ⌈Smax⌉) (m + ⌈Smax⌉)).subset fun m' hm' => ?_
    obtain ⟨-, habs, -⟩ := hm'
    have h1 : |((m' - m : ℤ) : ℝ)| ≤ Smax := by
      refine le_trans ?_ habs
      push_cast
      rw [abs_mul]
      have : (1 : ℝ) ≤ |(l : ℝ)| := by
        rw [abs_of_nonneg (Nat.cast_nonneg l)]; exact_mod_cast hl
      nlinarith [abs_nonneg ((m' : ℝ) - m)]
    have h2 : |m' - m| ≤ ⌈Smax⌉ := by
      have : ((|m' - m| : ℤ) : ℝ) ≤ Smax := by push_cast; push_cast at h1; exact h1
      exact (Int.cast_le.1 (this.trans (Int.le_ceil _)))
    rw [abs_le] at h2
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have key : ∀ m' ∈ F, ∀ᶠ j in atTop,
      ¬ SameBin S j (S.label P (m * l) R ω) (S.label P (m' * l) R ω) := by
    rintro m' ⟨hne, -, hbm⟩
    have ha := (harc _ R hR1 hb.1.1).1
    have hb' := (harc _ R hR1 hbm.1.1).1
    have hneq := h19 R M m m' hne.symm hR hb.1 hbm.1
    have hrne : S.J.r (S.label P (m * l) R ω) ≠ S.J.r (S.label P (m' * l) R ω) := fun h =>
      hneq (h23 ha.1 hb'.1 h)
    have sep : ∀ ρ ρ' : Plane →L[ℝ] ℝ, ρ ∈ S.J.arc → ρ' ∈ S.J.arc → S.J.r ρ < S.J.r ρ' →
        ∀ᶠ j in atTop, ¬ SameBin S j ρ ρ' ∧ ¬ SameBin S j ρ' ρ := by
      intro ρ ρ' hρ hρ' hlt
      obtain ⟨γ, hγ, h1, h2⟩ := exists_mem_all_between_of h16 S.DJ hρ hρ' hlt
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hγ
      refine eventually_atTop.2 ⟨i, fun j hj => ?_⟩
      have hγj : γ ∈ S.DJ.D j := S.DJ.mono hj hi
      constructor
      · rintro ⟨α, β, hbin, hx, hy⟩
        exact hbin.2.2.2 γ hγj ⟨by linarith [hx.2.1], by linarith [hy.2.2]⟩
      · rintro ⟨α, β, hbin, hx, hy⟩
        exact hbin.2.2.2 γ hγj ⟨by linarith [hy.2.1], by linarith [hx.2.2]⟩
    rcases lt_or_gt_of_ne hrne with h | h
    · filter_upwards [sep _ _ ha hb' h] with j hj using hj.1
    · filter_upwards [sep _ _ hb' ha h] with j hj using hj.2
  filter_upwards [(hfin.eventually_all).2 key] with j hj
  exact ⟨hb, fun m' hne habs hbm => hj m' ⟨hne, habs, hbm⟩⟩

theorem thinMark_subset_baseMark (S : PertSetup μ D₀) (P : Measure Config) (R₀ R : ℕ) (M K : ℝ) (l : ℕ)
    (Smax : ℝ) (j : ℕ) (m : ℤ) : thinMark S P R₀ R M K l Smax j m ⊆ baseMark S P R₀ R M K (m * l) :=
  fun _ h => h.1

/-- **The refinement limit** (display `eq:qMj-conv`). -/
theorem tendsto_measure_thinMark (S : PertSetup μ D₀) (P : Measure Config)
    (h16 : ∀ p : Plane, μ.1 p = 1 → ∃! ρ : Plane →L[ℝ] ℝ, IsSupporting μ ρ ∧ ρ p = 1)
    (h23 : Set.InjOn (fun ρ : Plane →L[ℝ] ℝ => ρ S.J.F.e₁) (upperDual μ S.J.F))
    (Q : Measure TripleConfig) [IsFiniteMeasure Q]
    (R₀ R : ℕ) (hR : R₀ ≤ R) (M : ℕ) (K : ℝ) (l : ℕ) (hl : 1 ≤ l) (Smax : ℝ) (m : ℤ)
    (h19 : ∀ᵐ ω ∂Q, ∀ (R M : ℕ) (m m' : ℤ), m ≠ m' → R₀ ≤ R →
      S.gainMark P R₀ R M (m * l) ω → S.gainMark P R₀ R M (m' * l) ω →
        S.label P (m * l) R ω ≠ S.label P (m' * l) R ω)
    (harc : ∀ᵐ ω ∂Q, ∀ (k : ℤ) (R : ℕ), 1 ≤ R → ω ∈ S.goodEvent P k R →
      S.label P k R ω ∈ S.J.arc \ S.DJ.all) :
    Tendsto (fun j => Q (thinMark S P R₀ R (M : ℝ) K l Smax j m)) atTop
      (𝓝 (Q (baseMark S P R₀ R (M : ℝ) K (m * l)))) := by
  set A := baseMark S P R₀ R (M : ℝ) K (m * l) with hA
  set Aj : ℕ → Set TripleConfig := fun j => thinMark S P R₀ R (M : ℝ) K l Smax j m with hAj
  set Lj : ℕ → Set TripleConfig := fun j => ⋂ i ∈ Ici j, Aj i with hLj
  have hmono : Monotone Lj := fun a b hab => by
    refine iInter₂_mono' fun i hi => ⟨i, le_trans hab hi, subset_rfl⟩
  have hLsub : ∀ j, Lj j ⊆ Aj j := fun j => iInter₂_subset j (mem_Ici.2 le_rfl)
  have hAsub : ∀ j, Aj j ⊆ A := fun j => thinMark_subset_baseMark S P R₀ R _ K l Smax j m
  have hUnion : (⋃ j, Lj j) =ᵐ[Q] A := by
    refine Filter.EventuallyLE.antisymm ?_ ?_
    · exact Eventually.of_forall fun ω hω => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hω
        exact hAsub j (hLsub j hj)
    · filter_upwards [h19, harc] with ω h1 h2 hω
      have := eventually_mem_thinMark S P h16 h23 R₀ R hR M K l hl Smax m ω h1 h2 hω
      obtain ⟨j, hj⟩ := eventually_atTop.1 this
      exact mem_iUnion.2 ⟨j, mem_iInter₂.2 fun i hi => hj i hi⟩
  have hlow : Tendsto (fun j => Q (Lj j)) atTop (𝓝 (Q A)) := by
    rw [← measure_congr hUnion]
    exact tendsto_measure_iUnion_atTop hmono
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun j => measure_mono (hLsub j)) (fun j => measure_mono (hAsub j))

end AhlbergHoffman.Bigeo.Part2
