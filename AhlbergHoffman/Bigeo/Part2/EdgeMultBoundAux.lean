/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.BinBoundAux10
public import AhlbergHoffman.Bigeo.Part2.BinSepAux

/-!
# The expected edge-label multiplicity

Labels of bigeodesics avoid `D_J` on `Ω₀`, and the bins of a level of the partition have total width at most
`W_J`.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.Bigeo.Part2

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- On `Ω₀`, no bigeodesic has an upper label in `D_J`. -/
theorem label_not_mem_all {P : Measure Config} {S : CanonicalData μ D₀}
    (hS : IsCanonicalData P μ D₀ S) {J : Chart μ D₀} (hJ : J ∈ S.C) {ω : Config} (hω : ω ∈ S.Ω₀)
    {γ : Plane →L[ℝ] ℝ} (hγ : γ ∈ (S.DJ J).all) {g : ℤ → ℤ × ℤ} (hinj : Function.Injective g)
    (hbg : IsBigeodesic ω g) (hl : BusemannLinearTo ω (upperArm g) γ) : False := by
  have hγQ : γ ∈ S.Qall := Or.inr (mem_iUnion₂.2 ⟨J, hJ, Or.inl hγ⟩)
  have hωγ : ω ∈ S.Ωγ γ := S.Ω₀_subset_Ωγ hγQ hω
  obtain ⟨hA, -, hfin⟩ := (hS.canonicalTree hγQ).2.2.2.2.2 ω hωγ
  have hmem : ∀ n : ℕ, g (-(n : ℤ)) ∈ {x : ℤ × ℤ | ∃ m, S.G γ ω x m = g 0} := by
    intro n
    have hb : IsBigeodesic ω (fun i => g (i + -(n : ℤ))) := isBigeodesic_shift hbg _
    have hray : upperArm (fun i => g (i + -(n : ℤ))) ∈ rays ω (g (-(n : ℤ))) := by
      have := upperArm_mem_rays hb
      simpa using this
    have hlab : BusemannLinearTo ω (upperArm fun i => g (i + -(n : ℤ))) γ :=
      (blt_upperArm_shift_iff _).2 hl
    have := (hA (g (-(n : ℤ)))).2.2.1 _ hray hlab
    exact ⟨n, by rw [← this]; simp [upperArm]⟩
  have hinf : {x : ℤ × ℤ | ∃ m, S.G γ ω x m = g 0}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => g (-(n : ℤ))) ?_ hmem
    intro a b hab
    have := hinj hab
    omega
  exact hinf (hfin (g 0))

/-- The bins of level `j` of the partition. -/
noncomputable def binsAt {J : Chart μ D₀} (DJ : ChartPartition J) (j : ℕ) :
    Finset ((Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ)) := by
  classical
  exact ((DJ.D j) ×ˢ (DJ.D j)).filter fun p => DJ.IsBin j p.1 p.2

theorem mem_binsAt {J : Chart μ D₀} (DJ : ChartPartition J) (j : ℕ) (p : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ)) :
    p ∈ binsAt DJ j ↔ DJ.IsBin j p.1 p.2 := by
  classical
  unfold binsAt
  simp only [Finset.mem_filter, Finset.mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1, h.2.1⟩, h⟩⟩

theorem bins_disjoint {J : Chart μ D₀} (hinj : Set.InjOn J.r J.arc) (DJ : ChartPartition J) (j : ℕ)
    {p q : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ)} (hp : DJ.IsBin j p.1 p.2) (hq : DJ.IsBin j q.1 q.2)
    (hne : p ≠ q) : Disjoint (Ioo (J.r p.1) (J.r p.2)) (Ioo (J.r q.1) (J.r q.2)) := by
  rw [Set.disjoint_left]
  intro x hxp hxq
  have key : ∀ {p q : (Plane →L[ℝ] ℝ) × (Plane →L[ℝ] ℝ)}, DJ.IsBin j p.1 p.2 → DJ.IsBin j q.1 q.2 →
      J.r p.1 < J.r q.1 → x ∈ Ioo (J.r p.1) (J.r p.2) → x ∈ Ioo (J.r q.1) (J.r q.2) → False := by
    intro p q hp hq h1 hxp hxq
    exact hp.2.2.2 q.1 hq.1 ⟨h1, hxq.1.trans hxp.2⟩
  rcases lt_trichotomy (J.r p.1) (J.r q.1) with h | h | h
  · exact key hp hq h hxp hxq
  · have hpq : p.1 = q.1 := hinj (DJ.sub j hp.1) (DJ.sub j hq.1) h
    rcases lt_trichotomy (J.r p.2) (J.r q.2) with h2 | h2 | h2
    · exact hq.2.2.2 p.2 hp.2.1 ⟨by linarith [hxp.1, hxp.2], h2⟩
    · exact hne (Prod.ext hpq (hinj (DJ.sub j hp.2.1) (DJ.sub j hq.2.1) h2))
    · exact hp.2.2.2 q.2 hq.2.1 ⟨by linarith [hxq.1, hxq.2], h2⟩
  · exact key hq hp h hxq hxp

theorem sum_bin_widths_le {J : Chart μ D₀} (hinj : Set.InjOn J.r J.arc) (DJ : ChartPartition J) (j : ℕ) :
    ∑ p ∈ binsAt DJ j, ENNReal.ofReal (J.r p.2 - J.r p.1) ≤ ENNReal.ofReal J.width := by
  have hvol : ∀ p ∈ binsAt DJ j, ENNReal.ofReal (J.r p.2 - J.r p.1) =
      volume (Ioo (J.r p.1) (J.r p.2)) := fun p _ => (Real.volume_Ioo).symm
  rw [Finset.sum_congr rfl hvol]
  rw [← measure_biUnion_finset (s := binsAt DJ j) (f := fun p => Ioo (J.r p.1) (J.r p.2))]
  · calc volume (⋃ p ∈ binsAt DJ j, Ioo (J.r p.1) (J.r p.2)) ≤ volume (Icc (J.r J.ρl) (J.r J.ρr)) := by
          refine measure_mono (iUnion₂_subset fun p hp x hx => ?_)
          have hb := (mem_binsAt DJ j p).1 hp
          have h1 := DJ.sub j hb.1
          have h2 := DJ.sub j hb.2.1
          have e1 : J.r J.ρl ≤ J.r p.1 := h1.2.1
          have e2 : J.r p.2 ≤ J.r J.ρr := h2.2.2
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      _ = ENNReal.ofReal J.width := by rw [Real.volume_Icc]; rfl
  · intro p hp q hq hne
    exact bins_disjoint hinj DJ j ((mem_binsAt DJ j p).1 hp) ((mem_binsAt DJ j q).1 hq) hne
  · intro p _
    exact measurableSet_Ioo

end AhlbergHoffman.Bigeo.Part2
