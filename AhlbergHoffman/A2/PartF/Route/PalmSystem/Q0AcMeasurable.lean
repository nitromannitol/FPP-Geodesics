/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem

/-!
# Measurability of the Palm transformations

Membership of a horizontal site is measurable modulo null sets by translating
the measurable Palm space. The successor and predecessor have countably many
measurable fibers, characterized by absence of intervening sites.
-/

@[expose] public section
open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace PalmSystemAux

theorem orderedEnumeration_neighbor_iff {S : Set Vertex} {x : ℤ → Vertex}
    (hx : IsOrderedEnumeration S x) (n : ℤ) (hn : n = 1 ∨ n = -1) (a : Vertex) :
    x n = a ↔ a ∈ S ∧
      (if n = 1 then 0 < a.1 else a.1 < 0) ∧
      ∀ b ∈ S, ¬ (if n = 1 then 0 < b.1 ∧ b.1 < a.1 else a.1 < b.1 ∧ b.1 < 0) := by
  have hmono := strictMono_int_of_lt_succ hx.2.1
  have hz : (x 0).1 = 0 := congrArg Prod.fst hx.1
  have hpos (k : ℤ) : 0 < (x k).1 ↔ 0 < k := by
    simpa only [hz] using (hmono.lt_iff_lt (a := 0) (b := k))
  have hneg (k : ℤ) : (x k).1 < 0 ↔ k < 0 := by
    simpa only [hz] using (hmono.lt_iff_lt (a := k) (b := 0))
  constructor
  · rintro rfl
    refine ⟨hx.2.2 ▸ mem_range_self n, ?_, ?_⟩
    · rcases hn with rfl | rfl <;> simp [hpos, hneg]
    · intro b hb
      obtain ⟨k, rfl⟩ := hx.2.2.symm ▸ hb
      rcases hn with rfl | rfl
      · change ¬ (0 < (x k).1 ∧ (x k).1 < (x 1).1)
        rw [hpos, hmono.lt_iff_lt]
        omega
      · change ¬ ((x (-1)).1 < (x k).1 ∧ (x k).1 < 0)
        rw [hneg, hmono.lt_iff_lt]
        omega
  · rintro ⟨ha, hsign, hgap⟩
    obtain ⟨k, rfl⟩ := hx.2.2.symm ▸ ha
    suffices k = n by rw [this]
    have hnk := hgap (x n) (hx.2.2 ▸ mem_range_self n)
    rcases hn with rfl | rfl
    · change 0 < (x k).1 at hsign
      change ¬ (0 < (x 1).1 ∧ (x 1).1 < (x k).1) at hnk
      rw [hpos] at hsign
      rw [hpos, hmono.lt_iff_lt] at hnk
      omega
    · change (x k).1 < 0 at hsign
      change ¬ ((x k).1 < (x (-1)).1 ∧ (x (-1)).1 < 0) at hnk
      rw [hneg] at hsign
      rw [hneg, hmono.lt_iff_lt] at hnk
      omega

theorem aemeasurable_of_nullMeasurable_fibers {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable β] [MeasurableSpace.CountablyGenerated β]
    {ν : Measure α} {f : α → β} (hf : ∀ b, NullMeasurableSet (f ⁻¹' {b}) ν) :
    AEMeasurable f ν := by
  have hm : @Measurable (NullMeasurableSpace α ν) β _ _ f :=
    measurable_to_countable' hf
  exact (show NullMeasurable f ν from hm).aemeasurable

end PalmSystemAux

theorem Route.F512 (hF500 : Stmt.F500) (hF503 : Stmt.F503) (hF506 : Stmt.F506)
    (hF508 : Stmt.F508) (hF511 : Stmt.F511) : Stmt.F512 := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc H₀ hH₀ hA X hX R hR Q₀ hQ₀
  obtain ⟨Ω, hΩ, hΩae, hspace⟩ := hF503 P hP hμ hQ hC hJ hc H₀ hH₀
  obtain ⟨_, hsupp, _, _, _, _, hac⟩ := hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀
  have lift_ae {p : Config → Prop} (h : ∀ᵐ ω ∂P, p ω) : ∀ᵐ z ∂Q₀, p z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le h)
  have hΩshift : ∀ᵐ ω ∂P, ∀ y : Vertex, latticeShift y ω ∈ Ω := by
    apply ae_all_iff.mpr
    intro y
    have hm : MeasurePreserving (latticeShift y) P P := by
      rw [latticeShift_eq_shift]
      exact hP.ergodic.1.measurePreserving_shift y
    exact hm.quasiMeasurePreserving.ae hΩae
  obtain ⟨hheavy, hcov⟩ := hF500 P hP hμ hQ hC hJ (t₀ := t₀)
  let E : Vertex → Set (Config × Slope) := fun y =>
    {z | y ∈ horizLattice (H₀ : ℝ) ∧ latticeShift y z.1 ∈ Ω ∧
      (latticeShift y z.1, z.2) ∈ palmSpace μ C J t₀ (H₀ : ℝ)}
  have hEm (y : Vertex) : MeasurableSet (E y) := by
    have hf : Measurable (fun z : Config × Slope => (latticeShift y z.1, z.2)) :=
      ((measurable_latticeShift y).comp measurable_fst).prodMk measurable_snd
    exact (MeasurableSet.const _).inter (hspace.preimage hf)
  have hE : ∀ᵐ z ∂Q₀, ∀ y : Vertex,
      z ∈ E y ↔ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) 0 z.2 z.1 := by
    filter_upwards [lift_ae hΩshift, lift_ae hcov] with z hΩz hcz y
    change (y ∈ horizLattice (H₀ : ℝ) ∧ _ ∧ _) ↔ _
    constructor
    · rintro ⟨hy, _, hmem⟩
      exact ⟨by simpa only [sub_zero] using hy,
        (hcz (H₀ : ℝ) y).1.mpr hmem.2.1,
        by rw [← hheavy]; exact hmem.2.2⟩
    · rintro ⟨hy, ha, hρ⟩
      refine ⟨by simpa only [sub_zero] using hy, hΩz y, ?_⟩
      exact ⟨hρ.1, (hcz (H₀ : ℝ) y).1.mp ha, by rw [hheavy]; exact hρ⟩
  have henum : ∀ᵐ z ∂Q₀, IsOrderedEnumeration
      (horizontalSet μ C J t₀ (H₀ : ℝ) 0 z.2 z.1) (X z.1 z.2) := by
    filter_upwards [lift_ae (hF508 P hP hμ hQ hC hJ hc H₀ hH₀ hX),
      (show ∀ᵐ z ∂Q₀, z ∈ palmSpace μ C J t₀ (H₀ : ℝ) from ae_iff.mpr hsupp)] with z hz hmem
    exact hz z.2 hmem
  have hm (n : ℤ) (hn : n = 1 ∨ n = -1) :
      AEMeasurable (fun z : Config × Slope => X z.1 z.2 n) Q₀ := by
    apply PalmSystemAux.aemeasurable_of_nullMeasurable_fibers
    intro a
    let F : Set (Config × Slope) := E a ∩
      {z | (if n = 1 then 0 < a.1 else a.1 < 0) ∧ ∀ b : Vertex,
        z ∈ E b → ¬ (if n = 1 then 0 < b.1 ∧ b.1 < a.1 else a.1 < b.1 ∧ b.1 < 0)}
    have hFm : MeasurableSet F := by
      apply (hEm a).inter
      apply (MeasurableSet.const _).inter
      have hh := MeasurableSet.iInter fun b : Vertex => (hEm b).compl.union
        (MeasurableSet.const (α := Config × Slope)
          (¬ (if n = 1 then 0 < b.1 ∧ b.1 < a.1 else a.1 < b.1 ∧ b.1 < 0)))
      have heq : {z : Config × Slope | ∀ b : Vertex, z ∈ E b →
          ¬ (if n = 1 then 0 < b.1 ∧ b.1 < a.1 else a.1 < b.1 ∧ b.1 < 0)} =
          ⋂ b : Vertex, (E b)ᶜ ∪ {z : Config × Slope |
            ¬ (if n = 1 then 0 < b.1 ∧ b.1 < a.1 else a.1 < b.1 ∧ b.1 < 0)} := by
        ext z
        simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
      exact (congrArg (fun s : Set (Config × Slope) => MeasurableSet s) heq).mpr hh
    apply hFm.nullMeasurableSet.congr
    filter_upwards [hE, henum] with z hEz henz
    apply propext
    simpa only [F, mem_preimage, mem_inter_iff, mem_ofPred_eq, hEz, mem_singleton_iff] using
      (PalmSystemAux.orderedEnumeration_neighbor_iff henz n hn a).symm
  have hshift (n : ℤ) (hn : n = 1 ∨ n = -1) :
      AEMeasurable (fun z : Config × Slope => (latticeShift (X z.1 z.2 n) z.1, z.2)) Q₀ := by
    have hf : Measurable (fun p : Vertex × (Config × Slope) =>
        (latticeShift p.1 p.2.1, p.2.2)) :=
      measurable_from_prod_countable_right fun y =>
        ((measurable_latticeShift y).comp measurable_fst).prodMk measurable_snd
    exact hf.comp_aemeasurable ((hm n hn).prodMk aemeasurable_id)
  refine ⟨hshift 1 (Or.inl rfl), ?_⟩
  apply (hshift (-1) (Or.inr rfl)).congr
  filter_upwards [lift_ae (hF511 P hP hμ hQ hC hJ hc H₀ hH₀ hX hR),
    (show ∀ᵐ z ∂Q₀, z ∈ palmSpace μ C J t₀ (H₀ : ℝ) from ae_iff.mpr hsupp)] with z hz hmem
  exact (hz z.2 hmem (-1)).symm

end AhlbergHoffman.A2.PartF
