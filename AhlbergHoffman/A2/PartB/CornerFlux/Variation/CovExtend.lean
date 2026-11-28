/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.CovRho
public import AhlbergHoffman.A2.PartB.CornerFlux.Variation.Gaps

/-! # From covariance at the selected nodes to covariance everywhere

Two variation paths whose nodes correspond under a continuous monotone change of parameter,
which is affine on the gaps of the first path, agree after the change of parameter. -/

@[expose] public section

open Set Filter
open scoped Topology

namespace AhlbergHoffman.A2.PartB.CornerFlux

/-- Translation of a cocycle's base points. -/
def shiftCocycle (z : Vertex) (C : Cocycle) : Cocycle := fun x y => C (x + z) (y + z)

theorem additive_shiftCocycle {z : Vertex} {C : Cocycle} (h : Additive C) :
    Additive (shiftCocycle z C) := fun _ _ _ => h _ _ _

theorem edgeValue_shiftCocycle (z : Vertex) (C : Cocycle) (e : EdgeIndex) :
    edgeValue (shiftCocycle z C) e = edgeValue C (edgeAdd z e) := by
  simp only [edgeValue, shiftCocycle]
  rw [edgeHead_edgeAdd]
  rfl

theorem eq_shift_of_nodes
    {ω ω' : Config} {Ga Gb : Config → Vertex → Ray} {L L' : ℝ} {B B' : ℝ → Cocycle}
    {τ τ' : ℕ → ℝ} {σ σ' : ℕ → Ray} {Ba Bb Ba' Bb' : Cocycle} (z : Vertex)
    (hVP : VariationPath ω Ga Gb L B τ σ Ba Bb)
    (hVP' : VariationPath ω' Ga Gb L' B' τ' σ' Ba' Bb')
    {ρ : ℝ → ℝ} (hρc : ContinuousOn ρ (Icc 0 L)) (hρm : MonotoneOn ρ (Icc 0 L))
    (hρ0 : ρ 0 = 0) (hρL : ρ L = L')
    (hρgap : ∀ s u, s ∈ closure (range τ) → u ∈ closure (range τ) → s < u →
      Ioo s u ∩ closure (range τ) = ∅ → ∀ r ∈ Icc s u,
        ρ r = ((u - r) / (u - s)) * ρ s + ((r - s) / (u - s)) * ρ u)
    (hn1 : ∀ n, ∃ n', ρ (τ n) = τ' n' ∧ B' (τ' n') = shiftCocycle z (B (τ n)))
    (hn2 : ∀ n', ∃ n, ρ (τ n) = τ' n') :
    ∀ t ∈ Icc 0 L, B' (ρ t) = shiftCocycle z (B t) := by
  classical
  have hL0 : (0 : ℝ) ≤ L := hVP.length_pos.le
  have hKI : closure (range τ) ⊆ Icc 0 L := hVP.params_bounded
  have hρI : ∀ t ∈ Icc 0 L, ρ t ∈ Icc 0 L' := fun t ht =>
    ⟨hρ0 ▸ hρm ⟨le_rfl, hL0⟩ ht ht.1, hρL ▸ hρm ht ⟨hL0, le_rfl⟩ ht.2⟩
  have hrangeK : range τ ⊆ Icc 0 L := subset_closure.trans hKI
  have himg : ρ '' closure (range τ) ⊆ closure (range τ') := by
    rintro _ ⟨t, ht, rfl⟩
    have hcw : ContinuousWithinAt ρ (range τ) t := (hρc t (hKI ht)).mono hrangeK
    refine closure_mono ?_ (hcw.mem_closure_image ht)
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    obtain ⟨n', h1, -⟩ := hn1 n
    exact ⟨n', h1.symm⟩
  have hcomp : IsCompact (ρ '' closure (range τ)) :=
    hVP.isCompact_parameters.image_of_continuousOn (hρc.mono hKI)
  have hK'sub : closure (range τ') ⊆ ρ '' closure (range τ) := by
    apply closure_minimal _ hcomp.isClosed
    rintro _ ⟨n', rfl⟩
    obtain ⟨n, h⟩ := hn2 n'
    exact ⟨τ n, subset_closure ⟨n, rfl⟩, h⟩
  have hEK : ∀ t ∈ closure (range τ), B' (ρ t) = shiftCocycle z (B t) := by
    intro t ht
    have hz : ∀ e : EdgeIndex, edgeValue (B' (ρ t)) e = edgeValue (shiftCocycle z (B t)) e := by
      intro e
      have hcl : IsClosed (Icc 0 L ∩ (fun t => edgeValue (B' (ρ t)) e -
          edgeValue (shiftCocycle z (B t)) e) ⁻¹' {0}) := by
        apply ContinuousOn.preimage_isClosed_of_isClosed _ isClosed_Icc isClosed_singleton
        apply ContinuousOn.sub
        · exact (hVP'.lipschitzOn_edge e).continuousOn.comp hρc hρI
        · simp_rw [edgeValue_shiftCocycle]
          exact (hVP.lipschitzOn_edge (edgeAdd z e)).continuousOn
      have hsub : range τ ⊆ Icc 0 L ∩ (fun t => edgeValue (B' (ρ t)) e -
          edgeValue (shiftCocycle z (B t)) e) ⁻¹' {0} := by
        rintro _ ⟨n, rfl⟩
        obtain ⟨n', h1, h2⟩ := hn1 n
        refine ⟨hrangeK ⟨n, rfl⟩, ?_⟩
        simp only [mem_preimage, mem_singleton_iff, h1, h2, sub_self]
      exact sub_eq_zero.mp (closure_minimal hsub hcl ht).2
    exact (hVP'.additive _ (hρI t (hKI ht))).ext_edgeValue
      (additive_shiftCocycle (hVP.additive t (hKI ht))) hz
  intro t ht
  by_cases htK : t ∈ closure (range τ)
  · exact hEK t htK
  obtain ⟨hlt, htu, hgap⟩ := parameterGap_open isClosed_closure hVP.lower_param_mem
    hVP.upper_param_mem ht htK
  obtain ⟨hlK, huK, -, -, -, -⟩ := parameterGap_bracket isClosed_closure hVP.lower_param_mem
    hVP.upper_param_mem ht
  set s := parameterGapLeft (closure (range τ)) t with hsdef
  set u := parameterGapRight (closure (range τ)) t with hudef
  have hsu : s < u := hlt.trans htu
  have hne : u - s ≠ 0 := (sub_pos.mpr hsu).ne'
  have htsu : t ∈ Icc s u := ⟨hlt.le, htu.le⟩
  have hρt := hρgap s u hlK huK hsu hgap t htsu
  have hGt := fun x y => hVP.affine_on_parameter_gaps s u hlK huK hsu hgap t htsu x y
  have hs := hEK s hlK
  have hu := hEK u huK
  have hsI := hKI hlK
  have huI := hKI huK
  have htI : t ∈ Icc 0 L := ht
  have hρst : ρ s ≤ ρ t := hρm hsI htI hlt.le
  have hρtu : ρ t ≤ ρ u := hρm htI huI htu.le
  have hρsu : ρ s ≤ ρ u := hρst.trans hρtu
  funext x y
  have hshift : shiftCocycle z (B t) x y =
      ((u - t) / (u - s)) * shiftCocycle z (B s) x y +
        ((t - s) / (u - s)) * shiftCocycle z (B u) x y := hGt (x + z) (y + z)
  by_cases hρeq : ρ s = ρ u
  · have hρts : ρ t = ρ s := le_antisymm (hρeq ▸ hρtu) hρst
    have hsu' : shiftCocycle z (B s) = shiftCocycle z (B u) := by
      rw [← hs, ← hu, hρeq]
    rw [hρts, hs, hshift, ← hsu']
    have : (u - t) / (u - s) + (t - s) / (u - s) = 1 := by field_simp; ring
    calc _ = (((u - t) / (u - s)) + ((t - s) / (u - s))) * shiftCocycle z (B s) x y := by
          rw [this, one_mul]
      _ = _ := by ring
  · have hρlt : ρ s < ρ u := lt_of_le_of_ne hρsu hρeq
    have hD : ρ u - ρ s ≠ 0 := (sub_pos.mpr hρlt).ne'
    have hgap' : Ioo (ρ s) (ρ u) ∩ closure (range τ') = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro v ⟨⟨hv1, hv2⟩, hvK⟩
      obtain ⟨w, hwK, rfl⟩ := hK'sub hvK
      have hwI := hKI hwK
      have hsw : s < w := by
        by_contra h
        exact absurd (hρm hwI hsI (not_lt.mp h)) (not_le.mpr hv1)
      have hwu : w < u := by
        by_contra h
        exact absurd (hρm huI hwI (not_lt.mp h)) (not_le.mpr hv2)
      have : w ∈ Ioo s u ∩ closure (range τ) := ⟨⟨hsw, hwu⟩, hwK⟩
      rw [hgap] at this
      exact this
    have hsK' : ρ s ∈ closure (range τ') := himg ⟨s, hlK, rfl⟩
    have huK' : ρ u ∈ closure (range τ') := himg ⟨u, huK, rfl⟩
    have haff := hVP'.affine_on_parameter_gaps (ρ s) (ρ u) hsK' huK' hρlt hgap' (ρ t)
      ⟨hρst, hρtu⟩ x y
    have c1 : (ρ u - ρ t) / (ρ u - ρ s) = (u - t) / (u - s) := by
      rw [div_eq_div_iff hD hne, hρt]
      field_simp
      ring
    have c2 : (ρ t - ρ s) / (ρ u - ρ s) = (t - s) / (u - s) := by
      rw [div_eq_div_iff hD hne, hρt]
      field_simp
      ring
    rw [haff, c1, c2, hs, hu, hshift]

end AhlbergHoffman.A2.PartB.CornerFlux
