/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.LinesAux.Velocity.Stationarity

/-! # The invertible successor transformation on occupied states -/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.A2.PartC.Velocity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Config} {Q : Measure Ω}
  {τ : ℤ × ℤ → Ω → Ω} {π : Ω → Config}
  {occ : Ω → Set (ℤ × ℤ)} {s : Ω → ℤ × ℤ → ℤ × ℤ} {G : Set Ω}

/-- Recenter at the successor on `G ∩ {0 ∈ occ}`, and act trivially elsewhere. -/
noncomputable def successorTranslation (G : Set Ω) (occ : Ω → Set (ℤ × ℤ))
    (s : Ω → ℤ × ℤ → ℤ × ℤ) (w : Ω) : ℤ × ℤ := by
  classical
  exact if w ∈ G ∩ {w | 0 ∈ occ w} then s w 0 else 0

theorem measurable_successorTranslation (hG : MeasurableSet G)
    (hocc : MeasurableSet {w | 0 ∈ occ w}) (hs : Measurable fun w => s w 0) :
    Measurable (successorTranslation G occ s) := by
  classical
  exact Measurable.ite (hG.inter hocc) hs measurable_const

omit [MeasurableSpace Ω] in
theorem successorTranslation_eq {w : Ω} (hw : w ∈ G ∩ {w | 0 ∈ occ w}) :
    successorTranslation G occ s w = s w 0 := by
  classical
  exact ite_eq_left hw

theorem recenter_successor_mem (hE : R418.IsStationaryExtension P Q τ π)
    (hGinv : ∀ z w, τ z w ∈ G ↔ w ∈ G)
    (hcov : ∀ w ∈ G, ∀ z x, (x ∈ occ (τ z w) ↔ x + z ∈ occ w) ∧
      s (τ z w) x = s w (x + z))
    (hsucc : ∀ w ∈ G, ∀ x ∈ occ w, x + s w x ∈ occ w)
    (w : Ω) :
    τ (successorTranslation G occ s w) w ∈ G ∩ {w | 0 ∈ occ w} ↔
      w ∈ G ∩ {w | 0 ∈ occ w} := by
  classical
  by_cases hw : w ∈ G ∩ {w | 0 ∈ occ w}
  · rw [successorTranslation_eq hw]
    refine iff_of_true ⟨(hGinv _ _).2 hw.1, ?_⟩ hw
    exact (hcov w hw.1 (s w 0) 0).1.2 (hsucc w hw.1 0 hw.2)
  · simp only [successorTranslation, ite_eq_right hw, hE.act_zero]

/-- Unique occupied predecessors give bijectivity of the successor recentering. -/
theorem bijective_recenter_successor (hE : R418.IsStationaryExtension P Q τ π)
    (hGinv : ∀ z w, τ z w ∈ G ↔ w ∈ G)
    (hcov : ∀ w ∈ G, ∀ z x, (x ∈ occ (τ z w) ↔ x + z ∈ occ w) ∧
      s (τ z w) x = s w (x + z))
    (hline : ∀ w ∈ G, ∀ x ∈ occ w, x + s w x ∈ occ w ∧
      ∃! y, y ∈ occ w ∧ y + s w y = x) :
    Function.Bijective (fun w => τ (successorTranslation G occ s w) w) := by
  classical
  let E := G ∩ {w | 0 ∈ occ w}
  let T := fun w => τ (successorTranslation G occ s w) w
  have hmem : ∀ w, T w ∈ E ↔ w ∈ E :=
    recenter_successor_mem hE hGinv hcov (fun w hw x hx => (hline w hw x hx).1)
  have hoff : ∀ w, w ∉ E → T w = w := by
    intro w hw
    change τ (successorTranslation G occ s w) w = w
    have hh : w ∉ G ∩ {w | 0 ∈ occ w} := hw
    simp only [successorTranslation, ite_eq_right hh, hE.act_zero]
  constructor
  · intro u v huv
    change T u = T v at huv
    by_cases hu : u ∈ E
    · have hv : v ∈ E := (hmem v).1 (huv ▸ (hmem u).2 hu)
      have hTu : T u = τ (s u 0) u := by
        change τ (successorTranslation G occ s u) u = _
        rw [successorTranslation_eq hu]
      have hTv : T v = τ (s v 0) v := by
        change τ (successorTranslation G occ s v) v = _
        rw [successorTranslation_eq hv]
      have hp : ∀ w ∈ E, (-s w 0) ∈ occ (T w) ∧
          -s w 0 + s (T w) (-s w 0) = 0 := by
        intro w hw
        have hh := hcov w hw.1 (s w 0) (-s w 0)
        have hTw : T w = τ (s w 0) w := by
          change τ (successorTranslation G occ s w) w = _
          rw [successorTranslation_eq hw]
        rw [hTw, hh.2]
        simpa only [neg_add_cancel] using
          (show (-s w 0 ∈ occ (τ (s w 0) w)) ∧ -s w 0 + s w 0 = 0 from
            ⟨hh.1.2 (by simpa only [neg_add_cancel] using
              (show 0 ∈ occ w from hw.2)), neg_add_cancel _⟩)
      have ht : T u ∈ E := (hmem u).2 hu
      have hsu : -s u 0 = -s v 0 :=
        (hline (T u) ht.1 0 ht.2).2.unique (hp u hu) (huv.symm ▸ hp v hv)
      have hsteps : s u 0 = s v 0 := neg_injective hsu
      have hh : τ (s u 0) u = τ (s u 0) v := by
        rw [← hTu, hsteps, ← hTv]
        exact huv
      exact (actEquiv hE (s u 0)).injective hh
    · have hv : v ∉ E := by
        intro hv
        exact hu ((hmem u).1 (huv.symm ▸ (hmem v).2 hv))
      simpa only [hoff u hu, hoff v hv] using huv
  · intro w
    by_cases hw : w ∈ E
    · obtain ⟨y, hy, -⟩ := (hline w hw.1 0 hw.2).2
      have huG : τ y w ∈ G := (hGinv y w).2 hw.1
      have hu0 : 0 ∈ occ (τ y w) := (hcov w hw.1 y 0).1.2 (by simpa using hy.1)
      have hsu : s (τ y w) 0 = s w y := by simpa using (hcov w hw.1 y 0).2
      refine ⟨τ y w, ?_⟩
      change τ (successorTranslation G occ s (τ y w)) (τ y w) = w
      rw [successorTranslation_eq ⟨huG, hu0⟩, hsu, ← hE.act_add,
        add_comm (s w y) y, hy.2, hE.act_zero]
    · exact ⟨w, hoff w hw⟩

/-- A bijective measurable recentering is a measurable equivalence. -/
noncomputable def recenterEquiv [StandardBorelSpace Ω]
    (hE : R418.IsStationaryExtension P Q τ π) (a : Ω → ℤ × ℤ) (ha : Measurable a)
    (hb : Function.Bijective (fun w => τ (a w) w)) : Ω ≃ᵐ Ω := by
  let e : Ω ≃ Ω := Equiv.ofBijective (fun w => τ (a w) w) hb
  have hm : Measurable e := measurable_recenter hE ha
  refine ⟨e, hm, ?_⟩
  have he := hm.measurableEmbedding e.injective
  intro A hA
  rw [show e.symm ⁻¹' A = e '' A by ext w; simp]
  exact he.measurableSet_image.2 hA

end AhlbergHoffman.A2.PartC.Velocity
