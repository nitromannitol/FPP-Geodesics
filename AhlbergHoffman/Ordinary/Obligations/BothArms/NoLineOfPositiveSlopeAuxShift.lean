/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsGeodesic
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.IsSupporting
public import AhlbergHoffman.Ordinary.Core.Terminal
public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.Infra.Shape.Theorem
public import AhlbergHoffman.Bridge.Shift
public import AhlbergHoffman.Bigeo.Part1.ShiftAux

/-!
# No line of positive slope: translation of the marking event

Source: Part I, Section 13 (the marking event at the row origin `o` is the
translate of the marking event at `0`).

The witness events of the induction step and the marking event at the origin are written as predicates of the
configuration (`Witness`, `Marked`); a witness at the site `o` for `ω` with finite offsets at `o` is a marked origin of
the translated configuration `Shape.shift o ω` (`marked_shift_of_witness`). The translation of geodesic walks along
`Bridge.shiftIso` and the invariance of the filter `toContact K` under lattice translations are proved here.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.NoLineOfPositiveSlopeAux

/-- The witness predicate of the induction step: an injective bigeodesic through `o` with (12.1) for `J` and `n₀`, the
excess `δ` at the row sites `o + (i, 0)`, `i ∈ I`, and excess at least `m δ` at the row sites eventually. -/
def Witness (μ : PlaneNorm) (J : Set (Plane →L[ℝ] ℝ)) (o : ℤ × ℤ) (n₀ : ℕ) (I : Set ℤ) (δ : ℝ) (m : ℕ)
    (ω : Config) : Prop :=
  ∃ q : ℤ → ℤ × ℤ, Function.Injective q ∧ IsBigeodesic ω q ∧ q 0 = o ∧
    (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane (q j - o)) ∈ J ∧
      fderiv ℝ (⇑μ.1) (-toPlane (q (-(j : ℤ)) - o)) ∈ J) ∧
    (∀ i ∈ I, ∀ N : ℕ, δ ≤ passExcess ω (o + (i, 0)) (q (-(N : ℤ))) (q N)) ∧
    (∃ i₁ : ℤ, ∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ,
      (m : ℝ) * δ ≤ passExcess ω (o + (i, 0)) (q (-(N : ℤ))) (q N))

/-- The marking predicate at the origin (the event of `measure_marked_eq_zero`). -/
def Marked (μ : PlaneNorm) (lo hi : ℝ) (φ : ℝ → Plane →L[ℝ] ℝ) (U : Set Plane) (n₀ k : ℕ) (δ : ℝ)
    (ω : Config) : Prop :=
  (∃ q : ℤ → ℤ × ℤ, Function.Injective q ∧ IsBigeodesic ω q ∧ q 0 = (0 : ℤ × ℤ) ∧
      (∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane (q j - (0 : ℤ × ℤ))) ∈ (φ '' Icc lo hi) ∧
        fderiv ℝ (⇑μ.1) (-toPlane (q (-(j : ℤ)) - (0 : ℤ × ℤ))) ∈ (φ '' Icc lo hi)) ∧
      (∀ i ∈ {i : ℤ | (k : ℤ) ≤ i}, ∀ N : ℕ,
        δ ≤ passExcess ω ((0 : ℤ × ℤ) + (i, 0)) (q (-(N : ℤ))) (q N)) ∧
      (∃ i₁ : ℤ, ∀ i : ℤ, i₁ ≤ i → ∀ N : ℕ,
        (0 : ℝ) * δ ≤ passExcess ω ((0 : ℤ × ℤ) + (i, 0)) (q (-(N : ℤ))) (q N))) ∧
    (∀ᶠ z in toContact U, ∀ p : grid.Walk (0 : ℤ × ℤ) z, p.IsPath → IsGeodesic ω p →
      ∀ w ∈ p.support, w.2 ≤ (0 : ℤ × ℤ).2 → ‖toPlane (w - (0 : ℤ × ℤ))‖ ≤ (((k - 1) / 2 : ℕ) : ℝ)) ∧
    (∀ᶠ z in toContact {u : Plane | -u ∈ U}, ∀ p : grid.Walk (0 : ℤ × ℤ) z, p.IsPath → IsGeodesic ω p →
      ∀ w ∈ p.support, (0 : ℤ × ℤ).2 ≤ w.2 → ‖toPlane (w - (0 : ℤ × ℤ))‖ ≤ (((k - 1) / 2 : ℕ) : ℝ))

theorem toPlane_add (x y : ℤ × ℤ) : toPlane (x + y) = toPlane x + toPlane y := by
  ext i
  fin_cases i <;> simp [toPlane]

/-- Translation cofinality (Part I, Section 8): the filter of terminals `z → K` is preserved by `z ↦ z + v`. -/
theorem tendsto_add_toContact (K : Set Plane) (hK : IsCompact K) (v : ℤ × ℤ) :
    Tendsto (fun z : ℤ × ℤ => z + v) (toContact K) (toContact K) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [toContact]
  rw [tendsto_toContact_iff hK hne]
  have hid := (tendsto_toContact_iff hK hne).1 tendsto_id
  simp only [id] at hid
  refine ⟨((add_left_injective v).tendsto_cofinite).mono_left inf_le_left, ?_⟩
  have hb : Tendsto (fun z : ℤ × ℤ => 2 * ‖toPlane v‖ / ‖toPlane z‖) (toContact K) (𝓝 0) :=
    (tendsto_const_nhds.div_atTop Shape.tendsto_norm_toPlane_cofinite).mono_left inf_le_left
  have hsum := hid.2.add hb
  rw [add_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall fun z => Metric.infDist_nonneg) ?_ hsum
  filter_upwards [(Filter.eventually_cofinite_ne (0 : ℤ × ℤ)).filter_mono
    (inf_le_left : toContact K ≤ cofinite)] with z hz
  refine (Metric.infDist_le_infDist_add_dist (s := K)
    (x := unitDir (z + v)) (y := unitDir z)).trans ?_
  gcongr
  rw [dist_eq_norm]
  have h := R418.Trap.norm_unitDir_sub_le (a := toPlane (z + v)) (b := toPlane z) (Shape.toPlane_ne_zero hz)
  rw [toPlane_add, add_sub_cancel_left] at h
  unfold unitDir
  rw [toPlane_add]
  exact h

/-- Translating a walk by `o` transports paths, geodesics of the translated configuration, and supports. -/
theorem exists_shifted_walk (ω : Config) (o : ℤ × ℤ) {a b c d : ℤ × ℤ} (hc : a + o = c) (hd : b + o = d)
    (p' : grid.Walk a b) :
    ∃ p : grid.Walk c d, (p'.IsPath → p.IsPath) ∧ (IsGeodesic (Shape.shift o ω) p' → IsGeodesic ω p) ∧
      ∀ w ∈ p'.support, w + o ∈ p.support := by
  subst hc hd
  refine ⟨Bridge.walkEquivOfIso (Bridge.shiftIso o) a b p', fun h => ?_, fun h => ?_, fun w hw => ?_⟩
  · exact (Bridge.isPath_walkEquivOfIso _ _).2 h
  · unfold IsGeodesic at h ⊢
    rw [Shape.shift_apply, Bridge.walkCost_comp_edgeShift, Bridge.passageTime_comp_edgeShift] at h
    exact h
  · have h := Bridge.support_walkEquivOfIso (Bridge.shiftIso o) p'
    have hm : w + o ∈ (Bridge.walkEquivOfIso (Bridge.shiftIso o) a b p').support := by
      rw [h]
      exact List.mem_map.2 ⟨w, hw, rfl⟩
    exact hm

/-- The offset event at the site `o` for `ω` gives the offset event at the origin for the translated configuration. -/
theorem offset_shift (ω : Config) (o : ℤ × ℤ) (r : ℤ → ℤ → Prop)
    (hr : ∀ x y c : ℤ, r (x + c) (y + c) ↔ r x y) (K : Set Plane) (hK : IsCompact K) (H : ℝ)
    (h : ∀ᶠ z in toContact K, ∀ p : grid.Walk o z, p.IsPath → IsGeodesic ω p →
      ∀ w ∈ p.support, r w.2 o.2 → ‖toPlane (w - o)‖ ≤ H) :
    ∀ᶠ z in toContact K, ∀ p : grid.Walk (0 : ℤ × ℤ) z, p.IsPath → IsGeodesic (Shape.shift o ω) p →
      ∀ w ∈ p.support, r w.2 (0 : ℤ × ℤ).2 → ‖toPlane (w - (0 : ℤ × ℤ))‖ ≤ H := by
  filter_upwards [(tendsto_add_toContact K hK o).eventually h] with z hz p' hp' hg w' hw' hr'
  obtain ⟨p, hpath, hgeo, hsup⟩ := exists_shifted_walk ω o (zero_add o) rfl p'
  have := hz p (hpath hp') (hgeo hg) (w' + o) (hsup w' hw')
    (by
      have h2 := (hr w'.2 (0 : ℤ × ℤ).2 o.2).2 hr'
      have h3 : (0 : ℤ × ℤ).2 + o.2 = o.2 := by simp
      rw [h3] at h2
      rw [Prod.snd_add]
      exact h2)
  simpa using this

theorem passExcess_shift (ω : Config) (o x b z : ℤ × ℤ) :
    passExcess (Shape.shift o ω) x b z = passExcess ω (x + o) (b + o) (z + o) := by
  simp only [passExcess, Shape.passageTime_shift]

/-- A witness at `o` for `ω` with finite offsets at `o` is a marked origin of the translated configuration. -/
theorem marked_shift_of_witness (μ : PlaneNorm) (lo hi : ℝ) (φ : ℝ → Plane →L[ℝ] ℝ) (U : Set Plane)
    (hU : IsCompact U) (n₀ k : ℕ) (δ : ℝ) (ω : Config) (o : ℤ × ℤ) (q : ℤ → ℤ × ℤ)
    (hq : Function.Injective q) (hb : IsBigeodesic ω q) (h0 : q 0 = o)
    (h121 : ∀ j : ℕ, n₀ ≤ j → fderiv ℝ (⇑μ.1) (toPlane (q j - o)) ∈ (φ '' Icc lo hi) ∧
      fderiv ℝ (⇑μ.1) (-toPlane (q (-(j : ℤ)) - o)) ∈ (φ '' Icc lo hi))
    (hex : ∀ i : ℤ, (k : ℤ) ≤ i → ∀ N : ℕ, δ ≤ passExcess ω (o + (i, 0)) (q (-(N : ℤ))) (q N))
    (hup : ∀ᶠ z in toContact U, ∀ p : grid.Walk o z, p.IsPath → IsGeodesic ω p →
      ∀ w ∈ p.support, w.2 ≤ o.2 → ‖toPlane (w - o)‖ ≤ (((k - 1) / 2 : ℕ) : ℝ))
    (hlow : ∀ᶠ z in toContact {u : Plane | -u ∈ U}, ∀ p : grid.Walk o z, p.IsPath → IsGeodesic ω p →
      ∀ w ∈ p.support, o.2 ≤ w.2 → ‖toPlane (w - o)‖ ≤ (((k - 1) / 2 : ℕ) : ℝ)) :
    Marked μ lo hi φ U n₀ k δ (Shape.shift o ω) := by
  refine ⟨⟨fun n => q n - o, fun a b hab => hq (by simpa using hab), ?_, by simp [h0], ?_, ?_,
    ⟨0, fun i _ N => by rw [zero_mul]; exact passExcess_nonneg _ _ _ _⟩⟩,
    offset_shift ω o (· ≤ ·) (fun x y c => by simp) U hU _ hup,
    offset_shift ω o (fun x y => y ≤ x) (fun x y c => by simp) _ hU.neg _ hlow⟩
  · exact (Bigeo.Part1.isBigeodesic_envAct_iff_aux ω o _).2 (by simpa using hb)
  · intro j hj
    simpa using h121 j hj
  · intro i hi N
    rw [passExcess_shift, show ((0 : ℤ × ℤ) + (i, 0)) + o = o + (i, 0) by rw [zero_add, add_comm]]
    simpa using hex i hi N

end AhlbergHoffman.Ordinary.NoLineOfPositiveSlopeAux
