/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.MidpointLower.Corner
public import AhlbergHoffman.A2.PartC.Expectation.DoubleCone
public import AhlbergHoffman.A2.PartC.Expectation.Spacing
public import AhlbergHoffman.A2.PartC.Expectation.Stationarity

/-! # The count-lower estimate and the no-visit property

The two central wedges at the corners `us` and `vs`, a common transverse cone cutoff and the
translates by the marks `x_i = i ℓ η₀` give events `I_{k,i}` whose probability is at least
that of the geodesic event up to `2ε` plus a sequence tending to zero, and on which no other
mark lies on the translated finite geodesic.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal Classical

namespace AhlbergHoffman.A2.PartC

theorem expectationLower_exists_measurable_good {P : Measure Config} {p : Config → Prop}
    (h : ∀ᵐ ω ∂P, p ω) :
    ∃ S : Set Config, MeasurableSet S ∧ P Sᶜ = 0 ∧ ∀ ω ∈ S, p ω := by
  obtain ⟨t, hts, htm, htn⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  refine ⟨tᶜ, htm.compl, by rwa [compl_compl], fun ω hω => ?_⟩
  by_contra hp
  exact hω (hts hp)

theorem expectation_midpoint_count_lower (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (hA15 : ∀ {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G r → ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) ⊆ contactArc μ r)
    (hA20 : ∀ {G H : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G r → IsCanonicalFamily P H r →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, G ω x = H ω x)
    (hA21 : ∀ {G₁ G₂ G₃ : Config → ℤ × ℤ → ℕ → ℤ × ℤ} {r₁ r₂ r₃ : Plane →L[ℝ] ℝ},
      IsCanonicalFamily P G₁ r₁ → IsCanonicalFamily P G₂ r₂ → IsCanonicalFamily P G₃ r₃ →
      ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ,
        EndsCCW (G₁ ω x) (G₂ ω x) (G₃ ω x) ↔ SlopeCCW r₁ r₂ r₃)
    (hA31 : ∀ (s : ℕ → Plane →L[ℝ] ℝ) (r : Plane →L[ℝ] ℝ), (∀ n, s n ∈ slopeSet P) →
      ((∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW (s n) (s (n + 1)) r) ∨
        ∀ n, s (n + 1) = s n ∨ s (n + 1) = r ∨ SlopeCCW r (s (n + 1)) (s n)) →
      Tendsto s atTop (𝓝 r) →
      ∀ (Gs : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ),
        (∀ n, IsCanonicalFamily P (Gs n) (s n)) → IsCanonicalFamily P G r →
        ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, Tendsto (fun n => Gs n ω x) atTop (𝓝 (G ω x))) ∧
          ∃ (Bs : ℕ → ℤ × ℤ → ℤ × ℤ → ℝ) (B : ℤ × ℤ → ℤ × ℤ → ℝ),
            (∀ n, IsBusemann ω (Gs n ω 0) (Bs n)) ∧ IsBusemann ω (G ω 0) B ∧
            ∀ x y : ℤ × ℤ, ∀ᶠ n in atTop, Bs n x y = B x y)
    (hA33 : ∀ {r : Plane →L[ℝ] ℝ}, r ∈ slopeSet P →
      ∃ r' ∈ slopeSet P, ∀ x : Plane, r' x = r (planeRot x))
    (hB06 : ∀ {a b : Plane →L[ℝ] ℝ}, IsGap (slopeSet P) a b →
      ∀ {Ga Gb : Config → ℤ × ℤ → ℕ → ℤ × ℤ},
      IsCanonicalFamily P Ga a → IsCanonicalFamily P Gb b →
      ∀ᵐ ω ∂P, (∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ¬ EndsCCW (Ga ω x) g (Gb ω x)) ∨
        ∀ x : ℤ × ℤ, {g | g ∈ rays ω x ∧ EndsCCW (Ga ω x) g (Gb ω x)}.Infinite)
    (hDc : IsClosed (slopeSet P)) (hDs : ∀ r ∈ slopeSet P, IsSupporting μ r)
    (hA26 : ∀ {q : Plane}, μ.1 q = 1 → (supportSet μ q).extremePoints ℝ ⊆ slopeSet P)
    (hC27 : ∀ (P : Measure Config) [IsProbabilityMeasure P],
    AssumptionA2 P → ∀ (μ : PlaneNorm), IsShapeNorm P μ → ∀ (u v : ℕ → ℤ × ℤ),
    Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop →
    ∀ {w : Plane}, ‖w‖ = 1 → Tendsto (fun k => unitDir (v k)) atTop (𝓝 w) →
    IsActiveCorner P μ ((μ.1 w)⁻¹ • w) → ∀ {rm rp : Plane →L[ℝ] ℝ},
    rm ∈ (supportSet μ ((μ.1 w)⁻¹ • w)).extremePoints ℝ →
    rp ∈ (supportSet μ ((μ.1 w)⁻¹ • w)).extremePoints ℝ → rm ≠ rp →
    (∀ r ∈ supportInterior μ ((μ.1 w)⁻¹ • w), SlopeCCW rm r rp) →
    ∀ {Gm Gp Gn : Config → ℤ × ℤ → ℕ → ℤ × ℤ}, IsCanonicalFamily P Gm rm →
    IsCanonicalFamily P Gp rp → IsCanonicalFamily P Gn (-rm) →
      Tendsto (fun k => P {ω | 0 ∈ geoSet ω (u k) (v k) ∧
      ¬ ∃ (hω : IsMetricConfig ω) (hm : Gm ω 0 ∈ rays ω 0) (hp : Gp ω 0 ∈ rays ω 0)
        (hn : Gn ω 0 ∈ rays ω 0) (hext : EndsCCW (Gp ω 0) (Gn ω 0) (Gm ω 0)),
        v k ∈ wedge (Gm ω 0) (Gp ω 0) (Gn ω 0) hω hm hp hn (Or.inr hext)}) atTop (𝓝 0))
    (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop)
    {us vs : Plane} (hus : ‖us‖ = 1) (hvs : ‖vs‖ = 1)
    (hu : Tendsto (fun k => unitDir (u k)) atTop (𝓝 us))
    (hv : Tendsto (fun k => unitDir (v k)) atTop (𝓝 vs))
    (hau : IsActiveCorner P μ ((μ.1 us)⁻¹ • us)) (hav : IsActiveCorner P μ ((μ.1 vs)⁻¹ • vs))
    {ξ : ℤ × ℤ} (hξ : IsPrimitiveVec ξ) (hξu : bracketPairing ξ us < 0)
    (hξv : 0 < bracketPairing ξ vs) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∀ M : ℕ, ∃ I : Fin M → ℕ → Set Config,
      (∀ i k, MeasurableSet (I i k)) ∧
      (∃ d : ℕ → ℝ≥0∞, Tendsto d atTop (𝓝 0) ∧
        ∀ k (i : Fin M), P {ω | 0 ∈ geoSet ω (u k) (v k)} ≤
          P (I i k) + (ENNReal.ofReal (2 * ε) + d k)) ∧
      ∀ k (i : Fin M), ∀ ω ∈ I i k,
        expectationTransverseShift ξ ℓ i ∈ geoSet ω (u k + expectationTransverseShift ξ ℓ i) (v k + expectationTransverseShift ξ ℓ i) ∧
          ∀ j : Fin M, j ≠ i → expectationTransverseShift ξ ℓ j ∉ geoSet ω (u k + expectationTransverseShift ξ ℓ i) (v k + expectationTransverseShift ξ ℓ i) := by
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨aV, bV, eV, haVm, hbVm, heVm, hgV, dV, hdV, hboundV⟩ :=
    expectationLower_corner_data P hP μ hμ hA15 hA20 hA21 hA31 hA33 hB06 hDc hDs hA26 hC27
      u v huv hvs hv hav hε2
  have huv' : Tendsto (fun k => min (max |(v k).1| |(v k).2|) (max |(u k).1| |(u k).2|))
      atTop atTop := by
    have h : (fun k => min (max |(v k).1| |(v k).2|) (max |(u k).1| |(u k).2|)) =
        fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|) :=
      funext fun k => min_comm _ _
    rw [h]
    exact huv
  obtain ⟨aU, bU, eU, haUm, hbUm, heUm, hgU, dU, hdU, hboundU⟩ :=
    expectationLower_corner_data P hP μ hμ hA15 hA20 hA21 hA31 hA33 hB06 hDc hDs hA26 hC27
      v u huv' hus hu hau hε2
  obtain ⟨c, hc, ℓ, hℓ, Q, hQm, hQ, hcone⟩ := expectation_exists_double_cone_cutoff P
    aU bU eU aV bV eV haUm hbUm haVm hbVm (ξ := ξ) (A := {us}) (B := {vs})
    (Set.singleton_subset_iff.mpr (mem_sphere_zero_iff_norm.mpr hus)) isCompact_singleton
    isConnected_singleton
    (Set.singleton_subset_iff.mpr (mem_sphere_zero_iff_norm.mpr hvs)) isCompact_singleton
    isConnected_singleton (by rintro z rfl; exact hξu) (by rintro z rfl; exact hξv) hgU hgV
    (ε := ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨S, hSm, hS0, hS⟩ := expectationLower_exists_measurable_good (hgU.and hgV)
  let A : ℕ → Set Config := fun k => {ω | 0 ∈ geoSet ω (u k) (v k)}
  let WU : ℕ → Set Config := fun k => Barrier.wedgeByWalkEvent aU bU (u k)
  let WV : ℕ → Set Config := fun k => Barrier.wedgeByWalkEvent aV bV (v k)
  let I₀ : ℕ → Set Config := fun k => A k ∩ WU k ∩ WV k ∩ Q ∩ S
  have hI₀m : ∀ k, MeasurableSet (I₀ k) := fun k =>
    ((((Barrier.measurableSet_mem_geoSet 0 (u k) (v k)).inter
      (Barrier.measurableSet_wedgeByWalkEvent aU bU haUm hbUm (u k))).inter
      (Barrier.measurableSet_wedgeByWalkEvent aV bV haVm hbVm (v k))).inter hQm).inter hSm
  have key : ∀ k, ∀ ω' ∈ I₀ k, ∀ i j : ℕ, i ≠ j →
      expectationTransverseShift ξ ℓ j - expectationTransverseShift ξ ℓ i ∉
        geoSet ω' (u k) (v k) := by
    intro k ω' hω' i j hij
    obtain ⟨⟨⟨⟨hA, hWU⟩, hWV⟩, hQω⟩, hSω⟩ := hω'
    obtain ⟨⟨hωm, haU, hbU', heU, hrU, -, -, -⟩, ⟨-, haV, hbV', heV, hrV, -, -, -⟩⟩ := hS _ hSω
    have hU : u k ∈ wedge (aU ω') (bU ω') (eU ω') hωm haU hbU' heU hrU :=
      (mem_bracketWedgeTest_iff_wedge hωm haU hbU' heU hrU (u k)).mp hWU
    have hV : v k ∈ wedge (aV ω') (bV ω') (eV ω') hωm haV hbV' heV hrV :=
      (mem_bracketWedgeTest_iff_wedge hωm haV hbV' heV hrV (v k)).mp hWV
    have hconf := expectation_geoSet_subset_wedge_union hωm (x := 0) haU hbU' heU haV hbV' heV
      hrU hrV hA hU hV
    have hcone' : ∀ z ∈ wedge (aU ω') (bU ω') (eU ω') hωm haU hbU' heU hrU ∪
        wedge (aV ω') (bV ω') (eV ω') hωm haV hbV' heV hrV,
        (ℓ : ℝ) ≤ ‖toPlane (z - 0)‖ →
          c * ‖toPlane (z - 0)‖ ≤ |(dotZ ξ (z - 0) : ℝ)| := by
      intro z hz hlz
      rw [sub_zero] at hlz ⊢
      refine (hcone ω' hQω z ?_ hlz).le
      rcases hz with hz | hz
      · exact Or.inl ((mem_bracketWedgeTest_iff_wedge hωm haU hbU' heU hrU z).mpr hz)
      · exact Or.inr ((mem_bracketWedgeTest_iff_wedge hωm haV hbV' heV hrV z).mpr hz)
    have hy : (ℓ : ℝ) ≤ ‖toPlane (expectationTransverseShift ξ ℓ j -
        expectationTransverseShift ξ ℓ i - 0)‖ := by
      rw [sub_zero]
      exact expectation_shift_distance hξ ℓ hij
    have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    exact expectation_no_visit_of_cone (x := 0) hconf hcone' hc hy (hℓpos.trans_le hy)
      (by rw [sub_zero]; exact expectation_shift_normal_zero ξ ℓ i j)
  have hsum : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) + ENNReal.ofReal ε =
      ENNReal.ofReal (2 * ε) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  refine ⟨ℓ, hℓ, fun M => ⟨fun i k => latticeShift (expectationTransverseShift ξ ℓ i) ⁻¹' I₀ k,
    fun i k => measurable_latticeShift _ (hI₀m k), ⟨fun k => dU k + dV k, ?_, ?_⟩, ?_⟩⟩
  · simpa using hdU.add hdV
  · intro k i
    dsimp only
    rw [expectationShift_measure_preimage P hP]
    let BU : Set Config := {ω | 0 ∈ geoSet ω (u k) (v k) ∧ ω ∉ WU k}
    let BV : Set Config := {ω | 0 ∈ geoSet ω (u k) (v k) ∧ ω ∉ WV k}
    have hsub : A k ⊆ I₀ k ∪ BU ∪ BV ∪ Qᶜ ∪ Sᶜ := by
      intro ω hA
      by_cases h1 : ω ∈ WU k
      · by_cases h2 : ω ∈ WV k
        · by_cases h3 : ω ∈ Q
          · by_cases h4 : ω ∈ S
            · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨⟨⟨hA, h1⟩, h2⟩, h3⟩, h4⟩)))
            · exact Or.inr h4
          · exact Or.inl (Or.inr h3)
        · exact Or.inl (Or.inl (Or.inr ⟨hA, h2⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hA, h1⟩)))
    have hmeas : P (A k) ≤ P (I₀ k) + P BU + P BV + P Qᶜ + P Sᶜ :=
      (measure_mono hsub).trans (by
        refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
        refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
        refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
        exact measure_union_le _ _)
    have hBU : P BU ≤ ENNReal.ofReal (ε / 2) + dU k := by
      refine (le_of_eq ?_).trans (hboundU k)
      congr 1
      ext ω
      simp only [BU, WU, Set.mem_ofPred_eq]
      rw [geoSet_comm (v k) (u k)]
    have hBV : P BV ≤ ENNReal.ofReal (ε / 2) + dV k := hboundV k
    calc P {ω | 0 ∈ geoSet ω (u k) (v k)} = P (A k) := rfl
      _ ≤ P (I₀ k) + P BU + P BV + P Qᶜ + P Sᶜ := hmeas
      _ ≤ P (I₀ k) + (ENNReal.ofReal (ε / 2) + dU k) + (ENNReal.ofReal (ε / 2) + dV k) +
          ENNReal.ofReal ε + 0 :=
        add_le_add (add_le_add (add_le_add (add_le_add le_rfl hBU) hBV) hQ) hS0.le
      _ = P (I₀ k) + (ENNReal.ofReal (2 * ε) + (dU k + dV k)) := by
        rw [← hsum]; ring
  · intro k i ω hω
    have hω' : latticeShift (expectationTransverseShift ξ ℓ i) ω ∈ I₀ k := hω
    refine ⟨?_, fun j hji hj => ?_⟩
    · have := (mem_geoSet_latticeShift_iff (expectationTransverseShift ξ ℓ i) ω).mp hω'.1.1.1.1
      simpa only [zero_add] using this
    · refine key k _ hω' i j (fun h => hji (Fin.ext h.symm)) ?_
      refine (mem_geoSet_latticeShift_iff (expectationTransverseShift ξ ℓ i) ω).mpr ?_
      rw [sub_add_cancel]
      exact hj

end AhlbergHoffman.A2.PartC
