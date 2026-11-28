/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Core
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Statements.ContactArc
public import AhlbergHoffman.Statements.Dir
public import AhlbergHoffman.A2.Statements.LatticeSymmetry
public import AhlbergHoffman.R418.Rayb.Supporting
public import AhlbergHoffman.R418.Rayb.Cocycle
public import AhlbergHoffman.A2.PartA.Obligations.Cocycle
public import AhlbergHoffman.A2.PartA.ContactWidthAux
public import AhlbergHoffman.A2.PartA.CommonDirAux

/-!
# Slopes and directions of environmental coalescing families

The canonical family theorem and its proof, using the stationary cocycle lemma and the contact-width remark.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartA

/-- **Asymptotic slope**: under A2 every environmental coalescing
family has an asymptotic slope (its common Busemann function is a dominated environmental cocycle). -/
theorem exists_isCanonicalFamily_of_isCoalescingFamily (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ} (hG : IsCoalescingFamily P G) :
    ∃ r : Plane →L[ℝ] ℝ, IsCanonicalFamily P G r := by
  obtain ⟨hGm, hGray, hGcov, hGcoal⟩ := hG
  have hgood : ∀ᵐ ω ∂P, (∀ x, G ω x ∈ rays ω x) ∧ ∀ x y, R418.Coalesce (G ω x) (G ω y) := by
    filter_upwards [hGray, hGcoal] with ω h1 h2 using ⟨h1, h2⟩
  have hBus : ∀ᵐ ω ∂P, ∀ x, IsBusemann ω (G ω x) (R418.familyBusemann G ω) := by
    filter_upwards [hgood] with ω h
    exact R418.isBusemann_familyBusemann h.1 h.2
  have hTm : ∀ x n, Measurable fun ω => (passageTime ω x (G ω 0 n) : ℝ) := by
    intro x n
    have hU : Measurable fun p : Config × (ℤ × ℤ) => (passageTime p.1 x p.2 : ℝ) :=
      measurable_from_prod_countable_left fun v => Shape.measurable_passageTime_real x v
    have hGcoord : Measurable fun ω => G ω 0 n :=
      (measurable_pi_iff.mp ((measurable_pi_iff.mp hGm) 0)) n
    exact hU.comp (measurable_id.prodMk hGcoord)
  have hm : ∀ x y, AEMeasurable (fun ω => R418.familyBusemann G ω x y) P := by
    intro x y
    refine aemeasurable_of_tendsto_metrizable_ae'
      (fun n => ((hTm x n).sub (hTm y n)).aemeasurable) ?_
    filter_upwards [hBus] with ω h
    exact h 0 x y
  let hE := AhlbergHoffman.A2.isStationaryExtension_self_of_translationInvariant hP.ergodic.1
  have hcov : ∀ z, ∀ᵐ ω ∂P, ∀ x y,
      R418.familyBusemann G (R418.envAct z ω) x y =
        R418.familyBusemann G ω (x + z) (y + z) := by
    intro z
    filter_upwards [hBus, hE.ae_act z hBus, hGcov] with ω h1 h2 h3 x y
    have hshift : ∀ v, G (R418.envAct z ω) v = fun k => G ω (v + z) k - z := by
      intro v
      rw [R418.envAct, ← AhlbergHoffman.A2.latticeShift_eq_shift]
      exact h3 v z
    refine tendsto_nhds_unique (h2 0 x y) ((h1 z (x + z) (y + z)).congr fun n => ?_)
    simp only [R418.passageTime_envAct, hshift, zero_add, sub_add_cancel]
  obtain ⟨b, hbm, hbc, hbae⟩ := hE.exists_covariant_cocycle hm hcov
  have hbBus : ∀ᵐ ω ∂P, ∀ x, IsBusemann ω (G ω x) (b ω) := by
    filter_upwards [hBus, hbae] with ω h1 h2
    rwa [h2]
  have hb : R418.IsDominatedCocycle P R418.envAct id b := by
    refine ⟨hbm, hbc, ?_, ?_⟩
    · filter_upwards [hbBus] with ω h x y w using R418.isBusemann_add (h 0) x y w
    · filter_upwards [hbBus] with ω h x y using R418.isBusemann_abs_le (h 0) x y
  have hbcLat : ∀ᵐ ω ∂P, ∀ z x y,
      b (AhlbergHoffman.A2.latticeShift z ω) x y = b ω (x + z) (y + z) := by
    filter_upwards [] with ω z x y
    have hshift : AhlbergHoffman.A2.latticeShift z ω = R418.envAct z ω := by
      rw [R418.envAct, AhlbergHoffman.A2.latticeShift_eq_shift]
    rw [hshift]
    exact hbc ω z x y
  obtain ⟨r, hAsym, -⟩ :=
    exists_slope_of_environmental P hP hbm hbcLat hb.ae_additive hb.ae_abs_le
  have hG' : IsCoalescingFamily P G := ⟨hGm, hGray, hGcov, hGcoal⟩
  refine ⟨r, hG', ?_⟩
  filter_upwards [hbBus, hAsym] with ω h1 h2
  exact R418.busemannLinearTo_iff.mpr ⟨b ω, h1 0, h2⟩

/-- **Directions in the contact arc** (`Dir(G_r(x)) ⊆ S_r`): under A2 the rays of a canonical
family have, almost surely, their directions in the contact arc `S_r`. -/
theorem ae_dir_subset_contactArc (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {r : Plane →L[ℝ] ℝ} (hG : IsCanonicalFamily P G r) :
    ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) ⊆ contactArc μ r := by
  obtain ⟨-, hrays, -, hcoal⟩ := hG.1
  filter_upwards [R418.rayb_supporting_direction_ae P μ hμ, ae_isMetricConfig P hP, hrays, hcoal,
    hG.2] with ω h hω hr hc hlin x
  obtain ⟨B, hB, hBl⟩ := hlin
  exact (h hω.1 (G ω x) r (hr x).2 ⟨B, R418.IsBusemann.of_coalesce hB (hc 0 x), hBl⟩).2

/-- **The slope is supporting** (`D ⊆ 𝒮`): under A2 the slope of a canonical family is
a supporting functional. -/
theorem isSupporting_of_isCanonicalFamily (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA2 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {r : Plane →L[ℝ] ℝ} (hG : IsCanonicalFamily P G r) : IsSupporting μ r := by
  obtain ⟨-, hrays, -, -⟩ := hG.1
  have hne : (ae P).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω, ⟨h, hω⟩, hr, hlin⟩ := (((R418.rayb_supporting_direction_ae P μ hμ).and
    (ae_isMetricConfig P hP)).and (hrays.and hG.2)).exists
  exact (h hω.1 (G ω 0) r (hr 0).2 hlin).1

/-- **Common direction set**: under A2 a canonical family has a
deterministic common direction set, a nonempty compact connected subset of `S_r` (coalescence makes
`Dir(G_r(x))` independent of `x`, covariance makes it invariant, ergodicity deterministic). -/
theorem exists_common_dir (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) {G : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    {r : Plane →L[ℝ] ℝ} (hG : IsCanonicalFamily P G r) :
    ∃ K ⊆ contactArc μ r, IsCompact K ∧ IsConnected K ∧ ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) = K := by
  classical
  obtain ⟨hGm, hGray, hGcov, hGcoal⟩ := hG.1
  let F : Config → ℕ → Plane := fun ω n => unitDir (G ω 0 n)
  let S : Set Plane → Set Config := fun U => commonDirHitApproxSet F U
  let H : Set Plane → Set Config := fun U => {ω | ∃ u, u ∈ dir (G ω 0) ∧ u ∈ U}
  have hGcoord : ∀ n, Measurable (fun ω => G ω 0 n) := by
    intro n
    exact (measurable_pi_iff.mp ((measurable_pi_iff.mp hGm) 0)) n
  have hF : ∀ n, Measurable (fun ω => F ω n) := by
    intro n
    exact (measurable_of_countable (fun z : ℤ × ℤ => unitDir z)).comp (hGcoord n)
  have hSmeas : ∀ U, MeasurableSet (S U) := fun U =>
    measurableSet_commonDirHitApproxSet hF U
  have hGood : ∀ᵐ ω ∂P, IsMetricConfig ω ∧ G ω 0 ∈ rays ω 0 := by
    filter_upwards [ae_isMetricConfig P hP, hGray] with ω hω hR
    exact ⟨hω, hR 0⟩
  have hDirRoots : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) = dir (G ω 0) := by
    filter_upwards [hGcoal] with ω hcoal x
    exact dir_eq_of_coalesce (hcoal x 0)
  have hDirShift : ∀ z : ℤ × ℤ, ∀ᵐ ω ∂P,
      dir (G (latticeShift z ω) 0) = dir (G ω 0) := by
    intro z
    filter_upwards [ae_isMetricConfig P hP, hGray, hGcov, hDirRoots] with ω hω hR hcov hroots
    have hnorm : Tendsto (fun n => ‖toPlane (G ω z n)‖) atTop atTop :=
      Shape.tendsto_norm_toPlane_cofinite.comp
        (R418.Trap.tendsto_cofinite_of_mem_rays hω.1 (hR z))
    calc
      dir (G (latticeShift z ω) 0) = dir (fun n => G ω (0 + z) n - z) :=
        congrArg dir (hcov 0 z)
      _ = dir (G ω z) := by
        simpa [zero_add] using dir_eq_of_sub_of_escape z hnorm
      _ = dir (G ω 0) := hroots z
  have hHitEq : ∀ U ∈ commonDirBasis, S U =ᵐ[P] H U := by
    intro U hU
    filter_upwards [hGood] with ω hω
    have hesc := R418.Trap.tendsto_cofinite_of_mem_rays hω.1.1 hω.2
    have hunit : ∀ᶠ n in atTop, unitDir (G ω 0 n) ∈ Metric.sphere (0 : Plane) 1 := by
      filter_upwards [hesc.eventually (eventually_cofinite_ne 0)] with n hn
      rw [mem_sphere_zero_iff_norm]
      exact R418.Sector.norm_unitDir hn
    have hiff := dirHit_iff_commonDirHitApprox (g := G ω 0) hunit
      ((TopologicalSpace.isBasis_countableBasis Plane).isOpen hU)
    apply propext
    dsimp [S, H]
    rw [mem_commonDirHitApproxSet]
    simpa [F] using hiff.symm
  have hInvariant : ∀ U ∈ commonDirBasis, ∀ z : ℤ × ℤ,
      S U =ᵐ[P] latticeShift z ⁻¹' S U := by
    intro U hU z
    have happrox := hHitEq U hU
    have happroxShift := (hP.ergodic.1 z).quasiMeasurePreserving.ae happrox
    filter_upwards [happrox, happroxShift, hDirShift z] with ω h1 h2 h3
    apply propext
    have h1' : ω ∈ S U ↔ ω ∈ H U := Iff.of_eq h1
    have h2' : latticeShift z ω ∈ S U ↔ latticeShift z ω ∈ H U := Iff.of_eq h2
    change ω ∈ S U ↔ latticeShift z ω ∈ S U
    rw [h1', h2']
    change (∃ u, u ∈ dir (G ω 0) ∧ u ∈ U) ↔
      (∃ u, u ∈ dir (G (latticeShift z ω) 0) ∧ u ∈ U)
    rw [h3]
  have hZeroOne : ∀ U ∈ commonDirBasis, P (S U) = 0 ∨ P (S U) = 1 := by
    intro U hU
    let B : Set Config := ⋃ z : ℤ × ℤ, latticeShift z ⁻¹' S U
    have hBmeas : MeasurableSet B := by
      apply MeasurableSet.iUnion
      intro z
      exact (hSmeas U).preimage (measurable_latticeShift z)
    have hBinv : ∀ w : ℤ × ℤ, latticeShift w ⁻¹' B = B := by
      intro w
      ext ω
      simp only [B, Set.mem_preimage, Set.mem_iUnion]
      constructor
      · rintro ⟨z, hz⟩
        refine ⟨w + z, ?_⟩
        simpa only [latticeShift_latticeShift] using hz
      · rintro ⟨z, hz⟩
        refine ⟨z - w, ?_⟩
        have hsum : w + (z - w) = z := by abel
        simpa only [latticeShift_latticeShift, hsum] using hz
    have hSsub : S U ⊆ B := by
      intro ω hω
      refine Set.mem_iUnion.2 ⟨0, ?_⟩
      simpa only [Set.mem_preimage, latticeShift_zero] using hω
    have hnullDiff : ∀ z : ℤ × ℤ, P (latticeShift z ⁻¹' S U \ S U) = 0 := by
      intro z
      apply measure_mono_null (fun ω hω => ?_) (ae_iff.1 (hInvariant U hU z))
      change ω ∈ latticeShift z ⁻¹' S U ∧ ω ∉ S U at hω
      change ¬ ((ω ∈ S U) = (ω ∈ latticeShift z ⁻¹' S U))
      intro heq
      exact hω.2 ((Iff.of_eq heq).mpr hω.1)
    have hnullB : P (B \ S U) = 0 := by
      apply measure_mono_null (fun ω hω => ?_) (measure_iUnion_null hnullDiff)
      rcases hω with ⟨hωB, hωnot⟩
      obtain ⟨z, hz⟩ := Set.mem_iUnion.1 hωB
      exact Set.mem_iUnion.2 ⟨z, ⟨hz, hωnot⟩⟩
    have hBae : B =ᵐ[P] S U := by
      apply ae_iff.2
      have heq : {ω | ¬ ((ω ∈ B) = (ω ∈ S U))} = B \ S U := by
        ext ω
        by_cases hB : ω ∈ B
        · by_cases hS : ω ∈ S U <;> simp [hB, hS]
        · by_cases hS : ω ∈ S U
          · exact False.elim (hB (hSsub hS))
          · simp [hB, hS]
      rw [heq]
      exact hnullB
    have hmeasure : P B = P (S U) := measure_congr hBae
    rcases hP.ergodic.2 B hBmeas hBinv with h0 | h1
    · left
      rw [← hmeasure]
      exact h0
    · right
      rw [← hmeasure]
      exact h1
  let p (U : Set Plane) := P (S U)
  let K : Set Plane := {u | ∀ U ∈ commonDirBasis, u ∈ U → p U = 1}
  let : Countable {U : Set Plane // U ∈ commonDirBasis} :=
    (TopologicalSpace.countable_countableBasis Plane).to_subtype
  have hEventBits : ∀ᵐ ω ∂P, ∀ U : {U : Set Plane // U ∈ commonDirBasis},
      (ω ∈ S U.1 ↔ p U.1 = 1) := by
    apply ae_all_iff.2
    intro U
    have hzeroone := hZeroOne U.1 U.2
    by_cases hp : p U.1 = 1
    · have hhit : ∀ᵐ ω ∂P, ω ∈ S U.1 := by
        apply ae_iff.2
        exact (prob_compl_eq_zero_iff (hSmeas U.1)).mpr hp
      filter_upwards [hhit] with ω hω
      simp [p, hp, hω]
    · have hzero : p U.1 = 0 := hzeroone.resolve_right hp
      have hmiss : ∀ᵐ ω ∂P, ω ∉ S U.1 := by
        apply ae_iff.2
        simpa [p] using hzero
      filter_upwards [hmiss] with ω hω
      simp [p, hp, hω]
  have hHitAll : ∀ᵐ ω ∂P, ∀ U : {U : Set Plane // U ∈ commonDirBasis},
      (ω ∈ S U.1 ↔ ω ∈ H U.1) := by
    apply ae_all_iff.2
    intro U
    filter_upwards [hHitEq U.1 U.2] with ω hEq
    exact Iff.of_eq hEq
  have hKae : ∀ᵐ ω ∂P, dir (G ω 0) = K := by
    filter_upwards [hGood, hEventBits, hHitAll] with ω hω hbits hhits
    have hprops := dir_nonempty_isCompact_isConnected hω.1 hω.2
    have hclosed : IsClosed (dir (G ω 0)) := hprops.2.1.isClosed
    ext u
    constructor
    · intro hu U hU huU
      have hS : ω ∈ S U := by
        simpa using (hhits ⟨U, hU⟩).2 ⟨u, hu, huU⟩
      exact (hbits ⟨U, hU⟩).1 hS
    · intro huK
      by_contra huDir
      obtain ⟨U, hU, huU, hUout⟩ :=
        (TopologicalSpace.isBasis_countableBasis Plane).exists_subset_of_mem_open huDir hclosed.isOpen_compl
      have hnoHit : ¬ ω ∈ H U := by
        rintro ⟨v, hv, hvU⟩
        exact hUout hvU hv
      have hnoS : ω ∉ S U := by
        intro hS
        apply hnoHit
        simpa using (hhits ⟨U, hU⟩).1 hS
      have hp0 : p U = 0 := (hZeroOne U hU).resolve_right (fun hp => by
        apply hnoS
        simpa using (hbits ⟨U, hU⟩).2 hp)
      have hK := huK U hU huU
      rw [hp0] at hK
      norm_num at hK
  have hArc : K ⊆ contactArc μ r := by
    obtain ⟨ω, ⟨⟨hmetric, hray⟩, hEq⟩, hA15⟩ :=
      ((hGood.and hKae).and (ae_dir_subset_contactArc P hP μ hμ hG)).exists
    intro u hu
    rw [← hEq] at hu
    exact hA15 0 hu
  have hFinal : ∀ᵐ ω ∂P, ∀ x : ℤ × ℤ, dir (G ω x) = K := by
    filter_upwards [hKae, hDirRoots] with ω hK hroots x
    rw [hroots x, hK]
  obtain ⟨ω, hω⟩ :=
    ((hGood.and hKae).and (ae_dir_subset_contactArc P hP μ hμ hG)).exists
  have hprops := dir_nonempty_isCompact_isConnected hω.1.1.1 hω.1.1.2
  have hEq : dir (G ω 0) = K := hω.1.2
  refine ⟨K, hArc, ?_, ?_, hFinal⟩
  · rw [← hEq]
    exact hprops.2.1
  · rw [← hEq]
    exact hprops.2.2

/-- **Contact width** (deterministic): for a norm with the quarter-turn
symmetry, every contact arc `S_r` lies in a strict forward cone of an axial or diagonal integer normal `n`
(`S_r` has angular width at most `π/2`). -/
theorem exists_axialDiagonal_pos_on_contactArc (μ : PlaneNorm)
    (hrot : ∀ x : Plane, μ.1 (planeRot x) = μ.1 x) {r : Plane →L[ℝ] ℝ} (hr : IsSupporting μ r) :
    ∃ n : ℤ × ℤ, n ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)} :
      Set (ℤ × ℤ)) ∧ ∀ u ∈ contactArc μ r, 0 < (n.1 : ℝ) * u 0 + (n.2 : ℝ) * u 1 := by
  exact ContactWidthAux.exists_axialDiagonal_pos_on_contactArc μ hrot hr

end AhlbergHoffman.A2.PartA
