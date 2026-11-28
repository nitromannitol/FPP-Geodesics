/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core
public import AhlbergHoffman.Bigeo.Part1.ExcA.Cover
public import AhlbergHoffman.Bigeo.Part1.ExcB.Cover
public import AhlbergHoffman.Bigeo.Part1.CutBCAux
public import AhlbergHoffman.Bigeo.Part1.CutUpperAux2
public import AhlbergHoffman.Bigeo.Part1.CutUpperLabelAux
public import AhlbergHoffman.Bigeo.Part1.Obligations.Busemann
public import AhlbergHoffman.Bigeo.Part1.Meas.Exceptional
public import AhlbergHoffman.Bigeo.Part1.CutLowerAux
public import AhlbergHoffman.Bigeo.Part1.CouplingLawAux
public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Bigeo.Part1.CalRayAux
public import AhlbergHoffman.Bigeo.Part1.OppCoalAux
public import AhlbergHoffman.R418.Allrays.Main
public import AhlbergHoffman.R418.Deductions.Basic
public import AhlbergHoffman.Infra.Convex.Smooth
public import AhlbergHoffman.Statements.Main.AePosAndExistsUniqueGeodesic

/-!
# Exceptional labels and opposite coalescence

Calibrated rays from an arbitrary vertex, the countable Borel covering of the exceptional labels, exceptional
labels in an independent environment, the law of the horizontal-cut coupling, the half-plane transfer, and
simultaneous opposite coalescence.

Statements about `E_{-J}` are those about `E_J` for the vertically reflected chart (`Chart.flip`, `Core/Flip`:
`exceptional (J.flip hD) ω = exceptionalNeg J ω`).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.Bigeo.Part1

/-- **Calibrated rays from every vertex**: almost surely, for every ray `p` with Busemann function `B` and
label `ρ`, and every vertex `x`, there is a ray `q` from `x` calibrated by `B` (`T(x, q_j) = B(x, q_j)` for all
`j`) with the same label. -/
theorem exists_calibrated_ray (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) :
    ∀ᵐ ω ∂P, ∀ (y : ℤ × ℤ), ∀ p ∈ rays ω y, ∀ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo ω p ρ →
      ∀ B : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω p B → ∀ x : ℤ × ℤ,
        ∃ q ∈ rays ω x, (∀ j, (passageTime ω x (q j) : ℝ) = B x (q j)) ∧ BusemannLinearTo ω q ρ := by
  have hsmooth := R418.Deductions.smooth hP hμ
  filter_upwards [ae_pos_and_existsUnique_geodesic P hP, R418.Allrays.allrays hP hμ hsmooth]
    with ω h1 h2
  intro y p hp ρ hρ B hB x
  obtain ⟨q, hq, hcal⟩ := exists_calibrated_ray_of_pos h1.1 h1.2 hp hB x
  obtain ⟨σ, -, hσ, -⟩ := (h2 x).1 q hq
  exact ⟨q, hq, hcal, (eq_of_calibrated hB hcal hρ hσ) ▸ hσ⟩

/-- **The exceptional labels are countable**: there are countably many `𝓑(Ω)`-measurable maps
`σ_m : Ω → J` such that almost surely the exceptional labels satisfy `E_J(ω) ⊆ {σ_m(ω) : m ≥ 1}` (in
particular `E_J(ω)` is countable). (The statement for `E_{-J}` is this one for `Chart.flip`.) -/
theorem exceptional_countable_cover (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ))
    (J : Chart μ D₀) :
    ∃ σ : ℕ → Config → Plane →L[ℝ] ℝ, (∀ m, Measurable (σ m)) ∧ (∀ m ω, σ m ω ∈ J.arc) ∧
      ∀ᵐ ω ∂P, exceptional J ω ⊆ range fun m => σ m ω := by
  obtain ⟨σA, hmA, harcA, hA⟩ := exists_branching_cover P hP μ hμ D₀ J
  obtain ⟨σB, hmB, harcB, hB⟩ := exists_busemannJump_cover P hP μ hμ D₀ J
  refine ⟨fun m => if m % 2 = 0 then σA (m / 2) else σB (m / 2), fun m => ?_, fun m ω => ?_, ?_⟩
  · by_cases h : m % 2 = 0
    · simpa only [h, ite_true] using hmA (m / 2)
    · simpa only [h, ite_false] using hmB (m / 2)
  · by_cases h : m % 2 = 0
    · simpa only [h, ite_true] using harcA (m / 2) ω
    · simpa only [h, ite_false] using harcB (m / 2) ω
  · filter_upwards [hA, hB] with ω ha hb ρ hρ
    obtain ⟨harc, h | h⟩ := hρ
    · obtain ⟨m, hm⟩ := ha ρ harc h
      refine ⟨2 * m, ?_⟩
      have h2 : (2 * m) % 2 = 0 := by omega
      have h3 : 2 * m / 2 = m := by omega
      simp only [h2, h3, ite_true]
      exact hm
    · obtain ⟨m, hm⟩ := hb ρ harc h
      refine ⟨2 * m + 1, ?_⟩
      have h2 : (2 * m + 1) % 2 ≠ 0 := by omega
      have h3 : (2 * m + 1) / 2 = m := by omega
      simp only [h2, h3, ite_false]
      exact hm

/-- **Exceptional labels in an independent environment**: under `P ⊗ P`, almost surely, simultaneously
for every exceptional label `ρ ∈ E_J(V)`, all `W`-rays of label `-ρ` coalesce. -/
theorem ae_prod_coalesce_of_exceptional (P : Measure Config) [IsProbabilityMeasure P]
    (hP : AssumptionA1 P) (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ))
    (J : Chart μ D₀) :
    ∀ᵐ vw ∂(P.prod P), ∀ ρ ∈ exceptional J vw.1, ∀ x y : ℤ × ℤ, ∀ g ∈ rays vw.2 x,
      ∀ h ∈ rays vw.2 y, BusemannLinearTo vw.2 g (-ρ) → BusemannLinearTo vw.2 h (-ρ) →
        R418.Coalesce g h := by
  obtain ⟨σ, -, hσarc, hσ⟩ := exceptional_countable_cover P hP μ hμ D₀ J
  have hnc : ∀ ρ ∈ J.arc, P {w : Config | ∃ x y : ℤ × ℤ, ∃ g ∈ rays w x, ∃ h ∈ rays w y,
      BusemannLinearTo w g (-ρ) ∧ BusemannLinearTo w h (-ρ) ∧ ¬ R418.Coalesce g h} = 0 := by
    intro ρ hρ
    obtain ⟨Ω, G, hm, h1, -, -, -, hG⟩ :=
      canonical_family P hP μ hμ (-ρ) (isSupporting_neg (J.isSupporting_of_mem_arc hρ))
    refine measure_mono_null ?_ ((prob_compl_eq_zero_iff hm).2 h1)
    rintro w ⟨x, y, g, hg, h, hh, hlg, hlh, hc⟩ hw
    obtain ⟨hA, hco, -⟩ := hG w hw
    have e1 : g = G w x := (hA x).2.2.1 g hg hlg
    have e2 : h = G w y := (hA y).2.2.1 h hh hlh
    exact hc (e1 ▸ e2 ▸ hco x y)
  set A : Set (Config × Config) := {vw | ∃ ρ ∈ exceptional J vw.1, ∃ x y : ℤ × ℤ,
      ∃ g ∈ rays vw.2 x, ∃ h ∈ rays vw.2 y, BusemannLinearTo vw.2 g (-ρ) ∧
        BusemannLinearTo vw.2 h (-ρ) ∧ ¬ R418.Coalesce g h} with hA
  have hsec : ∀ᵐ v ∂P, P (Prod.mk v ⁻¹' A) = 0 := by
    filter_upwards [hσ] with v hv
    refine measure_mono_null ?_ (measure_iUnion_null fun m => hnc (σ m v) (hσarc m v))
    rintro w ⟨ρ, hρ, x, y, g, hg, h, hh, hlg, hlh, hc⟩
    obtain ⟨m, hm⟩ := hv hρ
    have hm' : σ m v = ρ := hm
    simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨m, x, y, g, hg, h, hh, by rw [hm']; exact hlg, by rw [hm']; exact hlh, hc⟩
  obtain ⟨A', hA'sub, hA'm, hA'ae⟩ :=
    (nullMeasurableSet_nonCoal_exceptional P J).exists_measurable_subset_ae_eq
  have h0 : (P.prod P) A' = 0 := by
    rw [Measure.prod_apply hA'm]
    rw [lintegral_eq_zero_iff (measurable_measure_prodMk_left hA'm)]
    filter_upwards [hsec] with v hv
    exact measure_mono_null (preimage_mono hA'sub) hv
  have : (P.prod P) A = 0 := by
    rw [← measure_congr hA'ae]; exact h0
  rw [ae_iff]
  refine measure_mono_null ?_ this
  intro vw hvw
  by_contra hn
  apply hvw
  intro ρ hρ x y g hg h hh hlg hlh
  by_contra hc
  exact hn ⟨ρ, hρ, x, y, g, hg, h, hh, hlg, hlh, hc⟩

/-- **P1-38** (lines 1337–1342, display `eq:cut-coupling`): for each `n`, the pair `(V_n, W_n)` of the
horizontal-cut coupling has law `P ⊗ P` under `P ⊗ P_aux`. -/
theorem map_cut_coupling (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)} (J : Chart μ D₀) (n : ℕ) :
    (P.prod (auxLaw P)).map (fun p : Config × AuxConfig => (cutV J n p.1 p.2, cutW J n p.1 p.2)) =
      P.prod P := by
  obtain ⟨F, hF, hiid, -⟩ := hP
  have hPeq : P = Measure.infinitePi fun _ : Edge => F :=
    eq_infinitePi_of_iIndepFun hiid.1 hiid.2
  subst hPeq
  exact map_cut_coupling_infinitePi F J n

/-- **Half-plane transfer, upper rays**: there is a deterministic increasing sequence `n_k` such
that almost surely, for every upper `U`-ray `p` and finite `K ⊆ ℤ²`, for all large `k`, `p` is a
`V_{n_k}`-ray with the same label and the same Busemann function on `K`. -/
theorem cut_transfer_upper (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (J : Chart μ D₀) :
    ∃ nk : ℕ → ℕ, StrictMono nk ∧ ∀ᵐ p ∂(P.prod (auxLaw P)),
      ∀ (x : ℤ × ℤ), ∀ g ∈ rays p.1 x, IsUpperRay J p.1 g → ∀ K : Finset (ℤ × ℤ),
        ∀ᶠ k in atTop, IsRay (cutV J (nk k) p.1 p.2) g ∧
          (∀ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo p.1 g ρ →
            BusemannLinearTo (cutV J (nk k) p.1 p.2) g ρ) ∧
          ∀ B B' : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann p.1 g B → IsBusemann (cutV J (nk k) p.1 p.2) g B' →
            ∀ a ∈ K, ∀ b ∈ K, B' a b = B a b := by
  obtain ⟨nk, hnk, hshape⟩ := exists_subseq_shape_cutV P hP μ hμ J
  refine ⟨nk, hnk, ?_⟩
  have hrb := ae_cutV_ray_busemann P hP μ hμ J nk hnk hshape
  have hray : ∀ᵐ p ∂(P.prod (auxLaw P)), ∀ (x : ℤ × ℤ), ∀ g ∈ rays p.1 x, IsUpperRay J p.1 g →
      ∀ᶠ k in atTop, IsRay (cutV J (nk k) p.1 p.2) g := by
    filter_upwards [hrb] with p hp x g hg hu
    exact (hp x g hg hu ∅).mono fun k hk => hk.1
  have hlab := ae_cutV_label P hP μ hμ J nk hray
  filter_upwards [hrb, hlab] with p hp hl x g hg hu K
  filter_upwards [hp x g hg hu K, hl x g hg hu] with k h1 h2
  exact ⟨h1.1, h2, h1.2⟩

/-- **Half-plane transfer, lower rays**: almost surely, for each fixed `n ≥ 1`, every lower `U`-ray
has a tail that is a `W_n`-ray with the same label. -/
theorem cut_transfer_lower (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (J : Chart μ D₀) :
    ∀ᵐ p ∂(P.prod (auxLaw P)), ∀ n : ℕ, 1 ≤ n → ∀ (x : ℤ × ℤ), ∀ q ∈ rays p.1 x, IsLowerRay J p.1 q →
      ∃ L : ℕ, IsRay (cutW J n p.1 p.2) (fun j => q (L + j)) ∧
        ∀ ρ : Plane →L[ℝ] ℝ, BusemannLinearTo p.1 q ρ →
          BusemannLinearTo (cutW J n p.1 p.2) (fun j => q (L + j)) ρ := by
  have hsmooth := R418.Deductions.smooth hP hμ
  have hPcopy := hP
  obtain ⟨F, hF, hiid, -⟩ := hPcopy
  let Good (ω : Config) : Prop :=
    (∀ e : Edge, 0 < ω e) ∧
    (∀ ε > 0, ∃ K, 0 ≤ K ∧ ∀ a b : ℤ × ℤ,
      |(passageTime ω a b : ℝ) - μ.1 (toPlane b - toPlane a)| ≤
        ε * (‖toPlane a‖ + ‖toPlane b‖) + K) ∧
    Tendsto (fun z : ℤ × ℤ => |(passageTime ω 0 z : ℝ) - μ.1 (toPlane z)| /
      ‖toPlane z‖) cofinite (𝓝 0) ∧
    ∀ x : ℤ × ℤ, ∀ g ∈ rays ω x, ∃ σ : Plane →L[ℝ] ℝ,
      IsSupporting μ σ ∧ BusemannLinearTo ω g σ ∧ dir g ⊆ contactArc μ σ
  have hgood : ∀ᵐ ω ∂P, Good ω := by
    filter_upwards [ae_pos_and_existsUnique_geodesic P hP,
      R418.ae_abs_passageTime_sub_le hiid hμ, hμ,
      R418.Allrays.allrays hP hμ hsmooth] with ω hpos hs hsh hall
    exact ⟨hpos.1, hs, hsh, fun x => (hall x).1⟩
  have hU : ∀ᵐ p ∂(P.prod (auxLaw P)), Good p.1 := by
    apply ae_of_ae_map measurable_fst.aemeasurable
    simpa only [Measure.map_fst_prod, measure_univ, one_smul] using hgood
  have hW : ∀ᵐ p ∂(P.prod (auxLaw P)), ∀ n : ℕ, Good (cutW J n p.1 p.2) := by
    apply ae_all_iff.2
    intro n
    have hlaw : (P.prod (auxLaw P)).map (fun p : Config × AuxConfig => cutW J n p.1 p.2) = P := by
      have hh := congrArg (fun m : Measure (Config × Config) => m.map Prod.snd)
        (map_cut_coupling P hP J n)
      rw [Measure.map_map measurable_snd ((measurable_cutV J n).prodMk (measurable_cutW J n)),
        Measure.map_snd_prod, measure_univ, one_smul] at hh
      exact hh
    apply ae_of_ae_map (measurable_cutW J n).aemeasurable
    rwa [hlaw]
  filter_upwards [hU, hW] with p hu hw
  intro n hn x q hq hlow
  obtain ⟨ρ, hρ, hlin⟩ := hlow.2.2
  have hdir : R418.IsDirectedIn (contactArc μ (-ρ)) q := by
    apply R418.Deductions.isDirectedIn_of_dir_subset
      (R418.Deductions.tendsto_cofinite_of_isRay hu.1 hq.2)
    exact (R418.rayb_supporting_direction p.1 μ hu.2.2.1 hq.2 hlow.1 hlin).2
  obtain ⟨L, htail⟩ := cutLower_exists_tail J n p.1 p.2 hq.2 hρ hlin hdir (hw n).2.1
  refine ⟨L, htail, ?_⟩
  intro τ hτ
  have hτeq : τ = -ρ := R418.Deductions.eq_of_busemannLinearTo hsmooth hu.1 hu.2.2.1 hq.2 hτ hlin
  obtain ⟨σ, hσs, hσ, -⟩ := (hw n).2.2.2 (q L) (fun j => q (L + j)) ⟨by simp, htail⟩
  have hdt : R418.IsDirectedIn (contactArc μ (-ρ)) (fun j => q (L + j)) := by
    simpa only [Nat.add_comm] using (R418.Sector.isDirectedIn_shift_iff q L).2 hdir
  have hσeq : σ = -ρ := R418.Sector.eq_of_isDirectedIn hsmooth (hw n).1 (hw n).2.2.1
    (isSupporting_neg (J.isSupporting_of_mem_arc hρ)) htail hdt hσ
  simpa only [hτeq, hσeq] using hσ

/-- **Opposite coalescence**: almost surely, for every `ρ ∈ E_J(ω)` all rays of label
`-ρ` coalesce, and for every `λ ∈ E_{-J}(ω)` all rays of label `-λ` coalesce. -/
theorem ae_opposite_coalescence (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA1 P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (D₀ : Set (Plane →L[ℝ] ℝ)) (hD₀ : IsChartBase μ D₀)
    (J : Chart μ D₀) :
    ∀ᵐ ω ∂P,
      (∀ ρ ∈ exceptional J ω, ∀ x y : ℤ × ℤ, ∀ g ∈ rays ω x, ∀ h ∈ rays ω y,
        BusemannLinearTo ω g (-ρ) → BusemannLinearTo ω h (-ρ) → R418.Coalesce g h) ∧
      ∀ l ∈ exceptionalNeg J ω, ∀ x y : ℤ × ℤ, ∀ g ∈ rays ω x, ∀ h ∈ rays ω y,
        BusemannLinearTo ω g (-l) → BusemannLinearTo ω h (-l) → R418.Coalesce g h := by
  have hD : ∀ ρ ∈ D₀, -ρ ∈ D₀ := hD₀.2.2.1
  have hpos := (ae_pos_and_existsUnique_geodesic P hP).mono fun _ h => h.1
  have key : ∀ J' : Chart μ D₀, ∀ᵐ ω ∂P, OppCoal J' ω := fun J' =>
    ae_opp_coalesce_of_inputs P J' hpos (ae_prod_coalesce_of_exceptional P hP μ hμ D₀ J')
      (map_cut_coupling P hP J') (cut_transfer_upper P hP μ hμ D₀ J')
      (cut_transfer_lower P hP μ hμ D₀ J')
  filter_upwards [key J, key (J.flip hD)] with ω h1 h2
  refine ⟨h1, ?_⟩
  rw [← exceptional_flip J hD]
  exact h2

end AhlbergHoffman.Bigeo.Part1
