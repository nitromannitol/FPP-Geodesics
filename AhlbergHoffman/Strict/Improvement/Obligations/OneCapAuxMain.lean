/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsIIDWeights
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import AhlbergHoffman.Strict.Improvement.Core.Links
public import AhlbergHoffman.Strict.Improvement.Core.Cap
public import AhlbergHoffman.Strict.Improvement.Core.Swap
public import AhlbergHoffman.Strict.Improvement.Obligations.Extraction
public import AhlbergHoffman.Strict.Improvement.Obligations.TailLoss
public import AhlbergHoffman.Strict.Improvement.Obligations.LinkNegPartMean
public import AhlbergHoffman.Strict.Improvement.Obligations.LinkLocality
public import AhlbergHoffman.Strict.Improvement.Obligations.LinkLtTop
public import AhlbergHoffman.Strict.Improvement.Obligations.PhasesLocality
public import AhlbergHoffman.Strict.Improvement.Obligations.AccessJIidAuxBasic
public import AhlbergHoffman.Strict.Improvement.Obligations.OneCapAuxBasic
public import AhlbergHoffman.Strict.Improvement.Obligations.OneCapAuxProb
public import AhlbergHoffman.Strict.Improvement.Obligations.OneCapAuxPath
public import AhlbergHoffman.Strict.Improvement.Obligations.OneCapAuxRows
public import AhlbergHoffman.Strict.Improvement.Obligations.OneCapAuxArith

/-!
# Proof of `oneCap` ( Proposition 8.4)

Source: Part V, Proposition 8.4 and Section 8.4. Theorem `oneCap_main` proves `oneCap`, with the quantifier order of the paper.

Order of the choices. `δ₀` is the minimum of the initial neighborhoods of the dependencies. For the cycle `q_s`, the preliminary
extraction at the geometric threshold `r₀₀` of `tailLoss` fixes the structural constants `r₀, S, rObs, K, …, c, C_j,
C_K, δ₁, η₁`; `Q₀ = ⌈2K⌉ + 4` and `C_X` is the constant of `link_negPart_mean`. Given `ζ`, put `κ = c ζ`; `tailLoss` fixes
`F'` with `C/F' ≤ κ/12`, then `C_F` and `T_min` with `2 C_F/√T ≤ κ/12` for `T ≥ T_min`. For `T`, `J` the bound is
`B₀ = Q 2^{J-1} T` (`abs_capWeight_le`), `row_concentration` (through `rowConc_world`) gives `δ₀', η₀', N₀` at the
tolerance `ε' = κ/(12(C_j+1))`; then `η` with `C_K η` below `c δ₀'/2, c η₀'/2` and `T C_K η ≤ κ/24`, the thin width
`δ = min(δ₁, F'⁻²)`, and `extraction` gives the final direction tolerance. For a geometry and an initialization bound the size
threshold makes the errors `ε_n, π_n` small.

At one size `n`: on the extraction event the cap sum over the regular pieces is at most `ε_n N + T |𝓘| + H` (`pathwise`, using
`pieceClip`) and, with the row discrepancy `D` (`rowConc_world`), `m̄ c N ≤ ε_n N + T |𝓘| + H + D` (`pointwise`); the
expectation (`integral_combine`) gives `m̄ c N / 2 ≤ K + a + b`, hence `m̄ ≤ ζ`. The second bound is
`min(x⁺, T) ≤ w(x) + x⁻` (`min_max_le_capWeight_add`) with `link_negPart_mean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.OneCapAux


/-- The tail field `J_z = Y_z + c_S + 2 ∑_{|b - z|_∞ ≤ 3K} E_b` of `tailLoss`, as a function of the world. -/
noncomputable abbrev Jfield {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
    {g : RoadGeometry f} {n : ℕ+} (π : RoadPair P g n) (S rObs K Hw : ℕ) (cS : ℝ) :
    ℤ × ℤ → World π.U (Bool × ℤ) → ℝ≥0∞ :=
  AccessJIidAux.field π ⟨S, rObs, K, Hw, 24, π.value + (n : ℝ) ^ (9 / 10 : ℝ)⟩ cS

theorem oneCap_main
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q_s : ℕ, q_s % 8000 = 1 → ∃ Q₀ C_X : ℝ, 1 ≤ Q₀ ∧ 0 ≤ C_X ∧ ∀ Q : ℝ, Q₀ ≤ Q → ∀ ζ : ℝ, 0 < ζ →
      ∃ T_min : ℝ, 0 < T_min ∧ ∀ T : ℝ, T_min ≤ T → ∀ J : ℕ, 1 ≤ J →
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ g : RoadGeometry f, (g.s : ℝ) = 8000 / (q_s : ℝ) →
          NearFaceEndpoints δ g →
          ∀ B : ℕ+ → ℝ, Tendsto (fun n : ℕ+ => B n / (n : ℝ)) atTop (𝓝 0) →
            ∃ N q : ℕ+, ∀ n : ℕ+, N ≤ n → (q : ℕ) ∣ (n : ℕ) → ∀ π : RoadPair P g n, π.value ≤ B n →
              letI := worldMeasurableSpace π.U (Bool × ℤ)
              (∀ h : ℕ, h < q_s → ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
                link π 0 0 (h : ℤ) x ≠ ⊤ ∧ link π 0 0 (h : ℤ) x ≠ ⊥) ∧
              (∀ h : ℕ, h < q_s →
                Integrable (fun x => capWeight Q T J ((link π 0 0 (h : ℤ) x).toReal / π.value))
                    (worldLaw P π.U (Bool × ℤ)) ∧
                  Integrable (fun x => min (max ((link π 0 0 (h : ℤ) x).toReal / π.value) 0) T)
                    (worldLaw P π.U (Bool × ℤ))) ∧
              (1 / (q_s : ℝ)) * ∑ h ∈ Finset.range q_s,
                  ∫ x, capWeight Q T J ((link π 0 0 (h : ℤ) x).toReal / π.value)
                    ∂(worldLaw P π.U (Bool × ℤ)) ≤ ζ ∧
              (1 / (q_s : ℝ)) * ∑ h ∈ Finset.range q_s,
                  ∫ x, min (max ((link π 0 0 (h : ℤ) x).toReal / π.value) 0) T
                    ∂(worldLaw P π.U (Bool × ℤ)) ≤ C_X + ζ := by
  classical
  obtain ⟨δE, hδE, hext⟩ := extraction P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δT, hδT, htail⟩ := tailLoss P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δN, hδN, hneg⟩ := link_negPart_mean P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨δL, hδL, R₀, hR₀, hloc⟩ := link_locality P F hPF p hp hMoment hAtom μ hμ f
  obtain ⟨S₀, hph⟩ := phasesLocality P F hPF p hp hMoment hAtom μ hμ f
  have hδ₀pos : 0 < min δE (min δT (min δN δL)) := lt_min hδE (lt_min hδT (lt_min hδN hδL))
  refine ⟨min δE (min δT (min δN δL)), hδ₀pos, fun q_s hqs => ?_⟩
  have hqpos : 0 < q_s := by omega
  have hqR : (0 : ℝ) < (q_s : ℝ) := by exact_mod_cast hqpos
  -- the structural constants of the extraction, at the geometric threshold of `tailLoss`
  obtain ⟨r₀₀, htail₁⟩ := htail q_s hqs
  obtain ⟨r₀, S, rObs, K, Hw, m, hr₀, hm, hHw, hK, hrObs, hEven, hS, cS, hcS, 𝓔, h𝓔c, h𝓔d, a, Hord, c, Cj, CK,
    δ₁, η₁, m₀, ha, hHord, hm₀, hc, hCj, hCK, hδ₁, hη₁, hgeo⟩ := hext q_s hqs r₀₀
  subst hm
  obtain ⟨C, hC, htail₂⟩ := htail₁ r₀ hr₀ S rObs K Hw 24 (by norm_num) hHw hK hrObs hEven hS cS hcS 𝓔 h𝓔c h𝓔d
    a Hord ha hHord m₀ hm₀
  obtain ⟨Cneg, hCneg, hneg₁⟩ := hneg q_s hqs
  refine ⟨((⌈2 * (K : ℝ)⌉₊ + 4 : ℕ) : ℝ), Cneg, by exact_mod_cast (by omega : 1 ≤ ⌈2 * (K : ℝ)⌉₊ + 4),
    hCneg.le, fun Q hQ ζ hζ => ?_⟩
  have hQ1 : 1 ≤ Q := le_trans (by exact_mod_cast (by omega : 1 ≤ ⌈2 * (K : ℝ)⌉₊ + 4)) hQ
  have hQ0 : 0 ≤ Q := by linarith
  have hQq : (((⌈2 * (K : ℝ)⌉₊ + 3 : ℕ) : ℝ)) + 1 ≤ Q := by push_cast at hQ ⊢; linarith
  -- the constants of the tail loss
  have hκ : 0 < c * ζ := mul_pos hc hζ
  obtain ⟨F', hF'1, hF'⟩ : ∃ F' : ℕ, 1 ≤ F' ∧ 12 * C / (c * ζ) ≤ (F' : ℝ) :=
    ⟨⌈12 * C / (c * ζ)⌉₊ + 1, by omega, by
      have := Nat.le_ceil (12 * C / (c * ζ)); push_cast; linarith⟩
  obtain ⟨CF, hCF, htail₃⟩ := htail₂ F' hF'1
  refine ⟨max 1 ((24 * CF / (c * ζ)) ^ 2), lt_of_lt_of_le one_pos (le_max_left _ _), fun T hT J hJ => ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 ≤ T := by linarith
  have hsqrtT : 24 * CF / (c * ζ) ≤ Real.sqrt T :=
    Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hT)
  -- the observation bound, the tolerance of Lemma 6.4 and the row tolerances
  have hB₀ : 0 ≤ Q * 2 ^ (J - 1) * T := by positivity
  have hCj1 : 0 < Cj + 1 := by linarith
  have hε' : 0 < c * ζ / (12 * (Cj + 1)) := by positivity
  have hσpos : 0 < 1 / (q_s : ℝ) := by positivity
  obtain ⟨δ₀', η₀', hδ₀', hη₀', N₀, hRC⟩ := rowConc_world (f := f) P hPF.1 ⟨q_s, hqpos⟩ (Q * 2 ^ (J - 1) * T) R₀
    (1 / (q_s : ℝ)) (1 / 2) 1 hB₀ hR₀ hσpos (by norm_num) (by norm_num) _ hε'
  have hCK1 : 0 < CK + 1 := by linarith
  have hTCK1 : 0 < T * CK + 1 := by positivity
  obtain ⟨η, hηpos, hη1, hη2, hη3, hη4⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ η₁ ∧ CK * η ≤ δ₀' * c / 2 ∧
      CK * η ≤ η₀' * c / 2 ∧ T * CK * η ≤ c * ζ / 24 := by
    refine ⟨min η₁ (min (δ₀' * c / (2 * (CK + 1))) (min (η₀' * c / (2 * (CK + 1)))
      (c * ζ / (24 * (T * CK + 1))))), by positivity, min_le_left _ _, ?_, ?_, ?_⟩
    · have h1 : min η₁ (min (δ₀' * c / (2 * (CK + 1))) (min (η₀' * c / (2 * (CK + 1)))
          (c * ζ / (24 * (T * CK + 1))))) ≤ δ₀' * c / (2 * (CK + 1)) :=
        (min_le_right _ _).trans (min_le_left _ _)
      exact (mul_le_mul_of_nonneg_left h1 hCK).trans
        (mul_div_succ_le hCK (mul_pos hδ₀' hc).le two_pos)
    · have h1 : min η₁ (min (δ₀' * c / (2 * (CK + 1))) (min (η₀' * c / (2 * (CK + 1)))
          (c * ζ / (24 * (T * CK + 1))))) ≤ η₀' * c / (2 * (CK + 1)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      exact (mul_le_mul_of_nonneg_left h1 hCK).trans
        (mul_div_succ_le hCK (mul_pos hη₀' hc).le two_pos)
    · have h1 : min η₁ (min (δ₀' * c / (2 * (CK + 1))) (min (η₀' * c / (2 * (CK + 1)))
          (c * ζ / (24 * (T * CK + 1))))) ≤ c * ζ / (24 * (T * CK + 1)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg hT0 hCK)).trans
        (mul_div_succ_le (mul_nonneg hT0 hCK) hκ.le (by norm_num))
  have hδth : 0 < min δ₁ (1 / (F' : ℝ) ^ 2) := lt_min hδ₁ (by
    have : (0 : ℝ) < F' := by exact_mod_cast hF'1
    positivity)
  obtain ⟨δ_dir, hδdir, hδdir₀, hgeo'⟩ := hgeo (min δ₁ (1 / (F' : ℝ) ^ 2)) hδth (min_le_left _ _) η hηpos hη1
  refine ⟨min δ_dir (min δE (min δT (min δN δL))), lt_min hδdir hδ₀pos, min_le_right _ _,
    fun g hgs hnear B hB => ?_⟩
  have hnearD : NearFaceEndpoints δ_dir g := hnear.mono (min_le_left _ _)
  have hnearE : ∀ δ' : ℝ, min δE (min δT (min δN δL)) ≤ δ' → NearFaceEndpoints δ' g := fun δ' h =>
    hnear.mono ((min_le_right _ _).trans h)
  obtain ⟨E, hE𝓔, hgeoB⟩ := hgeo' g hgs hnearD
  obtain ⟨εs, πs, hεs, hπs, N₀x, q'x, hx⟩ := hgeoB B hB
  obtain ⟨qT, NT, hT'⟩ := htail₃ g hgs (hnearE _ ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨Nn', qn, hn'⟩ := hneg₁ g hgs
    (hnearE _ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  obtain ⟨Nl, ql, hl'⟩ := hloc q_s hqs g hgs
    (hnearE _ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨Np, qp, hp'⟩ := hph g q_s hqs hgs
  obtain ⟨Nt, ht'⟩ := link_lt_top P F hPF p hp hMoment hAtom μ hμ f g
  -- thresholds for the sequences `ε_n`, `π_n` and for the size `N`
  have hε₁ : 0 < min (δ₀' * c / 2) (min (η₀' * c / 2) (c * ζ / (24 * (T + 1)))) := by positivity
  obtain ⟨Ne, hNe⟩ := eventually_le_pnat εs hεs hε₁
  obtain ⟨Nπ, hNπ⟩ := eventually_le_pnat πs hπs (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨Msz, hMsz⟩ : ∃ M : ℕ, max (12 * CF / (c * ζ)) (max ((N₀ : ℝ) / c) 1) ≤ (M : ℝ) := exists_nat_ge _
  refine ⟨max (max (max N₀x Nπ) (max Ne NT)) (max (max Nn' Nl) (max (max Np Nt) ⟨Msz + 1, Nat.succ_pos _⟩)),
    q'x * qT * qn * ql * qp, fun n hn hq π hπ => ?_⟩
  obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := pnat_dvd5 _ _ _ _ _ n hq
  have hn_x : N₀x ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have hn_π : Nπ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have hn_e : Ne ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have hn_T : NT ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have hn_n : Nn' ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn_l : Nl ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn_p : Np ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hn_t : Nt ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hn_S : (⟨Msz + 1, Nat.succ_pos _⟩ : ℕ+) ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hn))
  have hnM : Msz + 1 ≤ (n : ℕ) := hn_S
  let _ : MeasurableSpace (World π.U (Bool × ℤ)) := worldMeasurableSpace π.U (Bool × ℤ)
  have hPm : IsProbabilityMeasure (worldLaw P π.U (Bool × ℤ)) :=
    WorldLawIndep.isProbabilityMeasure_worldLaw P π.U (Bool × ℤ)
  have hβ1 : 1 ≤ π.value := ExtractionCoarseAux.value_ge_one P F hPF p hp hMoment hAtom μ hμ f π
  have hβ0 : 0 < π.value := by linarith
  obtain ⟨hmeas, hlaw, -⟩ := hp' n hn_p hq5 π
  -- all links are almost surely finite
  have hnegint := hn' n hn_n hq3 π
  have hltTop := ht' n hn_t π
  have hG : Measurable (fun e : EReal => (-e).toENNReal) := by
    have hanti : Antitone (fun e : EReal => (-e).toENNReal) := fun e₁ e₂ h =>
      EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 h)
    exact hanti.measurable
  have hfinAll : ∀ j k : ℤ, ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)),
      link π 0 j k x ≠ ⊤ ∧ link π 0 j k x ≠ ⊥ := by
    intro j k
    have h1 := hnegint 0 hqpos j k
    simp only [Nat.cast_zero, zero_mul] at h1
    have h2 : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), (-(link π 0 j k x)).toENNReal < ⊤ :=
      ae_lt_top (hG.comp (hmeas 0 j k)) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)
    filter_upwards [hltTop 0 j k, h2] with x hx1 hx2
    refine ⟨hx1.ne, fun hbot => ?_⟩
    rw [hbot] at hx2
    simp at hx2
  -- the observations `W_{j,k} = w(X_{j,k}/β)`
  obtain ⟨Gf, hGf⟩ : ∃ Gf : ℤ → ℤ → World π.U (Bool × ℤ) → ℝ,
      ∀ i k x, Gf i k x = capWeight Q T J ((link π 0 i k x).toReal / π.value) :=
    ⟨fun i k x => capWeight Q T J ((link π 0 i k x).toReal / π.value), fun _ _ _ => rfl⟩
  have hΦm : Measurable (fun e : EReal => capWeight Q T J (e.toReal / π.value)) :=
    (capWeight_mono J hQ0 hT0).measurable.comp (measurable_ereal_toReal.div_const _)
  have hGm : ∀ i k, Measurable (Gf i k) := fun i k => by
    have : Gf i k = fun x => capWeight Q T J ((link π 0 i k x).toReal / π.value) := funext (hGf i k)
    rw [this]
    exact measurable_cap _ (hmeas 0 i k) Q T J hQ0 hT0 _
  have hGb : ∀ i k x, |Gf i k x| ≤ Q * 2 ^ (J - 1) * T := fun i k x => by
    rw [hGf]; exact abs_capWeight_le hJ hQ1 hT0 _
  have hGloc : ∀ i k, ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), ∀ᵐ y ∂(worldLaw P π.U (Bool × ℤ)),
      Gf i k (mergeWorld (linkRegion g n R₀ i k) x y) = Gf i k x := by
    intro i k
    have h1 := hl' n hn_l hq4 π 0 hqpos i k
    simp only [Nat.cast_zero, zero_mul] at h1
    filter_upwards [h1] with x hx
    filter_upwards [hx] with y hy
    rw [hGf, hGf]
    exact congrArg (fun e : EReal => capWeight Q T J (e.toReal / π.value)) hy
  have hlawG : ∀ i k : ℤ, ∫ x, Gf i k x ∂(worldLaw P π.U (Bool × ℤ)) =
      ∫ x, Gf 0 ((k - 8000 * i) % (q_s : ℤ)) x ∂(worldLaw P π.U (Bool × ℤ)) := by
    intro i k
    have h0 := hlaw 0 i k le_rfl (by exact_mod_cast hqpos)
    simp only [Int.cast_zero, zero_mul, sub_zero] at h0
    have := integral_eq_of_map_eq (worldLaw P π.U (Bool × ℤ)) (link π 0 i k)
      (link π 0 0 ((k - 8000 * i) % (q_s : ℤ))) (hmeas 0 i k) (hmeas 0 0 _)
      (fun e : EReal => capWeight Q T J (e.toReal / π.value)) hΦm h0
    simpa only [hGf] using this
  obtain ⟨mbar, hmbar⟩ : ∃ mbar : ℝ, mbar = (1 / (q_s : ℝ)) * ∑ h ∈ Finset.range q_s,
      ∫ x, Gf 0 (h : ℤ) x ∂(worldLaw P π.U (Bool × ℤ)) := ⟨_, rfl⟩
  have hmean : ∀ k i₀ : ℤ, (∑ i ∈ Finset.Ico i₀ (i₀ + (((⟨q_s, hqpos⟩ : ℕ+) : ℕ) : ℤ)),
      ∫ x, Gf i k x ∂(worldLaw P π.U (Bool × ℤ))) = (((⟨q_s, hqpos⟩ : ℕ+) : ℕ) : ℝ) * mbar := by
    intro k i₀
    rw [Finset.sum_congr rfl (fun i _ => hlawG i k),
      sum_residues q_s hqs (fun h => ∫ x, Gf 0 h x ∂(worldLaw P π.U (Bool × ℤ))) i₀ k, hmbar]
    field_simp
  have hσg : rowSpacing g = 1 / (q_s : ℝ) := by
    unfold rowSpacing; rw [hgs]; field_simp
  have hs0 : (0 : ℝ) < g.s := by exact_mod_cast g.s_pos
  have hs1 : (g.s : ℝ) < 1 / 4 := by
    have := (Rat.cast_lt (K := ℝ)).2 g.s_lt
    simpa using this
  have hd1 : (1 / 2 : ℝ) ≤ 1 - (g.s : ℝ) ^ 2 := by nlinarith only [hs0, hs1]
  have hd2 : 1 - (g.s : ℝ) ^ 2 ≤ 1 := by nlinarith only [hs0, hs1]
  obtain ⟨W, hWae, hWbd⟩ := hRC g n π hσg hd1 hd2 Gf hGm hGb hGloc mbar hmean
  have hGood : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), (∀ j k : ℤ, link π 0 j k x ≠ ⊤ ∧ link π 0 j k x ≠ ⊥) ∧
      ∀ i k : ℤ, W i k x = Gf i k x :=
    (ae_all_iff.2 fun j => ae_all_iff.2 fun k => hfinAll j k).and
      (ae_all_iff.2 fun i => ae_all_iff.2 fun k => hWae i k)
  -- the extraction event and the tail field
  obtain ⟨Nn, jn, hNn, hj1, hj2, Ω, hΩm, hΩπ, hΩx⟩ := hx n hn_x hq1 π hπ
  have hNn1 : 1 ≤ Nn := (Nat.one_le_pow _ _ n.pos).trans hNn
  have hNnM : Msz + 1 ≤ Nn := hnM.trans ((Nat.le_self_pow two_ne_zero _).trans hNn)
  have hNnR1 : (1 : ℝ) ≤ Nn := by exact_mod_cast hNn1
  have hNnR : max (12 * CF / (c * ζ)) (max ((N₀ : ℝ) / c) 1) ≤ (Nn : ℝ) :=
    hMsz.trans (by exact_mod_cast (by omega : Msz ≤ Nn))
  have hN₀jn : N₀ ≤ jn := by
    have h1 : (N₀ : ℝ) / c ≤ Nn := (le_max_left _ _).trans ((le_max_right _ _).trans hNnR)
    have h2 : (N₀ : ℝ) ≤ jn := by
      rw [div_le_iff₀ hc] at h1
      linarith only [h1, hj1]
    exact_mod_cast h2
  have htailn := hT' n hq2 hn_T π E hE𝓔 Nn hNn1 (min δ₁ (1 / (F' : ℝ) ^ 2)) hδth.le (min_le_right _ _) T hT1
  obtain ⟨H, hHm, hHint, hHle⟩ := tail_package (worldLaw P π.U (Bool × ℤ)) (Jfield π S rObs K Hw cS)
    (fun z => AccessJIidAux.measurable_field π _ cS z) T _ _ htailn
  have hRCapp := hWbd jn hN₀jn
  obtain ⟨D, hDint, hDle⟩ := disc_package (worldLaw P π.U (Bool × ℤ)) _ _ _ hRCapp
  -- the sizes of the error terms
  have hεn : εs n ≤ min (δ₀' * c / 2) (min (η₀' * c / 2) (c * ζ / (24 * (T + 1)))) := hNe n hn_e
  have hep : max (εs n) 0 ≤ c * ζ / (24 * (T + 1)) :=
    max_le (hεn.trans ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)
  have hepδ : εs n ≤ δ₀' * c / 2 := hεn.trans (min_le_left _ _)
  have hepη : εs n ≤ η₀' * c / 2 := hεn.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hNn0 : (0 : ℝ) ≤ Nn := by linarith only [hNnR1]
  have hvarb : (CK * η + εs n) * Nn ≤ δ₀' * jn :=
    calc (CK * η + εs n) * Nn ≤ (δ₀' * c) * Nn :=
          mul_le_mul_of_nonneg_right (by linarith only [hη2, hepδ]) hNn0
      _ = δ₀' * (c * Nn) := by ring
      _ ≤ δ₀' * jn := mul_le_mul_of_nonneg_left hj1 hδ₀'.le
  have hombd : (CK * η + εs n) * Nn ≤ η₀' * jn :=
    calc (CK * η + εs n) * Nn ≤ (η₀' * c) * Nn :=
          mul_le_mul_of_nonneg_right (by linarith only [hη3, hepη]) hNn0
      _ = η₀' * (c * Nn) := by ring
      _ ≤ η₀' * jn := mul_le_mul_of_nonneg_left hj1 hη₀'.le
  have hepn : 0 ≤ max (εs n) 0 := le_max_right _ _
  have hCKη : 0 ≤ CK * η := mul_nonneg hCK hηpos.le
  -- the pointwise inequality on the extraction event
  have hmain : 0 < mbar → mbar ≤ ζ := by
    intro hmb
    have hpt : ∀ᵐ x ∂(worldLaw P π.U (Bool × ℤ)), x ∈ Ω →
        ENNReal.ofReal (mbar * (c * Nn)) ≤
          ENNReal.ofReal (max (εs n) 0 * Nn + T * ((CK * η + max (εs n) 0) * Nn)) + H x + D x := by
      filter_upwards [hGood] with x hx hxΩ
      obtain ⟨hfinx, hWx⟩ := hx
      obtain ⟨m', R, I, v, qq, kk, rows, z, cost, hR, hI, hcost, ⟨l, hl, hcount, hpair, hmem⟩, hcard, hq,
        hdisj, hSq, hOm, hVar, hJz⟩ := hΩx x hxΩ
      have hH : tailSum (fun w => Jfield π S rObs K Hw cS w x) T
          (((List.range m').filter (fun i => decide (i ∉ R))).map z) ≤ H x := by
        rw [← hl]; exact hHle x l ⟨hcount, hpair, hmem⟩
      exact pointwise Q T J (⌈2 * (K : ℝ)⌉₊ + 3) hJ hT0 hQq π.value hβ0 (fun c r => link π 0 c r x) hfinx
        (fun c r => W c r x) (fun c r => (hWx c r).trans (hGf c r x)) m' jn R I hI v qq kk rows z cost
        (fun w => Jfield π S rObs K Hw cS w x) (max (εs n) 0 * Nn) ((CK * η + max (εs n) 0) * Nn)
        (mul_nonneg hepn hNn0) (mul_nonneg (add_nonneg hCKη hepn) hNn0)
        (hcost.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hNn0))
        (hcard.trans (mul_le_mul_of_nonneg_right (by linarith only [le_max_left (εs n) 0]) hNn0))
        hq hdisj hJz mbar (c * Nn) hmb hSq (H x) (D x) hH
        (hDle x rows _ ⟨Finset.sdiff_subset, hVar.trans hvarb, hOm.trans hombd⟩)
    have hcomb := integral_combine (worldLaw P π.U (Bool × ℤ)) Ω hΩm (max (πs n) 0)
      (hΩπ.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) (le_max_right _ _)
      (max_le (hNπ n hn_π) (by norm_num)) H D hHm (C * Nn / F' + CF + CF * (Nn + 1) / Real.sqrt T)
      (c * ζ / (12 * (Cj + 1)) * jn) (max (εs n) 0 * Nn + T * ((CK * η + max (εs n) 0) * Nn))
      (mbar * (c * Nn)) (by positivity) (by positivity)
      (add_nonneg (mul_nonneg hepn hNn0) (mul_nonneg hT0 (mul_nonneg (add_nonneg hCKη hepn) hNn0)))
      hHint hDint hpt
    refine bound_final hc hζ (by linarith only [hNnR1]) (bound_K hT0 hep hη4 hNn0)
      (bound_tail hCF (by exact_mod_cast hF'1) hκ hNnR1 hF' ((le_max_left _ _).trans hNnR) hsqrtT) ?_ hcomb
    calc c * ζ / (12 * (Cj + 1)) * jn ≤ c * ζ / (12 * (Cj + 1)) * (Cj * Nn) :=
          mul_le_mul_of_nonneg_left hj2 (by positivity)
      _ = Cj * (c * ζ / (12 * (Cj + 1))) * Nn := by ring
      _ ≤ c * ζ / 12 * Nn := mul_le_mul_of_nonneg_right (mul_div_succ_le hCj.le hκ.le (by norm_num)) hNn0
      _ = c * ζ * Nn / 12 := by ring
  have hmbζ : mbar ≤ ζ := by
    by_cases hmb : 0 < mbar
    · exact hmain hmb
    · linarith only [hmb, hζ]
  -- integrability and the negative part
  have hint_cap : ∀ h : ℕ, Integrable
      (fun x => capWeight Q T J ((link π 0 0 (h : ℤ) x).toReal / π.value)) (worldLaw P π.U (Bool × ℤ)) := by
    intro h
    refine Integrable.of_bound (measurable_cap _ (hmeas 0 0 _) Q T J hQ0 hT0 _).aestronglyMeasurable
      (Q * 2 ^ (J - 1) * T) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact abs_capWeight_le hJ hQ1 hT0 _
  have hint_min : ∀ h : ℕ, Integrable
      (fun x => min (max ((link π 0 0 (h : ℤ) x).toReal / π.value) 0) T) (worldLaw P π.U (Bool × ℤ)) := by
    intro h
    refine Integrable.of_bound (measurable_minmax _ (hmeas 0 0 _) T _).aestronglyMeasurable T
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (le_max_right _ _) hT0)]
    exact min_le_right _ _
  have hneg : ∀ h : ℕ, Integrable (fun x => max (-((link π 0 0 (h : ℤ) x).toReal / π.value)) 0)
      (worldLaw P π.U (Bool × ℤ)) ∧ ∫ x, max (-((link π 0 0 (h : ℤ) x).toReal / π.value)) 0
        ∂(worldLaw P π.U (Bool × ℤ)) ≤ Cneg := by
    intro h
    have h1 := hnegint 0 hqpos 0 h
    simp only [Nat.cast_zero, zero_mul] at h1
    exact negPart_bound _ (link π 0 0 (h : ℤ)) (hmeas 0 0 _) (hfinAll 0 h) π.value hβ0 Cneg hCneg.le h1
  have hmbar' : (1 / (q_s : ℝ)) * ∑ h ∈ Finset.range q_s,
      ∫ x, capWeight Q T J ((link π 0 0 (h : ℤ) x).toReal / π.value) ∂(worldLaw P π.U (Bool × ℤ)) = mbar := by
    rw [hmbar]; simp only [hGf]
  refine ⟨fun h _ => hfinAll 0 h, fun h _ => ⟨hint_cap h, hint_min h⟩, hmbar' ▸ hmbζ, ?_⟩
  have hbound : ∀ h ∈ Finset.range q_s, ∫ x, min (max ((link π 0 0 (h : ℤ) x).toReal / π.value) 0) T
      ∂(worldLaw P π.U (Bool × ℤ)) ≤
      (∫ x, capWeight Q T J ((link π 0 0 (h : ℤ) x).toReal / π.value) ∂(worldLaw P π.U (Bool × ℤ))) + Cneg := by
    intro h _
    obtain ⟨hI, hle⟩ := hneg h
    calc ∫ x, min (max ((link π 0 0 (h : ℤ) x).toReal / π.value) 0) T ∂(worldLaw P π.U (Bool × ℤ))
        ≤ ∫ x, (capWeight Q T J ((link π 0 0 (h : ℤ) x).toReal / π.value) +
            max (-((link π 0 0 (h : ℤ) x).toReal / π.value)) 0) ∂(worldLaw P π.U (Bool × ℤ)) :=
          integral_mono (hint_min h) ((hint_cap h).add hI)
            (fun x => min_max_le_capWeight_add hJ hQ0 hT0 _)
      _ = (∫ x, capWeight Q T J ((link π 0 0 (h : ℤ) x).toReal / π.value) ∂(worldLaw P π.U (Bool × ℤ))) +
          ∫ x, max (-((link π 0 0 (h : ℤ) x).toReal / π.value)) 0 ∂(worldLaw P π.U (Bool × ℤ)) :=
          integral_add (hint_cap h) hI
      _ ≤ _ := by linarith only [hle]
  calc (1 / (q_s : ℝ)) * ∑ h ∈ Finset.range q_s,
        ∫ x, min (max ((link π 0 0 (h : ℤ) x).toReal / π.value) 0) T ∂(worldLaw P π.U (Bool × ℤ))
      ≤ (1 / (q_s : ℝ)) * ∑ h ∈ Finset.range q_s,
        ((∫ x, capWeight Q T J ((link π 0 0 (h : ℤ) x).toReal / π.value) ∂(worldLaw P π.U (Bool × ℤ))) + Cneg) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound) (by positivity)
    _ = mbar + Cneg := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add, hmbar']
        field_simp
    _ ≤ Cneg + ζ := by linarith only [hmbζ]

end AhlbergHoffman.Strict.Improvement.OneCapAux
