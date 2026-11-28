/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.Expectation.EndpointCount.Systems
public import AhlbergHoffman.A2.PartC.Expectation.EndpointCount.PrefixProbability
public import AhlbergHoffman.A2.PartC.Expectation.EndpointCount.Assembly

/-! # Endpoint events and the merger count in the expectation argument

The canonical merger depth is chosen before the barrier index and empty-gap
cutoff. The only property of the midpoint events used here is `hI`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal Classical

namespace AhlbergHoffman.A2.PartC

theorem expectation_endpoint_count (P : Measure Config) [IsProbabilityMeasure P]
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
    (hA29 : ∀ {a b : Plane →L[ℝ] ℝ}, IsGap (slopeSet P) a b →
      ∃ p : Plane, μ.1 p = 1 ∧ (supportSet μ p).Nontrivial ∧
        ∀ r : Plane →L[ℝ] ℝ, IsSupporting μ r → SlopeCCW a r b → r ∈ supportInterior μ p)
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
    (u v : ℕ → ℤ × ℤ)
    (huv : Tendsto (fun k => min (max |(u k).1| |(u k).2|) (max |(v k).1| |(v k).2|)) atTop atTop)
    {w : Plane} (hw : ‖w‖ = 1) (hdir : Tendsto (fun k => unitDir (v k - u k)) atTop (𝓝 w))
    (hlen : Tendsto (fun k => ‖toPlane (v k - u k)‖) atTop atTop)
    (hact : IsActiveCorner P μ ((μ.1 w)⁻¹ • w))
    {ε : ℝ} (hε : 0 < ε) (ξ : ℤ × ℤ) (ℓ M : ℕ) (I : Fin M → ℕ → Set Config)
    (hI : ∀ k (i : Fin M), ∀ ω ∈ I i k,
        expectationTransverseShift ξ ℓ i ∈ geoSet ω (u k + expectationTransverseShift ξ ℓ i) (v k + expectationTransverseShift ξ ℓ i) ∧
          ∀ j : Fin M, j ≠ i → expectationTransverseShift ξ ℓ j ∉ geoSet ω (u k + expectationTransverseShift ξ ℓ i) (v k + expectationTransverseShift ξ ℓ i)) :
    ∃ (E : ℕ → Set Config) (F : Fin M → ℕ → Set Config),
      (∀ k, MeasurableSet (E k)) ∧ (∀ i k, MeasurableSet (F i k)) ∧
      (∃ e : ℕ → ℝ≥0∞, Tendsto e atTop (𝓝 0) ∧ ∀ k, P (E k)ᶜ ≤ ENNReal.ofReal ε + e k) ∧
      (∀ᶠ k in atTop, ∀ᵐ ω ∂P,
        (Finset.univ.filter fun i => ω ∈ I i k ∧ ω ∈ E k ∧ ω ∉ F i k).card ≤ 36) ∧
      ∀ i, Tendsto (fun k => P (F i k)) atTop (𝓝 0) := by
  obtain ⟨R, Ep, G, D, B, hRm, hEp, hG, hRg, hRa, hDm, hDlim, hBm, hBlim, hcases⟩ :=
    expectationEnd_exists_ray_system P hP μ hμ hA15 hA20 hA21 hA29 hA31 hA33 hB06 hDc hDs hA26 hw hact
  have hactn : IsActiveCorner P μ ((μ.1 (-w))⁻¹ • (-w)) := by
    have hh := expectationExt_isActiveCorner_neg P hP μ hμ hA33 hact
    simpa only [map_neg_eq_map, smul_neg] using hh
  obtain ⟨S, Em, H, D', B', hSm, hEm, hH, hSg, hSa, hD'm, hD'lim, hB'm, hB'lim, hcases'⟩ :=
    expectationEnd_exists_ray_system P hP μ hμ hA15 hA20 hA21 hA29 hA31 hA33 hB06 hDc hDs hA26
      (by simpa only [norm_neg] using hw) hactn
  have hGc (s : Fin 6) : IsCoalescingFamily P (G s) := by
    obtain ⟨r, hr⟩ := hG s
    exact hr.1
  have hHc (s : Fin 6) : IsCoalescingFamily P (H s) := by
    obtain ⟨r, hr⟩ := hH s
    exact hr.1
  let x : Fin M → ℤ × ℤ := fun i => expectationTransverseShift ξ ℓ i
  let Q := fun m n K => expectationEnd_prefixEvent G (R n) m K
  let Q' := fun m n K => expectationEnd_prefixEvent H (S n) m K
  let T := fun m n K => P ((Q m n K)ᶜ \ (D m ∪ B m n))
  let T' := fun m n K => P ((Q' m n K)ᶜ \ (D' m ∪ B' m n))
  have hT (m : ℕ) (hm : 1 ≤ m) (n : ℕ) : Tendsto (T m n) atTop (𝓝 0) := by
    apply expectationEnd_tendsto_prefix_failure P G (R n) Ep (fun s => (hGc s).1)
      (hRm n) hm (D m) (B m n) (hDm m) (hBm m n)
    · filter_upwards [ae_isMetricConfig P hP, hRg] with ω hω h
      exact ⟨hω, (h n).1, (h n).2.1, (h n).2.2.1⟩
    · exact hcases.mono fun _ h => h m n
  have hT' (m : ℕ) (hm : 1 ≤ m) (n : ℕ) : Tendsto (T' m n) atTop (𝓝 0) := by
    apply expectationEnd_tendsto_prefix_failure P H (S n) Em (fun s => (hHc s).1)
      (hSm n) hm (D' m) (B' m n) (hD'm m) (hB'm m n)
    · filter_upwards [ae_isMetricConfig P hP, hSg] with ω hω h
      exact ⟨hω, (h n).1, (h n).2.1, (h n).2.2.1⟩
    · exact hcases'.mono fun _ h => h m n
  have hMG : Tendsto (fun m => P (⋃ s, (expectationMergerEvent (G s) x m)ᶜ)) atTop (𝓝 0) :=
    expectation_tendsto_measure_iUnion_zero P _ (fun s => expectation_tendsto_merger_failure P (hGc s) x)
  have hMH : Tendsto (fun m => P (⋃ s, (expectationMergerEvent (H s) x m)ᶜ)) atTop (𝓝 0) :=
    expectation_tendsto_measure_iUnion_zero P _ (fun s => expectation_tendsto_merger_failure P (hHc s) x)
  obtain ⟨m, n, K, -, hprob⟩ := expectationEnd_choose_parameters
    (fun m => P (⋃ s, (expectationMergerEvent (G s) x m)ᶜ) +
      P (⋃ s, (expectationMergerEvent (H s) x m)ᶜ))
    (fun m => P (D m)) (fun m => P (D' m))
    (fun m n => P (B m n)) (fun m n => P (B' m n))
    (fun m n K => P (Q m n K)ᶜ) (fun m n K => P (Q' m n K)ᶜ) T T'
    (by simpa only [add_zero] using hMG.add hMH) hDlim hD'lim hBlim hB'lim hT hT'
    (fun m n K => expectationEnd_measure_prefix_failure_le P (Q m n K) (D m) (B m n))
    (fun m n K => expectationEnd_measure_prefix_failure_le P (Q' m n K) (D' m) (B' m n))
    M (ENNReal.ofReal_pos.mpr hε)
  have hRgood : ∀ᵐ ω ∂P, (∀ j, R n j ω ∈ rays ω 0) ∧ Ep ω ∈ rays ω 0 ∧
      ∀ a b : Fin 6, a < b → EndsCCW (R n b ω) (Ep ω) (R n a ω) :=
    hRg.mono fun _ h => ⟨(h n).1, (h n).2.1, (h n).2.2.1⟩
  have hSgood : ∀ᵐ ω ∂P, (∀ j, S n j ω ∈ rays ω 0) ∧ Em ω ∈ rays ω 0 ∧
      ∀ a b : Fin 6, a < b → EndsCCW (S n b ω) (Em ω) (S n a ω) :=
    hSg.mono fun _ h => ⟨(h n).1, (h n).2.1, (h n).2.2.1⟩
  have hdirn : Tendsto (fun k => unitDir (u k - v k)) atTop (𝓝 (-w)) := by
    apply hdir.neg.congr
    intro k
    simp only [show u k - v k = -(v k - u k) by abel, unitDir, R418.toPlane_neg,
      norm_neg, smul_neg]
  have hlenn : Tendsto (fun k => ‖toPlane (u k - v k)‖) atTop atTop := by
    apply hlen.congr
    intro k
    rw [show u k - v k = -(v k - u k) by abel, R418.toPlane_neg, norm_neg]
  have hbackR (i : Fin M) : Tendsto (fun k => P
      (expectationEnd_wedgeEvent (R n 5) (R n 0) (u k + x i) (v k - u k))) atTop (𝓝 0) := by
    apply expectationEnd_tendsto_backEvent P hP (R n) Ep (hRm n) hw ?_ _ _ hlen hdir
    filter_upwards [hRg] with ω h
    obtain ⟨hr, he, ho, hd, -, -, h0, h5⟩ := h n
    exact ⟨hr, he, ho, hd, h0, h5⟩
  have hbackS (i : Fin M) : Tendsto (fun k => P
      (expectationEnd_wedgeEvent (S n 5) (S n 0) (v k + x i) (u k - v k))) atTop (𝓝 0) := by
    apply expectationEnd_tendsto_backEvent P hP (S n) Em (hSm n)
      (by simpa only [norm_neg] using hw) ?_ _ _ hlenn hdirn
    filter_upwards [hSg] with ω h
    obtain ⟨hr, he, ho, hd, -, -, h0, h5⟩ := h n
    exact ⟨hr, he, ho, hd, h0, h5⟩
  obtain ⟨A, hAm, hAe, hcount⟩ := expectationEnd_assemble_count P hP G H hGc hHc
    (R n) (S n) Ep Em (hRm n) (hSm n) hRgood hSgood u v huv hlen x I hI
    hbackR hbackS m K hprob
  refine ⟨A, fun i k => expectationEnd_mainEvent (R n) (S n) (x i) (u k) (v k),
    hAm, (fun i k => expectationEnd_measurableSet_mainEvent _ _ (hRm n) (hSm n) _ _ _),
    hAe, hcount, fun i => ?_⟩
  apply expectationEnd_tendsto_mainEvent P hP (R n) (S n) Ep Em (hRm n) (hSm n) hEp hEm
  · filter_upwards [hRgood, hSgood] with ω hr hs
    exact ⟨hr.1, hr.2.1, hr.2.2, hs.1, hs.2.1, hs.2.2⟩
  · filter_upwards [hRg, hSg] with ω hr hs
    obtain ⟨-, -, -, h2, h3, he, -, -⟩ := hr n
    obtain ⟨-, -, -, h2', h3', he', -, -⟩ := hs n
    exact ⟨h2, h3, h2', h3', he, by simpa only [neg_neg] using he'⟩
  · exact hRa n
  · exact hSa n
  · exact huv

end AhlbergHoffman.A2.PartC
