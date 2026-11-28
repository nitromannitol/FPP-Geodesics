/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core
public import AhlbergHoffman.A2.PartE.Route.ClassBounds
public import AhlbergHoffman.A2.PartE.Route.CrossMeasurable
public import AhlbergHoffman.A2.PartE.Route.CrossOrbit

/-!
# The two-sided covariance of the crossing orbit and of the side rays

Almost surely for `M`, for every `j ∈ ℤ`, the iterate `S^j χ` lives in the environment `θ_{z_j(χ)} ω` at the parameter
`r_{z_j(χ)}(t)`, its crossings are those of `χ` of index `n + j` moved by `-z_j(χ)`, and its side rays are the side
rays of `χ` of index `n + j` moved by `-z_j(χ)` (`ae_crossIter_covariant_route`).

* `crossIterCov_orbit`: the orbit bookkeeping for an orbit `T^[n] χ` of a translated crossing map `T` (translated
  predecessor or successor, with `F` the crossing map in the fixed environment), at a reference state of `{ω ∈ Ω}`
  along whose `T`-orbit the translated profile law holds (the same induction as `crossOrbit_orbit`, which only records
  the corner coordinates; here the cell and the edge index of every crossing are recorded);
* `crossIterCov_orbit_forward`, `crossIterCov_orbit_backward`: the two directions (`F` the crossing predecessor, the
  crossing successor);
* `crossIterCov_ae_transAt_forward`: the translated profile law holds along the whole forward orbit almost surely
  (the mirror of `crossOrbit_ae_transAt`);
* `crossIterCov_pointwise`, `crossIterCov_conclusion`: the assembly over `j : ℤ` at a state of `Σ_cross` with the law
  along both orbits (`crossIter_of_nonneg`, `crossIter_of_neg`), and the ray clause by `classBounds_sideRay_shift`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartB.CornerFlux.Contour PartB.CornerFlux.CrossingState PartD

/-! ### The orbit bookkeeping for a translated crossing map -/

section Orbit

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

/-- The orbit bookkeeping of the iterates `T^[n] ξ` of a translated crossing map `T` (over the crossing map `F`
of the fixed environment) at a reference state of `{ω ∈ Ω}` along whose `T`-orbit the translated profile law holds:
the iterate is at the reference cell, in the environment `θ_{(F^n ξ).q} ω` at the parameter `r_{(F^n ξ).q}(t)`, and
its crossings are those of `F^[n] ξ` moved by `-(F^n ξ).q`. -/
theorem crossIterCov_orbit (hD : IsVarParam P Ga Gb D) (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    (F T : CrossState D → CrossState D)
    (hFω : ∀ ξ, (F ξ).ω = ξ.ω) (hFt : ∀ ξ, (F ξ).t = ξ.t) (hFs : ∀ ξ, (F ξ).s = ξ.s)
    (hFo : ∀ ξ : CrossState D, IsOutgoing (Profile D.b ξ.ω ξ.t) ξ.s (F ξ).q (F ξ).i)
    (hcov : ∀ {ξ ξ' : CrossState D} {φ : ℝ → ℝ}, StrictMono φ → ∀ z : Vertex,
      (∀ x, Profile D.b ξ'.ω ξ'.t x = φ (Profile D.b ξ.ω ξ.t (x + z))) → ξ'.s = φ ξ.s →
      ξ.q = ξ'.q + z → ξ.i = ξ'.i → (F ξ').q = (F ξ).q - z ∧ (F ξ').i = (F ξ).i)
    (hT : ∀ (ζ : CrossState D) (h : Cur.TransAt D.L D.b (F ζ).q ζ.ω ζ.t),
      T ζ = translateState (F ζ).q ζ (F ζ).i h (hFo ζ))
    {ξ : CrossState D} (hq : ξ.q = 0) (hω : ξ.ω ∈ Ω)
    (hG : ∀ n : ℕ, Cur.TransAt D.L D.b (F (T^[n] ξ)).q (T^[n] ξ).ω (T^[n] ξ).t) (n : ℕ) :
    (T^[n] ξ).q = 0 ∧ (T^[n] ξ).ω = latticeShift (F^[n] ξ).q ξ.ω ∧
      (T^[n] ξ).t = rParam D.L D.b ξ.ω (F^[n] ξ).q ξ.t ∧
        ∀ k : ℤ, (crossAt D (T^[n] ξ) k).q = (crossAt D (F^[n] ξ) k).q - (F^[n] ξ).q ∧
          (crossAt D (T^[n] ξ) k).i = (crossAt D (F^[n] ξ) k).i := by
  have hoc := orbit_edge_corr F T hFω hFt hFs hFo hcov hT ξ hq hG
  have hωt : ∀ n : ℕ, (T^[n] ξ).ω = latticeShift (F^[n] ξ).q ξ.ω ∧
      (T^[n] ξ).t = rParam D.L D.b ξ.ω (F^[n] ξ).q ξ.t := by
    intro n
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq]
      rw [hq, latticeShift_zero]
      exact ⟨rfl, (crossOrbit_rParam_zero hD hΩ hω ⟨ξ.time_window.1.le, ξ.time_window.2.le⟩).symm⟩
    | succ n ih =>
      obtain ⟨hq0, hi, φ, hφ, hf, hs⟩ := hoc n
      have hFq : (F (T^[n] ξ)).q = (F (F^[n] ξ)).q - (F^[n] ξ).q :=
        (hcov hφ _ hf hs (by rw [hq0, zero_add]) hi.symm).1
      have hT' : T^[n + 1] ξ = translateState (F (T^[n] ξ)).q (T^[n] ξ) (F (T^[n] ξ)).i (hG n)
          (hFo (T^[n] ξ)) := by
        rw [Function.iterate_succ_apply']
        exact hT _ (hG n)
      rw [hT', Function.iterate_succ_apply' F]
      refine ⟨?_, ?_⟩
      · show latticeShift (F (T^[n] ξ)).q (T^[n] ξ).ω = _
        rw [ih.1, hFq, latticeShift_latticeShift]
        congr 1
        abel
      · show rParam D.L D.b (T^[n] ξ).ω (F (T^[n] ξ)).q (T^[n] ξ).t = _
        rw [ih.1, ih.2, hFq, crossOrbit_rParam_comp hD hΩ hω _ _ ξ.time_window]
        congr 1
        abel
  obtain ⟨hq0, hi, φ, hφ, hf, hs⟩ := hoc n
  exact ⟨hq0, (hωt n).1, (hωt n).2, fun k =>
    crossOrbit_crossAt_cov hφ _ hf hs (by rw [hq0, zero_add]) hi.symm k⟩

/-- The `n`-th iterate of the crossing predecessor is the crossing `crossAt D ξ n`. -/
theorem crossIterCov_iterate_predecessor (ξ : CrossState D) (n : ℕ) :
    (crossingPredecessor D.L D.b)^[n] ξ = crossAt D ξ (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have h : crossAt D ξ ((n + 1 : ℕ) : ℤ) = crossAt D (crossAt D ξ (n : ℤ)) 1 := by
      rw [← crossAt_add]
      congr 1
      push_cast
      ring
    rw [h, crossAt_one]

/-- The forward orbit bookkeeping at a reference state of `{ω ∈ Ω}` along whose forward orbit the translated profile
law holds: `S^n χ` is at the reference cell, in the environment `θ_{z_n} ω` at the parameter `r_{z_n}(t)`, and its
crossings are those of `χ` of index `k + n` moved by `-z_n`. -/
theorem crossIterCov_orbit_forward (hD : IsVarParam P Ga Gb D) (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ξ : CrossState D} (hq : ξ.q = 0) (hω : ξ.ω ∈ Ω)
    (hG : ∀ n : ℕ, Cur.TransAt D.L D.b (crossingPredecessor D.L D.b ((crossStep D)^[n] ξ)).q
      ((crossStep D)^[n] ξ).ω ((crossStep D)^[n] ξ).t) (n : ℕ) :
    ((crossStep D)^[n] ξ).q = 0 ∧
      ((crossStep D)^[n] ξ).ω = latticeShift (zPos D ξ (n : ℤ)) ξ.ω ∧
        ((crossStep D)^[n] ξ).t = rParam D.L D.b ξ.ω (zPos D ξ (n : ℤ)) ξ.t ∧
          ∀ k : ℤ, (crossAt D ((crossStep D)^[n] ξ) k).q = (crossAt D ξ (k + (n : ℤ))).q - zPos D ξ (n : ℤ) ∧
            (crossAt D ((crossStep D)^[n] ξ) k).i = (crossAt D ξ (k + (n : ℤ))).i := by
  obtain ⟨h1, h2, h3, h4⟩ := crossIterCov_orbit hD hΩ (crossingPredecessor D.L D.b) (crossStep D)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun ζ => (crossingPredecessor D.L D.b ζ).outgoing)
    crossingPredecessor_cov (fun _ h => translatedPredecessor_of h) hq hω hG n
  have hz : zPos D ξ (n : ℤ) = ((crossingPredecessor D.L D.b)^[n] ξ).q := by
    rw [zPos, hq, sub_zero, crossIterCov_iterate_predecessor]
  have hη : ∀ k : ℤ, crossAt D ((crossingPredecessor D.L D.b)^[n] ξ) k = crossAt D ξ (k + (n : ℤ)) := by
    intro k
    rw [crossIterCov_iterate_predecessor, ← crossAt_add]
  refine ⟨h1, ?_, ?_, fun k => ?_⟩
  · rw [hz]; exact h2
  · rw [hz]; exact h3
  · have h4k := h4 k
    rw [hη k] at h4k
    rw [← hz] at h4k
    exact h4k

/-- The backward orbit bookkeeping at a reference state of `{ω ∈ Ω}` along whose backward orbit the translated
profile law holds: `S^{-n} χ` is at the reference cell, in the environment `θ_{z_{-n}} ω` at the parameter
`r_{z_{-n}}(t)`, and its crossings are those of `χ` of index `k - n` moved by `-z_{-n}`. -/
theorem crossIterCov_orbit_backward (hD : IsVarParam P Ga Gb D) (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ξ : CrossState D} (hq : ξ.q = 0) (hω : ξ.ω ∈ Ω)
    (hG : ∀ n : ℕ, Cur.TransAt D.L D.b (crossingSuccessor D.L D.b ((crossBack D)^[n] ξ)).q
      ((crossBack D)^[n] ξ).ω ((crossBack D)^[n] ξ).t) (n : ℕ) :
    ((crossBack D)^[n] ξ).q = 0 ∧
      ((crossBack D)^[n] ξ).ω = latticeShift (zPos D ξ (-(n : ℤ))) ξ.ω ∧
        ((crossBack D)^[n] ξ).t = rParam D.L D.b ξ.ω (zPos D ξ (-(n : ℤ))) ξ.t ∧
          ∀ k : ℤ, (crossAt D ((crossBack D)^[n] ξ) k).q =
              (crossAt D ξ (k + -(n : ℤ))).q - zPos D ξ (-(n : ℤ)) ∧
            (crossAt D ((crossBack D)^[n] ξ) k).i = (crossAt D ξ (k + -(n : ℤ))).i := by
  obtain ⟨h1, h2, h3, h4⟩ := crossIterCov_orbit hD hΩ (crossingSuccessor D.L D.b) (crossBack D)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun ζ => (crossingSuccessor D.L D.b ζ).outgoing)
    crossingSuccessor_cov (fun _ h => translatedSuccessor_of h) hq hω hG n
  have hz : zPos D ξ (-(n : ℤ)) = ((crossingSuccessor D.L D.b)^[n] ξ).q := by
    rw [zPos, hq, sub_zero, crossOrbit_iterate_successor]
  have hη : ∀ k : ℤ, crossAt D ((crossingSuccessor D.L D.b)^[n] ξ) k =
      crossAt D ξ (k + -(n : ℤ)) := by
    intro k
    rw [crossOrbit_iterate_successor, ← crossAt_add]
  refine ⟨h1, ?_, ?_, fun k => ?_⟩
  · rw [hz]; exact h2
  · rw [hz]; exact h3
  · have h4k := h4 k
    rw [hη k] at h4k
    rw [← hz] at h4k
    exact h4k

end Orbit

/-! ### The translated profile law along the whole forward orbit, almost surely -/

section Ae

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} {G : ContourField}
  {Ω : Set Config}

/-- Almost surely for the current, the translated profile law holds at the predecessor cell along the whole forward
orbit `((S)^n χ)_n` (the mirror of `crossOrbit_ae_transAt`: the current is invariant under the translated
predecessor and the law holds almost surely for the level measure). -/
theorem crossIterCov_ae_transAt_forward [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    (hD : IsVarParam P Ga Gb D) :
    ∀ᵐ ξ ∂(currentMeasure P D.L D.b), ∀ n : ℕ,
      Cur.TransAt D.L D.b (crossingPredecessor D.L D.b ((crossStep D)^[n] ξ)).q
        ((crossStep D)^[n] ξ).ω ((crossStep D)^[n] ξ).t := by
  have hfam := hD.family
  have hpath := hD.path
  have hd := hfam.deriv_measurable
  have hL := hfam.length_measurable
  have hshift := measurePreserving_markedShift P hP hfam hpath
  have hS := measurePreserving_translatedPredecessor P hP hfam hpath hshift
  have hproj : Measurable (fun ξ : CrossState D => (ξ.ω, (ξ.t, ξ.s))) :=
    coord_measurable.fst.prodMk (coord_measurable.snd.fst.prodMk coord_measurable.snd.snd.fst)
  have h1 : ∀ᵐ p ∂levelMeasure P D.L, ∀ z : Vertex, Cur.TransAt D.L D.b z p.1 p.2.1 :=
    ae_all_iff.2 fun z => Cur.ae_levelMeasure_transAt P hP hfam hpath z
  have h2 := ae_of_ae_map hproj.aemeasurable ((currentMeasure_map_ac P hd hL).ae_le h1)
  have h0 : ∀ᵐ ξ ∂(currentMeasure P D.L D.b),
      Cur.TransAt D.L D.b (crossingPredecessor D.L D.b ξ).q ξ.ω ξ.t := by
    filter_upwards [h2] with ξ h using h _
  exact ae_all_iff.2 fun n => (hS.iterate n).quasiMeasurePreserving.ae h0

end Ae

/-! ### The assembly over `j : ℤ` -/

section Assembly

variable {P : Measure Config} {Gm Ga Gb : Config → Vertex → Ray} {D : VarData}
  {G : ContourField} {Ω : Set Config}

/-- The orbit bookkeeping of the iterate `S^j χ`, `j ∈ ℤ`, at a reference state of `{ω ∈ Ω}` along both of whose
orbits the translated profile law holds. -/
theorem crossIterCov_pointwise (hD : IsVarParam P Ga Gb D) (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ξ : CrossState D} (hq : ξ.q = 0) (hω : ξ.ω ∈ Ω)
    (hf : ∀ n : ℕ, Cur.TransAt D.L D.b (crossingPredecessor D.L D.b ((crossStep D)^[n] ξ)).q
      ((crossStep D)^[n] ξ).ω ((crossStep D)^[n] ξ).t)
    (hb : ∀ n : ℕ, Cur.TransAt D.L D.b (crossingSuccessor D.L D.b ((crossBack D)^[n] ξ)).q
      ((crossBack D)^[n] ξ).ω ((crossBack D)^[n] ξ).t) (j : ℤ) :
    (crossIter D j ξ).q = 0 ∧ (crossIter D j ξ).ω = latticeShift (zPos D ξ j) ξ.ω ∧
      (crossIter D j ξ).t = rParam D.L D.b ξ.ω (zPos D ξ j) ξ.t ∧
        ∀ k : ℤ, (crossAt D (crossIter D j ξ) k).q = (crossAt D ξ (k + j)).q - zPos D ξ j ∧
          (crossAt D (crossIter D j ξ) k).i = (crossAt D ξ (k + j)).i := by
  rcases le_or_gt 0 j with hj | hj
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    rw [crossIter_of_nonneg hj]
    exact crossIterCov_orbit_forward hD hΩ hq hω hf n
  · obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hj.le
    rw [crossIter_of_neg hj]
    have hn : (-(-(n : ℤ))).toNat = n := by simp
    rw [hn]
    exact crossIterCov_orbit_backward hD hΩ hq hω hb n

/-- The covariance of the crossing orbit and of the side rays at a state of `Σ_cross` along both of whose orbits the
translated profile law holds. -/
theorem crossIterCov_conclusion [IsProbabilityMeasure P] (hD : IsVarParam P Ga Gb D) (hΩ : IsContourEvent P Gm Ga Gb D G Ω)
    {ξ : CrossState D} (hq : ξ.q = 0) (hω : ξ.ω ∈ Ω) (ht : ξ.t ∈ D.goodTimes ξ.ω)
    (hf : ∀ n : ℕ, Cur.TransAt D.L D.b (crossingPredecessor D.L D.b ((crossStep D)^[n] ξ)).q
      ((crossStep D)^[n] ξ).ω ((crossStep D)^[n] ξ).t)
    (hb : ∀ n : ℕ, Cur.TransAt D.L D.b (crossingSuccessor D.L D.b ((crossBack D)^[n] ξ)).q
      ((crossBack D)^[n] ξ).ω ((crossBack D)^[n] ξ).t) (j : ℤ) :
    (crossIter D j ξ).ω = latticeShift (zPos D ξ j) ξ.ω ∧
      ∀ n : ℤ, zPos D (crossIter D j ξ) n = zPos D ξ (n + j) - zPos D ξ j ∧
        xMinus D (crossIter D j ξ) n = xMinus D ξ (n + j) - zPos D ξ j ∧
        xPlus D (crossIter D j ξ) n = xPlus D ξ (n + j) - zPos D ξ j ∧
          ∀ (σ : Bool) (k : ℕ),
            sideRay D G (crossIter D j ξ) σ n k = sideRay D G ξ σ (n + j) k - zPos D ξ j := by
  obtain ⟨h0, h1, h2, h3⟩ := crossIterCov_pointwise hD hΩ hq hω hf hb j
  refine ⟨h1, fun n => ?_⟩
  obtain ⟨hq', hi'⟩ := h3 n
  have hz' : ∀ m : ℤ, zPos D ξ m = (crossAt D ξ m).q := fun m => by rw [zPos, hq, sub_zero]
  have hxm : xMinus D (crossIter D j ξ) n = xMinus D ξ (n + j) - zPos D ξ j := by
    simp only [xMinus]
    rw [hq', hi', crossOrbit_corner_sub]
  have hxp : xPlus D (crossIter D j ξ) n = xPlus D ξ (n + j) - zPos D ξ j := by
    simp only [xPlus]
    rw [hq', hi', crossOrbit_corner_sub]
  refine ⟨?_, hxm, hxp, fun σ k => ?_⟩
  · have e : zPos D (crossIter D j ξ) n =
        (crossAt D (crossIter D j ξ) n).q - (crossIter D j ξ).q := rfl
    rw [e, hq', h0, sub_zero, hz' (n + j)]
  · refine classBounds_sideRay_shift hΩ (zPos D ξ j) hω ht h1 h2 σ n (n + j) ?_ k
    cases σ
    · exact hxm
    · exact hxp

end Assembly

/-- **The orbit notation and the covariance of the crossing sequence and of the rays:** `M`-almost
surely, for every `j ∈ ℤ` and `n ∈ ℤ`, the environment of `S^j χ` is `θ_{z_j(χ)} ω`, and
`z_n(S^j χ) = z_{n+j}(χ) - z_j(χ)`, `x̃_n^∓(S^j χ) = x̃_{n+j}^∓(χ) - z_j(χ)` and
`g_n^σ(S^j χ) = g_{n+j}^σ(χ) - z_j(χ)`. -/
theorem ae_crossIter_covariant_route (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {Gm Ga Gb : Config → Vertex → Ray} {D : VarData} (hD : IsVarParam P Ga Gb D) {G : ContourField}
    {Ω : Set Config} (hΩ : IsContourEvent P Gm Ga Gb D G Ω) :
    ∀ᵐ ξ ∂(crossMeasure P D Ω), ∀ j : ℤ,
      (crossIter D j ξ).ω = latticeShift (zPos D ξ j) ξ.ω ∧
        ∀ n : ℤ, zPos D (crossIter D j ξ) n = zPos D ξ (n + j) - zPos D ξ j ∧
          xMinus D (crossIter D j ξ) n = xMinus D ξ (n + j) - zPos D ξ j ∧
          xPlus D (crossIter D j ξ) n = xPlus D ξ (n + j) - zPos D ξ j ∧
          ∀ (σ : Bool) (k : ℕ),
            sideRay D G (crossIter D j ξ) σ n k = sideRay D G ξ σ (n + j) k - zPos D ξ j := by
  have hmeas := crossMeas_measurableSet_crossSet hD hΩ
  have h1 : ∀ᵐ ξ ∂(crossMeasure P D Ω), ∀ n : ℕ,
      Cur.TransAt D.L D.b (crossingPredecessor D.L D.b ((crossStep D)^[n] ξ)).q
        ((crossStep D)^[n] ξ).ω ((crossStep D)^[n] ξ).t :=
    ae_restrict_of_ae (crossIterCov_ae_transAt_forward hP hD)
  have h2 : ∀ᵐ ξ ∂(crossMeasure P D Ω), ∀ n : ℕ,
      Cur.TransAt D.L D.b (crossingSuccessor D.L D.b ((crossBack D)^[n] ξ)).q
        ((crossBack D)^[n] ξ).ω ((crossBack D)^[n] ξ).t :=
    ae_restrict_of_ae (crossOrbit_ae_transAt hP hD)
  have h3 : ∀ᵐ ξ ∂(crossMeasure P D Ω), ξ ∈ crossSet D Ω := ae_restrict_mem hmeas
  filter_upwards [h1, h2, h3] with ξ hf hb hmem j
  exact crossIterCov_conclusion hD hΩ hmem.1 hmem.2.1 hmem.2.2 hf hb j

end AhlbergHoffman.A2.PartE
