/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.Interfaces.MI
public import AhlbergHoffman.Strict.MI.AllPairs.Geometry
public import AhlbergHoffman.Strict.R415.Geometry.Exits
public import AhlbergHoffman.Strict.R415.Geometry.Halo
public import AhlbergHoffman.Strict.R415.Geometry.WalkPieces
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Bad
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Extract
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Fine
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.FineChain
public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Numeric
import Mathlib.Tactic

/-! # The skeleton bounds of the source record

The source record `phasedRecordAt` is the record `toRecord` of the piece skeleton of the geodesic,
with the marked set and the rows of the given fine partition, the density halo and the
source-frame column count `sourceColumns`. In the metric event this skeleton satisfies every
clause of `PieceSkeleton.Bounds` with `A = A' N`, `V = V' N`, `Rmax = R' N`, and it has at most
`badBudget` bad pieces (`skeleton_bounds_of_fine`, the fine chain of the extraction record run on the
given fine partition; the number of its intervals is bounded by its full steps,
`finePartition_count_budget`). The record then omits at most `(1+q) Cj (2 + A + 3 Bbad/θ)`
columns and has at most `3 Bbad/θ + A + Cj (2 + A + 3 Bbad/θ)` irregular pieces
(`toRecord_omitted_le`, `toRecord_irregular_le`).
-/

@[expose] public noncomputable section

open MeasureTheory Finset
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Extraction

/-- A fine partition of an `L`-Lipschitz path has at most `L (b - a)/r + 1` intervals: every
interval but the last has displacement `r`. -/
theorem finePartition_count_budget {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) {r a b : ℝ} {M : ℕ}
    (fp : Geometry.FinePartition γ r a b M) (hr : 0 ≤ r) :
    (M : ℝ) * r ≤ (L : ℝ) * (b - a) + r := by
  rcases M with _ | m
  · have hab : a = b := by
      have h1 := fp.first
      have h2 := fp.last
      rw [show (Fin.last 0 : Fin 1) = 0 from rfl] at h2
      exact h1.symm.trans h2
    subst hab
    simp only [Nat.cast_zero, zero_mul, sub_self, mul_zero, zero_add]
    exact hr
  · have hs : ∀ i : Fin m, r ≤ (L : ℝ) * fp.time i.succ.castSucc -
        (L : ℝ) * fp.time i.castSucc.castSucc := by
      intro i
      have hstep := fp.full_step i.castSucc (by simp only [Fin.val_castSucc]; omega)
      have hlt := fp.increasing i.castSucc.castSucc_lt_succ
      have hh := hγ.dist_le_mul (fp.time i.castSucc.succ) (fp.time i.castSucc.castSucc)
      rw [hstep, Real.dist_eq, abs_of_pos (sub_pos.2 hlt), mul_sub, Fin.succ_castSucc] at hh
      exact hh
    have hb := Geometry.fin_step_budget (fun j : Fin (m + 1) => (L : ℝ) * fp.time j.castSucc) r hs
    simp only [Fin.castSucc_zero] at hb
    have hle : fp.time (Fin.last m).castSucc ≤ fp.time (Fin.last (m + 1)) :=
      fp.increasing.monotone (Fin.le_last _)
    rw [fp.last] at hle
    rw [fp.first] at hb
    have hL := L.coe_nonneg
    have hLb := mul_le_mul_of_nonneg_left hle hL
    push_cast
    linarith

/-- **The skeleton bounds from the fine chain**: for a geodesic in
the metric event, the piece skeleton with the marked set and rows of a fine partition satisfies
every clause of `PieceSkeleton.Bounds`, and its bad pieces number at most `badBudget`. -/
theorem skeleton_bounds_of_fine (cfg : Config) {μ : PlaneNorm} (f : FlatFace μ) {z : ℤ × ℤ}
    (γ : grid.Walk 0 z) (hgeo : walkCost cfg γ = passageTime cfg 0 z)
    (φ : Plane ≃L[ℝ] (Fin 2 → ℝ)) {n : ℕ} (hn : 0 < n) {K H ϱ : ℝ} {N Mf : ℕ}
    (hN : 0 < N) (hMf : 0 < Mf)
    (cuts : Geometry.OccurrenceCuts (Geometry.walkCoordinates φ n γ) K H 0 γ.length N)
    (fp : Geometry.FinePartition (Geometry.walkCoordinates φ n γ) ϱ 0 γ.length Mf)
    (hH10 : H < K / 10)
    (hres : ∀ s ∈ Set.Icc (cuts.marks.time (Fin.last N)) (γ.length : ℝ),
      dist (Geometry.walkCoordinates φ n γ s)
        (Geometry.walkCoordinates φ n γ (cuts.marks.time (Fin.last N))) < K)
    {α Klen b C₀ B : ℝ} (hlen : (γ.length : ℝ) ≤ Klen * latticeL1 z)
    (hbox : Klen * latticeL1 z ≤ (n : ℝ) ^ b)
    (hC₀ : 4 * ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * K ≤ C₀)
    (hall : ∀ u v : ℤ × ℤ, (∀ i, |toPlane u i| ≤ (n : ℝ) ^ b) →
      (∀ i, |toPlane v i| ≤ (n : ℝ) ^ b) → planeL1 (toPlane v - toPlane u) ≤ C₀ * n →
      μ.1 (toPlane v - toPlane u) - (n : ℝ) ^ α - 2 * muMax μ ≤ passageTime cfg u v)
    (hsingle : |(passageTime cfg 0 z : ℝ) - μ.1 (toPlane z)| ≤ latticeL1 z ^ α)
    (hB : |μ.1 (toPlane z) - f.h (toPlane z)| ≤ B)
    {Ub : Set Plane} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hgap : ∀ x, K / 2 / ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ ≤ ‖x‖ →
      ‖x‖ ≤ ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * (2 * K) → x ∉ Ub → c₁ ≤ μ.1 x - f.h x)
    (he₁ : (n : ℝ) ^ α + 2 * muMax μ ≤ c₁ * n / 2)
    (he₂ : 3 * ((n : ℝ) ^ α + 2 * muMax μ) ≤ n)
    {q : ℕ} (hq : ⌈2 * K⌉₊ + 1 ≤ q)
    (hJ0 : 0 ≤ ⌊φ ((1 / (n : ℝ)) • toPlane z) 0 + 1 / 2⌋)
    {Nsc : ℝ} (hNsc : 0 < Nsc)
    {Uf : Set Plane} {ep : Plane} {κ s σ bb εf dmod cμ εy excess A V Rmax : ℝ}
    (hϱ : 0 < ϱ) (hϱK : 12 * ϱ < K / 2) (hK2 : 2 ≤ K) (hκ : 0 ≤ κ) (hκ2 : κ ≤ 1 / 2)
    (hs : 0 ≤ s) (hσ : 0 < σ) (hbb : σ / 2 < bb)
    (hUκ : ∀ x ∈ Uf, 0 ≤ (φ x) 0 ∧ |(φ x) 1| ≤ κ * (φ x) 0)
    (hUy : ∀ x ∈ Uf, |transverse s (φ x)| ≤ εy * μ.1 x) (hεy : 0 ≤ εy)
    (hd : ∀ {ι : Type} (s T : Finset ι) (z : ι → Plane) (t : ι → ℝ) (n N e excess : ℝ),
      0 < n → 0 < N → T ⊆ s →
      (∀ i ∈ T, (μ.1 (z i))⁻¹ • z i ∉ Uf) →
      ‖(∑ i ∈ s, z i) - N • ep‖ ≤ dmod * N →
      (1 - dmod) * N ≤ μ.1 (∑ i ∈ s, z i) →
      (∀ i ∈ s, n * μ.1 (z i) - e ≤ t i) → (∑ i ∈ s, t i) ≤ n * N + excess →
      (excess + e * s.card) / n ≤ dmod * N →
      (∑ i ∈ T, μ.1 (z i)) ≤ εf * N)
    (hcμ : 0 < cμ) (hcμle : ∀ x, cμ * ‖x‖ ≤ μ.1 x)
    (htargetf : ‖(1 / (n : ℝ)) • toPlane z - Nsc • ep‖ ≤ dmod * Nsc)
    (hlowf : (1 - dmod) * Nsc ≤ μ.1 ((1 / (n : ℝ)) • toPlane z))
    (hexcess : μ.1 (toPlane z) + latticeL1 z ^ α ≤ (n : ℝ) * Nsc + excess)
    (hsmallf : (excess + fineSlack μ φ n α * fineCountBound φ n Klen (latticeL1 z) ϱ) / n ≤
      dmod * Nsc)
    (hC₀f : 2 * ‖(φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)‖ * (ϱ + 2 * Geometry.frameStepBound φ) ≤ C₀)
    (hA : rowVariationBound φ σ bb εy (fineLengthBound Nsc excess (fineSlack μ φ n α)
        (fineCountBound φ n Klen (latticeL1 z) ϱ) n) s cμ εf Nsc +
      3 * badFineBound φ εf Nsc cμ ϱ ≤ A)
    (hV : rowVariationBound φ σ bb εy (fineLengthBound Nsc excess (fineSlack μ φ n α)
        (fineCountBound φ n Klen (latticeL1 z) ϱ) n) s cμ εf Nsc ≤ V)
    (hR : rowSizeBound φ s σ bb n Klen (latticeL1 z) ≤ Rmax) :
    (geodesicSkeleton cfg f Ub γ φ n cuts (markedSet cuts fp μ Uf s σ bb)
        (pieceRows cuts fp s σ bb)).Bounds
      (⌊φ ((1 / (n : ℝ)) • toPlane z) 0 + 1 / 2⌋).toNat q (⌈2 * K⌉₊ + 1) n
      (((n : ℝ) ^ α + 2 * muMax μ) / n) (min (c₁ / 2) 1)
      (latticeL1 z ^ α + B + 2 * ((n : ℝ) ^ α + 2 * muMax μ)) A V Rmax ∧
    ((geodesicSkeleton cfg f Ub γ φ n cuts (markedSet cuts fp μ Uf s σ bb)
        (pieceRows cuts fp s σ bb)).bad.card : ℝ) ≤
      badBudget μ φ n α Klen (latticeL1 z) B K c₁ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hK : 0 < K := by linarith
  set e : ℝ := (n : ℝ) ^ α + 2 * muMax μ with he
  set cc : ℝ := min (c₁ / 2) 1 with hcc
  have hcc0 : 0 < cc := lt_min (by linarith) one_pos
  have hm0 := AllPairs.muMax_nonneg μ
  have he0 : 0 ≤ e := add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  have hfs : 0 ≤ Geometry.frameStepBound φ := zero_le_one.trans (Geometry.one_le_frameStepBound φ)
  have hφs := norm_nonneg (φ.symm : (Fin 2 → ℝ) →L[ℝ] Plane)
  have hφ := norm_nonneg (φ : Plane →L[ℝ] (Fin 2 → ℝ))
  set e' := fineSlack μ φ n α with he'
  have he'0 : 0 ≤ e' := by
    simp only [he', fineSlack]; positivity
  have hlip := Geometry.walkCoordinates_lipschitz φ hnR γ
  have hMfb0 := finePartition_count_budget hlip fp hϱ.le
  have hMfl : (Mf : ℝ) * ϱ ≤ Geometry.frameStepBound φ / n * γ.length + ϱ := by
    simp only [Geometry.walkSpeed, sub_zero] at hMfb0
    exact hMfb0
  have hboxv : ∀ j i, |toPlane (γ.getVert j) i| ≤ (n : ℝ) ^ b := fun j i =>
    (abs_coord_le_length γ j i).trans (hlen.trans hbox)
  -- the fine bounds
  have hmetricf : ∀ j, (n : ℝ) * μ.1 (fineIncrement fp j) - e' ≤ fineCost cfg fp j := by
    intro j
    have hd' := fine_planeL1_le fp hn1 j
    have hpl : planeL1 (toPlane (γ.getVert (fineVisit fp j.succ)) -
        toPlane (γ.getVert (fineVisit fp j.castSucc))) ≤ C₀ * n :=
      hd'.trans (mul_le_mul_of_nonneg_right hC₀f hnR.le)
    have hm := hall _ _ (hboxv _) (hboxv _) hpl
    exact fineCost_ge fp hnR j (by linarith only [hm])
  have hMfb : (Mf : ℝ) ≤ fineCountBound φ n Klen (latticeL1 z) ϱ := by
    unfold fineCountBound
    have h1 : (Mf : ℝ) ≤ Geometry.frameStepBound φ / n * γ.length / ϱ + 1 := by
      rw [div_add_one hϱ.ne', le_div_iff₀ hϱ]; linarith
    have h2 : Geometry.frameStepBound φ / n * γ.length / ϱ ≤
        Geometry.frameStepBound φ * (Klen * latticeL1 z) / (n * ϱ) := by
      rw [div_mul_eq_mul_div, div_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hfs) (by positivity)
    linarith
  have htotalw : (walkCost cfg γ : ℝ) ≤ (n : ℝ) * Nsc + excess := by
    rw [hgeo]; rw [abs_le] at hsingle; linarith
  have hsmallw : (excess + e' * Mf) / n ≤ dmod * Nsc := by
    refine le_trans ?_ hsmallf
    apply div_le_div_of_nonneg_right _ hnR.le
    have := mul_le_mul_of_nonneg_left hMfb he'0
    linarith
  obtain ⟨hmass, hbadcount, hS, htrans⟩ := fine_direction_bounds fp hnR hNsc hcμ hcμle hs hϱ hεy
    hd hUy hmetricf htargetf hlowf htotalw hsmallw
  -- the marked set and the rows
  set M := markedSet cuts fp μ Uf s σ bb
  set k := pieceRows cuts fp s σ bb
  set Vρ : ℤ := ∑ j ∈ range Mf, |fineRows fp s σ bb (j + 1) - fineRows fp s σ bb j|
  set Sb := fineLengthBound Nsc excess e' (fineCountBound φ n Klen (latticeL1 z) ϱ) n
    with hSbdef
  have hSb : (∑ j, μ.1 (fineIncrement fp j)) ≤ Sb := by
    refine hS.trans ?_
    rw [hSbdef]
    unfold fineLengthBound
    have := mul_le_mul_of_nonneg_left hMfb he'0
    have : (excess + e' * Mf) / n ≤
        (excess + e' * fineCountBound φ n Klen (latticeL1 z) ϱ) / n :=
      div_le_div_of_nonneg_right (by linarith) hnR.le
    linarith
  have hVρ : (Vρ : ℝ) ≤ rowVariationBound φ σ bb εy Sb s cμ εf Nsc := by
    have h1 := fineRows_variation_le fp (s := s) hσ hbb
    have hcy : 0 ≤ (s + 1) * ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ / cμ := by positivity
    have h2 : (∑ j, |transverse s (φ (fineIncrement fp j))|) ≤
        εy * Sb + (s + 1) * ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ / cμ * (εf * Nsc) := by
      refine htrans.trans ?_
      exact add_le_add (mul_le_mul_of_nonneg_left hSb hεy) (mul_le_mul_of_nonneg_left hmass hcy)
    have hfac : 0 ≤ 1 + σ / (bb - σ / 2) := by
      have : 0 < bb - σ / 2 := by linarith
      positivity
    have h3 : σ * (Vρ : ℝ) ≤ (1 + σ / (bb - σ / 2)) *
        (εy * Sb + (s + 1) * ‖(φ : Plane →L[ℝ] (Fin 2 → ℝ))‖ / cμ * (εf * Nsc) + σ / 2) :=
      h1.trans (mul_le_mul_of_nonneg_left (by linarith) hfac)
    unfold rowVariationBound
    rw [le_div_iff₀ hσ]
    linarith
  have hMcard : (M.card : ℝ) ≤ A := by
    have h1 := card_markedSet_le cuts fp (μ := μ) (U := Uf) (s := s) (σ := σ) (b := bb)
      (by linarith : 2 * ϱ < K)
    have h2 := card_changes_le fp s σ bb
    have h2' : (((range Mf).filter fun j => fineRows fp s σ bb (j + 1) ≠
        fineRows fp s σ bb j).card : ℝ) ≤ (Vρ : ℝ) := by exact_mod_cast h2
    have h1' : (M.card : ℝ) ≤ (((range Mf).filter fun j => fineRows fp s σ bb (j + 1) ≠
        fineRows fp s σ bb j).card : ℝ) +
          3 * ((Finset.univ.filter (BadFine fp μ Uf)).card : ℝ) := by
      exact_mod_cast h1
    have h3 : ((Finset.univ.filter (BadFine fp μ Uf)).card : ℝ) ≤ badFineBound φ εf Nsc cμ ϱ := by
      unfold badFineBound
      convert hbadcount using 3
      ext j
      simp [BadFine]
    linarith
  have hkvar : ((∑ i ∈ range (N - 1 - 1), |k (i + 1) - k i| : ℤ) : ℝ) ≤ V := by
    have h := rowVariation_pieceRows_le cuts fp s σ bb (N - 1 - 1)
    have h' : ((∑ i ∈ range (N - 1 - 1), |k (i + 1) - k i| : ℤ) : ℝ) ≤ (Vρ : ℝ) := by
      exact_mod_cast h
    linarith
  have hkrow : ∀ i, ((k i).natAbs : ℝ) ≤ Rmax := by
    intro i
    have h := abs_fineRows_le fp hs hσ hbb.le hnR (lastFine fp (cutVisit cuts i)) (b := bb)
    refine h.trans (le_trans ?_ hR)
    unfold rowSizeBound
    apply div_le_div_of_nonneg_right _ hσ.le
    have h1 : Geometry.frameStepBound φ / n * γ.length ≤
        Geometry.frameStepBound φ / n * (Klen * latticeL1 z) :=
      mul_le_mul_of_nonneg_left hlen (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [hs] : (0 : ℝ) ≤ s + 1)
    linarith only [h2]
  have hstep : ∀ i ∈ range (N - 1), i ∉ M → cutColumn cuts i < cutColumn cuts (i + 1) :=
    fun i hi hm => cutColumn_lt_of_not_marked cuts fp hκ hκ2 hϱ.le hϱK hK2 hH10 hMf hUκ
      (mem_range.1 hi) hm
  have hadj : ∀ i, i + 1 < N - 1 → i ∉ M → i + 1 ∉ M → k i = k (i + 1) :=
    fun i hi hm _ => pieceRows_succ_eq cuts fp (by omega) hm
  -- the skeleton
  have hbound := geodesicSkeleton_bounds f γ hgeo φ hn hN cuts hH10 hres (hlen.trans hbox)
    hC₀ hall hsingle hB hgap he₁ he₂ M k hstep hq hadj hMcard hkvar hkrow
    (by rw [← targetColumn_eq φ (n : ℝ) γ] at hJ0; exact hJ0)
  rw [targetColumn_eq] at hbound
  refine ⟨hbound, ?_⟩
  -- the bad count
  have hcn : 0 < cc * (n : ℝ) := mul_pos hcc0 hnR
  have hNb : ((N - 1 : ℕ) : ℝ) ≤ Geometry.frameStepBound φ * (Klen * latticeL1 z) / (n * K) := by
    have hbud := cuts.marks.count_budget (Geometry.walkCoordinates_lipschitz φ hnR γ)
    simp only [Geometry.walkSpeed, sub_zero] at hbud
    rw [le_div_iff₀ (mul_pos hnR hK)]
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    calc ((N - 1 : ℕ) : ℝ) * (n * K) ≤ N * (n * K) :=
          mul_le_mul_of_nonneg_right hN1 (by positivity)
      _ = N * K * n := by ring
      _ ≤ Geometry.frameStepBound φ / n * γ.length * n :=
        mul_le_mul_of_nonneg_right hbud hnR.le
      _ = Geometry.frameStepBound φ * γ.length := by field_simp
      _ ≤ Geometry.frameStepBound φ * (Klen * latticeL1 z) :=
        mul_le_mul_of_nonneg_left hlen hfs
  have hb := badCount_le _ hbound hcn (by rw [div_mul_cancel₀ e hnR.ne']; exact he0)
  rw [div_mul_cancel₀ e hnR.ne'] at hb
  refine hb.trans ?_
  unfold badBudget
  refine div_le_div_of_nonneg_right ?_ hcn.le
  have hm : ((geodesicSkeleton cfg f Ub γ φ n cuts M k).m : ℝ) ≤
      Geometry.frameStepBound φ * (Klen * latticeL1 z) / (n * K) := by
    change ((N - 1 : ℕ) : ℝ) ≤ _
    exact hNb
  have := mul_le_mul_of_nonneg_left hm he0
  linarith

/-- **The omitted columns of a skeleton record**: with the density halo removed, the record
omits at most `(1+q) Cj (2 + A + 3 Bbad/θ)` columns. -/
theorem toRecord_omitted_le (K : PieceSkeleton) {J q Cj : ℕ} {n ε c total A V Rmax θ Bbad : ℝ}
    (hK : K.Bounds J q Cj n ε c total A V Rmax) (hθ : 0 < θ) (hbad : (K.bad.card : ℝ) ≤ Bbad)
    (β : ℝ) (ghat : ℕ → ℤ → ℝ) (gref : ℕ → ℝ) (Y E : ℕ → ℝ) :
    ((K.toRecord J (Geometry.densityHalo K.m K.bad θ)
        (K.cleanSet J (Geometry.densityHalo K.m K.bad θ)) β ghat gref Y E).omitted.card : ℝ) ≤
      ((1 + q) * Cj : ℝ) * (2 + A + 3 * Bbad / θ) := by
  set R := Geometry.densityHalo K.m K.bad θ
  set G := K.cleanSet J R
  set U := K.unitSet R
  have hRcard : θ * R.card ≤ 3 * K.bad.card := Geometry.densityHalo_card_bound K.m K.bad hθ
  have hRcard' : (R.card : ℝ) ≤ 3 * Bbad / θ := by
    rw [le_div_iff₀ hθ]; linarith
  have hX : ((range K.m \ U).card : ℝ) ≤ A + 3 * Bbad / θ := by
    have h := K.card_range_sdiff_unitSet R
    have h' : ((range K.m \ U).card : ℝ) ≤ K.marked.card + R.card := by exact_mod_cast h
    linarith [hK.marked_card]
  have hom := K.omitted_bound hK R
  have hpair := K.columns_pairwise (J := J) (R := R)
  have hnodup : ((K.allLinks G).map Prod.fst).Nodup := hpair.imp (fun h => ne_of_lt h)
  have hsubJ : ((K.allLinks G).map Prod.fst).toFinset ⊆ range J := fun x hx =>
    mem_range.2 (K.columns_lt_J (List.mem_toFinset.1 hx))
  have hcardS : (((K.allLinks G).map Prod.fst).toFinset.card : ℤ) =
      ∑ i ∈ G, (K.col (i + 1) - K.col i) := by
    rw [List.toFinset_card_of_nodup hnodup, K.length_allLinks, Nat.cast_sum]
    apply sum_congr rfl
    intro i hi
    have := hK.unit_step i (K.mem_cleanSet hi).1.1 (K.mem_cleanSet hi).1.2.1
    omega
  have h1 : ((K.toRecord J R G β ghat gref Y E).omitted.card : ℤ) =
      J - ((K.allLinks G).map Prod.fst).toFinset.card := by
    change ((range J \ ((K.allLinks G).map Prod.fst).toFinset).card : ℤ) = _
    rw [card_sdiff_of_subset hsubJ, card_range, Nat.cast_sub (by
      simpa using card_le_card hsubJ)]
  have h2 : ((K.toRecord J R G β ghat gref Y E).omitted.card : ℤ) ≤
      (1 + q) * Cj * (2 + (range K.m \ U).card) := by
    rw [h1, hcardS]; exact hom
  have h3 : ((K.toRecord J R G β ghat gref Y E).omitted.card : ℝ) ≤
      (1 + q) * Cj * (2 + (range K.m \ U).card) := by
    exact_mod_cast h2
  have hq : (0 : ℝ) ≤ (1 + q) * Cj := by positivity
  nlinarith

/-- **The irregular pieces of a skeleton record**: the pieces outside the clean set are the
marked ones, the halo and the rejected unit pieces, at most
`3 Bbad/θ + A + Cj (2 + A + 3 Bbad/θ)`. -/
theorem toRecord_irregular_le (K : PieceSkeleton) {J q Cj : ℕ} {n ε c total A V Rmax θ Bbad : ℝ}
    (hK : K.Bounds J q Cj n ε c total A V Rmax) (hθ : 0 < θ) (hbad : (K.bad.card : ℝ) ≤ Bbad)
    (β : ℝ) (ghat : ℕ → ℤ → ℝ) (gref : ℕ → ℝ) (Y E : ℕ → ℝ) :
    ((Finset.univ \ (K.toRecord J (Geometry.densityHalo K.m K.bad θ)
        (K.cleanSet J (Geometry.densityHalo K.m K.bad θ)) β ghat gref Y E).regular).card : ℝ) ≤
      3 * Bbad / θ + A + Cj * (2 + A + 3 * Bbad / θ) := by
  set R := Geometry.densityHalo K.m K.bad θ
  set G := K.cleanSet J R
  set U := K.unitSet R
  have hRcard : θ * R.card ≤ 3 * K.bad.card := Geometry.densityHalo_card_bound K.m K.bad hθ
  have hRcard' : (R.card : ℝ) ≤ 3 * Bbad / θ := by
    rw [le_div_iff₀ hθ]; linarith
  have hX : ((range K.m \ U).card : ℝ) ≤ A + 3 * Bbad / θ := by
    have h := K.card_range_sdiff_unitSet R
    have h' : ((range K.m \ U).card : ℝ) ≤ K.marked.card + R.card := by exact_mod_cast h
    linarith [hK.marked_card]
  have hUG := K.card_unit_sdiff_clean hK R
  have hUG' : ((U \ G).card : ℝ) ≤ Cj * (2 + (range K.m \ U).card) := by exact_mod_cast hUG
  have hGU := K.cleanSet_subset_unitSet J R
  have hU := K.unitSet_subset R
  -- the irregular indices are the pieces outside `G`
  have hirr : (Finset.univ \ (K.toRecord J R G β ghat gref Y E).regular).card =
      (range K.m \ G).card := by
    change (Finset.univ \ Finset.univ.filter fun i : Fin K.m => i.val ∈ G).card = _
    refine Finset.card_bij (fun (i : Fin K.m) _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [mem_sdiff, mem_univ, mem_filter, true_and] at hi
      exact mem_sdiff.2 ⟨mem_range.2 i.isLt, hi⟩
    · intro i _ j _ hij
      exact Fin.ext hij
    · intro x hx
      obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      refine ⟨⟨x, mem_range.1 hx1⟩, ?_, rfl⟩
      simp only [mem_sdiff, mem_univ, mem_filter, true_and]
      exact hx2
  have hsplit : (range K.m \ G).card = (range K.m \ U).card + (U \ G).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext i
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hi, hiG⟩
        by_cases hiU : i ∈ U
        · exact Or.inr ⟨hiU, hiG⟩
        · exact Or.inl ⟨hi, hiU⟩
      · rintro (⟨hi, hiU⟩ | ⟨hiU, hiG⟩)
        · exact ⟨hi, fun hG => hiU (hGU hG)⟩
        · exact ⟨hU hiU, hiG⟩
    · exact disjoint_left.2 fun i hi hi' => (mem_sdiff.1 hi).2 (mem_sdiff.1 hi').1
  rw [hirr, hsplit]
  push_cast
  have hCj : (0 : ℝ) ≤ Cj := Nat.cast_nonneg _
  nlinarith

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotRecords
