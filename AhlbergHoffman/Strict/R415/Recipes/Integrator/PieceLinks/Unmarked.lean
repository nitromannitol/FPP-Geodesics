module

public import AhlbergHoffman.Strict.R415.Recipes.Extraction.Marked

/-! # Uniform band and drawdown of an unmarked piece

All assertions concern the actual occurrence
curve, including repeated visits; no geodesic optimality is needed.
-/

@[expose] public noncomputable section

open Finset Set
open scoped Classical NNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks

open Extraction

variable {φ : Plane ≃L[ℝ] (Fin 2 → ℝ)} {n : ℝ} {z : ℤ × ℤ} {γ : grid.Walk 0 z}
  {K H : ℝ} {N : ℕ} {ϱ : ℝ} {Mf : ℕ}
  (p : Geometry.OccurrenceCuts (Geometry.walkCoordinates φ n γ) K H 0 γ.length N)
  (fp : Geometry.FinePartition (Geometry.walkCoordinates φ n γ) ϱ 0 γ.length Mf)

theorem unmarked_submotion {μ : PlaneNorm} {U : Set Plane} {s σ b κ : ℝ}
    (hκ : 0 ≤ κ) (hMf : 0 < Mf)
    (hU : ∀ x ∈ U, 0 ≤ (φ x) 0 ∧ |(φ x) 1| ≤ κ * (φ x) 0)
    {i : ℕ} (hi : i < N - 1) (hm : i ∉ markedSet p fp μ U s σ b)
    {a b' : ℝ} (ha : (cutVisit p i : ℝ) ≤ a) (hab : a ≤ b')
    (hb : b' ≤ cutVisit p (i + 1)) :
    -2 * (2 * ϱ) ≤ Geometry.walkCoordinates φ n γ b' 0 - Geometry.walkCoordinates φ n γ a 0 ∧
      |Geometry.walkCoordinates φ n γ b' 1 - Geometry.walkCoordinates φ n γ a 1| ≤
        κ * (Geometry.walkCoordinates φ n γ b' 0 - Geometry.walkCoordinates φ n γ a 0) +
          2 * (1 + κ) * (2 * ϱ) := by
  have hiN : i + 1 < N := by omega
  have hci := cutVisit_cast p (show i < N by omega)
  have hcj := cutVisit_cast p hiN
  -- the piece lies between the marks `i` and `i + 2`
  have hmi : markTime p i ≤ cutVisit p i := by
    rw [hci]
    have h := (p.after ⟨i, by omega⟩).le
    unfold markTime
    convert h using 2
    exact Fin.ext (by simp; omega)
  have hmj : (cutVisit p (i + 1) : ℝ) ≤ markTime p (i + 2) := by
    rw [hcj]
    have h := p.before ⟨i + 1, hiN⟩
    unfold markTime
    convert h using 2
    exact Fin.ext (by simp; omega)
  -- every fine interval meeting the piece is good
  have hgood : ∀ j : Fin Mf, fp.time j.castSucc ≤ cutVisit p (i + 1) →
      (cutVisit p i : ℝ) ≤ fp.time j.succ →
      0 ≤ Geometry.walkCoordinates φ n γ (fp.time j.succ) 0 -
          Geometry.walkCoordinates φ n γ (fp.time j.castSucc) 0 ∧
        |Geometry.walkCoordinates φ n γ (fp.time j.succ) 1 -
          Geometry.walkCoordinates φ n γ (fp.time j.castSucc) 1| ≤
        κ * (Geometry.walkCoordinates φ n γ (fp.time j.succ) 0 -
          Geometry.walkCoordinates φ n γ (fp.time j.castSucc) 0) := by
    intro j h1 h2
    have hnb : ¬ BadFine fp μ U j := by
      intro hbad
      apply hm
      simp only [markedSet, Finset.mem_filter]
      exact ⟨mem_range.2 hi, Or.inr ⟨j, hbad, h1.trans hmj, hmi.trans h2⟩⟩
    have hx : (μ.1 (fineIncrement fp j))⁻¹ • fineIncrement fp j ∈ U := by
      unfold BadFine at hnb; push Not at hnb; exact hnb
    obtain ⟨hx0, hx1⟩ := hU _ hx
    have hz : fineIncrement fp j = μ.1 (fineIncrement fp j) •
        ((μ.1 (fineIncrement fp j))⁻¹ • fineIncrement fp j) := by
      by_cases h0 : μ.1 (fineIncrement fp j) = 0
      · have := μ.2 _ h0; rw [this]; simp
      · rw [smul_inv_smul₀ h0]
    have hφz : φ (fineIncrement fp j) = Geometry.walkCoordinates φ n γ (fp.time j.succ) -
        Geometry.walkCoordinates φ n γ (fp.time j.castSucc) := by
      unfold fineIncrement; rw [ContinuousLinearEquiv.apply_symm_apply]
    have hμ0 := apply_nonneg μ.1 (fineIncrement fp j)
    have e0 : Geometry.walkCoordinates φ n γ (fp.time j.succ) 0 -
        Geometry.walkCoordinates φ n γ (fp.time j.castSucc) 0 =
        μ.1 (fineIncrement fp j) * (φ ((μ.1 (fineIncrement fp j))⁻¹ • fineIncrement fp j)) 0 := by
      have := congrArg (fun v => v 0) hφz
      simp only [Pi.sub_apply] at this
      rw [← this]
      conv_lhs => rw [hz]
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    have e1 : Geometry.walkCoordinates φ n γ (fp.time j.succ) 1 -
        Geometry.walkCoordinates φ n γ (fp.time j.castSucc) 1 =
        μ.1 (fineIncrement fp j) * (φ ((μ.1 (fineIncrement fp j))⁻¹ • fineIncrement fp j)) 1 := by
      have := congrArg (fun v => v 1) hφz
      simp only [Pi.sub_apply] at this
      rw [← this]
      conv_lhs => rw [hz]
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [e0, e1, abs_mul, abs_of_nonneg hμ0]
    exact ⟨mul_nonneg hμ0 hx0, by nlinarith⟩
  have hc0 : (0 : ℝ) ≤ cutVisit p i := Nat.cast_nonneg _
  have hcl : (cutVisit p (i + 1) : ℝ) ≤ γ.length := by exact_mod_cast cutVisit_le_length p _
  have hcc : (cutVisit p i : ℝ) ≤ cutVisit p (i + 1) := by
    exact_mod_cast (cutVisit_lt p hiN).le
  exact fp.submotion hMf hκ hgood hc0 hcl ha hab hb

/-- The held row stays unchanged at every fine vertex preceding a time
inside the unmarked piece. -/
theorem unmarked_row {μ : PlaneNorm} {U : Set Plane} {s σ b : ℝ}
    {i : ℕ} (hi : i < N - 1) (hm : i ∉ markedSet p fp μ U s σ b)
    {t : ℝ} (ht : t ∈ Icc (cutVisit p i : ℝ) (cutVisit p (i + 1))) :
    fineRows fp s σ b (lastFine fp t) = pieceRows p fp s σ b i := by
  apply fineRows_eq_of_no_change fp (lastFine_mono fp ht.1)
  intro k hk hk'
  have hkM : k ≤ Mf := hk'.trans (lastFine_le fp _)
  by_contra hne
  apply hm
  simp only [markedSet, Finset.mem_filter]
  have hk1 : k - 1 + 1 = k := by omega
  refine ⟨mem_range.2 hi, Or.inl ⟨k - 1, mem_range.2 (by omega),
    by rw [hk1]; exact hne, ?_, ?_⟩⟩
  · rw [hk1]; exact lt_fineTime_of_lastFine_lt fp hkM hk
  · rw [hk1]
    exact (fineTime_mono fp hk').trans
      ((fineTime_lastFine_le fp ((Nat.cast_nonneg _).trans ht.1)).trans ht.2)

theorem dist_lastFine_le (hϱ : 0 ≤ ϱ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) γ.length) :
    dist (Geometry.walkCoordinates φ n γ t)
      (Geometry.walkCoordinates φ n γ (fineTime fp (lastFine fp t))) ≤ 2 * ϱ := by
  let k := lastFine fp t
  have hk := lastFine_le fp t
  have hl := fineTime_lastFine_le fp ht.1
  by_cases hk' : k < Mf
  · let j : Fin Mf := ⟨k, hk'⟩
    have he0 : fineTime fp k = fp.time j.castSucc := by
      unfold fineTime
      congr 1
      apply Fin.ext
      exact min_eq_left hk'.le
    have he1 : fineTime fp (k + 1) = fp.time j.succ := by
      unfold fineTime
      congr 1
      apply Fin.ext
      exact min_eq_left (by omega)
    have hh : t ≤ fp.time j.succ := by
      rw [← he1]
      exact (lt_fineTime_of_lastFine_lt fp (by omega) (by dsimp [k]; omega)).le
    rw [show lastFine fp t = k from rfl, he0]
    exact fp.trace_diameter j ⟨he0 ▸ hl, hh⟩ ⟨le_rfl, (fp.increasing j.castSucc_lt_succ).le⟩
  · have he : k = Mf := by omega
    have hf : fineTime fp k = γ.length := by
      rw [he]
      unfold fineTime
      simp only [Nat.min_self]
      convert fp.last using 2
      apply Fin.ext
      rfl
    have heq : t = fineTime fp k := le_antisymm (hf ▸ ht.2) hl
    rw [show lastFine fp t = k from rfl, heq, dist_self]
    positivity

/-- The complete path, including all fractional times, stays in the
central band of its one held row. -/
theorem unmarked_band {μ : PlaneNorm} {U : Set Plane} {s σ b : ℝ}
    (hs : 0 ≤ s) (hσ : 0 < σ) (hb : σ / 2 ≤ b) (hϱ : 0 ≤ ϱ)
    {i : ℕ} (hi : i < N - 1) (hm : i ∉ markedSet p fp μ U s σ b)
    {t : ℝ} (ht : t ∈ Icc (cutVisit p i : ℝ) (cutVisit p (i + 1))) :
    |transverse s (Geometry.walkCoordinates φ n γ t) -
      σ * (pieceRows p fp s σ b i : ℝ)| ≤ b + 2 * (s + 1) * ϱ := by
  have hmsh := dist_lastFine_le fp hϱ
    ⟨(Nat.cast_nonneg _).trans ht.1, ht.2.trans (by exact_mod_cast cutVisit_le_length p _)⟩
  have herr := Geometry.hysteresisRows_error hσ hb (fineTransverse fp s) (lastFine fp t)
  change |fineTransverse fp s (lastFine fp t) - σ * (fineRows fp s σ b (lastFine fp t) : ℝ)| ≤ b at herr
  rw [unmarked_row p fp hi hm ht] at herr
  have htr := abs_transverse_le hs (Geometry.walkCoordinates φ n γ t -
    Geometry.walkCoordinates φ n γ (fineTime fp (lastFine fp t)))
  rw [dist_eq_norm] at hmsh
  have htr' := htr.trans (mul_le_mul_of_nonneg_left hmsh (by linarith only [hs]))
  rw [transverse_sub] at htr'
  have htriangle := abs_sub_le
    (transverse s (Geometry.walkCoordinates φ n γ t))
    (fineTransverse fp s (lastFine fp t)) (σ * (pieceRows p fp s σ b i : ℝ))
  change |transverse s (Geometry.walkCoordinates φ n γ t) -
    transverse s (Geometry.walkCoordinates φ n γ (fineTime fp (lastFine fp t)))| ≤ _ at htr'
  dsimp only [fineTransverse] at herr htriangle
  linarith only [htriangle, herr, htr']

end AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks
