/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Recipes.Access.Templates
import Mathlib.Tactic

/-! # The expected tail functional

Under the two estimates `TunnelCollection` and `CutTails`, uniformly over probability
spaces, laws, admissible shapes and `N`,

  `E H_N ≤ C N / F + C_F (N+1) / T + C_F`,   for `F ≥ 1`, `δ ≤ F⁻²`, `T ≥ max(r, r')`,

with `C` independent of `F, T, δ, N` and of the law. The thin-tail lemma
(`P4.thin_tail_bound`) controls each sparse tunnel template; the integrated
fourth-power bound (`P4.integrated_lattice_fourth_tails`) controls each cut
template.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set Matrix
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.R415.Recipes.Access

universe u

/-! ### Monotonicity of the maxima -/

theorem collectionMaximum_mono_cone {Ω : Type*} (Λ : Submodule ℤ P4.Plane) [DiscreteTopology Λ]
    (Y : Λ → Ω → ℝ≥0) {K K' : Set P4.Plane} (hK : K ⊆ K') (r₀ L : ℝ) (x : P4.Plane) (ω : Ω) :
    P4.collectionMaximum Λ Y K r₀ L x ω ≤ P4.collectionMaximum Λ Y K' r₀ L x ω := by
  unfold P4.collectionMaximum
  apply Finset.sup_mono
  intro A hA
  rw [P4.mem_collectionFamily] at hA ⊢
  obtain ⟨hsub, l, hnd, heq, hchain⟩ := hA
  exact ⟨hsub, l, hnd, heq, hchain.imp fun _ _ h => ⟨hK h.1, h.2⟩⟩

theorem thinTailMaximum_mono {Ω : Type*} [MeasurableSpace Ω] {Λ : Submodule ℤ P4.Plane}
    (Y : Λ → Ω → ℝ≥0) (E : P4.PlaneMatrix) {H H' c c' : ℝ} {m₀ m₀' : ℕ} (N : ℕ) (δ T : ℝ)
    (hH : H ≤ H') (hc : c ≤ c') (hm : m₀ ≤ m₀') (ω : Ω) :
    P4.thinTailMaximum Y E H c m₀ N δ T ω ≤ P4.thinTailMaximum Y E H' c' m₀' N δ T ω := by
  classical
  unfold P4.thinTailMaximum
  refine iSup_le fun l => ?_
  split_ifs with hl
  · refine le_trans (le_of_eq ?_) (le_iSup _ l)
    rw [ite_eq_left (isThinSequence_mono hH hc hm hl)]
  · exact zero_le

theorem admissibleTailMaximum_mono {Ω ι : Type*} [DecidableEq ι] (U : ι → Ω → ℝ≥0)
    {P P' : List ι → Prop} (hP : ∀ l, P l → P' l) (T : ℝ) (ω : Ω) :
    P4.admissibleTailMaximum U P T ω ≤ P4.admissibleTailMaximum U P' T ω := by
  classical
  unfold P4.admissibleTailMaximum
  refine iSup_le fun l => ?_
  split_ifs with hl
  · refine le_trans (le_of_eq ?_) (le_iSup _ l)
    rw [ite_eq_left (hP l hl)]
  · exact zero_le

/-- The same geometry with every allowed matrix scaled by `S⁻¹`: the matrices
of the quotient lattices of the sparse residue classes. -/
def scaledGeometry (g : P4.ThinGeometryData) (S : ℕ+) : P4.ThinGeometryData where
  cone := g.cone
  quadrant := g.quadrant
  directions := g.directions
  interior_column := g.interior_column
  directions_det_pos := g.directions_det_pos
  matrices := (fun E => (S : ℝ)⁻¹ • E) '' g.matrices
  compact_matrices := g.compact_matrices.image (continuous_const_smul _)
  matrix_det_pos := by
    rintro _ ⟨E, hE, rfl⟩
    rw [Matrix.det_smul]
    have h := g.matrix_det_pos E hE
    positivity

/-- The residue offsets are uniformly controlled in the coordinates of every
allowed matrix. -/
theorem exists_residue_bound (g : P4.ThinGeometryData) (S : ℕ+) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ E ∈ g.matrices, ∀ v i,
      |(E⁻¹ *ᵥ (residueSite S v : P4.Plane)) i| ≤ B := by
  obtain ⟨Bg, hBg1, hBg⟩ := P4.thin_compact_bounds g
  refine ⟨Bg * S, by positivity, fun E hE v i => ?_⟩
  have hi : |(E⁻¹ *ᵥ (residueSite S v : P4.Plane)) i| ≤ ‖E⁻¹ *ᵥ (residueSite S v : P4.Plane)‖ := by
    have h := norm_le_pi_norm (E⁻¹ *ᵥ (residueSite S v : P4.Plane)) i
    rwa [Real.norm_eq_abs] at h
  have hop : ‖E⁻¹ *ᵥ (residueSite S v : P4.Plane)‖ ≤
      ‖P4.matrixMap E⁻¹‖ * ‖(residueSite S v : P4.Plane)‖ := by
    have h := (P4.matrixMap E⁻¹).le_opNorm (residueSite S v : P4.Plane)
    rwa [P4.matrixMap_apply] at h
  have hn := norm_residueSite_le S v
  have hb := (hBg E hE).2.1
  calc _ ≤ _ := hi
    _ ≤ _ := hop
    _ ≤ Bg * S := mul_le_mul hb hn (norm_nonneg _) (zero_le_one.trans hBg1)

/-! ### The uniform expectation bound -/

theorem natCast_mul_ofReal (n : ℕ) (x : ℝ) :
    (n : ℝ≥0∞) * ENNReal.ofReal x = ENNReal.ofReal (n * x) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]

/-- **Expected selected tail.**
Under the tunnel collection and cut-tail estimates, uniformly in the probability
space, the law, the admissible thin shape and `N`,
`E H_N ≤ C N/F + C_F (N+1)/T + C_F` whenever `F ≥ 1`, `0 ≤ δ ≤ F⁻²` and
`T ≥ max(r, r')`. The constant `C` does not depend on `F`; `C_F` does not depend
on `T`, `δ`, `N` or the law. -/
theorem lintegral_selectedTail_le (g : P4.ThinGeometryData) {τ r r' : ℕ} (hr : 0 < r)
    (hr' : 0 < r') (S q : ℕ+) {H c r₀ C₀ C₁ A : ℝ} (hH : 0 ≤ H) (hc : 0 ≤ c) (hr₀ : 0 ≤ r₀)
    (hA : 0 ≤ A) (m₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ, 1 ≤ F → ∃ C_F : ℝ, 0 < C_F ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
        (Y : Site → Fin τ → Ω → ℝ≥0) (E : Site → Ω → ℝ≥0),
        TunnelCollection Q Y r S r₀ C₀ C₁ → CutTails Q E r' q A →
        ∀ θ : ThinShape, θ.E ∈ g.matrices → θ.H ≤ H → θ.c ≤ c → θ.m₀ ≤ m₀ →
        0 ≤ θ.δ → θ.δ ≤ 1 / F ^ 2 →
        ∀ (N : ℕ) (T : ℝ), (r : ℝ) ≤ T → (r' : ℝ) ≤ T →
          (∫⁻ ω, selectedTail θ N T Y E ω ∂Q) ≤
            ENNReal.ofReal (C * N / F + C_F * (N + 1 : ℕ) / T + C_F) := by
  classical
  obtain ⟨B, hB0, hB⟩ := exists_residue_bound g S
  have hS0 : (0 : ℝ) < S := by exact_mod_cast S.pos
  obtain ⟨C₁', hC₁', hthin⟩ := P4.thin_tail_bound.{u} siteLattice (scaledGeometry g S)
    (H := H + B) (c := c + S) (r₀ := r₀) (C₀ := C₀) (C₁ := C₁) (by linarith) (by linarith) hr₀ m₀
  obtain ⟨C₂, hC₂, hcut⟩ := P4.integrated_lattice_fourth_tails.{u} siteLattice q c hc A hA
  set K : ℝ := (r : ℝ) * ((r : ℝ) * τ * (S : ℝ) ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  set K' : ℝ := (r' : ℝ) * ((r' : ℝ) * m₀) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  refine ⟨K * C₁' + 1, by positivity, fun F hF => ?_⟩
  obtain ⟨C_F', hC_F', hthinF⟩ := hthin F hF
  refine ⟨K * ((r : ℝ) * C_F' + C_F') + K' * ((r' : ℝ) * C₂) + 1, by positivity, ?_⟩
  intro Ω _ Q _ Y E hY hE θ hθ hθH hθc hθm hδ0 hδF N T hTr hTr'
  obtain ⟨Yt, hYm, hYdom, hYiid⟩ := hY
  obtain ⟨Et, col, hEm, hEdom, hEind, hEtail⟩ := hE
  have hdet : IsUnit θ.E.det := (g.matrix_det_pos θ.E hθ).ne'.isUnit
  have hθB : ∀ v i, |(θ.E⁻¹ *ᵥ (residueSite S v : P4.Plane)) i| ≤ B := hB θ.E hθ
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr'0 : (0 : ℝ) < r' := by exact_mod_cast hr'
  have hT0 : 0 < T := hr0.trans_le hTr
  have hTr1 : 1 ≤ T / r := (le_div_iff₀ hr0).2 (by linarith)
  have hTr'1 : 1 ≤ T / r' := (le_div_iff₀ hr'0).2 (by linarith)
  have hF0 : 0 < F := zero_lt_one.trans_le hF
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- the template maxima with the uniform shape
  set thin : Fin r → Fin τ → (Fin 2 → Fin (S : ℕ)) → Ω → ℝ≥0∞ := fun ν t v ω =>
    P4.thinTailMaximum (fun w => Yt ν (sparseSite S v w) t) ((S : ℝ)⁻¹ • θ.E) (H + B) (c + S)
      m₀ N θ.δ (T / r) ω with hthin_def
  set adm : Fin r' → Ω → ℝ≥0∞ := fun ν ω =>
    P4.admissibleTailMaximum (Et ν) (fun l => P4.latticeVisitLength 0 l ≤ c * (N + 1 : ℕ))
      (T / r') ω with hadm_def
  have hmthin (ν : Fin r) (t : Fin τ) (v : Fin 2 → Fin (S : ℕ)) : Measurable (thin ν t v) :=
    P4.measurable_thinTailMaximum siteLattice _ (fun w => hYm ν _ t) _ _ _ _ _ _ _
  have hmadm (ν : Fin r') : Measurable (adm ν) :=
    P4.measurable_admissibleTailMaximum (Et ν) (hEm ν) _ _
  have hpoint (ω : Ω) : selectedTail θ N T Y E ω ≤
      (r : ℝ≥0∞) * ∑ ν, ∑ t, ∑ v, thin ν t v ω + (r' : ℝ≥0∞) * ∑ ν, (m₀ : ℝ≥0∞) * adm ν ω := by
    refine (selectedTail_le_templates hr hr' S hdet hθB N T Yt hYdom Et hEdom ω).trans ?_
    refine add_le_add (mul_le_mul_right (Finset.sum_le_sum fun ν _ => Finset.sum_le_sum fun t _ =>
      Finset.sum_le_sum fun v _ => ?_) _) (mul_le_mul_right (Finset.sum_le_sum fun ν _ => ?_) _)
    · exact thinTailMaximum_mono _ _ N _ _ (by linarith) (by linarith) hθm ω
    · refine mul_le_mul' (by exact_mod_cast hθm) ?_
      exact admissibleTailMaximum_mono _ (fun l hl => hl.trans
        (mul_le_mul_of_nonneg_right hθc (Nat.cast_nonneg _))) _ ω
  -- the two integrated estimates
  set P : ℝ := C₁' * N / F + C_F' * (N + 1 : ℕ) / (T / r) + C_F' with hP
  set R : ℝ := C₂ * (N + 1 : ℕ) / (T / r') with hR
  have hthin_int (ν : Fin r) (t : Fin τ) (v : Fin 2 → Fin (S : ℕ)) :
      (∫⁻ ω, thin ν t v ω ∂Q) ≤ ENNReal.ofReal P := by
    obtain ⟨hind, hsame, hcoll⟩ := hYiid ν t v
    refine hthinF Q (fun w => Yt ν (sparseSite S v w) t) (fun w => hYm ν _ t) hind hsame ?_
      ((S : ℝ)⁻¹ • θ.E) ⟨θ.E, hθ, rfl⟩ N (T / r) θ.δ hTr1 hδ0 hδF
    intro L hL x
    refine le_trans (lintegral_mono fun ω => ?_) (hcoll L hL x)
    exact ENNReal.coe_le_coe.2 (collectionMaximum_mono_cone siteLattice _
      (fun y hy => (g.quadrant y hy : ∀ i, 0 ≤ y i)) r₀ L x ω)
  have hadm_int (ν : Fin r') : (∫⁻ ω, adm ν ω ∂Q) ≤ ENNReal.ofReal R :=
    hcut Q (Et ν) (hEm ν) col (hEind ν) (fun t ht z => hEtail ν z t ht) N (T / r') hTr'1
  have hP0 : 0 ≤ P := by positivity
  have hR0 : 0 ≤ R := by positivity
  have hX : (∫⁻ ω, (r : ℝ≥0∞) * ∑ ν, ∑ t, ∑ v, thin ν t v ω ∂Q) ≤ ENNReal.ofReal (K * P) := by
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun ν _ => Finset.measurable_sum _
      fun t _ => Finset.measurable_sum _ fun v _ => hmthin ν t v)]
    have hsum : (∫⁻ ω, ∑ ν, ∑ t, ∑ v, thin ν t v ω ∂Q) ≤
        ∑ _ν : Fin r, ∑ _t : Fin τ, ∑ _v : Fin 2 → Fin (S : ℕ), ENNReal.ofReal P := by
      rw [lintegral_finsetSum _ fun ν _ => Finset.measurable_sum _ fun t _ =>
        Finset.measurable_sum _ fun v _ => hmthin ν t v]
      refine Finset.sum_le_sum fun ν _ => ?_
      rw [lintegral_finsetSum _ fun t _ => Finset.measurable_sum _ fun v _ => hmthin ν t v]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [lintegral_finsetSum _ fun v _ => hmthin ν t v]
      exact Finset.sum_le_sum fun v _ => hthin_int ν t v
    refine (mul_le_mul_right hsum _).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fun,
      nsmul_eq_mul, natCast_mul_ofReal]
    congr 1
    rw [hK]
    push_cast
    ring
  have hZ : (∫⁻ ω, (r' : ℝ≥0∞) * ∑ ν, (m₀ : ℝ≥0∞) * adm ν ω ∂Q) ≤ ENNReal.ofReal (K' * R) := by
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun ν _ => (hmadm ν).const_mul _),
      lintegral_finsetSum _ fun ν _ => (hmadm ν).const_mul _]
    have hsum : ∑ ν : Fin r', (∫⁻ ω, (m₀ : ℝ≥0∞) * adm ν ω ∂Q) ≤
        ∑ _ν : Fin r', (m₀ : ℝ≥0∞) * ENNReal.ofReal R := by
      refine Finset.sum_le_sum fun ν _ => ?_
      rw [lintegral_const_mul _ (hmadm ν)]
      exact mul_le_mul_right (hadm_int ν) _
    refine (mul_le_mul_right hsum _).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      natCast_mul_ofReal]
    congr 1
    rw [hK']
    ring
  calc (∫⁻ ω, selectedTail θ N T Y E ω ∂Q)
      ≤ ∫⁻ ω, ((r : ℝ≥0∞) * ∑ ν, ∑ t, ∑ v, thin ν t v ω +
          (r' : ℝ≥0∞) * ∑ ν, (m₀ : ℝ≥0∞) * adm ν ω) ∂Q := lintegral_mono hpoint
    _ = (∫⁻ ω, (r : ℝ≥0∞) * ∑ ν, ∑ t, ∑ v, thin ν t v ω ∂Q) +
          ∫⁻ ω, (r' : ℝ≥0∞) * ∑ ν, (m₀ : ℝ≥0∞) * adm ν ω ∂Q :=
        lintegral_add_left ((Finset.measurable_sum _ fun ν _ => Finset.measurable_sum _
          fun t _ => Finset.measurable_sum _ fun v _ => hmthin ν t v).const_mul _) _
    _ ≤ ENNReal.ofReal (K * P) + ENNReal.ofReal (K' * R) := add_le_add hX hZ
    _ = ENNReal.ofReal (K * P + K' * R) := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have ha : 0 ≤ (N : ℝ) / F := div_nonneg hN hF0.le
      have hb : 0 ≤ ((N + 1 : ℕ) : ℝ) / T := div_nonneg (Nat.cast_nonneg _) hT0.le
      have hPe : P = C₁' * ((N : ℝ) / F) + (r : ℝ) * C_F' * (((N + 1 : ℕ) : ℝ) / T) + C_F' := by
        rw [hP]; field_simp
      have hRe : R = (r' : ℝ) * C₂ * (((N + 1 : ℕ) : ℝ) / T) := by
        rw [hR]; field_simp
      rw [hPe, hRe, mul_div_assoc, mul_div_assoc]
      have h1 : 0 ≤ K * C_F' * (((N + 1 : ℕ) : ℝ) / T) := by positivity
      have h2 : 0 ≤ K * ((r : ℝ) * C_F') := by positivity
      have h3 : 0 ≤ K' * ((r' : ℝ) * C₂) := by positivity
      nlinarith [h1, h2, h3, ha, hb]

end AhlbergHoffman.Strict.R415.Recipes.Access
