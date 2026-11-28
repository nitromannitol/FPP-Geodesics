/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedRecord
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartF.Stmt.VarParamGraph
public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux
public import AhlbergHoffman.A2.PartF.Stmt.SmoothReduction
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.Step3SetupCocycle
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.Step3SetupAsymptotics

/-!
# `K_U^{(m)} → ±∞` and the asymptotics along the return times

For `P_σ`-almost every `χ ∈ U`:

* `w_{n_m}/n_m → v = c u_ρ` as `m → ±∞`: `‖w_{n_m} - x̃_{n_m}^-‖ ≤ R₀ + 2` (the state `S^{n_m} χ` is in `U`, so
  `‖y_0‖₁ ≤ R₀`, and `x̃_n^- - z_n` is a corner offset), `x̃_n^- / n → v` (`χ ∈ Σ_var^+`) and `|n_m| ≥ |m|`; the
  velocity is `v = ⟨v, u_ρ⟩ u_ρ` with `⟨v, e₂⟩ > 0` and `⟨u_ρ, e₂⟩ > 0` (chart condition (C1)), so `c > 0`; the
  slope `ρ` of a state is smooth and has the direction `u_ρ`;
* `n_m⁻¹ b(w_0, w_{n_m}) → c μ(u_ρ)` from `b(x, x + z) = ρ(z) + o(|z|)` at the node `u_σ`;
* `K_U^{(m)} → ±∞`: the index of `w_{n_m}` on the injective line tends to `±∞` because `b` is additive and
  `≥ 0` forward along the tight line while `n_m⁻¹ b(w_0, w_{n_m})` has the sign of `n_m`.
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
open scoped Classical

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace MarkedRecordAux

section Limits

variable {P : Measure Config} {μ : PlaneNorm} {C : Canon} {J : Chart} {O : OneSided} {Ms : ℝ}
  {Xb : Set (Config × Slope)} {D : MarkedVarData} {G : MarkedArrows} {M : Measure (MarkedState D)}

/-- An almost sure event of the environment holds at the environment of `P_σ`-almost every state. -/
theorem ae_markedSideMeasure_env (hM : IsMarkedCurrent P μ J O Ms Xb D M) {Good : Config → Prop}
    (hGood : ∀ᵐ ω ∂P, Good ω) (ι σ : Bool) :
    ∀ᵐ ξ ∂(markedSideMeasure P μ C J O Ms Xb D G M ι σ), Good ξ.ω := by
  obtain ⟨E, -, hEg, hEae⟩ := exists_measurable_env hM hGood
  have h1 := ae_markedMeasure_of_ae (P := P) (μ := μ) (J := J) (O := O) (Ms := Ms) (Xb := Xb) hEae
  filter_upwards [(markedSideMeasure_ac (G := G) ι σ).ae_le h1] with ξ hξ using hEg _ hξ

theorem inner_toPlane_snd (v : Plane) : inner ℝ v (toPlane (0, 1)) = v 1 := by
  simp [toPlane, PiLp.inner_apply, Fin.sum_univ_two]

/-- The smooth direction `u_ρ` of a slope of the chart has positive second coordinate (property (C1)). -/
theorem smoothDir_snd_pos {ν : PlaneNorm} {Jc : Chart} (hC1 : Jc.C1 ν) {ρ : Slope} (hρ : ρ ∈ Jc.arc ν)
    {u : Plane} (hu : IsSmoothDir ν ρ u) : 0 < u 1 := by
  obtain ⟨c₀, -, w, -, h1, h2⟩ := hC1
  have hmem : u ∈ contactArc ν ρ := by
    rw [hu]
    exact mem_singleton u
  have h3 := h2 u hmem.1 (h1 ρ hρ u hmem)
  have hs : (0 : ℝ) < sJ := by
    unfold sJ
    norm_num
  nlinarith [abs_nonneg (u 0)]

/-- At a state with `ξ.q = 0`, `w_n - x̃_n^-` is a corner offset plus `y_0(S^n ξ)`. -/
theorem norm_markedW_sub_markedXMinus_le {σ : Bool} {ξ : MarkedState D} (hq : ξ.q = 0) (n : ℤ) {R₀ : ℕ}
    (hy : (markedY0 C J O D G σ (markedIter D n ξ)).1.natAbs +
      (markedY0 C J O D G σ (markedIter D n ξ)).2.natAbs ≤ R₀) :
    ‖toPlane (markedW C J O D G σ ξ n) - toPlane (markedXMinus D ξ n)‖ ≤ R₀ + 2 := by
  rw [← PartE.stepAsym_toPlane_sub]
  have h : markedW C J O D G σ ξ n - markedXMinus D ξ n =
      markedY0 C J O D G σ (markedIter D n ξ) -
        (corner (markedAt D ξ n).q (markedAt D ξ n).i - (markedAt D ξ n).q) := by
    simp only [markedW, markedZ, markedXMinus, hq, sub_zero]
    abel
  rw [h, PartE.stepAsym_toPlane_sub]
  have h1 : ‖toPlane (markedY0 C J O D G σ (markedIter D n ξ))‖ ≤ R₀ := by
    refine (PartE.stepAsym_norm_le _).trans ?_
    have : ((((markedY0 C J O D G σ (markedIter D n ξ)).1.natAbs +
        (markedY0 C J O D G σ (markedIter D n ξ)).2.natAbs : ℕ)) : ℝ) ≤ R₀ := by
      exact_mod_cast hy
    push_cast at this
    simpa using this
  have h2 := PartE.stepAsym_corner_sub_le (markedAt D ξ n).q (markedAt D ξ n).i
  calc ‖toPlane (markedY0 C J O D G σ (markedIter D n ξ)) -
        toPlane (corner (markedAt D ξ n).q (markedAt D ξ n).i - (markedAt D ξ n).q)‖
      ≤ ‖toPlane (markedY0 C J O D G σ (markedIter D n ξ))‖ +
        ‖toPlane (corner (markedAt D ξ n).q (markedAt D ξ n).i - (markedAt D ξ n).q)‖ := norm_sub_le _ _
    _ ≤ R₀ + 2 := add_le_add h1 h2

end Limits

end MarkedRecordAux

theorem Route.F860 (hF858 : Stmt.F858) (hF855 : Stmt.F855) (hF811 : Stmt.F811) (hF853 : Stmt.F853)
    (hF854 : Stmt.F854) (hF856 : Stmt.F856) (hF802 : Stmt.F802) (hF711 : Stmt.F711) (hF744 : Stmt.F744)
    (hF530 : Stmt.F530) (hF135 : Stmt.F135) : Stmt.F860 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM ι σ hσ
    R₀ hR₀
  have h856 := hF856 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ
  have h858 := hF858 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ R₀ hR₀
  have h855 := hF855 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ
  have h811 := hF811 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM
  have h853 := hF853 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM
  have h854 := hF854 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM
  have h802 := hF802 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have h711 := hF711 P hP hμ hQ hC hJ hO Ms Xb D hD
  have h744 := hF744 P hP hμ hQ hC hJ hO Ms Xb D hD
  have h530 := hF530 P hP hμ hQ hC hJ hO
  have hfin := MarkedRecordAux.markedMeasure_univ_ne_top h802.2.2 h802.2.1
  have hac := MarkedRecordAux.markedSideMeasure_ac (P := P) (μ := μ) (C := C) (J := J) (O := O) (Ms := Ms)
    (Xb := Xb) (D := D) (G := G) (M := M) ι σ
  have hacP := MarkedRecordAux.markedSideMeasure_ac_plus (C := C) (G := G) hfin ι σ
  have hGood := h854.1.and (h711.and (h744.and h530))
  have hGoodξ := MarkedRecordAux.ae_markedSideMeasure_env (C := C) (G := G) hM hGood ι σ
  filter_upwards [hacP.ae_le h853, hac.ae_le h855.2.2, hac.ae_le h811, hGoodξ, h858.2.2] with ξ h3 h5 h11 hGξ h8
    hξU h
  obtain ⟨h854ξ, h711ξ, h744ξ, h530ξ⟩ := hGξ
  have hξS : ξ ∈ markedSigmaSide P μ C J O Ms Xb D G ι σ :=
    markedBase_subset_markedSigmaSide P μ Ms Xb ι σ R₀
      (markedCrossSection_subset_markedBase P μ Ms Xb ι σ R₀ hξU)
  have hgood : ξ ∈ markedGood P μ C J O Ms Xb D G :=
    MarkedRecordAux.markedSplit_subset_markedGood P μ C J O Ms Xb D G ι hξS.1
  obtain ⟨hξσ, v, hv, hvpos⟩ := markedGood_subset_markedSigmaPlus P μ C J O Ms Xb D G hgood
  have hq : ξ.q = 0 := hξσ.1
  have hρ : ξ.ρ ∈ jumpSetIntPlus P μ J O Ms Xb ξ.ω := hξσ.2.1
  -- the smooth direction and the speed
  have hsm := h530ξ (jumpSetIntPlus_subset_jumpSet P μ J O Ms Xb ξ.ω hρ)
  obtain ⟨u₀, hu₀, -⟩ := hF135 P hP hμ hsm.1.1.1
  have hu₀pos := MarkedRecordAux.smoothDir_snd_pos hJ.2.2.2.2.2.1 (Chart.int_subset_arc μ J hsm.1.1.2) hu₀
  have hu₀ne : u₀ ≠ 0 := fun h0 => by simp [h0] at hu₀pos
  have hmem : u₀ ∈ contactArc μ ξ.ρ := by
    rw [hu₀]
    exact mem_singleton u₀
  have hvu := h11 v hv u₀ hu₀
  have hv1 : 0 < v 1 := by
    rw [← MarkedRecordAux.inner_toPlane_snd]
    exact hvpos
  have hv0 : v ≠ 0 := fun h0 => by simp [h0] at hv1
  have hc₁ : 0 < inner ℝ v u₀ := by
    have h1 := hvpos
    rw [hvu, inner_smul_left, MarkedRecordAux.inner_toPlane_snd] at h1
    simp only [conj_trivial] at h1
    exact (mul_pos_iff_of_pos_right hu₀pos).1 h1
  have hρv : ξ.ρ v = inner ℝ v u₀ * μ.1 u₀ := by
    conv_lhs => rw [hvu]
    rw [map_smul, smul_eq_mul, hmem.2]
  have hmupos : 0 < μ.1 u₀ := Convex.pos_of_ne_zero μ.2 hu₀ne
  have hL : 0 < ξ.ρ v := by
    rw [hρv]
    exact mul_pos hc₁ hmupos
  -- the line and the return times
  obtain ⟨ℓ, hinj, hs, hrange⟩ := (h3 σ h).1 hξS.2
  have hs' : ∀ k : ℤ, markedLineSucc C J O D G σ ξ h (ℓ k) = ℓ (k + 1) := fun k => (hs k).symm
  have hJ' : ∀ k : ℤ, ∃ j : ℤ, ℓ j = markedW C J O D G σ ξ k := fun k => by
    have := (h5 hξS k 0).1
    rw [← hrange] at this
    exact this
  choose Jx hJx using hJ'
  have hnode := (MarkedRecordAux.markedSideTime_mem (C := C) (J := J) (O := O) σ ξ h).2
  have hadd := (h711ξ ξ.ρ hρ _ hnode).1
  have hlin := fun x : Vertex => (h744ξ ξ.ρ hρ _ hnode x).1
  have hnonneg : ∀ i j : ℤ, i ≤ j →
      0 ≤ D.b ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) (ℓ i) (ℓ j) := by
    intro i j hij
    have hk : markedRay G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) (ℓ i) (j - i).toNat = ℓ j := by
      rw [MarkedRecordAux.markedRay_eq_iterate_succ σ ξ h, PartE.iterate_line hs' i]
      congr 1
      omega
    have := ((h854ξ ξ rfl hξσ σ h (ℓ i)).2.1 (j - i).toNat)
    rw [hk] at this
    rw [← this]
    positivity
  have hret := h8 hξU
  have hbd : ∀ k : ℤ, ‖toPlane (markedW C J O D G σ ξ (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ k)) -
      toPlane (markedXMinus D ξ (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ k))‖ ≤ R₀ + 2 := fun k =>
    MarkedRecordAux.norm_markedW_sub_markedXMinus_le hq _
      (markedCrossSection_subset_markedBase P μ Ms Xb ι σ R₀ (hret.1 k)).2
  obtain ⟨hxp, hxm⟩ := hv
  obtain ⟨hZp, hZm⟩ := PartE.stepAsym_tendsto_int_of_nat
    (Z := fun k : ℤ => toPlane (markedXMinus D ξ k)) (v := v) hxp hxm
  have hwp := PartE.stepAsym_tendsto_of_bounded
    (X := fun m : ℕ => toPlane (markedXMinus D ξ (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ (m : ℤ))))
    (PartE.stepAsym_abs_tendsto_pos fun m => (hret.2.2.1 m).1)
    (hZp.comp (PartE.stepAsym_tendsto_pos fun m => (hret.2.2.1 m).1)) (fun m => hbd (m : ℤ))
  have hwm := PartE.stepAsym_tendsto_of_bounded
    (X := fun m : ℕ => toPlane (markedXMinus D ξ (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ (-(m : ℤ)))))
    (PartE.stepAsym_abs_tendsto_neg fun m => (hret.2.2.1 m).2)
    (hZm.comp (PartE.stepAsym_tendsto_neg fun m => (hret.2.2.1 m).2)) (fun m => hbd (-(m : ℤ)))
  have hbp := MarkedRecordAux.tendsto_busemann_of_linear
    (B := fun x y => D.b ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) x y) (ρ := ξ.ρ)
    (x₀ := markedW C J O D G σ ξ 0) (hlin (markedW C J O D G σ ξ 0))
    (PartE.stepAsym_abs_tendsto_pos fun m => (hret.2.2.1 m).1) hwp hv0
  have hbm := MarkedRecordAux.tendsto_busemann_of_linear
    (B := fun x y => D.b ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) x y) (ρ := ξ.ρ)
    (x₀ := markedW C J O D G σ ξ 0) (hlin (markedW C J O D G σ ξ 0))
    (PartE.stepAsym_abs_tendsto_neg fun m => (hret.2.2.1 m).2) hwm hv0
  have hK : ∀ k : ℤ, markedStepCocycle P μ C J O Ms Xb D G ι σ R₀ ξ h k =
      Jx (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ k) - Jx 0 := fun k => by
    unfold markedStepCocycle
    rw [← hJx 0, ← hJx (PartE.returnIndex (markedStep D) (markedBack D) (markedCrossSection P μ C J O Ms Xb D G ι σ R₀) ξ k)]
    exact MarkedRecordAux.stepDist_line_eq hinj (fun j => (hs j).trans rfl) _ _
  have hidx := MarkedRecordAux.tendsto_index_of_busemann (ℓ := ℓ)
    (B := fun x y => D.b ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) x y) hadd hnonneg hret.2.2.1
    (Wn := fun k => markedW C J O D G σ ξ k) hJx hv0 hL hwp hwm hbp hbm
  refine ⟨⟨inner ℝ v u₀, hc₁, fun u hu => ?_⟩, ?_, ?_⟩
  · have hueq : u = u₀ := by
      have h1 : ({u} : Set Plane) = {u₀} := by rw [← hu, ← hu₀]
      exact singleton_eq_singleton_iff.1 h1
    subst hueq
    rw [hρv] at hbp hbm
    rw [hvu] at hwp hwm
    exact ⟨hwp, hwm, hbp, hbm⟩
  · exact hidx.1.congr fun m => (hK _).symm
  · exact hidx.2.congr fun m => (hK _).symm

end AhlbergHoffman.A2.PartF
