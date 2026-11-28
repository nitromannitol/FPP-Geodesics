/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.MarkedRecord
public import AhlbergHoffman.A2.PartF.Stmt.MarkedCrossing
public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.BigeodesicLstarSigma

/-!
# Bounds for the marked record defect

Telescope the tight and reference cocycles along
the record block, then use covariance and the triangle inequality.
-/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal Classical
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedRecordAux
/-- The passage time between the ends of a chain is at most the sum along the chain. -/
theorem passageTime_chain_le (ω : Config) (p : ℕ → Vertex) (n : ℕ) :
    (passageTime ω (p 0) (p n) : ℝ) ≤
      ∑ j ∈ Finset.range n, (passageTime ω (p j) (p (j + 1)) : ℝ) := by
  induction n with
  | zero => simp [Shape.passageTime_self]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : (passageTime ω (p 0) (p (n + 1)) : ℝ) ≤
        passageTime ω (p 0) (p n) + passageTime ω (p n) (p (n + 1)) :=
      by exact_mod_cast Shape.passageTime_triangle ω (p 0) (p n) (p (n + 1))
    linarith

/-- The triangle inequality along `a → 0 → p r → p r + c` for a chain `p` from `0`. -/
theorem passageTime_triangle_chain_le (ω : Config) (a c : Vertex) (p : ℕ → Vertex) (hp0 : p 0 = 0)
    (r : ℕ) :
    (passageTime ω a (p r + c) : ℝ) ≤ (passageTime ω 0 a : ℝ) +
      ∑ j ∈ Finset.range r, (passageTime ω (p j) (p (j + 1)) : ℝ) +
        (passageTime ω (p r) (p r + c) : ℝ) := by
  have h1 : (passageTime ω a (p r + c) : ℝ) ≤ passageTime ω a 0 + passageTime ω 0 (p r + c) := by
    exact_mod_cast Shape.passageTime_triangle ω a 0 (p r + c)
  have h2 : (passageTime ω 0 (p r + c) : ℝ) ≤ passageTime ω 0 (p r) + passageTime ω (p r) (p r + c) := by
    exact_mod_cast Shape.passageTime_triangle ω 0 (p r) (p r + c)
  have h3 : (passageTime ω a 0 : ℝ) = passageTime ω 0 a := by rw [Shape.passageTime_symm]
  have h4 := passageTime_chain_le ω p r
  rw [hp0] at h4
  linarith

theorem sum_cocycle_path {B : Cocycle} (hB : Additive B) (g : Ray) (m : ℕ) :
    ∑ k ∈ Finset.range m, B (g k) (g (k + 1)) = B (g 0) (g m) := by
  induction m with
  | zero =>
    have h0 : B (g 0) (g 0) = 0 := by
      have := hB (g 0) (g 0) (g 0)
      linarith
    simp only [Finset.range_zero, Finset.sum_empty, h0]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, hB (g 0) (g m) (g (m + 1))]

theorem markedSideMeasure_absolutelyContinuous
    (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided)
    (Ms : ℝ) (Xb : Set (Config × Slope)) (D : MarkedVarData) (G : MarkedArrows)
    (M : Measure (MarkedState D)) (ι σ : Bool) :
    markedSideMeasure P μ C J O Ms Xb D G M ι σ ≪ markedMeasure P μ J O Ms Xb D M :=
  ProbabilityTheory.cond_absolutelyContinuous.trans ProbabilityTheory.cond_absolutelyContinuous

end MarkedRecordAux

theorem Route.F863 (hF862 : Stmt.F862) (hF854 : Stmt.F854) (hF809 : Stmt.F809)
    (hF711 : Stmt.F711) (hF712 : Stmt.F712) : Stmt.F863 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM ι σ hσ R₀ hR₀
  have hret := (hF862 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀
    Xb hXb hD hG hM ι σ hσ R₀ hR₀).2.2.2.2
  have hac := MarkedRecordAux.markedSideMeasure_absolutelyContinuous P μ C J O Ms Xb D G M ι σ
  have hcov := hac.ae_le (hF809 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hG hM)
  have htight := (hF854 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA
    hX hR hQ₀ Xb hXb hD hG hM).1
  have hvar := hF711 P hP hμ hQ hC hJ hO Ms Xb D hD
  have hend := hF712 P hP hμ hQ hC hJ hO Ms Xb D hD
  obtain ⟨E, -, hE, hEM⟩ := MarkedRecordAux.exists_measurable_env hM (htight.and (hvar.and hend))
  have henv := hac.ae_le (MarkedRecordAux.ae_markedMeasure_of_ae hEM)
  filter_upwards [hret, hcov, henv] with ξ hr hcξ hξE hU h
  have hsig : ξ ∈ markedSigma P μ J O Ms Xb D :=
    MarkedRecordAux.markedGood_subset_markedSigma P μ C J O Ms Xb D G
      (MarkedRecordAux.markedSplit_subset_markedGood P μ C J O Ms Xb D G ι hU.1.1.1.1)
  obtain ⟨ht, hv, he⟩ := hE ξ.ω hξE
  have hρ := hsig.2.1
  have hu := (MarkedRecordAux.markedSideTime_mem σ ξ h).2
  have hline := ht ξ rfl hsig σ h (markedW C J O D G σ ξ 0)
  have ha := (hv ξ.ρ hρ _ hu).1
  have hL : 0 ≤ D.L ξ.ω ξ.ρ := le_trans ξ.time_window.1.le ξ.time_window.2.le
  have hB : Additive (refCocycle O ι ξ.ρ ξ.ω) ∧ IsDominated ξ.ω (refCocycle O ι ξ.ρ ξ.ω) := by
    have hp := hv ξ.ρ hρ 0 ⟨le_rfl, hL⟩
    have hm := hv ξ.ρ hρ (D.L ξ.ω ξ.ρ) ⟨hL, le_rfl⟩
    have hep := he ξ.ρ hρ
    cases ι
    · simpa [refCocycle, ← hep.2, IsDominated] using And.intro hm.1 hm.2.1
    · simpa [refCocycle, ← hep.1, IsDominated] using And.intro hp.1 hp.2.1
  let r := PartE.returnTime (markedStep D) (markedRecordSet P μ C J O Ms Xb D G ι σ R₀) ξ
  let K := (markedRecordStep P μ C J O Ms Xb D G ι σ R₀ ξ h).toNat
  let g := markedLineVertex C J O D G σ ξ h
  have hg0 : g 0 = markedW C J O D G σ ξ 0 := rfl
  have hgK : g K = markedW C J O D G σ ξ (r : ℤ) := ((hr hU).2.2.2 h).2.symm
  have hterm : ∀ k, refDefect O ι ξ.ρ ξ.ω (g k) (g (k + 1))
      (markedRay_adj G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) (markedW C J O D G σ ξ 0) k) =
      D.b ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) (g k) (g (k + 1)) -
        refCocycle O ι ξ.ρ ξ.ω (g k) (g (k + 1)) := by
    intro k
    obtain ⟨hk, heq⟩ := hline.1 k
    change _ - _ = _ - _
    exact congrArg (fun a : ℝ => a - refCocycle O ι ξ.ρ ξ.ω (g k) (g (k + 1))) heq.symm
  have hsum : markedRecordDefect P μ C J O Ms Xb D G ι σ R₀ ξ h =
      (passageTime ξ.ω (markedW C J O D G σ ξ 0) (markedW C J O D G σ ξ (r : ℤ)) : ℝ) -
        refCocycle O ι ξ.ρ ξ.ω (markedW C J O D G σ ξ 0) (markedW C J O D G σ ξ (r : ℤ)) := by
    change (∑ k ∈ Finset.range K, _) = _
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_sub_distrib,
      MarkedRecordAux.sum_cocycle_path ha g K, MarkedRecordAux.sum_cocycle_path hB.1 g K,
      hg0, hgK]
    have hcal := hline.2.1 K
    change (passageTime ξ.ω (markedW C J O D G σ ξ 0) (g K) : ℝ) =
      D.b ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) (markedW C J O D G σ ξ 0) (g K) at hcal
    rw [hgK] at hcal
    rw [hcal]
  have hnn : 0 ≤ markedRecordDefect P μ C J O Ms Xb D G ι σ R₀ ξ h := by
    rw [hsum]
    exact sub_nonneg.2 ((le_abs_self _).trans (hB.2 _ _))
  refine ⟨hnn, hsum, ?_, ?_⟩
  · have hd := (abs_le.1 (hB.2 (markedW C J O D G σ ξ 0) (markedW C J O D G σ ξ (r : ℤ)))).1
    linarith only [hsum, hd]
  · have hw0 : markedW C J O D G σ ξ 0 = markedY0 C J O D G σ ξ := by
      simp only [markedW, markedZ_zero, markedIter_zero, zero_add]
    have hwr : markedW C J O D G σ ξ (r : ℤ) = markedZ D ξ (r : ℤ) +
        markedY0 C J O D G σ ((markedStep D)^[r] ξ) := by
      rw [markedW, MarkedRecordAux.markedIter_natCast]
    let p : ℕ → Vertex := fun j => markedZ D ξ (j : ℤ)
    have hp0 : p 0 = 0 := markedZ_zero ξ
    have hTj : ∀ j : ℕ, (passageTime ((markedStep D)^[j] ξ).ω 0
        (markedZ D ((markedStep D)^[j] ξ) 1) : ℝ) = passageTime ξ.ω (p j) (p (j + 1)) := by
      intro j
      rw [← MarkedRecordAux.markedIter_natCast ξ j, (hcξ (j : ℤ)).1,
        passageTime_latticeShift, ((hcξ (j : ℤ)).2.2.2 1).1]
      have h1 : (1 : ℤ) + (j : ℤ) = ((j + 1 : ℕ) : ℤ) := by omega
      simp only [p, h1, zero_add, sub_add_cancel]
    have hTr : (passageTime ((markedStep D)^[r] ξ).ω 0
        (markedY0 C J O D G σ ((markedStep D)^[r] ξ)) : ℝ) =
        passageTime ξ.ω (p r) (p r + markedY0 C J O D G σ ((markedStep D)^[r] ξ)) := by
      rw [← MarkedRecordAux.markedIter_natCast ξ r, (hcξ (r : ℤ)).1,
        passageTime_latticeShift, MarkedRecordAux.markedIter_natCast]
      simp only [p, zero_add, add_comm]
    have hsumeq := Finset.sum_congr (s₁ := Finset.range r) rfl (fun j _ => hTj j)
    change (passageTime ξ.ω _ _ : ℝ) ≤ _ + (∑ j ∈ Finset.range r, _) + _
    rw [hsumeq, hTr, hw0, hwr]
    exact MarkedRecordAux.passageTime_triangle_chain_le ξ.ω (markedY0 C J O D G σ ξ)
      (markedY0 C J O D G σ ((markedStep D)^[r] ξ)) p hp0 r

end AhlbergHoffman.A2.PartF
