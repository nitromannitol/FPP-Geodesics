/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.InductionGrefMean
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.BigeodesicLstarMeasure
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Stmt.Omega5
public import AhlbergHoffman.A2.PartF.Stmt.VarParam
public import AhlbergHoffman.A2.PartF.Route.MarkedDrift.RefDiverge
public import AhlbergHoffman.A2.PartA.Obligations.RayBasics
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.BigeodesicLstarDictionary

/-!
# Zero marked record defect and identification with the reference ray

Birkhoff for the return times and the defect
identifies the conditional mean. Nonnegativity gives zero defect; the
unbounded record segments give zero defect on each edge. Unique tight
successors of the coalescing reference family identify the whole ray.
-/
@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal Classical
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedRecordAux

/-- The edge defects against a dominated reference cocycle are nonnegative. -/
theorem refDefect_nonneg {O : OneSided} {ι : Bool} {ρ : Slope} {ω : Config}
    (hd : IsDominated ω (refCocycle O ι ρ ω)) (x y : Vertex) (h : grid.Adj x y) :
    0 ≤ refDefect O ι ρ ω x y h := by
  have ht : (passageTime ω x y : ℝ) ≤ (ω ⟨s(x, y), h⟩ : ℝ) := by
    have hh := Glue.passageTime_le ω (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
    have ht : passageTime ω x y ≤ ω ⟨s(x, y), h⟩ := by
      simpa only [Glue.walkCost_cons, Shape.walkCost_nil, add_zero] using hh
    exact_mod_cast ht
  have hB := (le_abs_self (refCocycle O ι ρ ω x y)).trans (hd x y)
  exact sub_nonneg.mpr (hB.trans ht)

/-- Additive cocycles telescope on a finite trajectory. -/
theorem sum_cocycle_trajectory {B : Vertex → Vertex → ℝ} (hB : IsCocycle B)
    (g : Ray) (m : ℕ) : ∑ k ∈ Finset.range m, B (g k) (g (k + 1)) = B (g 0) (g m) := by
  induction m with
  | zero =>
    have hh := hB (g 0) (g 0) (g 0)
    simp only [Finset.range_zero, Finset.sum_empty]
    linarith
  | succ m ih => rw [Finset.sum_range_succ, ih, hB (g 0) (g m) (g (m + 1))]

/-- Along a tight trajectory the sum of edge defects equals the endpoint defect. -/
theorem sum_refDefect {O : OneSided} {ι : Bool} {ρ : Slope} {ω : Config}
    {b : Vertex → Vertex → ℝ} {g : Ray} (hb : IsCocycle b)
    (hB : IsCocycle (refCocycle O ι ρ ω)) (hadj : ∀ k, grid.Adj (g k) (g (k + 1)))
    (hstep : ∀ k, IsTightSuccessor ω b (g k) (g (k + 1)))
    (hcal : ∀ m, (passageTime ω (g 0) (g m) : ℝ) = b (g 0) (g m)) (m : ℕ) :
    ∑ k ∈ Finset.range m, refDefect O ι ρ ω (g k) (g (k + 1)) (hadj k) =
      (passageTime ω (g 0) (g m) : ℝ) - refCocycle O ι ρ ω (g 0) (g m) := by
  have ht : ∀ k, refDefect O ι ρ ω (g k) (g (k + 1)) (hadj k) =
      b (g k) (g (k + 1)) - refCocycle O ι ρ ω (g k) (g (k + 1)) := by
    intro k
    obtain ⟨h, he⟩ := hstep k
    exact congrArg (fun a => a - refCocycle O ι ρ ω (g k) (g (k + 1))) he.symm
  rw [Finset.sum_congr rfl (fun k _ => ht k), Finset.sum_sub_distrib,
    sum_cocycle_trajectory hb, sum_cocycle_trajectory hB, hcal]

end MarkedRecordAux

theorem Route.F866 (hF865 : Stmt.F865) (hF864 : Stmt.F864)
    (hF863 : Stmt.F863) (hF862 : Stmt.F862) (hF861 : Stmt.F861)
    (hF859 : Stmt.F859) (hF856 : Stmt.F856) (hF854 : Stmt.F854)
    (hF711 : Stmt.F711) (hF219 : Stmt.F219) (hF701 : Stmt.F701) : Stmt.F866 := by
  intro P inst hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM ι σ hσ R₀ hR₀ T hT hTae
  let U := markedRecordSet P μ C J O Ms Xb D G ι σ R₀
  let νs := markedSideMeasure P μ C J O Ms Xb D G M ι σ
  let ν := markedRecordMeasure P μ C J O Ms Xb D G M ι σ R₀
  let S := PartE.inducedMap (markedStep D) U
  let f := fun ξ : MarkedState D => if h : markedSideDomain C J O D σ ξ then
    markedRecordDefect P μ C J O Ms Xb D G ι σ R₀ ξ h else 0
  let r := PartE.returnTime (markedStep D) U
  have h856 := hF856 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ
  have := h856.1
  have h861 := hF861 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ R₀ hR₀
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure h861.2.ne'
  have hac : ν ≪ νs := cond_absolutelyContinuous
  have hacM : ν ≪ markedMeasure P μ J O Ms Xb D M :=
    hac.trans (cond_absolutelyContinuous.trans cond_absolutelyContinuous)
  have h859 := hF859 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ R₀ hR₀
  have hmem : ∀ᵐ ξ ∂ν, ξ ∈ U := ae_cond_mem₀ h859.2.2.1
  have h862 := hF862 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ R₀ hR₀
  have hpres : MeasurePreserving T ν ν :=
    ⟨hT, (Measure.map_congr hTae).trans h862.1.2⟩
  have hi := OneCornerCrossingAux.ae_iterates_eq hpres.quasiMeasurePreserving hTae
  have hmemall : ∀ᵐ ξ ∂ν, ∀ i : ℕ, S^[i] ξ ∈ U := by
    filter_upwards [hi, ae_all_iff.mpr (fun i =>
      (hpres.iterate i).quasiMeasurePreserving.ae hmem)] with ξ hi hξ i
    rw [← hi i]
    exact hξ i
  have hrpos : ∀ᵐ ξ ∂ν, 1 ≤ r ξ := by
    filter_upwards [hmem, hac.ae_le h862.2.1] with ξ hξ hr
    exact (hr hξ).1.1
  have h863 := hF863 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ R₀ hR₀
  have hnn : 0 ≤ᵐ[ν] f := by
    filter_upwards [hmem, hac.ae_le h863] with ξ hξ hb
    dsimp [f]
    split_ifs with h
    · exact (hb hξ h).1
    · exact le_rfl
  have hf : Integrable f ν := (hF864 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ R₀ hR₀).1
  have h865 := hF865 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM ι σ hσ R₀ hR₀
  have hlim : ∀ᵐ ξ ∂ν, Tendsto (fun q : ℕ =>
      (∑ i ∈ Finset.range q, (r (S^[i] ξ) : ℝ))⁻¹ *
        (∑ i ∈ Finset.range q, f (S^[i] ξ))) atTop (𝓝 0) := by
    filter_upwards [hmem, hac.ae_le h865] with ξ hξ ht
    refine (ht hξ).2.2.congr fun q => ?_
    have hsum : ((PartE.returnIndex (markedStep D) (markedBack D) U ξ (q : ℤ) : ℤ) : ℝ) =
        ∑ i ∈ Finset.range q, (r (S^[i] ξ) : ℝ) := by
      change ((∑ i ∈ Finset.range q, (r (S^[i] ξ) : ℤ) : ℤ) : ℝ) = _
      push_cast
      rfl
    rw [hsum, ← (ht hξ).2.1 q]
  have hz := MarkedRecordAux.record_condExp_zero hpres hTae h862.2.2.2.1 hf hrpos hnn hlim
  have hfzero : ∀ᵐ ξ ∂ν, ∀ h : markedSideDomain C J O D σ ξ,
      markedRecordDefect P μ C J O Ms Xb D G ι σ R₀ ξ h = 0 := by
    filter_upwards [hz.2] with ξ hξ h
    simpa only [f, dite_eq_left h, Pi.zero_apply] using hξ
  refine ⟨hz.1, hfzero, ?_⟩
  have hfzeroall : ∀ᵐ ξ ∂ν, ∀ i : ℕ, f (S^[i] ξ) = 0 := by
    filter_upwards [hi, ae_all_iff.mpr (fun i =>
      (hpres.iterate i).quasiMeasurePreserving.ae hz.2)] with ξ hi hξ i
    rw [← hi i]
    exact hξ i
  have h219 := MarkedDriftAux.ae_env_of_current hM (hF219 P hP hμ hQ hC hJ hO)
  have h701 := MarkedDriftAux.ae_env_of_current hM (hF701 P hP hμ hQ hC hJ hO Ms Xb)
  have hmet := MarkedDriftAux.ae_env_of_current hM (ae_isMetricConfig P hP)
  have h711 := MarkedDriftAux.ae_env_of_current hM (hF711 P hP hμ hQ hC hJ hO Ms Xb D hD)
  have h854 := MarkedDriftAux.ae_env_of_current hM (hF854 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀
    H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM).1
  have hsig : ∀ᵐ ξ ∂ν, ξ ∈ markedSigmaSide P μ C J O Ms Xb D G ι σ := hac.ae_le h856.2.1
  have hgeom : ∀ᵐ ξ ∂ν, (∀ (h : markedSideDomain C J O D σ ξ) (k : ℕ),
      refDefect O ι ξ.ρ ξ.ω (markedLineVertex C J O D G σ ξ h k)
        (markedLineVertex C J O D G σ ξ h (k + 1))
          (markedRay_adj G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) (markedW C J O D G σ ξ 0) k) = 0) ∧
      ∀ (h : markedSideDomain C J O D σ ξ) (k : ℕ),
        markedLineVertex C J O D G σ ξ h k = refRay O ι ξ.ρ ξ.ω (markedW C J O D G σ ξ 0) k := by
    filter_upwards [hmem, hmemall, hfzeroall, hac.ae_le h865, hsig,
      hacM.ae_le h219, hacM.ae_le h701, hacM.ae_le hmet, hacM.ae_le h711,
      hacM.ae_le h854] with ξ hξ hξall hf0 ht hsig href hbus hmet hb hstep
    have hg : ξ ∈ markedGood P μ C J O Ms Xb D G := by
      cases ι <;> exact hsig.1.1
    have hρ := hg.1.1.2.1
    have hSigma := hg.1.1
    have hRef : IsCocycle (refCocycle O ι ξ.ρ ξ.ω) ∧
        IsDominated ξ.ω (refCocycle O ι ξ.ρ ξ.ω) ∧
        (∀ x, refRay O ι ξ.ρ ξ.ω x ∈ rays ξ.ω x) := by
      cases ι
      · exact ⟨(href ξ.ρ ⟨hρ.1.1, hρ.1.2.1⟩ (O.Gm ξ.ρ ξ.ω, O.Bm ξ.ρ ξ.ω) (by simp)).1,
          (href ξ.ρ ⟨hρ.1.1, hρ.1.2.1⟩ (O.Gm ξ.ρ ξ.ω, O.Bm ξ.ρ ξ.ω) (by simp)).2.1,
          (href ξ.ρ ⟨hρ.1.1, hρ.1.2.1⟩ (O.Gm ξ.ρ ξ.ω, O.Bm ξ.ρ ξ.ω) (by simp)).2.2.1⟩
      · exact ⟨(href ξ.ρ ⟨hρ.1.1, hρ.1.2.1⟩ (O.Gp ξ.ρ ξ.ω, O.Bp ξ.ρ ξ.ω) (by simp)).1,
          (href ξ.ρ ⟨hρ.1.1, hρ.1.2.1⟩ (O.Gp ξ.ρ ξ.ω, O.Bp ξ.ρ ξ.ω) (by simp)).2.1,
          (href ξ.ρ ⟨hρ.1.1, hρ.1.2.1⟩ (O.Gp ξ.ρ ξ.ω, O.Bp ξ.ρ ξ.ω) (by simp)).2.2.1⟩
    have hB : IsBusemann ξ.ω (refRay O ι ξ.ρ ξ.ω 0) (refCocycle O ι ξ.ρ ξ.ω) := by
      cases ι
      · exact (hbus ξ.ρ hρ).2.2 0 |>.2.2.2
      · exact (hbus ξ.ρ hρ).2.2 0 |>.2.2.1
    have hcoal : GloballyCoalescent (refRay O ι ξ.ρ ξ.ω) := by
      cases ι
      · exact hρ.2.2.2.2
      · exact hρ.2.2.2.1
    obtain ⟨-, hcompat, hfirst⟩ := PartA.coalescing_family_busemann hmet hRef.2.2 hcoal hB
    have hedges : ∀ (h : markedSideDomain C J O D σ ξ) (k : ℕ),
        refDefect O ι ξ.ρ ξ.ω (markedLineVertex C J O D G σ ξ h k)
          (markedLineVertex C J O D G σ ξ h (k + 1))
          (markedRay_adj G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) (markedW C J O D G σ ξ 0) k) = 0 := by
      intro h k
      let q := k + 1
      let K := ∑ i ∈ Finset.range q,
        if hi : markedSideDomain C J O D σ (S^[i] ξ) then
          markedRecordStep P μ C J O Ms Xb D G ι σ R₀ (S^[i] ξ) hi else 0
      have hK : (q : ℤ) ≤ K := ((ht hξ).1 q).1
      have hq : markedSideDomain C J O D σ (S^[q] ξ) := (hξall q).2.choose
      have hniter : markedIter D (PartE.returnIndex (markedStep D) (markedBack D) U ξ (q : ℤ)) ξ = S^[q] ξ := by
        have hn : PartE.returnIndex (markedStep D) (markedBack D) U ξ (q : ℤ) =
            ((∑ i ∈ Finset.range q, r (S^[i] ξ) : ℕ) : ℤ) := by
          simp only [PartE.returnIndex, Nat.cast_sum]
          rfl
        rw [hn, MarkedRecordAux.markedIter_natCast, ← MarkedRecordAux.iterate_inducedMap_eq_sum]
      have hend : markedLineVertex C J O D G σ ξ h K.toNat =
          markedW C J O D G σ ξ (PartE.returnIndex (markedStep D) (markedBack D) U ξ (q : ℤ)) := by
        have hh := ((ht hξ).1 q).2 h hq 0
        simp only [Nat.add_zero, markedLineVertex, markedRay_zero, markedW,
          markedZ_zero, markedIter_zero, zero_add] at hh
        simp only [markedW, hniter]
        simpa only [markedLineVertex, markedW, markedZ_zero, markedIter_zero,
          zero_add, add_comm] using hh.symm
      have hsumzero : (passageTime ξ.ω (markedW C J O D G σ ξ 0)
          (markedLineVertex C J O D G σ ξ h K.toNat) : ℝ) -
          refCocycle O ι ξ.ρ ξ.ω (markedW C J O D G σ ξ 0)
            (markedLineVertex C J O D G σ ξ h K.toNat) = 0 := by
        rw [hend, ← (ht hξ).2.1 q]
        exact Finset.sum_eq_zero fun i _ => hf0 i
      have hside := hstep ξ rfl hSigma σ h (markedW C J O D G σ ξ 0)
      have hb' := (hb ξ.ρ hρ _ (MarkedRecordAux.markedSideTime_mem σ ξ h).2).1
      have hsum := MarkedRecordAux.sum_refDefect hb' hRef.1
        (markedRay_adj G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) (markedW C J O D G σ ξ 0))
        hside.1 (by simpa only [markedRay_zero] using hside.2.1) K.toNat
      rw [markedRay_zero] at hsum
      have hsum0 := hsum.trans hsumzero
      apply (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        MarkedRecordAux.refDefect_nonneg hRef.2.1 _ _
          (markedRay_adj G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h) (markedW C J O D G σ ξ 0) i))).mp hsum0 k
      exact Finset.mem_range.mpr (by dsimp [q] at hK; omega)
    refine ⟨hedges, ?_⟩
    intro h k
    have key : ∀ n j : ℕ, refRay O ι ξ.ρ ξ.ω (markedLineVertex C J O D G σ ξ h j) n =
        markedLineVertex C J O D G σ ξ h (j + n) := by
      intro n
      induction n with
      | zero => intro j; exact (hRef.2.2 _).1
      | succ n ih =>
        intro j
        have hy : markedLineVertex C J O D G σ ξ h (j + 1) =
            refRay O ι ξ.ρ ξ.ω (markedLineVertex C J O D G σ ξ h j) 1 := by
          apply (hfirst _ _).mp
          refine ⟨markedRay_adj G ξ.ω ξ.ρ (markedSideTime C J O D σ ξ h)
            (markedW C J O D G σ ξ 0) j, ?_⟩
          have hh := hedges h j
          dsimp [refDefect] at hh
          linarith only [hh]
        have hh := hcompat (markedLineVertex C J O D G σ ξ h j) 1 n
        rw [← hy, ih (j + 1)] at hh
        simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hh.symm
    have hh := key k 0
    simpa only [Nat.zero_add, markedLineVertex, markedRay_zero] using hh.symm
  exact ⟨hgeom.mono fun _ h => h.1, hgeom.mono fun _ h => h.2⟩

end AhlbergHoffman.A2.PartF
