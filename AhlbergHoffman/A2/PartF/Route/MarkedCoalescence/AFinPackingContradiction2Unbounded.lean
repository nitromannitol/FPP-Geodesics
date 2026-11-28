/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCoalescence.AFinPackingContradiction2Classes

/-!
# Two-sided unboundedness of marked classes

A finite class has a least element; translating this
element to zero gives the null event of the exclusion of finite classes. Half-bounded classes are excluded separately.
-/
@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner
namespace MarkedCoalescenceAux

/-- Almost-sure properties persist under every iterate of two measure-preserving maps. -/
theorem ae_markedIter_of_ae {D : MarkedVarData} {ν : Measure (MarkedState D)}
    (hf : AEMeasurable (markedStep D) ν) (hg : AEMeasurable (markedBack D) ν)
    (hfm : Measure.map (markedStep D) ν = ν) (hgm : Measure.map (markedBack D) ν = ν)
    {p : MarkedState D → Prop} (hp : ∀ᵐ ξ ∂ν, p ξ) :
    ∀ᵐ ξ ∂ν, ∀ z : ℤ, p (markedIter D z ξ) := by
  have hi : ∀ (f : MarkedState D → MarkedState D), AEMeasurable f ν → Measure.map f ν = ν →
      ∀ n : ℕ, ∀ᵐ ξ ∂ν, p (f^[n] ξ) := by
    intro f hfm hmap n
    induction n with
    | zero => exact hp
    | succ n ih =>
      have hh : ∀ᵐ ξ ∂Measure.map f ν, p (f^[n] ξ) := hmap.symm ▸ ih
      simpa only [Function.iterate_succ_apply] using ae_of_ae_map hfm hh
  refine ae_all_iff.2 fun z => ?_
  unfold markedIter
  split
  · exact hi _ hf hfm _
  · exact hi _ hg hgm _

/-- Translation of all vertices preserves coalescence. -/
theorem marked_coalesce_sub {g h : Ray} (c : Vertex) :
    Coalesce (fun j => g j - c) (fun j => h j - c) ↔ Coalesce g h := by
  unfold Coalesce
  simp only [sub_left_inj]

end MarkedCoalescenceAux
open MarkedCoalescenceAux

theorem Route.F821 (hF817 : Stmt.F817) (hF820 : Stmt.F820)
    (hF809 : Stmt.F809) (hF814 : Stmt.F814)
    (hF802 : Stmt.F802) (hF801 : Stmt.F801) (hF806 : Stmt.F806) : Stmt.F821 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD G hG M hM
  have hbound := (hF802 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM).1
  have hac₀ : Measure.map (fun ξ : MarkedState D => ξ.ω) (markedMeasure P μ J O Ms Xb D M) ≪ P :=
    (Measure.absolutelyContinuous_of_le hbound).trans (withDensity_absolutelyContinuous _ _)
  have hac : Measure.map (fun ξ : MarkedState D => ξ.ω) (markedPlusMeasure P μ J O Ms Xb D M) ≪ P :=
    ((cond_absolutelyContinuous (μ := markedMeasure P μ J O Ms Xb D M)
      (s := markedSigmaPlus P μ J O Ms Xb D)).map (MarkedCrossingAux.measurable_marked_env D)).trans hac₀
  have hsigma := (hF801 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM).1
  have hs : ∀ᵐ ξ ∂markedPlusMeasure P μ J O Ms Xb D M, ξ ∈ markedSigma P μ J O Ms Xb D :=
    cond_absolutelyContinuous.ae_le (ae_restrict_mem₀ hsigma)
  have hd := ae_marked_environment hac
    (hF806 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD)
  have hdom : ∀ᵐ ξ ∂markedPlusMeasure P μ J O Ms Xb D M, ∀ σ : Bool, markedSideDomain C J O D σ ξ := by
    filter_upwards [hs, hd] with ξ hsξ hdξ σ
    cases σ
    · exact (hdξ ξ rfl hsξ.2.1).2
    · exact (hdξ ξ rfl hsξ.2.1).1
  obtain ⟨hf, hg, hfm, hgm⟩ := hF814 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hnull : ∀ᵐ ξ ∂markedPlusMeasure P μ J O Ms Xb D M, ∀ σ : Bool,
      ¬ (({n : ℤ | ∃ h : markedSideDomain C J O D σ ξ,
          Coalesce (markedSideRay C J O D G σ ξ 0 h) (markedSideRay C J O D G σ ξ n h)}).Finite ∧
        IsLeast {n : ℤ | ∃ h : markedSideDomain C J O D σ ξ,
          Coalesce (markedSideRay C J O D G σ ξ 0 h) (markedSideRay C J O D G σ ξ n h)} 0) :=
    ae_all_iff.2 fun σ => measure_eq_zero_iff_ae_notMem.1
      (hF820 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM σ)
  have hcov : ∀ᵐ ξ ∂markedPlusMeasure P μ J O Ms Xb D M, ∀ j : ℤ,
      (markedIter D j ξ).ω = latticeShift (markedZ D ξ j) ξ.ω ∧ (markedIter D j ξ).ρ = ξ.ρ ∧
      (markedIter D j ξ).q = 0 ∧
      ∀ n : ℤ, markedZ D (markedIter D j ξ) n = markedZ D ξ (n + j) - markedZ D ξ j ∧
        markedXMinus D (markedIter D j ξ) n = markedXMinus D ξ (n + j) - markedZ D ξ j ∧
        markedXPlus D (markedIter D j ξ) n = markedXPlus D ξ (n + j) - markedZ D ξ j ∧
        ∀ (σ : Bool) (h : markedSideDomain C J O D σ ξ)
          (h' : markedSideDomain C J O D σ (markedIter D j ξ)) (k : ℕ),
          markedSideRay C J O D G σ (markedIter D j ξ) n h' k =
            markedSideRay C J O D G σ ξ (n + j) h k - markedZ D ξ j :=
    cond_absolutelyContinuous.ae_le
      (hF809 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM)
  filter_upwards [hdom, ae_markedIter_of_ae hf hg hfm hgm hdom,
    ae_markedIter_of_ae hf hg hfm hgm hnull, hcov,
    hF817 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM]
    with ξ hdξ hdτ hnτ hcξ hhξ
  intro σ m N
  let r : ℤ → ℤ → Prop := fun m n => ∃ h : markedSideDomain C J O D σ ξ,
    Coalesce (markedSideRay C J O D G σ ξ m h) (markedSideRay C J O D G σ ξ n h)
  have hr : Equivalence r := by
    refine ⟨fun m => ⟨hdξ σ, PartE.coalesce_equivalence.refl _⟩, ?_, ?_⟩
    · rintro a b ⟨h, he⟩; exact ⟨h, PartE.coalesce_equivalence.symm he⟩
    · rintro a b c ⟨h, he⟩ ⟨h', he'⟩; exact ⟨h, PartE.coalesce_equivalence.trans he he'⟩
  have hinf : {n : ℤ | r m n}.Infinite := by
    intro hfin
    obtain ⟨j, hj, hjmin⟩ := Set.exists_min_image {n : ℤ | r m n} id hfin ⟨m, hr.refl m⟩
    let τ := markedIter D j ξ
    let s : Set ℤ := {n | ∃ h : markedSideDomain C J O D σ τ,
      Coalesce (markedSideRay C J O D G σ τ 0 h) (markedSideRay C J O D G σ τ n h)}
    have hequiv : ∀ n, n ∈ s ↔ r j (n + j) := by
      intro n
      have he : ∀ a, markedSideRay C J O D G σ τ a (hdτ j σ) =
          fun k => markedSideRay C J O D G σ ξ (a + j) (hdξ σ) k - markedZ D ξ j :=
        fun a => funext fun k => (hcξ j).2.2.2 a |>.2.2.2 σ (hdξ σ) (hdτ j σ) k
      change (∃ h, Coalesce (markedSideRay C J O D G σ τ 0 h) (markedSideRay C J O D G σ τ n h)) ↔ _
      constructor
      · rintro ⟨h, hco⟩
        rw [he 0, he n] at hco
        exact ⟨hdξ σ, by simpa only [zero_add] using (marked_coalesce_sub _).1 hco⟩
      · rintro ⟨h, hco⟩
        refine ⟨hdτ j σ, ?_⟩
        rw [he 0, he n]
        exact (marked_coalesce_sub _).2 (by simpa only [zero_add] using hco)
    apply hnτ j σ
    refine ⟨?_, ?_, ?_⟩
    · exact (hfin.preimage (fun a _ b _ he => add_right_cancel he)).subset
        (fun n hn => hr.trans hj ((hequiv n).1 hn))
    · exact (hequiv 0).2 (by simpa using hr.refl j)
    · intro n hn
      have hmin := hjmin (n + j) (hr.trans hj ((hequiv n).1 hn))
      change j ≤ n + j at hmin
      omega
  obtain ⟨hb, ha⟩ := hhξ σ m hinf
  obtain ⟨n, hn, hN⟩ := not_bddAbove_iff.1 ha N
  obtain ⟨n', hn', hN'⟩ := not_bddBelow_iff.1 hb N
  exact ⟨⟨n, hN, hn⟩, n', hN', hn'⟩

end AhlbergHoffman.A2.PartF
