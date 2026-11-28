/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedCoalescence.VelocityParallelUClasses
public import AhlbergHoffman.A2.PartE.Route.ClassCoalesce

/-!
# Many finite classes

If the class of `0` for `∼_σ` is finite with least element `0` on a set of
positive `P_+`-measure, the visit-density theorem of `PartE` (`PartE.classCoalesce_exists_many`) applied to a
measure-preserving measurable modification of `S` and a measurable, everywhere-equivalence modification of the
relation `∼_σ` (the data of `VelocityParallelUClasses`) gives `δ` and an event of positive measure on which
`δ N` indices `j < N` lie in pairwise different classes. Their roots grow at most linearly because the crossing
sequence has a velocity (and `x̃_n^+ - x̃_n^-` is a lattice step).
-/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

namespace MarkedCoalescenceAux

/-- The root `x̃_n^σ` of the ray `g_n^σ`. -/
noncomputable def markedRoot (D : MarkedVarData) (σ : Bool) (ξ : MarkedState D) (n : ℤ) : Vertex :=
  if σ then markedXPlus D ξ n else markedXMinus D ξ n

theorem markedSideRay_zero (C : Canon) (J : Chart) (O : OneSided) (D : MarkedVarData) (G : MarkedArrows)
    (σ : Bool) (ξ : MarkedState D) (n : ℤ) (h : markedSideDomain C J O D σ ξ) :
    markedSideRay C J O D G σ ξ n h 0 = markedRoot D σ ξ n := by
  cases σ <;> rfl

/-- A sequence of vertices with a velocity grows at most linearly. -/
theorem root_bound_of_tendsto {x : ℕ → Vertex} {v : Plane}
    (hx : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹) • toPlane (x n)) atTop (𝓝 v)) :
    ∃ C K : ℕ, ∀ n : ℕ, (max |(x n).1| |(x n).2|).toNat ≤ K + C * n := by
  obtain ⟨C, hC⟩ : ∃ C : ℕ, ‖v‖ + 1 ≤ C := ⟨⌈‖v‖ + 1⌉₊, Nat.le_ceil _⟩
  have h2 : ∀ᶠ n : ℕ in atTop, ‖(n : ℝ)⁻¹ • toPlane (x n)‖ < ‖v‖ + 1 :=
    hx.norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h2.and (eventually_ge_atTop 1))
  have hxm : ∀ n ≥ n₀, |((x n).1 : ℝ)| ≤ C * n ∧ |((x n).2 : ℝ)| ≤ C * n := by
    intro n hn
    obtain ⟨hlt, hn1⟩ := hn₀ n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hnpos), inv_mul_lt_iff₀ hnpos] at hlt
    have h3 : ‖toPlane (x n)‖ ≤ C * n := by nlinarith
    exact ⟨(AhlbergHoffman.Shape.abs_fst_le_norm_toPlane _).trans h3,
      (AhlbergHoffman.Shape.abs_snd_le_norm_toPlane _).trans h3⟩
  have hmax : ∀ n ≥ n₀, max |(x n).1| |(x n).2| ≤ ((C * n : ℕ) : ℤ) := by
    intro n hn
    obtain ⟨h1, h2⟩ := hxm n hn
    have h1' : |(x n).1| ≤ (C * n : ℤ) := by exact_mod_cast h1
    have h2' : |(x n).2| ≤ (C * n : ℤ) := by exact_mod_cast h2
    push_cast
    exact max_le h1' h2'
  refine ⟨C, (Finset.range n₀).sup (fun n => (max |(x n).1| |(x n).2|).toNat), fun n => ?_⟩
  by_cases hn : n₀ ≤ n
  · have := Int.toNat_le.2 (hmax n hn)
    omega
  · have := Finset.le_sup (f := fun n : ℕ => (max |(x n).1| |(x n).2|).toNat) (Finset.mem_range.2 (not_le.1 hn))
    omega

/-- The root of the `σ`-ray of a crossed edge grows at most linearly if the crossing sequence has a velocity. -/
theorem markedRoot_bound {D : MarkedVarData} {ξ : MarkedState D} {v : Plane} (hv : HasMarkedVelocity D ξ v)
    (σ : Bool) :
    ∃ C K : ℕ, ∀ n : ℕ, (max |(markedRoot D σ ξ n).1| |(markedRoot D σ ξ n).2|).toNat ≤ K + C * n := by
  obtain ⟨C, K, hCK⟩ := root_bound_of_tendsto hv.1
  cases σ
  · exact ⟨C, K, hCK⟩
  · refine ⟨C, K + 1, fun n => ?_⟩
    obtain ⟨hc1, hc2⟩ := PartE.classCoalesce_corner_succ_sub (markedAt D ξ n).q (markedAt D ξ n).i
    have h0 := hCK n
    have e : markedRoot D true ξ n = markedXPlus D ξ n := rfl
    have e' : (markedXMinus D ξ n) = markedXMinus D ξ (n : ℤ) := rfl
    have hx1 : |(markedXPlus D ξ n).1| ≤ |(markedXMinus D ξ n).1| + 1 := by
      have := abs_sub_abs_le_abs_sub (markedXPlus D ξ n).1 (markedXMinus D ξ n).1
      unfold markedXPlus markedXMinus at *
      linarith
    have hx2 : |(markedXPlus D ξ n).2| ≤ |(markedXMinus D ξ n).2| + 1 := by
      have := abs_sub_abs_le_abs_sub (markedXPlus D ξ n).2 (markedXMinus D ξ n).2
      unfold markedXPlus markedXMinus at *
      linarith
    rw [e]
    have : max |(markedXPlus D ξ n).1| |(markedXPlus D ξ n).2| ≤
        max |(markedXMinus D ξ n).1| |(markedXMinus D ξ n).2| + 1 :=
      max_le (by linarith [le_max_left |(markedXMinus D ξ n).1| |(markedXMinus D ξ n).2|])
        (by linarith [le_max_right |(markedXMinus D ξ n).1| |(markedXMinus D ξ n).2|])
    have h3 := Int.toNat_le_toNat this
    have h4 : (max |(markedXMinus D ξ n).1| |(markedXMinus D ξ n).2| + 1).toNat ≤
        (max |(markedXMinus D ξ n).1| |(markedXMinus D ξ n).2|).toNat + 1 := by omega
    omega

end MarkedCoalescenceAux

theorem Route.F818 (hF815 : Stmt.F815) (hF809 : Stmt.F809) (hF814 : Stmt.F814) (hF801 : Stmt.F801)
    (hF802 : Stmt.F802) (hF806 : Stmt.F806) (hF810 : Stmt.F810) : Stmt.F818 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xb hXb D hD
    G hG M hM σ hpos
  obtain ⟨hae, hmap, hr, hcov, hmeas⟩ := MarkedCoalescenceAux.markedClass_inputs hF815 hF809 hF814 hF801
    hF802 hF806 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hG hM
  have hdom := MarkedCoalescenceAux.ae_markedPlus_domain hF801 hF802 hF806 P hP hμ hQ hC hJ hO hc A₀ Ms
    hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hzp := MarkedCoalescenceAux.markedPlus_isZeroOrProbability P μ J O Ms Xb D M
  have hprob : IsProbabilityMeasure (markedPlusMeasure P μ J O Ms Xb D M) := by
    rcases eq_zero_or_isProbabilityMeasure (markedPlusMeasure P μ J O Ms Xb D M) with h | h
    · rw [h] at hpos
      exact absurd hpos (lt_irrefl _)
    · exact h
  -- the modified relation and maps
  obtain ⟨r', τ, hr', hmeas', hrae, hτ, hcov'⟩ := MarkedCoalescenceAux.exists_measurable_modification
    (markedIter D) hae hmap (MarkedCoalescenceAux.markedClassRel C J O D G σ) (hr σ) (hcov σ) (hmeas σ)
  -- the roots
  have h801 := (hF801 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM).2
  have hroot : ∀ n : ℤ, AEMeasurable (fun ξ => MarkedCoalescenceAux.markedRoot D σ ξ n)
      (markedPlusMeasure P μ J O Ms Xb D M) := by
    intro n
    cases σ
    · exact (h801 n).2.1.mono_ac cond_absolutelyContinuous
    · exact (h801 n).2.2.mono_ac cond_absolutelyContinuous
  let x' : ℕ → MarkedState D → Vertex := fun n => (hroot n).mk _
  have hx'm : ∀ n, Measurable (x' n) := fun n => (hroot n).measurable_mk
  have hx'ae : ∀ᵐ ξ ∂(markedPlusMeasure P μ J O Ms Xb D M), ∀ n : ℕ,
      x' n ξ = MarkedCoalescenceAux.markedRoot D σ ξ n :=
    ae_all_iff.2 fun n => (hroot n).ae_eq_mk.mono fun ξ h => h.symm
  let ρ' : MarkedState D → ℕ → ℕ := fun ξ n => (max |(x' n ξ).1| |(x' n ξ).2|).toNat
  have hρ : ∀ C : ℕ, MeasurableSet {ξ | ∃ K : ℕ, ∀ n : ℕ, ρ' ξ n ≤ K + C * n} := by
    intro C
    have hset : {ξ : MarkedState D | ∃ K : ℕ, ∀ n : ℕ, ρ' ξ n ≤ K + C * n} =
        ⋃ K : ℕ, ⋂ n : ℕ, (x' n) ⁻¹' {x : Vertex | (max |x.1| |x.2|).toNat ≤ K + C * n} := by
      ext ξ
      simp [ρ']
    rw [hset]
    exact MeasurableSet.iUnion fun K => MeasurableSet.iInter fun n => hx'm n MeasurableSet.of_discrete
  -- velocity
  obtain ⟨V, -, -, hV, -, -⟩ := hF810 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xb hXb hD hM
  have hρae : ∀ᵐ ξ ∂(markedPlusMeasure P μ J O Ms Xb D M), ∃ C K : ℕ, ∀ n : ℕ, ρ' ξ n ≤ K + C * n := by
    filter_upwards [cond_absolutelyContinuous.ae_le hV, hx'ae] with ξ h1 h2
    obtain ⟨C, K, hCK⟩ := MarkedCoalescenceAux.markedRoot_bound h1 σ
    refine ⟨C, K, fun n => ?_⟩
    simp only [ρ', h2 n]
    exact hCK n
  -- the event A_fin
  have hA' : MeasurableSet (PartE.classCoalesceFin r') := PartE.classCoalesceFin_measurableSet hr' hmeas'
  have hpos' : 0 < markedPlusMeasure P μ J O Ms Xb D M (PartE.classCoalesceFin r') := by
    have hset : PartE.classCoalesceFin r' =ᵐ[markedPlusMeasure P μ J O Ms Xb D M]
        {ξ : MarkedState D | ({n : ℤ | ∃ h : markedSideDomain C J O D σ ξ,
            Coalesce (markedSideRay C J O D G σ ξ 0 h) (markedSideRay C J O D G σ ξ n h)}).Finite ∧
          IsLeast {n : ℤ | ∃ h : markedSideDomain C J O D σ ξ,
            Coalesce (markedSideRay C J O D G σ ξ 0 h) (markedSideRay C J O D G σ ξ n h)} 0} := by
      filter_upwards [hrae] with ξ h
      have e : {n : ℤ | r' ξ 0 n} = {n : ℤ | MarkedCoalescenceAux.markedClassRel C J O D G σ ξ 0 n} := by
        rw [h]
      exact propext (by simp only [PartE.classCoalesceFin, Set.mem_ofPred_eq, e]; rfl)
    rw [measure_congr hset]
    exact hpos
  -- one step
  have hS : MeasurePreserving (τ 1) (markedPlusMeasure P μ J O Ms Xb D M)
      (markedPlusMeasure P μ J O Ms Xb D M) := hτ 1
  have hcovS : ∀ᵐ ξ ∂(markedPlusMeasure P μ J O Ms Xb D M), ∀ (j : ℕ) (m n : ℤ),
      r' ((τ 1)^[j] ξ) m n ↔ r' ξ (m + j) (n + j) :=
    ae_all_iff.2 fun j => MarkedCoalescenceAux.ae_cov_iterate hS (fun x y => hcov' 1 x y) j
  obtain ⟨δ, hδ, C₁, E, hE, hEpos, hEprop⟩ := PartE.classCoalesce_exists_many hS hr' hcovS hA' hpos' hρ hρae
  -- remove a null set
  obtain ⟨N, hNm, hN0, hNgood⟩ := MarkedCoalescenceAux.exists_measurable_null_of_ae
    (ν := markedPlusMeasure P μ J O Ms Xb D M)
    (p := fun ξ => r' ξ = MarkedCoalescenceAux.markedClassRel C J O D G σ ξ ∧
      (∀ n : ℕ, x' n ξ = MarkedCoalescenceAux.markedRoot D σ ξ n) ∧ markedSideDomain C J O D σ ξ)
    (by filter_upwards [hrae, hx'ae, hdom] with ξ h1 h2 h3 using ⟨h1, h2, h3 σ⟩)
  refine ⟨δ, hδ, C₁, E ∩ Nᶜ, hE.inter hNm.compl, ?_, fun ξ hξ => ?_⟩
  · by_contra hcon
    have h0 : markedPlusMeasure P μ J O Ms Xb D M (E ∩ Nᶜ) = 0 := le_antisymm (not_lt.1 hcon) bot_le
    have : markedPlusMeasure P μ J O Ms Xb D M E = 0 := by
      refine measure_mono_null (t := (E ∩ Nᶜ) ∪ N) (fun ξ hξE => ?_) (measure_union_null h0 hN0)
      by_cases hN : ξ ∈ N
      · exact Or.inr hN
      · exact Or.inl ⟨hξE, hN⟩
    exact hEpos.ne' this
  · obtain ⟨hξE, hξN⟩ := hξ
    obtain ⟨hrξ, hxξ, hdξ⟩ := hNgood ξ hξN
    filter_upwards [hEprop ξ hξE] with M' hM'
    obtain ⟨J', hJcard, hJroot, hJdisj⟩ := hM'
    refine ⟨J'.map ⟨Nat.cast, Nat.cast_injective⟩, ?_, ?_, ?_⟩
    · rw [Finset.card_map]
      exact hJcard
    · intro j hj
      obtain ⟨j', hj', rfl⟩ := Finset.mem_map.1 hj
      obtain ⟨h1, h2⟩ := hJroot j' hj'
      refine ⟨Nat.cast_nonneg _, (by exact_mod_cast h1 : (j' : ℤ) < (M' : ℤ)), hdξ, ?_⟩
      rw [MarkedCoalescenceAux.markedSideRay_zero]
      have h3 : (max |(x' j' ξ).1| |(x' j' ξ).2|).toNat ≤ C₁ * M' := h2
      rw [hxξ j'] at h3
      exact Int.toNat_le.1 h3
    · intro j hj j' hj' hne h
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hj
      obtain ⟨k', hk', rfl⟩ := Finset.mem_map.1 hj'
      have h1 := hJdisj k hk k' hk' (fun h => hne (by simp [h]))
      rw [hrξ] at h1
      exact fun hc => h1 ⟨h, hc⟩

end AhlbergHoffman.A2.PartF
