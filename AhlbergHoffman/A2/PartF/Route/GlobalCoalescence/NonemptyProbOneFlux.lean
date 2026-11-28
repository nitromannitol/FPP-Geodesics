/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.GlobalCoalescence.NonemptyProbOne
public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux
public import AhlbergHoffman.A2.PartF.Route.JumpDiverge.BinAndPrefixCocycle
public import AhlbergHoffman.A2.PartF.Route.JumpDiverge.TInt2Recurrence

/-!
# Positivity of the Palm jump integral

If the positive-part integral vanished, each forward
Palm increment would be nonpositive. Additivity along the original sites
would contradict divergence along their recurrent interior subset.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace GlobalCoalescenceAux

/-- Palm support and equality of environment families identify their saturations. -/
theorem ae_palm_saturation_eq {P : Measure Config} {ν : Measure (Config × Slope)}
    (hac : Measure.map Prod.fst ν ≪ P) {U : Set (Config × Slope)}
    (hs : ∀ᵐ z ∂ν, z ∈ U) {F G : Config → Set Slope}
    (he : ∀ᵐ ω ∂P, F ω = G ω) :
    {z : Config × Slope | z ∈ U ∧ z.2 ∈ G z.1} =ᵐ[ν]
      {z : Config × Slope | z.2 ∈ F z.1} := by
  have heν : ∀ᵐ z ∂ν, F z.1 = G z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le he)
  filter_upwards [hs, heν] with z hz heq
  simp only [hz, true_and, heq]

/-- An a.e. measure preserving map carries every forward iterate into a full event. -/
theorem ae_all_iterates_of_map_eq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {T : α → α} (hT : AEMeasurable T ν) (hmap : Measure.map T ν = ν)
    {p : α → Prop} (hp : ∀ᵐ z ∂ν, p z) : ∀ᵐ z ∂ν, ∀ n : ℕ, p (T^[n] z) := by
  have hm : MeasurePreserving (hT.mk T) ν ν :=
    ⟨hT.measurable_mk, (Measure.map_congr hT.ae_eq_mk).symm.trans hmap⟩
  filter_upwards [JumpDivergeAux.ae_iterate_eq_mk hT hmap,
    ae_all_iff.2 (fun n => (hm.iterate n).quasiMeasurePreserving.ae hp)] with z he hz n
  rw [he n]
  exact hz n

end GlobalCoalescenceAux

/-- The forward interior jumps force a positive Palm integral. -/
theorem Route.F658 (hF655 : Stmt.F655) (hF656 : Stmt.F656)
    (hF544 : Stmt.F544) (hF546 : Stmt.F546) (hF557 : Stmt.F557)
    (hF513 : Stmt.F513) (hF219 : Stmt.F219)
    (hF542 : Stmt.F542) (hF506 : Stmt.F506) (hF508 : Stmt.F508)
    (hF509 : Stmt.F509) (hF502 : Stmt.F502) (hF512 : Stmt.F512) : Stmt.F658 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀
    H₀ hH₀ hA X hX R hR Q₀ hQ₀ Xint hXint Y hY hpos
  classical
  obtain ⟨Xb, E, _, _, _, hE, hEP, _, hfamily, heq⟩ :=
    hF656 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xint hXint hY
  let F : Config → Set Slope := fun ω => {ρ | ω ∈ E ∧ ρ ∈ jumpSetIntPlus P μ J O Ms Xb ω}
  have hFeq := GlobalCoalescenceAux.ae_restricted_jump_family_eq hE hEP heq
  have h506 := hF506 P hP hμ hQ hC hJ hc H₀ hH₀ hA hQ₀
  have hac := h506.2.2.2.2.2.2
  have transfer : ∀ {p : Config → Prop}, (∀ᵐ ω ∂P, p ω) → ∀ᵐ z ∂Q₀, p z.1 :=
    fun h => ae_of_ae_map measurable_fst.aemeasurable (hac.ae_le h)
  have hs : ∀ᵐ z ∂Q₀, z ∈ palmSpace μ C J t₀ (H₀ : ℝ) := ae_iff.2 h506.2.1
  let S : Set (Config × Slope) := {z | z ∈ palmSpace μ C J t₀ (H₀ : ℝ) ∧
    z.2 ∈ jumpSetIntPlus P μ J O Ms Xint z.1}
  let Sf : Set (Config × Slope) := {z | z ∈ palmSpace μ C J t₀ (H₀ : ℝ) ∧ z.2 ∈ F z.1}
  let φ : Config × Slope → ℝ := fun z =>
    O.Bp z.2 z.1 0 (X z.1 z.2 1) - O.Bm z.2 z.1 0 (X z.1 z.2 1)
  have hSSf : S =ᵐ[Q₀] Sf := by
    filter_upwards [transfer hFeq] with z hz
    change F z.1 = jumpSetIntPlus P μ J O Ms Xint z.1 at hz
    change (_ ∧ _) = (_ ∧ _)
    rw [hz]
  have hi : IntegrableOn φ S Q₀ := by
    rw [IntegrableOn, Measure.restrict_congr_set hSSf]
    exact (hF542 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ hfamily).1
  change 0 < ∫⁻ z in S, ENNReal.ofReal (φ z) ∂Q₀
  by_contra hn
  have hzint : ∫⁻ z in S, ENNReal.ofReal (φ z) ∂Q₀ = 0 := le_antisymm (not_lt.mp hn) zero_le
  have hzφ : ∀ᵐ z ∂Q₀, z ∈ S → φ z ≤ 0 := by
    have hz := (lintegral_eq_zero_iff'
      (ENNReal.measurable_ofReal.comp_aemeasurable hi.aestronglyMeasurable.aemeasurable)).mp hzint
    exact ae_imp_of_ae_restrict (hz.mono fun z hz => ENNReal.ofReal_eq_zero.mp hz)
  have hT := (hF512 P hP hμ hQ hC hJ hc H₀ hH₀ hA hX hR hQ₀).1
  have hTm := (hF513 P hP hμ hQ hC hJ hc H₀ hH₀ hA hX hR hQ₀).1
  have hall := GlobalCoalescenceAux.ae_all_iterates_of_map_eq hT hTm (hzφ.and (transfer hFeq))
  have hFeqQ := transfer hFeq
  have hFmem : ∀ᵐ z ∂Q₀, z ∈ Xint → z.2 ∈ F z.1 := by
    filter_upwards [hFeqQ,
      hF655 P hP hμ hQ hC hJ hO hc A₀ Ms hMs hA₀ H₀ hH₀ hA hX hR hQ₀ Xint hXint hY]
      with z he hz hzin
    change F z.1 = jumpSetIntPlus P μ J O Ms Xint z.1 at he
    rw [he]
    exact hz hzin
  have hzero : Q₀ Xint = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hall, hFmem, hs,
      transfer (hF508 P hP hμ hQ hC hJ hc H₀ hH₀ hX),
      transfer (hF509 P hP hμ hQ hC hJ hc H₀ hH₀ hX),
      transfer (hF502 P hP hμ hQ hC hJ hO),
      transfer (hF219 P hP hμ hQ hC hJ hO),
      transfer (hF546 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR (hXint ▸ hY)),
      hF557 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀ (hXint ▸ hY)]
      with z hall hfm hs henum hshift hcov hcal hy hdiv hzin
    obtain ⟨ω, ρ⟩ := z
    have hρF := hfm hzin
    have hρjump := hfamily.1 ω hρF
    have hρ : ρ ∈ slopeSet P ∩ J.int μ := ⟨hρjump.1, hρjump.2.1⟩
    have hx := henum ρ hs
    have hsh := hshift ρ hs
    have hiT := JumpDivergeAux.iterate_siteShift hx.1 (fun m k => (hsh m).2 k)
    have hbp : IsCocycle (O.Bp ρ ω) :=
      (hcal ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (by simp only [mem_insert_iff, mem_singleton_iff]; tauto)).1
    have hbm : IsCocycle (O.Bm ρ ω) :=
      (hcal ρ hρ (O.Gm ρ ω, O.Bm ρ ω) (by simp only [mem_insert_iff, mem_singleton_iff]; tauto)).1
    have hn (n : ℕ) : O.Bp ρ ω 0 (X ω ρ (n : ℤ)) - O.Bm ρ ω 0 (X ω ρ (n : ℤ)) ≤ 0 := by
      induction n with
      | zero =>
        have hp := hbp 0 0 0
        have hm := hbm 0 0 0
        simp only [Nat.cast_zero, hx.1]
        linarith
      | succ n ih =>
        have hh := (hall n).1
        have heiter := (hall n).2
        rw [hiT n] at hh heiter
        have hmem : (latticeShift (X ω ρ n) ω, ρ) ∈ S := by
          refine ⟨(hsh n).1, ?_⟩
          have hωeq : F (latticeShift (X ω ρ n) ω) = F ω := hfamily.2.1 _ _
          change F (latticeShift (X ω ρ n) ω) =
            jumpSetIntPlus P μ J O Ms Xint (latticeShift (X ω ρ n) ω) at heiter
          rw [← heiter, hωeq]
          exact hρF
        have hle := hh hmem
        change O.Bp ρ (latticeShift (X ω ρ n) ω) 0
          (X (latticeShift (X ω ρ n) ω) ρ 1) -
          O.Bm ρ (latticeShift (X ω ρ n) ω) 0
          (X (latticeShift (X ω ρ n) ω) ρ 1) ≤ 0 at hle
        rw [(hsh n).2 1] at hle
        have hc := hcov (X ω ρ n) ρ hρ 0 (X ω ρ ((n : ℤ) + 1) - X ω ρ n)
        rw [hc.2.2.2.2.1, hc.2.2.2.2.2.1] at hle
        simp only [zero_add, sub_add_cancel] at hle
        have hp := hbp 0 (X ω ρ n) (X ω ρ ((n : ℤ) + 1))
        have hm := hbm 0 (X ω ρ n) (X ω ρ ((n : ℤ) + 1))
        simp only [Nat.cast_add, Nat.cast_one]
        linarith
    have hzin' : (ω, ρ) ∈ palmIntPlusRec μ C J t₀ (H₀ : ℝ) O X R := hXint ▸ hzin
    have hyenum := (hy ρ hzin').1
    have hyn (m : ℕ) : O.Bp ρ ω 0 (Y ω ρ (m : ℤ)) - O.Bm ρ ω 0 (Y ω ρ (m : ℤ)) ≤ 0 := by
      have hymem : Y ω ρ (m : ℤ) ∈ horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ ω :=
        (hyenum.2.2 ▸ mem_range_self (m : ℤ)).1
      obtain ⟨k, hk⟩ := hx.2.2.symm ▸ hymem
      have hmpos : 0 ≤ (Y ω ρ (m : ℤ)).1 := by
        have hh := (strictMono_int_of_lt_succ hyenum.2.1).monotone (Int.natCast_nonneg m)
        simpa only [hyenum.1, Prod.fst_zero] using hh
      have hkpos : 0 ≤ k := by
        have hmono := strictMono_int_of_lt_succ hx.2.1
        by_contra hneg
        have hh := hmono (lt_of_not_ge hneg)
        change (X ω ρ k).1 < (X ω ρ 0).1 at hh
        rw [hx.1, hk] at hh
        exact (not_lt_of_ge hmpos) hh
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hkpos
      simpa only [hk] using hn n
    obtain ⟨m, hm⟩ := ((hdiv hzin').1.eventually_gt_atTop 0).exists
    exact (not_lt_of_ge (hyn m)) hm
  have hXpos : 0 < Q₀ Xint := by
    apply GlobalCoalescenceAux.measure_pos_of_diff_null hpos
    rw [hXint]
    exact (hF544 P hP hμ hQ hC hJ hO hc H₀ hH₀ hA hX hR hQ₀).2.2
  exact (ne_of_gt hXpos) hzero

end AhlbergHoffman.A2.PartF
