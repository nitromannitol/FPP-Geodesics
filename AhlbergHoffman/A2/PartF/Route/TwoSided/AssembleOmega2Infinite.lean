/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartF.Route.TwoSided.ReflectionEvents
public import AhlbergHoffman.A2.PartF.Route.Telescoping.BasicShift
public import AhlbergHoffman.A2.PartF.Stmt.SmoothReduction
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
/-!
# Infinitely many heavy sites on both sides

Isolate each slope among the finite realized slopes, then
exclude a largest or smallest site using the avoidance of the two events.
-/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace TwoSidedAux

/-- A finite set has a positive coordinate gap around any given coordinate. -/
theorem finite_coordinate_gap {A : Type*} {s : Set A} (hs : s.Finite)
    (r : A → ℝ) (t : ℝ) : ∃ ε > 0, ∀ a ∈ s, |r a - t| < ε → r a = t := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨ε, hε, he⟩ := ih
    by_cases ha : r a = t
    · refine ⟨ε, hε, ?_⟩
      intro b hb hclose
      rcases hb with rfl | hb
      · exact ha
      · exact he b hb hclose
    · refine ⟨min ε |r a - t|, lt_min hε (abs_pos.mpr (sub_ne_zero.mpr ha)), ?_⟩
      intro b hb hclose
      rcases hb with rfl | hb
      · exact False.elim ((not_lt_of_ge (min_le_right _ _)) hclose)
      · exact he b hb (hclose.trans_le (min_le_left _ _))

/-- Two-sided rational accumulation isolates a member of a finite slope set. -/
theorem exists_isolating_rational_bin (hF231 : Stmt.F231)
    {P : Measure Config} {μ : PlaneNorm} {Q : Set Slope} {J : Chart}
    (hJ : IsChart P μ Q J) {s : Set Slope} (hs : (s ∩ J.int μ).Finite)
    {ρ : Slope} (hρs : ρ ∈ s) (hρ : ρ ∈ J.int μ)
    (hl : ρ ∈ accLeft μ (slopeSet P) Q J)
    (hr : ρ ∈ accRight μ (slopeSet P) Q J) :
    ∃ α β, IsRationalBin μ Q J α β ∧ s ∩ J.openBin μ α β = {ρ} := by
  obtain ⟨e, he⟩ := hF231 hJ.2.2.2.1 hJ.2.2.2.2.1 hJ.2.2.2.2.2.1
  have hinj : ∀ a ∈ J.arc μ, ∀ b ∈ J.arc μ, Chart.r a = Chart.r b → a = b := by
    intro a ha b hb hab
    have heq : e ⟨a, ha⟩ = e ⟨b, hb⟩ := Subtype.ext
      ((he ⟨a, ha⟩).trans (hab.trans (he ⟨b, hb⟩).symm))
    exact congrArg Subtype.val (e.injective heq)
  obtain ⟨ε, hε, hgap⟩ := finite_coordinate_gap hs Chart.r (Chart.r ρ)
  obtain ⟨α, hα, hαl, hαr⟩ := hl.2.2 ε hε
  obtain ⟨β, hβ, hβl, hβr⟩ := hr.2.2 ε hε
  have hI : IsRationalBin μ Q J α β := ⟨hα.1, hα.2, hβ.1, hβ.2, hαr.trans hβl⟩
  refine ⟨α, β, hI, Set.ext fun a => ?_⟩
  constructor
  · intro ha
    have haint := openBin_subset_int_of_homeomorph hF231 hJ hI ha.2
    apply mem_singleton_iff.mpr
    apply hinj a ha.2.1 ρ (J.int_subset_arc μ hρ)
    apply hgap a ⟨ha.1, haint⟩
    rw [abs_lt]
    constructor <;> linarith only [ha.2.2.1, ha.2.2.2, hαl, hβr]
  · rintro rfl
    exact ⟨hρs, J.int_subset_arc μ hρ, hαr, hβl⟩

/-- Changing the basepoint to a member does not change its horizontal set. -/
theorem horizontalSet_eq_of_mem {μ : PlaneNorm} {C : Canon} {J : Chart}
    {t H : ℝ} {ω : Config} {x y : Vertex} {ρ : Slope}
    (hy : y ∈ horizontalSet μ C J t H x ρ ω) :
    horizontalSet μ C J t H y ρ ω = horizontalSet μ C J t H x ρ ω := by
  ext z
  change (z - y ∈ horizLattice H ∧ _) ↔ (z - x ∈ horizLattice H ∧ _)
  apply and_congr_left
  intro _
  constructor
  · intro h
    have hh := TelescopingAux.horizLattice_add h hy.1
    simpa only [sub_add_sub_cancel] using hh
  · intro h
    have hh := TelescopingAux.horizLattice_sub h hy.1
    simpa only [sub_sub_sub_cancel_right] using hh

end TwoSidedAux

/-- Avoidance gives a greater and a smaller site at each heavy site. -/
theorem Route.F431 (hF342 : Stmt.F342) (hF138 : Stmt.F138)
    (hF213 : Stmt.F213) (hF231 : Stmt.F231) : Stmt.F431 := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc Er El hEr hEl
  filter_upwards [(hF342 P hP hμ hQ hC hJ hc).2, hF138 P hP hμ hQ]
    with ω hfinite hsmooth
  intro havoid H₀ hH₀ x hAx ρ hρ
  have hiso : ∀ y : Vertex, ρ ∈ heavyBigeoSlopes μ J t₀ ω y →
      ∃ α β, IsRationalBin μ Q J α β ∧ bigeoSlopes ω y ∩ J.openBin μ α β = {ρ} := by
    intro y hρy
    have hρs := TwoSidedAux.heavyBigeoSlopes_subset_bigeoSlopes μ J t₀ ω y hρy
    obtain ⟨q, hqi, hq, h0, hlin⟩ := hρs
    have hsm := (hsmooth q hqi hq ρ hlin).1
    have hacc := (hF213 P hP hμ hQ hJ.isChartArc).1 ⟨hsm, hρy.1⟩
    exact TwoSidedAux.exists_isolating_rational_bin hF231 hJ (hfinite.1 y)
      ⟨q, hqi, hq, h0, hlin⟩ hρy.1 hacc.1 hacc.2
  have hstep : ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ ω,
      (∃ z ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ ω, y.1 < z.1) ∧
      (∃ z ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ ω, z.1 < y.1) := by
    intro y hy
    obtain ⟨α, β, hI, heq⟩ := hiso y hy.2.2
    have havoid' := havoid H₀ hH₀ y α β hI
    have heqS := TwoSidedAux.horizontalSet_eq_of_mem hy
    constructor
    · by_contra hn
      apply havoid'.1
      rw [hEr]
      refine ⟨hy.2.1, ρ, heq, hy.2.2, ?_⟩
      intro z hz hlt
      exact hn ⟨z, heqS ▸ hz, hlt⟩
    · by_contra hn
      apply havoid'.2
      rw [hEl]
      refine ⟨hy.2.1, ρ, heq, hy.2.2, ?_⟩
      intro z hz hlt
      exact hn ⟨z, heqS ▸ hz, hlt⟩
  have hx : x ∈ horizontalSet μ C J t₀ (H₀ : ℝ) x ρ ω :=
    ⟨by simpa only [sub_self] using TelescopingAux.zero_mem_horizLattice (H₀ : ℝ), hAx, hρ⟩
  constructor
  · intro hf
    obtain ⟨y, hy, hmax⟩ := Set.exists_max_image _ Prod.fst hf ⟨_, (hstep x hx).1.choose_spec⟩
    obtain ⟨z, hz, hyz⟩ := (hstep y hy.1).1
    exact (not_lt_of_ge (hmax z ⟨hz, hy.2.trans hyz⟩)) hyz
  · intro hf
    obtain ⟨y, hy, hmin⟩ := Set.exists_min_image _ Prod.fst hf ⟨_, (hstep x hx).2.choose_spec⟩
    obtain ⟨z, hz, hzy⟩ := (hstep y hy.1).2
    exact (not_lt_of_ge (hmin z ⟨hz, hzy.trans hy.2⟩)) hzy

end AhlbergHoffman.A2.PartF
