/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.JumpDiverge
public import AhlbergHoffman.A2.PartF.Stmt.Qbi
public import AhlbergHoffman.A2.PartF.Stmt.Multiplicity
public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import AhlbergHoffman.A2.PartF.Route.JumpDiverge.TIntDetour
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcess.AMinusSuccessor
public import AhlbergHoffman.A2.Core.Wedge

/-!
# A rational bin and a prefix for interior bigeodesics

A finite intersection of rational bins isolates the
bigeodesic slope. A prefix past both forks excludes the extremal rays;
unique finite geodesics then give strict end order and disjoint tails.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpDivergeAux

theorem common_bin {μ : PlaneNorm} {Q : Set Slope} {J : Chart} {ρ a b c d : Slope}
    (ha : a ∈ Q ∩ J.arc μ) (hb : b ∈ Q ∩ J.arc μ)
    (hc : c ∈ Q ∩ J.arc μ) (hd : d ∈ Q ∩ J.arc μ)
    (har : Chart.r a < Chart.r ρ) (hrb : Chart.r ρ < Chart.r b)
    (hcr : Chart.r c < Chart.r ρ) (hrd : Chart.r ρ < Chart.r d) :
    ∃ e f, e ∈ Q ∩ J.arc μ ∧ f ∈ Q ∩ J.arc μ ∧
      Chart.r e < Chart.r ρ ∧ Chart.r ρ < Chart.r f ∧
      J.openBin μ e f ⊆ J.openBin μ a b ∩ J.openBin μ c d := by
  classical
  let e := if Chart.r a ≤ Chart.r c then c else a
  let f := if Chart.r b ≤ Chart.r d then b else d
  have he : e ∈ Q ∩ J.arc μ := by dsimp [e]; split <;> assumption
  have hf : f ∈ Q ∩ J.arc μ := by dsimp [f]; split <;> assumption
  have her : Chart.r e < Chart.r ρ := by dsimp [e]; split <;> assumption
  have hrf : Chart.r ρ < Chart.r f := by dsimp [f]; split <;> assumption
  refine ⟨e, f, he, hf, her, hrf, ?_⟩
  intro σ hσ
  have hlow : Chart.r a < Chart.r σ ∧ Chart.r c < Chart.r σ := by
    have hh := hσ.2.1
    dsimp [e] at hh
    split_ifs at hh <;> constructor <;> linarith
  have hhigh : Chart.r σ < Chart.r b ∧ Chart.r σ < Chart.r d := by
    have hh := hσ.2.2
    dsimp [f] at hh
    split_ifs at hh <;> constructor <;> linarith
  exact ⟨⟨hσ.1, hlow.1, hhigh.1⟩, ⟨hσ.1, hlow.2, hhigh.2⟩⟩

/-- A finite set can be separated by finitely many rational bins. -/
theorem finite_isolating_bin {μ : PlaneNorm} {D Q : Set Slope} {J : Chart} {ρ : Slope}
    {S : Set Slope} (hS : S.Finite) (hSD : S ⊆ D)
    (hstart : ∃ a b, a ∈ Q ∩ J.arc μ ∧ b ∈ Q ∩ J.arc μ ∧
      Chart.r a < Chart.r ρ ∧ Chart.r ρ < Chart.r b)
    (hinter : {σ | σ ∈ D ∧ ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ,
      Chart.r a < Chart.r ρ → Chart.r ρ < Chart.r b → σ ∈ J.openBin μ a b} = {ρ}) :
    ∃ a b, a ∈ Q ∩ J.arc μ ∧ b ∈ Q ∩ J.arc μ ∧
      Chart.r a < Chart.r ρ ∧ Chart.r ρ < Chart.r b ∧ S ∩ J.openBin μ a b ⊆ {ρ} := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    obtain ⟨a, b, ha, hb, har, hrb⟩ := hstart
    exact ⟨a, b, ha, hb, har, hrb, fun _ h => h.1.elim⟩
  | @insert σ S hS hnot ih =>
    obtain ⟨a, b, ha, hb, har, hrb, hab⟩ := ih (fun s hs => hSD (mem_insert_of_mem _ hs))
    by_cases he : σ = ρ
    · refine ⟨a, b, ha, hb, har, hrb, ?_⟩
      rintro s ⟨hs, hsbin⟩
      rcases hs with hs | hs
      · exact hs.trans he
      · exact hab ⟨hs, hsbin⟩
    · have hex : ∃ c ∈ Q ∩ J.arc μ, ∃ d ∈ Q ∩ J.arc μ,
          Chart.r c < Chart.r ρ ∧ Chart.r ρ < Chart.r d ∧ σ ∉ J.openBin μ c d := by
        by_contra! hn
        apply he
        have hm : σ ∈ {ρ} := hinter ▸ (show σ ∈ {σ | σ ∈ D ∧
          ∀ c ∈ Q ∩ J.arc μ, ∀ d ∈ Q ∩ J.arc μ,
            Chart.r c < Chart.r ρ → Chart.r ρ < Chart.r d → σ ∈ J.openBin μ c d} from
          ⟨hSD (mem_insert σ S), hn⟩)
        exact hm
      obtain ⟨c, hc, d, hd, hcr, hrd, hσ⟩ := hex
      obtain ⟨e, f, he, hf, her, hrf, hef⟩ := common_bin ha hb hc hd har hrb hcr hrd
      refine ⟨e, f, he, hf, her, hrf, ?_⟩
      rintro s ⟨hs, hsbin⟩
      rcases hs with hs | hs
      · subst s
        exact (hσ (hef hsbin).2).elim
      · exact hab ⟨hs, (hef hsbin).1⟩

/-- Every rational open bin is inside the chart interior, using only the strict monotonicity of the horizontal chart. -/
theorem openBin_subset_int_of_strictMono (hF230 : Stmt.F230)
    {μ : PlaneNorm} {Q : Set Slope} {J : Chart} (hJ : IsChartArc μ Q J)
    {a b : Slope} (ha : a ∈ J.arc μ) (hb : b ∈ J.arc μ) :
    J.openBin μ a b ⊆ J.int μ := by
  have hl : J.ρl ∈ J.arc μ := ⟨hJ.2.2.2.1, Or.inl rfl⟩
  have hr : J.ρr ∈ J.arc μ := ⟨hJ.2.2.2.2.1, Or.inr (Or.inl rfl)⟩
  have hleft : Chart.r J.ρl ≤ Chart.r a := by
    by_cases h : a = J.ρl
    · rw [h]
    · exact (hF230 hJ.2.2.2.2.2 _ hl _ ha (Or.inl ⟨rfl, h⟩)).le
  have hright : Chart.r b ≤ Chart.r J.ρr := by
    by_cases h : b = J.ρr
    · rw [h]
    · apply le_of_lt
      apply hF230 hJ.2.2.2.2.2 b hb J.ρr hr
      rcases hb.2 with hb | hb | hb
      · exact Or.inl ⟨hb, hJ.2.2.1.symm⟩
      · exact (h hb).elim
      · exact Or.inr hb
  intro σ hσ
  refine ⟨hσ.1.1, ?_⟩
  rcases hσ.1.2 with he | he | he
  · have hh := hσ.2.1
    rw [he] at hh
    exact (not_lt_of_ge hleft hh).elim
  · have hh := hσ.2.2
    rw [he] at hh
    exact (not_lt_of_ge hright hh).elim
  · exact he

/-- Distinct rays from one root have strictly ordered ends whenever their ends are weakly ordered. -/
theorem cutLT_of_cutLE_of_ne {ω : Config} (hω : IsMetricConfig ω)
    {C : Canon} {J : Chart} {x : Vertex} {g h : Ray}
    (hg : g ∈ rays ω x) (hh : h ∈ rays ω x)
    (hle : cutLE C J ω x g h) (hne : g ≠ h) : cutLT C J ω x g h := by
  have hn : ¬ Coalesce g h := fun hc => hne (eq_of_coalesce_of_mem_rays hω hg hh hc)
  rcases hle with he | he | he
  · exact (hn he).elim
  · exact Or.inl ⟨he, fun hc => hn (PartA.coalesce_trans he (PartA.coalesce_symmetric hc))⟩
  · exact Or.inr he

end JumpDivergeAux
theorem Route.F551 (hF304 : Stmt.F304) (hF220 : Stmt.F220)
    (hF213 : Stmt.F213) (hF230 : Stmt.F230) (hF203 : Stmt.F203)
    (hF341 : Stmt.F341) : Stmt.F551 := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hJ O hO
  filter_upwards [hF220 P hP hμ hQ hC hJ hO, hF203 P hP hμ hQ,
    hF341 P hP hμ hQ hC hJ, ae_isMetricConfig P hP] with ω hext hsmooth hfin hω
  intro ρ hρ q₀ hq₀ hlin hne
  have hρbi : ρ ∈ bigeoSlopes ω 0 :=
    ⟨q₀, Qbi.injective hq₀, Qbi.isBigeodesic hq₀, Qbi.zero hq₀, hlin⟩
  have hacc := (hF213 P hP hμ hQ hJ.isChartArc).1 ⟨hsmooth 0 hρbi, hρ.2⟩
  have hinter := (hF304 P hP hμ hQ hJ.isChartArc hρ.2).1 hρ.1
  have hstart : ∃ a b, a ∈ Q ∩ J.arc μ ∧ b ∈ Q ∩ J.arc μ ∧
      Chart.r a < Chart.r ρ ∧ Chart.r ρ < Chart.r b := by
    obtain ⟨a, ha, _, har⟩ := hacc.1.2.2 1 zero_lt_one
    obtain ⟨b, hb, hrb, _⟩ := hacc.2.2.2 1 zero_lt_one
    exact ⟨a, b, ha, hb, har, hrb⟩
  obtain ⟨a, b, ha, hb, har, hrb, hab⟩ := JumpDivergeAux.finite_isolating_bin
    (hfin.1 0) (fun s hs => (hsmooth 0 hs.1).1) hstart hinter
  have hbin : IsRationalBin μ Q J a b := ⟨ha.1, ha.2, hb.1, hb.2, har.trans hrb⟩
  have hbinint := JumpDivergeAux.openBin_subset_int_of_strictMono hF230 hJ.isChartArc ha.2 hb.2
  have hsingle : bigeoSlopes ω 0 ∩ J.openBin μ a b = {ρ} := by
    apply Set.Subset.antisymm
    · intro s hs
      exact hab ⟨⟨hs.1, hbinint hs.2⟩, hs.2⟩
    · rintro s rfl
      exact ⟨hρbi, Chart.int_subset_arc μ J hρ.2, har, hrb⟩
  have hp := (hext ρ hρ 0).1.1
  have hm := (hext ρ hρ 0).2.1
  have hqr₀ : (fun n : ℕ => q₀ n) ∈ rays ω 0 := by
    refine ⟨Qbi.zero hq₀, ?_⟩
    simpa only [zero_add] using Qbi.isBigeodesic hq₀ 0
  have hnep : (fun n : ℕ => q₀ n) ≠ O.Gp ρ ω 0 := fun h => hne (by simp only [h, mem_insert_iff, true_or])
  have hnem : (fun n : ℕ => q₀ n) ≠ O.Gm ρ ω 0 := fun h => hne (by simp only [h, mem_insert_iff, mem_singleton_iff, or_true])
  obtain ⟨i, hi⟩ := AnchoredExcessAux.exists_prefix_ne_of_ne hqr₀.1 hp.1.1 hnep
  obtain ⟨j, hj⟩ := AnchoredExcessAux.exists_prefix_ne_of_ne hqr₀.1 hm.1.1 hnem
  let k := max 1 (max i j)
  have hkp := hi k (le_trans (le_max_left _ _) (le_max_right _ _))
  have hkm := hj k (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨a, b, k, hbin, hsingle, le_max_left _ _, ?_⟩
  intro q hq
  obtain ⟨σ, hσ, hl⟩ := hq.2.2.2.1
  have hσbi : σ ∈ bigeoSlopes ω 0 :=
    ⟨q, Qbi.injective hq, Qbi.isBigeodesic hq, Qbi.zero hq, hl⟩
  have he : σ = ρ := by
    have hh : σ ∈ ({ρ} : Set Slope) := hsingle ▸ (show σ ∈ bigeoSlopes ω 0 ∩ J.openBin μ a b from ⟨hσbi, hσ⟩)
    exact hh
  subst σ
  have hqr : (fun n : ℕ => q n) ∈ rays ω 0 := by
    refine ⟨Qbi.zero hq, ?_⟩
    simpa only [zero_add] using Qbi.isBigeodesic hq 0
  have hpref : PartD.pathPrefix (fun n : ℕ => q n) k = PartD.pathPrefix (fun n : ℕ => q₀ n) k := by
    simpa only [PartD.length_pathPrefix] using hq.2.2.2.2
  have hqp : PartD.pathPrefix (fun n : ℕ => q n) k ≠ PartD.pathPrefix (O.Gp ρ ω 0) k := by
    rw [hpref]; exact hkp
  have hqm : PartD.pathPrefix (fun n : ℕ => q n) k ≠ PartD.pathPrefix (O.Gm ρ ω 0) k := by
    rw [hpref]; exact hkm
  refine ⟨hl, ?_, ?_, ?_⟩
  · exact JumpDivergeAux.cutLT_of_cutLE_of_ne hω hp.1 hqr
      ((hext ρ hρ 0).1.2 _ ⟨hqr, hl⟩)
      (fun he => hqp (congrArg (fun g => PartD.pathPrefix g k) he.symm))
  · exact JumpDivergeAux.cutLT_of_cutLE_of_ne hω hqr hm.1
      ((hext ρ hρ 0).2.2 _ ⟨hqr, hl⟩)
      (fun he => hqm (congrArg (fun g => PartD.pathPrefix g k) he))
  · intro n m hn
    exact ⟨JumpDivergeAux.ray_avoids_after_different_prefix hω hp.1 hqr hqp n hn m,
      JumpDivergeAux.ray_avoids_after_different_prefix hω hm.1 hqr hqm n hn m⟩

end AhlbergHoffman.A2.PartF
