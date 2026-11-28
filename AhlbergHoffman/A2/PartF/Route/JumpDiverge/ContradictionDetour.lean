/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpDiverge.ContradictionDetourLimits
public import AhlbergHoffman.A2.PartF.Stmt.Detour
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits

/-!
# The detour contradiction

Tightness on either extremal ray forces a nonempty rational
bin family to have maximal detour zero, an event excluded by the detour-window statement.
All inputs from the rest of the proof remain explicit conditional hypotheses.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace JumpDivergeAux

theorem simple_bigeodesic_prefix {ω : Config} {I : Set Slope} {q : ℤ → Vertex}
    (hq : q ∈ Qbi₀ ω 0 I) (m : ℕ) :
    IsSimplePathFrom 0 (PartD.pathPrefix (fun n : ℕ => q n) m) := by
  let g : Ray := fun n => q n
  have hi : Function.Injective g := (Qbi.injective hq).comp Nat.cast_injective
  have h0 : g 0 = 0 := Qbi.zero hq
  have he : g 0 :: PartD.pathPrefix g m = (List.range (m + 1)).map g := by
    rw [List.range_succ_eq_map]
    simp [PartD.pathPrefix, List.map_map, Function.comp_def]
  unfold IsSimplePathFrom
  rw [← h0, he]
  constructor
  · exact List.nodup_range.map hi
  · rw [List.isChain_map, List.isChain_range_succ]
    intro n _
    exact_mod_cast adj_of_isBigeodesic (Qbi.isBigeodesic hq) (n : ℤ)

theorem prefix_ne_of_avoid {q : ℤ → Vertex} {g : Ray} {k : ℕ}
    (hk : 1 ≤ k) (ha : q (k : ℤ) ≠ g k) :
    PartD.pathPrefix (fun n : ℕ => q n) k ≠ PartD.pathPrefix g k := by
  intro he
  have hh := congrArg (fun p : List Vertex => p[k - 1]?) he
  have hi : k - 1 + 1 = k := by omega
  have hm : k - 1 < k := by omega
  apply ha
  simpa only [PartD.pathPrefix, List.getElem?_map, List.getElem?_range hm, Option.map_some, Option.some.injEq, ← Int.natCast_add_one, hi] using hh

theorem ae_no_tight_extremal (hF551 : Stmt.F551) (hF552 : Stmt.F552)
    (hF553 : Stmt.F553) (hF554 : Stmt.F554) (hF423 : Stmt.F423)
    (hF203 : Stmt.F203) (hF220 : Stmt.F220)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J)
    {O : OneSided} (hO : IsOneSided P μ Q J C O) {t H : ℝ} :
    ∀ᵐ ω ∂P, ∀ ρ, (ω, ρ) ∈ palmIntPlus μ C J t H O →
      ∀ g : Ray, (g = O.Gp ρ ω 0 ∨ g = O.Gm ρ ω 0) →
      ¬(∀ n, O.Bp ρ ω 0 (g n) = (passageTime ω 0 (g n) : ℝ) ∧
        O.Bm ρ ω 0 (g n) = (passageTime ω 0 (g n) : ℝ)) := by
  have : Countable Q := hQ.2.1.to_subtype
  have hnull : ∀ᵐ ω ∂P, ∀ α β : Q, ∀ Ps : List Vertex,
      IsRationalBin μ Q J α β → IsSimplePathFrom 0 Ps →
      detourMax ω 0 (J.openBin μ α β) Ps ∉ Ico (0 : EReal) ⊤ := by
    apply ae_all_iff.mpr
    intro α
    apply ae_all_iff.mpr
    intro β
    apply ae_all_iff.mpr
    intro Ps
    by_cases hb : IsRationalBin μ Q J α β
    · by_cases hp : IsSimplePathFrom 0 Ps
      · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hF423 P hP hμ hQ hJ hb 0 Ps hp)]
          with ω hn _ _
        exact hn
      · exact Filter.Eventually.of_forall fun _ _ hh => (hp hh).elim
    · exact Filter.Eventually.of_forall fun _ hh => (hb hh).elim
  filter_upwards [hnull, hF551 P hP hμ hQ hC hJ hO, hF552 P hP hμ hQ hC hJ,
    hF553 P hP hμ hQ hC hJ hO, hF554 P hP hμ hQ hC hJ hO,
    hF203 P hP hμ hQ, hF220 P hP hμ hQ hC hJ hO]
    with ω hn h551 h552 h553 h554 h203 h220
  intro ρ hmem g hg htight
  obtain ⟨hspace, q₀, hq₀, hl₀, hne⟩ := hmem
  have hsm := h203 0 (heavy_slope_mem_bigeo hspace.2.2)
  have hρ : ρ ∈ slopeSet P ∩ J.int μ := ⟨hsm.1, hspace.1⟩
  obtain ⟨α, β, k, hb, hsingle, hk, hall⟩ := h551 ρ hρ q₀ hq₀ hl₀ hne
  have hbin : ρ ∈ J.openBin μ α β := by
    have hh : ρ ∈ bigeoSlopes ω 0 ∩ J.openBin μ α β := hsingle ▸ mem_singleton ρ
    exact hh.2
  let Ps := PartD.pathPrefix (fun n : ℕ => q₀ n) k
  have hlen : Ps.length = k := PartD.length_pathPrefix _ _
  have hq : q₀ ∈ Qbi ω 0 (J.openBin μ α β) Ps :=
    ⟨hq₀.1, hq₀.2.1, hq₀.2.2.1, ⟨ρ, hbin, hl₀⟩, by rw [hlen]⟩
  have havoid : q₀ (k : ℤ) ≠ g k := by
    rcases hg with hg | hg
    · rw [hg]; exact ((hall q₀ hq).2.2.2 k k le_rfl).1
    · rw [hg]; exact ((hall q₀ hq).2.2.2 k k le_rfl).2
  have hpref : Ps ≠ PartD.pathPrefix g Ps.length := by
    rw [hlen]
    exact prefix_ne_of_avoid hk havoid
  have hlabel : g ∈ labelRays ω 0 ρ := by
    rcases hg with hg | hg
    · rw [hg]; exact (h220 ρ hρ 0).1.1
    · rw [hg]; exact (h220 ρ hρ 0).2.1
  obtain ⟨N, hN⟩ := h552 ρ hρ g hlabel
  have hzero (q : ℤ → Vertex) (hq : q ∈ Qbi ω 0 (J.openBin μ α β) Ps) :
      detourInfty ω q (Qbi.isBigeodesic hq) Ps.length = 0 := by
    apply h554 ρ hρ _ Ps g hg (by omega) hpref q hq
    refine ⟨N, fun n hn B hB => ?_⟩
    have hr : (fun n : ℕ => q n) ∈ rays ω 0 := by
      refine ⟨Qbi.zero hq, ?_⟩
      simpa only [zero_add] using Qbi.isBigeodesic hq 0
    exact h553 ρ ⟨hsm, hρ.2⟩ _ hr (hall q hq).1 _
      (htight n).1 (htight n).2 (hN n hn) B hB
  have hmax : detourMax ω 0 (J.openBin μ α β) Ps = 0 := by
    apply le_antisymm
    · apply sSup_le
      rintro d ⟨q, hq, rfl, _⟩
      exact le_of_eq (hzero q hq)
    · apply le_sSup
      exact ⟨q₀, hq, (hzero q₀ hq).symm, by exact_mod_cast (EReal.coe_lt_top (0 : ℝ))⟩
  apply hn ⟨α, hb.1⟩ ⟨β, hb.2.2.1⟩ Ps hb (simple_bigeodesic_prefix hq₀ k)
  rw [hmax]
  exact ⟨le_rfl, by exact_mod_cast (EReal.coe_lt_top (0 : ℝ))⟩

end JumpDivergeAux
end AhlbergHoffman.A2.PartF
