/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.GlobalCoalescence

public import AhlbergHoffman.A2.PartF.Stmt.Selector
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Route.GlobalCoalescence.I8DyadicWindows
public import AhlbergHoffman.A2.PartF.Route.NonCoalescence.SidesChain

/-!
# Assembly of the left anchored coalescence event

Cover every finite nonnegative excess by
countably many windows, then exclude noncoalescing pairs by the cut order.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace GlobalCoalescenceAux

/-- The noncoalescence predicate for a fixed countable tuple. -/
def enclPredicate (P : Measure Config) (μ : PlaneNorm) (C : Canon) (J : Chart) (O : OneSided)
    (Ms : ℝ) (x₁ x₂ w : Vertex) (p : List Vertex) (ω : Config) (ρ : Slope) : Prop :=
  IsRhoStar C J ω w p ρ ∧ ρ ∈ slopeSet P ∩ J.int μ ∧
    PartD.pathPrefix (O.Gm ρ ω w) p.length = p ∧
    p ≠ PartD.pathPrefix (O.Gp ρ ω w) p.length ∧
    p ≠ PartD.pathPrefix (C.G J.ρl ω w) p.length ∧
    2 * Ms < O.Bp ρ ω w x₁ - O.Bm ρ ω w x₁ ∧
    cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁)

/-- Every positive real lies in a large window for one of countably many smaller constants. -/
theorem exists_scaled_window {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    ∃ n j : ℕ, 2 ≤ j ∧ (j : ℝ) * (δ / (n + 1)) / 8 ≤ a ∧
      a < (j : ℝ) * (δ / (n + 1)) / 8 + (δ / (n + 1)) / 8 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (δ / a)
  have hnpos : (0 : ℝ) < n + 1 := by positivity
  have hd : δ / (n + 1) < a := by
    apply (div_lt_iff₀ hnpos).2
    have h := (div_lt_iff₀ ha).1 hn
    linarith
  let ε := δ / (n + 1)
  have hε : 0 < ε := div_pos hδ hnpos
  let j : ℕ := ⌊a / (ε / 8)⌋₊
  have hlo : (j : ℝ) ≤ a / (ε / 8) := Nat.floor_le (by positivity)
  have hhi : a / (ε / 8) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj : 2 ≤ j := by
    have hh : 4 ≤ a / (ε / 8) := (le_div_iff₀ (by positivity)).2 (by dsimp [ε]; linarith)
    have hjr : (2 : ℝ) ≤ j := by linarith
    exact_mod_cast hjr
  refine ⟨n, j, hj, ?_, ?_⟩
  · have hh := (le_div_iff₀ (show 0 < ε / 8 by positivity)).1 hlo
    change (j : ℝ) * ε / 8 ≤ a
    linarith
  · have hh := (div_lt_iff₀ (show 0 < ε / 8 by positivity)).1 hhi
    change a < (j : ℝ) * ε / 8 + ε / 8
    linarith

/-- For a fixed tuple, no slope realizes the noncoalescence predicate almost surely. -/
theorem ae_not_enclPredicate (hF649 : Stmt.F649) (hF651 : Stmt.F651)
    (hF644 : Stmt.F644) (hF219 : Stmt.F219)
    (P : Measure Config) [IsProbabilityMeasure P] (hP : AssumptionA2 P)
    {μ : PlaneNorm} (hμ : IsShapeNorm P μ) {Q : Set Slope} (hQ : IsSlopeNet (slopeSet P) Q)
    {C : Canon} (hC : IsCanon P C) {J : Chart} (hJ : IsChart P μ Q J) {O : OneSided}
    (hO : IsOneSided P μ Q J C O) {t δ γ : ℝ} (hc : IsA2Constants P t δ γ)
    (A Ms : ℝ) (hMs : Ms = Mstar A t γ hc.2.2.1) (hA : 6 * μ.1 (toPlane (1, 0)) < A)
    (x₁ x₂ w : Vertex) (p : List Vertex) :
    ∀ᵐ ω ∂P, ∀ ρ, ¬ enclPredicate P μ C J O Ms x₁ x₂ w p ω ρ := by
  let Encl := enclPredicate P μ C J O Ms x₁ x₂ w p
  have hEncl : ∀ ω ρ, Encl ω ρ ↔ _ := fun _ _ => Iff.rfl
  obtain ⟨M, hM, hPM, _, _, _, hbound⟩ :=
    hF644 P hP hμ hQ hC hJ hO hc A Ms hMs x₁ x₂ w p Encl hEncl
  let W (n j : ℕ) : Set Config := {ω | ∃ (ρ : Slope) (B : Vertex → Vertex → ℝ),
    Encl ω ρ ∧ IsBusemann ω (O.Gp ρ ω x₂) B ∧
    (⨆ z ∈ range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B x₁ z : ℝ) : EReal)) ∈
      Ico (((j : ℝ) * (δ / (n + 1)) / 8 : ℝ) : EReal)
        (((j : ℝ) * (δ / (n + 1)) / 8 + (δ / (n + 1)) / 8 : ℝ) : EReal)}
  have hw : ∀ᵐ ω ∂P, ∀ n j : ℕ, 2 ≤ j → ω ∉ W n j := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun j => ?_
    by_cases hj : 2 ≤ j
    · have hn : (0 : ℝ) < n + 1 := by positivity
      have hc' := AnchoredExcessRedrawAux.isA2Constants_of_le hc (div_pos hc.2.1 hn)
        (show δ / (n + 1) ≤ δ by
          apply (div_le_iff₀ hn).2
          nlinarith [hc.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      have hnull : P (W n j) = 0 :=
        hF649 P hP hμ hQ hC hJ hO hc' A Ms hMs hA x₁ x₂ w p j hj Encl hEncl
      exact (ae_iff.2 (by simpa only [not_not, Set.ofPred_mem_eq] using hnull)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hj h).elim
  have hz : ∀ᵐ ω ∂P, ∀ j : ℤ, ¬ ∃ (ρ : Slope) (B : Vertex → Vertex → ℝ),
      Encl ω ρ ∧ IsBusemann ω (O.Gp ρ ω x₂) B ∧
      (⨆ z ∈ range (O.Gp ρ ω x₁), (((passageTime ω x₁ z : ℝ) - B x₁ z : ℝ) : EReal)) = 0 ∧
      B x₁ x₂ ∈ Ico ((j : ℝ) * δ / 2) (((j : ℝ) + 1) * δ / 2) :=
    ae_all_iff.2 fun j => ae_iff.2 (by
      simpa only [not_not] using hF651 P hP hμ hQ hC hJ hO hc A Ms hMs hA x₁ x₂ w p j Encl hEncl)
  filter_upwards [(mem_ae_iff_prob_eq_one hM).2 hPM, hw, hz,
    hF219 P hP hμ hQ hC hJ hO] with ω hm hw hz hg ρ he
  have hr := (hg ρ he.2.1 (O.Gp ρ ω, O.Bp ρ ω) (by simp)).2.2.1 x₂
  obtain ⟨B, hB⟩ := R418.exists_isBusemann ω hr.2
  let Φ : EReal := ⨆ z ∈ range (O.Gp ρ ω x₁),
    (((passageTime ω x₁ z : ℝ) - B x₁ z : ℝ) : EReal)
  obtain ⟨hlo, hhi⟩ := hbound ω hm ρ B he hB
  have htop : Φ ≠ ⊤ := ne_of_lt (hhi.trans_lt (EReal.coe_lt_top _))
  have hbot : Φ ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe (0 : ℝ)).trans_le hlo)
  have hcoe : (Φ.toReal : EReal) = Φ := EReal.coe_toReal htop hbot
  have hnonneg : 0 ≤ Φ.toReal := by
    apply EReal.coe_le_coe_iff.mp
    simpa only [EReal.coe_zero, hcoe] using hlo
  rcases eq_or_lt_of_le hnonneg with heq | hpos
  · let j : ℤ := ⌊B x₁ x₂ / (δ / 2)⌋
    have hδ : 0 < δ / 2 := by linarith [hc.2.1]
    have hjlo := (le_div_iff₀ hδ).1 (Int.floor_le (B x₁ x₂ / (δ / 2)))
    have hjhi := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one (B x₁ x₂ / (δ / 2)))
    apply hz j
    refine ⟨ρ, B, he, hB, ?_, ?_, ?_⟩
    · change Φ = 0
      rw [← hcoe, ← heq, EReal.coe_zero]
    · change (j : ℝ) * δ / 2 ≤ B x₁ x₂
      change (j : ℝ) * (δ / 2) ≤ B x₁ x₂ at hjlo
      linarith
    · change B x₁ x₂ < ((j : ℝ) + 1) * δ / 2
      change B x₁ x₂ < ((j : ℝ) + 1) * (δ / 2) at hjhi
      linarith
  · obtain ⟨n, j, hj, hl, hu⟩ := exists_scaled_window hc.2.1 hpos
    apply hw n j hj
    refine ⟨ρ, B, he, hB, ?_, ?_⟩
    · change (_ : EReal) ≤ Φ
      rw [← hcoe]
      exact EReal.coe_le_coe_iff.2 hl
    · change Φ < (_ : EReal)
      rw [← hcoe]
      exact EReal.coe_lt_coe_iff.2 hu

end GlobalCoalescenceAux

open GlobalCoalescenceAux in
/-- **Left anchored coalescence**: left anchoring at every root forces global coalescence simultaneously in slope. -/
theorem Route.F652 (hF649 : Stmt.F649) (hF651 : Stmt.F651) (hF644 : Stmt.F644)
    (hF607 : Stmt.F607) (hF608 : Stmt.F608) (hF219 : Stmt.F219) : Stmt.F652 := by
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t δ γ hc A Ms hMs hA
  have hnone : ∀ᵐ ω ∂P, ∀ (x₁ x₂ w : Vertex) (p : List Vertex) (ρ : Slope),
      ¬ enclPredicate P μ C J O Ms x₁ x₂ w p ω ρ :=
    ae_all_iff.2 fun x₁ => ae_all_iff.2 fun x₂ => ae_all_iff.2 fun w => ae_all_iff.2 fun p =>
      ae_not_enclPredicate hF649 hF651 hF644 hF219 P hP hμ hQ hC hJ hO hc A Ms hMs hA x₁ x₂ w p
  have hs : J.rStar ∈ slopeSet P := hQ.1 (NonCoalescenceAux.rStar_mem_net hQ hJ.1)
  filter_upwards [hnone, hF607 P hP hμ hQ hC hJ hO, hF608 P hP hμ hQ hC hJ hO,
    hF219 P hP hμ hQ hC hJ hO, ae_isMetricConfig P hP,
    (hC J.rStar hs).1.1.2.1, (hC J.rStar hs).1.1.2.2.2]
    with ω hn h607 h608 h219 hmet hrstar hcstar ρ hρ hi ha
  have hnot (x₁ x₂ : Vertex) : ¬ cutLT C J ω x₂ (O.Gp ρ ω x₂) (O.Gp ρ ω x₁) := by
    intro hlt
    obtain ⟨w, hne, hgap⟩ := (ha x₁).2.2
    obtain ⟨M, hM⟩ := h608 w ρ ⟨hρ, hi⟩ hne
    let m := max M 1
    have hm : M ≤ m := le_max_left _ _
    have hm1 : 1 ≤ m := le_max_right _ _
    obtain ⟨hp, hl, hs⟩ := hM m hm hm1
    let p := PartD.pathPrefix (O.Gm ρ ω w) m
    have hlen : p.length = m := PartD.length_pathPrefix _ _
    have hpm : PartD.pathPrefix (O.Gm ρ ω w) p.length = p := by rw [hlen]
    have hpp : p ≠ PartD.pathPrefix (O.Gp ρ ω w) p.length := by simpa only [hlen] using hp
    have hpl : p ≠ PartD.pathPrefix (C.G J.ρl ω w) p.length := by simpa only [hlen] using hl
    have hps : p ≠ PartD.pathPrefix (C.G J.rStar ω w) p.length := by simpa only [hlen] using hs
    have hstar := h607 w p ρ ⟨hρ, hi⟩ (hlen ▸ hm1) hpm hpp hpl hps
    exact hn x₁ x₂ w p ρ ⟨hstar, ⟨hρ, hi⟩, hpm, hpp, hpl, hgap, hlt⟩
  have hrays : ∀ x, O.Gp ρ ω x ∈ rays ω x :=
    (h219 ρ ⟨hρ, hi⟩ (O.Gp ρ ω, O.Bp ρ ω) (by simp)).2.2.1
  have selfray {g : Ray} {x : Vertex} (h : g ∈ rays ω x) : g ∈ rays ω (g 0) := by
    simpa only [h.1] using h
  intro x y
  have hle : cutLE C J ω y (O.Gp ρ ω x) (O.Gp ρ ω y) := by
    rcases PartD.endsLE_or_endsLT hmet (selfray (hrstar y))
      (selfray (hrays x)) (selfray (hrays y)) with h | h
    · exact h
    · exact (hnot x y h).elim
  have hle' : cutLE C J ω x (O.Gp ρ ω y) (O.Gp ρ ω x) := by
    rcases PartD.endsLE_or_endsLT hmet (selfray (hrstar x))
      (selfray (hrays y)) (selfray (hrays x)) with h | h
    · exact h
    · exact (hnot y x h).elim
  have hrefl (g : Ray) : Coalesce g g := ⟨0, 0, fun _ => rfl⟩
  have hle'' := (PartD.endsLE_congr (hcstar x y) (hrefl (O.Gp ρ ω y))
    (hrefl (O.Gp ρ ω x))).1 hle'
  exact PartD.coalesce_of_endsLE_of_endsLE hle hle''

end AhlbergHoffman.A2.PartF
