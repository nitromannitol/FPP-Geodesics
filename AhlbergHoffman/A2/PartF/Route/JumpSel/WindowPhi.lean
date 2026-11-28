/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpSel.Interface
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.PhiP1BorelSelection
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.PhiP1BorelDrop
public import AhlbergHoffman.A2.PartF.Route.AnchoredExcessRedraw.TailSharingOutput
public import AhlbergHoffman.A2.PartB.Obligations.Count
public import AhlbergHoffman.A2.PartB.TransferAux.Lowering

/-!
# The large excess windows are null, from the jump-selected count

Use a cutoff where every remote defect exceeds `δ₀ / 8`. Each eligible lowering leaves a
window of width `δ₀ / 8`. The resampling count is the statement `JumpSelectedCount` (taken as a hypothesis), which
replaces the identification of the slope of the lowered configuration and of its output set used in the earlier route
`Route.F638`: the route supplies the output condition along `G_{ρ+}(0)` at the lowered configuration and its escape.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace JumpSelAux

theorem F638_of_count (hJ : JumpSelectedCount) (hF636 : Stmt.F636) (hF637 : Stmt.F637)
    (hF616 : Stmt.F616) (hF609 : Stmt.F609) (hF610 : Stmt.F610) (hF219 : Stmt.F219)
    (hF604 : Stmt.F604) (hF605 : Stmt.F605) (hF213 : Stmt.F213)
    (hF214 : Stmt.F214) (hF222 : Stmt.F222) : Stmt.F638 := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hJc O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ w p pp pm hlen hne j hj E₀cl hE₀cl
  obtain ⟨Em, hEm, hPEm, _, hwindow⟩ := hF636 P hP hμ hQ hC hJc hO hc A₀ Ms hMs w p pp pm hlen hne E₀cl hE₀cl
  obtain ⟨Es, hEs, hPEs, r, g, B, hg, hB, hsel⟩ :=
    AnchoredExcessRedrawAux.exists_selected_ray_cocycle hF604 hF605 hF213 hF214 hF222 P hP hμ hQ hC hJc hO w p
  obtain ⟨E₂, hE₂, hPE₂, h616⟩ := hF616 P hP hμ hQ hC hJc hO hc A₀ Ms hMs
  obtain ⟨E₃, hE₃, hPE₃, h637⟩ := hF637 P hP hμ hQ hC hJc hO hc A₀ Ms hMs
  have hgood : ∀ᵐ ω ∂P, ω ∈ Em ∧ ω ∈ Es ∧ ω ∈ E₂ ∧ ω ∈ E₃ ∧
      IsMetricConfig ω ∧ ∀ ρ ∈ slopeSet P ∩ J.int μ,
      ∀ GB ∈ ({(O.Gp ρ ω, O.Bp ρ ω), (O.Gm ρ ω, O.Bm ρ ω), (O.Gnp ρ ω, O.Bnp ρ ω),
        (O.Gnm ρ ω, O.Bnm ρ ω)} : Set ((Vertex → Ray) × (Vertex → Vertex → ℝ))),
        IsCocycle GB.2 ∧ IsDominated ω GB.2 ∧ (∀ x, GB.1 x ∈ rays ω x) ∧
          (∀ x, TightFor ω GB.2 (GB.1 x)) ∧ ∀ x k n, GB.1 (GB.1 x k) n = GB.1 x (k + n) := by
    filter_upwards [(mem_ae_iff_prob_eq_one hEm).2 hPEm, (mem_ae_iff_prob_eq_one hEs).2 hPEs,
      (mem_ae_iff_prob_eq_one hE₂).2 hPE₂, (mem_ae_iff_prob_eq_one hE₃).2 hPE₃,
      ae_isMetricConfig P hP, hF219 P hP hμ hQ hC hJc hO] with ω hm hs h2 h3 hmet hcal
    exact ⟨hm, hs, h2, h3, hmet, hcal⟩
  obtain ⟨Ω, hΩ, hPΩ, hΩgood⟩ := AnchoredExcessRedrawAux.exists_borel_full_predicate hgood
  let lo : ℝ := (j : ℝ) * δ₀ / 8
  let W : Set Config := {ω | ∃ ρ, E₀cl ω ρ ∧
    (⨆ z ∈ range (O.Gp ρ ω 0), (((passageTime ω 0 z : ℝ) - O.Bm ρ ω 0 z : ℝ) : EReal)) ∈
      Ico (lo : EReal) ((lo + δ₀ / 8 : ℝ) : EReal)}
  let A := Ω ∩ W
  have hA : MeasurableSet A := by
    have hm := hwindow (Ico (lo : EReal) ((lo + δ₀ / 8 : ℝ) : EReal)) measurableSet_Ico
    have heq : A = Ω ∩ (Em ∩ W) := by
      ext ω
      exact ⟨fun h => ⟨h.1, (hΩgood ω h.1).1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [heq]
    exact hΩ.inter hm
  have hdata (ω : Config) (ha : ω ∈ A) : ∃ ρ,
      E₀cl ω ρ ∧ (r ω = ρ ∧ g ω = O.Gp ρ ω 0 ∧ B ω = O.Bm ρ ω 0) ∧
      (lo : EReal) ≤ (⨆ k : ℕ, (((passageTime ω 0 (g ω k) : ℝ) - B ω (g ω k) : ℝ) : EReal)) ∧
      (⨆ k : ℕ, (((passageTime ω 0 (g ω k) : ℝ) - B ω (g ω k) : ℝ) : EReal)) < ((lo + δ₀ / 8 : ℝ) : EReal) := by
    obtain ⟨ρ, he, hlo, hhi⟩ := ha.2
    have he' := (hE₀cl ω ρ).1 he
    have hcoords := hsel ω (hΩgood ω ha.1).2.1 ρ he'.1 he'.2.1
    refine ⟨ρ, he, hcoords, ?_, ?_⟩
    · simpa only [hcoords.2.1, hcoords.2.2, iSup_range] using hlo
    · simpa only [hcoords.2.1, hcoords.2.2, iSup_range] using hhi
  have hmono (ω : Config) (ha : ω ∈ A) : Monotone (fun k => (passageTime ω 0 (g ω k) : ℝ) - B ω (g ω k)) := by
    obtain ⟨ρ, he, hc', _, _⟩ := hdata ω ha
    have hρ := ((hE₀cl ω ρ).1 he).2.1
    have hcal := (hΩgood ω ha.1).2.2.2.2.2
    have hray := (hcal ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (by simp)).2.2.1 0
    have hb := hcal ρ hρ (O.Gm ρ ω, O.Bm ρ ω) (by simp)
    simpa only [hc'.2.1, hc'.2.2] using
      AnchoredExcessRedrawAux.defect_mono_of_dominated_cocycle hray hb.1 hb.2.1
  have hlo : δ₀ / 4 ≤ lo := by
    have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
    dsimp [lo]
    nlinarith [hc.2.1]
  have hlarge (ω : Config) (ha : ω ∈ A) : ∃ k, δ₀ / 8 < (passageTime ω 0 (g ω k) : ℝ) - B ω (g ω k) := by
    obtain ⟨_, _, _, hl, _⟩ := hdata ω ha
    by_contra hn
    push Not at hn
    have hh : (⨆ k : ℕ, (((passageTime ω 0 (g ω k) : ℝ) - B ω (g ω k) : ℝ) : EReal)) ≤ ((δ₀ / 8 : ℝ) : EReal) :=
      iSup_le fun k => EReal.coe_le_coe_iff.mpr (hn k)
    have hh' := EReal.coe_le_coe_iff.mp (hl.trans hh)
    linarith [hc.2.1]
  obtain ⟨Cut, hCut, hPCut, hCutdef⟩ := AnchoredExcessRedrawAux.exists_defect_cutoff P hA hg hB (δ₀ / 8) hmono hlarge
  obtain ⟨L, hC0, hL, hC0meas, hPC0, hC0def⟩ := hF609 P hP hμ hc A₀ hA₀
  let N : ℕ := (max |w.1| |w.2|).toNat + p.length
  let Cn : ℕ → Set Config := fun n => if N < n then hC0 n ∩ Cut n else ∅
  have hCn (n : ℕ) : MeasurableSet (Cn n) := by
    dsimp [Cn]
    split
    · exact (hC0meas n).inter (hCut n)
    · exact MeasurableSet.empty
  have hPCn : Tendsto (fun n => P (Cn n)) atTop (𝓝 1) := by
    apply (PartB.Transfer.tendsto_measure_inter_one P hC0meas hCut hPC0 hPCut).congr'
    filter_upwards [eventually_gt_atTop N] with n hn
    simp only [Cn, ite_eq_left hn]
  have hnlarge (n : ℕ) (ω : Config) (hω : ω ∈ Cn n) : N < n ∧ ω ∈ hC0 n ∧ ω ∈ Cut n := by
    dsimp [Cn] at hω
    split at hω
    · exact ⟨‹N < n›, hω⟩
    · exact hω.elim
  let elig : ℕ → Edge → Set Config := fun n e => {ω | PartD.RayUsesEdge (g ω) e ∧
    PartB.IsBoxEdge (2 * n) e ∧ t₀ < (ω e : ℝ) ∧ (ω e : ℝ) ≤ Ms}
  have helig (n : ℕ) (e : Edge) : MeasurableSet (elig n e) := by
    have hu : MeasurableSet {ω | PartD.RayUsesEdge (g ω) e} := by
      change MeasurableSet {ω | ∃ i : ℕ, s(g ω i, g ω (i + 1)) = (e : Sym2 Vertex)}
      simp only [ofPred_exists]
      refine MeasurableSet.iUnion fun i => ?_
      exact ((Set.to_countable {v : Vertex × Vertex | s(v.1, v.2) = (e : Sym2 Vertex)}).measurableSet).preimage
        (((measurable_pi_apply i).comp hg).prodMk ((measurable_pi_apply (i + 1)).comp hg))
    exact hu.inter ((MeasurableSet.const _).inter
      ((measurableSet_lt measurable_const ((measurable_pi_apply e).coe_nnreal_real)).inter
        (measurableSet_le ((measurable_pi_apply e).coe_nnreal_real) measurable_const)))
  have hA0 : 0 < A₀ := by
    have hnn : 0 ≤ μ.1 (toPlane (1, 0)) := apply_nonneg μ.1 _
    linarith
  have hcount (n : ℕ) (ω : Config) (ha : ω ∈ A ∩ Cn n) : ∃ F : Finset Edge,
      (∀ e ∈ F, ¬ PartB.IsBoxEdge n e ∧ ω ∈ elig n e) ∧ (γ / 2) * n ≤ F.card := by
    obtain ⟨ρ, he, hcoords, _, _⟩ := hdata ω ha.1
    have hρ := ((hE₀cl ω ρ).1 he).2.1
    obtain ⟨hn, hcn, _⟩ := hnlarge n ω ha.2
    have hn0 : (0 : ℤ) < n := by exact_mod_cast (show 0 < n by omega)
    have hmet := (hΩgood ω ha.1.1).2.2.2.2.1
    have hcal := (hΩgood ω ha.1.1).2.2.2.2.2
    have hray := (hcal ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (by simp)).2.2.1 0
    obtain ⟨F, hcard, hF⟩ := hF610 ω hmet hc.1 hc.2.2.1 hA0 Ms hMs n
      (hC0def n ω hcn).2.1 (hC0def n ω hcn).2.2 (by simpa using hn0) hray
    refine ⟨F, ?_, by linarith⟩
    intro e he
    obtain ⟨hout', hin, ht, hMs', huse⟩ := hF e he
    exact ⟨hout', by simpa only [elig, mem_ofPred_eq, hcoords.2.1] using ⟨huse, hin, ht, hMs'⟩⟩
  have hanchor : ∀ ω ∈ A, ∃ ρ, IsRhoStar C J ω w p ρ ∧ ρ ∈ slopeSet P ∩ J.int μ ∧
      2 * Ms < O.Bp ρ ω w 0 - O.Bm ρ ω w 0 := by
    intro ω ha
    obtain ⟨ρ, he, _⟩ := hdata ω ha
    have he' := (hE₀cl ω ρ).1 he
    exact ⟨ρ, he'.1, he'.2.1, he'.2.2.2.2.2.1⟩
  have hmap : ∀ n e, ¬ PartB.IsBoxEdge n e → ∀ ω ∈ A ∩ Cn n ∩ elig n e, ∀ s : ℝ≥0, (s : ℝ) < t₀ - δ₀ →
      PartD.lowerEdge ω e s ∈ Ω → ∀ ρ, IsRhoStar C J ω w p ρ → ρ ∈ slopeSet P ∩ J.int μ →
        AnchoredExcessRedrawAux.outputCondition O 0 L n e (PartD.lowerEdge ω e s) ρ ∧
          (IsRhoStar C J (PartD.lowerEdge ω e s) w p ρ → PartD.lowerEdge ω e s ∉ A) := by
    intro n e hbox ω ha s hs hnew ρ' hstar hρ
    let ω' := PartD.lowerEdge ω e s
    obtain ⟨ρ, he₀, hcoords, _, hΦhi⟩ := hdata ω ha.1.1
    have he₀' := (hE₀cl ω ρ).1 he₀
    have hρeq : ρ = ρ' := AnchoredExcessRedrawAux.rhoStar_unique he₀'.1 hstar
    subst hρeq
    obtain ⟨hn, hcn, hcut⟩ := hnlarge n ω ha.1.2
    have hnorm : max |(0 : Vertex).1| |(0 : Vertex).2| + max |w.1| |w.2| + (p.length : ℤ) < (n : ℤ) := by
      have hh : (N : ℤ) < n := by exact_mod_cast hn
      have hh' : max |w.1| |w.2| ≤ ((max |w.1| |w.2|).toNat : ℤ) := by omega
      dsimp [N] at hh
      simp only [Prod.fst_zero, Prod.snd_zero, abs_zero, max_self, zero_add]
      linarith
    obtain ⟨huses, hin, ht, hMs'⟩ := ha.2
    rw [hcoords.2.1] at huses
    obtain ⟨i, hi⟩ := huses
    have hsle : s ≤ ω e := by change (s : ℝ) ≤ (ω e : ℝ); linarith [hc.2.1]
    have hd : (ω e : ℝ) - (s : ℝ) ≤ Ms := by linarith [s.coe_nonneg]
    have hδd : δ₀ < (ω e : ℝ) - (s : ℝ) := by linarith
    have hm := hΩgood ω ha.1.1.1
    have hm' := hΩgood ω' hnew
    have hsame := h616 ω hm.2.2.1 ω' hm'.2.2.1 0 w p ρ n e s hρ he₀'.1.1
      he₀'.2.2.1 he₀'.2.2.2.1 he₀'.2.2.2.2.1 he₀'.1.2.1 he₀'.2.2.2.2.2.1 hnorm rfl
      ⟨i, hi⟩ hbox hsle hd
    have hgray : O.Gp ρ ω 0 ∈ rays ω 0 := (hm.2.2.2.2.2 ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (by simp)).2.2.1 0
    have hq : max |(O.Gp ρ ω 0 (i + 1)).1| |(O.Gp ρ ω 0 (i + 1)).2| ≤ ((2 * n : ℕ) : ℤ) := by
      apply hin
      rw [← hi]
      simp
    obtain ⟨l, hl⟩ := PartA.exists_isLastVisit_of_injective (R418.isRay_injective_of_pos hm.2.2.2.2.1.1 hgray.2)
      (n := 2 * n) (by simp only [hgray.1, Prod.fst_zero, Prod.snd_zero, abs_zero, max_self]; positivity)
    have hil : i < l := by
      have hh : i + 1 ≤ l := by
        by_contra hh
        exact (not_lt_of_ge hq) (hl.2 (i + 1) (by omega))
      omega
    have hlen' : (l : ℝ) ≤ 2 * L * n := by
      have hh := hsame.2 L (hC0def n ω hcn).1 l hl.1
      push_cast at hh
      nlinarith
    have hG : O.Gp ρ (PartD.lowerEdge ω e s) 0 = O.Gp ρ ω 0 := hsame.1
    refine ⟨⟨l, ?_, hlen', ?_⟩, ?_⟩
    · simpa only [IsLastVisit, hG] using hl
    · exact ⟨i, hil, by simpa only [hG] using hi⟩
    intro hargs hA'
    obtain ⟨σ, he', hΦlo', _⟩ := hA'.2
    have he'' := (hE₀cl ω' σ).1 he'
    have heqσ := AnchoredExcessRedrawAux.rhoStar_unique he''.1 hargs
    subst σ
    have hb : δ₀ / 8 < (passageTime ω 0 (O.Gp ρ ω 0 (i + 1)) : ℝ) - O.Bm ρ ω 0 (O.Gp ρ ω 0 (i + 1)) := by
      have hcut' := hCutdef n ω ⟨ha.1.1, hcut⟩
      have hmdef := hmono ω ha.1.1
      by_cases hqout : (n : ℤ) < max |(g ω (i + 1)).1| |(g ω (i + 1)).2|
      · simpa only [hcoords.2.1, hcoords.2.2] using hcut' (i + 1) hqout
      · have hpout : (n : ℤ) < max |(g ω i).1| |(g ω i).2| := by
          by_contra hh
          apply hbox
          intro v hv
          rw [← hi] at hv
          rcases (Sym2.mem_iff.mp hv) with hv | hv
          · subst v
            simpa only [hcoords.2.1] using (not_lt.mp hh)
          · subst v
            simpa only [hcoords.2.1] using (not_lt.mp hqout)
        have hh := (hcut' i hpout).trans_le (hmdef (Nat.le_succ i))
        simpa only [hcoords.2.1, hcoords.2.2] using hh
    have hmin : δ₀ / 8 ≤ min ((ω e : ℝ) - (s : ℝ))
        ((passageTime ω 0 (O.Gp ρ ω 0 (i + 1)) : ℝ) - O.Bm ρ ω 0 (O.Gp ρ ω 0 (i + 1))) :=
      le_min (by linarith [hc.2.1]) hb.le
    have hfinite : (⨆ z ∈ range (O.Gp ρ ω 0), (((passageTime ω 0 z : ℝ) - O.Bm ρ ω 0 z : ℝ) : EReal)) ≠ ⊤ := by
      apply ne_of_lt
      have hh : (⨆ z ∈ range (O.Gp ρ ω 0), (((passageTime ω 0 z : ℝ) - O.Bm ρ ω 0 z : ℝ) : EReal)) < ((lo + δ₀ / 8 : ℝ) : EReal) := by
        simpa only [hcoords.2.1, hcoords.2.2, iSup_range] using hΦhi
      exact hh.trans (EReal.coe_lt_top _)
    have hdrop := h637 ω hm.2.2.2.1 ω' hm'.2.2.2.1 0 w p ρ n e s hρ he₀'.1.1
      he₀'.2.2.1 he₀'.2.2.2.1 he₀'.2.2.2.2.1 he₀'.1.2.1 he₀'.2.2.2.2.2.1 hnorm rfl
      ⟨i, hi⟩ hbox hsle hd i hi hfinite
    have hle : ((lo + δ₀ / 8 : ℝ) : EReal) ≤
        (⨆ z ∈ range (O.Gp ρ ω 0), (((passageTime ω 0 z : ℝ) - O.Bm ρ ω 0 z : ℝ) : EReal)) := by
      rw [EReal.coe_add]
      exact (add_le_add hΦlo' (EReal.coe_le_coe_iff.mpr hmin)).trans hdrop
    have hh : (⨆ z ∈ range (O.Gp ρ ω 0), (((passageTime ω 0 z : ℝ) - O.Bm ρ ω 0 z : ℝ) : EReal)) < ((lo + δ₀ / 8 : ℝ) : EReal) := by
      simpa only [hcoords.2.1, hcoords.2.2, iSup_range] using hΦhi
    exact (not_lt_of_ge hle hh)
  have hnull : P A = 0 := hJ P hP hμ hQ hC hJc hO hc Ms w 0 p A hA Cn hCn hPCn elig helig
    (fun _ _ ω hω => ⟨hω.2.2.1, hω.2.2.2⟩) (γ / 2) L (div_pos hc.2.2.1 (by norm_num)) hL hcount hanchor Ω hΩ hPΩ hmap
  have hsub : W ⊆ A ∪ Ωᶜ := by
    intro ω hω
    by_cases hΩω : ω ∈ Ω
    · exact Or.inl ⟨hΩω, hω⟩
    · exact Or.inr hΩω
  exact measure_mono_null hsub (by
    apply le_antisymm _ zero_le
    exact (measure_union_le A Ωᶜ).trans (by
      rw [hnull, measure_compl hΩ (measure_ne_top P _), measure_univ, hPΩ]
      simp))

end JumpSelAux

end AhlbergHoffman.A2.PartF
