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
public import AhlbergHoffman.A2.PartB.TransferAux.Output

public import AhlbergHoffman.A2.PartF.Route.GlobalCoalescence.PsiShiftWindows
public import AhlbergHoffman.A2.PartF.Stmt.Anchoring
public import AhlbergHoffman.A2.PartF.Stmt.GlobalCoalescence

/-! # The large defect windows are null, from the jump-selected count

Remote defects exceed δ₀/8 on cutoff events
whose probabilities tend to one. Resampling drops the supremum out of its
window in Case A, or destroys strict end order in Case B.

The proof is that of the earlier route with its resampling count replaced by the jump-selected count
`JumpSelAux.JumpSelectedCount`: the slope of the lowered configuration is identified by the
jump selector, and the output segment is charged by the jump selector.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
open GlobalCoalescenceAux
namespace JumpSelAux

theorem F649_of_count (hJ : JumpSelectedCount) (hF644 : Stmt.F644) (hF645 : Stmt.F645)
    (hF646 : Stmt.F646) (hF648 : Stmt.F648) (hF616 : Stmt.F616)
    (hF609 : Stmt.F609) (hF610 : Stmt.F610)
    (hF219 : Stmt.F219) (hF600 : Stmt.F600)
    (hF604 : Stmt.F604) (hF605 : Stmt.F605) (hF213 : Stmt.F213)
    (hF214 : Stmt.F214) (hF222 : Stmt.F222) : Stmt.F649 := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hJc O hO t₀ δ₀ γ hc A₀ Ms hMs hA₀ x y w p j hj Encl hEncl
  have hMs0 : 0 ≤ Ms := by
    rw [hMs, Mstar]
    have ht : 0 < t₀ := hc.1
    linarith [le_max_left t₀ (4 * A₀ / γ)]
  obtain ⟨Em, hEm, hPEm, _, hphi, _, _⟩ := hF644 P hP hμ hQ hC hJc hO hc A₀ Ms hMs x y w p Encl hEncl
  obtain ⟨Es, hEs, hPEs, _, g, B, hg, hB, hsel⟩ :=
    exists_selected_noncoalescence_coordinates hF604 hF605 hF213 hF214 hF222 P hP hμ hQ hC hJc hO x y w p
  obtain ⟨E₂, hE₂, hPE₂, h616⟩ := hF616 P hP hμ hQ hC hJc hO hc A₀ Ms hMs
  obtain ⟨E₃, hE₃, hPE₃, h648⟩ := hF648 P hP hμ hQ hC hJc hO hc A₀ Ms hMs
  obtain ⟨E₄, hE₄, hPE₄, h645⟩ := hF645 P hP hμ hQ hC hJc hO
  obtain ⟨E₅, hE₅, hPE₅, h646⟩ := hF646 P hP hμ hQ hC hJc hO hc A₀ Ms hMs
  have hgood : ∀ᵐ ω ∂P, ω ∈ Em ∧ ω ∈ Es ∧ ω ∈ E₂ ∧ ω ∈ E₃ ∧
      ω ∈ E₄ ∧ ω ∈ E₅ ∧ IsMetricConfig ω ∧
      (∀ ρ ∈ slopeSet P ∩ J.int μ, ∀ z, O.Gp ρ ω z ∈ rays ω z) ∧
      (∀ z ρ, (IsAnchoredLeft P μ J O Ms ω z ρ ∨ IsAnchoredRight P μ J O Ms ω z ρ) →
        ρ ∈ accRight μ (slopeSet P) Q J) := by
    filter_upwards [(mem_ae_iff_prob_eq_one hEm).2 hPEm, (mem_ae_iff_prob_eq_one hEs).2 hPEs,
      (mem_ae_iff_prob_eq_one hE₂).2 hPE₂, (mem_ae_iff_prob_eq_one hE₃).2 hPE₃,
      (mem_ae_iff_prob_eq_one hE₄).2 hPE₄, (mem_ae_iff_prob_eq_one hE₅).2 hPE₅,
      ae_isMetricConfig P hP, hF219 P hP hμ hQ hC hJc hO,
      hF600 P hP hμ hQ hC hJc hO Ms hMs0] with ω hm hs h2 h3 h4 h5 hmet hcal hacc
    refine ⟨hm, hs, h2, h3, h4, h5, hmet, ?_, ?_⟩
    · intro ρ hρ z
      exact (hcal ρ hρ (O.Gp ρ ω, O.Bp ρ ω) (by simp)).2.2.1 z
    · intro z ρ ha
      exact (hacc z ρ ha).2.2.2.2
  obtain ⟨Ω, hΩ, hPΩ, hΩgood⟩ := AnchoredExcessRedrawAux.exists_borel_full_predicate hgood
  let lo : ℝ := (j : ℝ) * δ₀ / 8
  let W : Set Config := {ω | ∃ (ρ : Slope) (B₂ : Vertex → Vertex → ℝ), Encl ω ρ ∧
    IsBusemann ω (O.Gp ρ ω y) B₂ ∧
    (⨆ z ∈ range (O.Gp ρ ω x), (((passageTime ω x z : ℝ) - B₂ x z : ℝ) : EReal)) ∈
      Ico (lo : EReal) ((lo + δ₀ / 8 : ℝ) : EReal)}
  let A := Ω ∩ W
  have hA : MeasurableSet A := by
    have hm := hphi (Ico (lo : EReal) ((lo + δ₀ / 8 : ℝ) : EReal)) measurableSet_Ico
    have heq : A = Ω ∩ (Em ∩ W) := by
      ext ω
      exact ⟨fun h => ⟨h.1, (hΩgood ω h.1).1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [heq]
    exact hΩ.inter hm
  have hdata (ω : Config) (ha : ω ∈ A) : ∃ (ρ : Slope) (B₂ : Vertex → Vertex → ℝ),
      Encl ω ρ ∧ IsBusemann ω (O.Gp ρ ω y) B₂ ∧
      (g ω = O.Gp ρ ω x ∧ B ω = B₂ x) ∧
      (lo : EReal) ≤ (⨆ z ∈ range (O.Gp ρ ω x), (((passageTime ω x z : ℝ) - B₂ x z : ℝ) : EReal)) ∧
      (⨆ z ∈ range (O.Gp ρ ω x), (((passageTime ω x z : ℝ) - B₂ x z : ℝ) : EReal)) < ((lo + δ₀ / 8 : ℝ) : EReal) := by
    obtain ⟨ρ, B₂, he, hb, hφ, hψ⟩ := ha.2
    have he' := (hEncl ω ρ).1 he
    have hh := hsel ω (hΩgood ω ha.1).2.1 ρ he'.1 he'.2.1
    exact ⟨ρ, B₂, he, hb, ⟨hh.2.1, hh.2.2 B₂ hb⟩, hφ, hψ⟩
  have hmono (ω : Config) (ha : ω ∈ A) : Monotone (fun k => (passageTime ω x (g ω k) : ℝ) - B ω (g ω k)) := by
    obtain ⟨ρ, B₂, he, hb, hcoords, _, _⟩ := hdata ω ha
    have hρ := ((hEncl ω ρ).1 he).2.1
    have hray := (hΩgood ω ha.1).2.2.2.2.2.2.2.1 ρ hρ x
    simpa only [hcoords.1, hcoords.2] using
      AnchoredExcessRedrawAux.defect_mono_of_dominated_cocycle hray
        (R418.isBusemann_add hb) (R418.isBusemann_abs_le hb)
  have hlo : δ₀ / 4 ≤ lo := by
    have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
    dsimp [lo]
    nlinarith [hc.2.1]
  have hlarge (ω : Config) (ha : ω ∈ A) : ∃ k, δ₀ / 8 < (passageTime ω x (g ω k) : ℝ) - B ω (g ω k) := by
    obtain ⟨ρ, B₂, _, _, hcoords, hl, _⟩ := hdata ω ha
    by_contra hn
    push Not at hn
    have hh : (⨆ z ∈ range (O.Gp ρ ω x), (((passageTime ω x z : ℝ) - B₂ x z : ℝ) : EReal)) ≤ ((δ₀ / 8 : ℝ) : EReal) := by
      rw [iSup_range]
      refine iSup_le fun k => EReal.coe_le_coe_iff.mpr ?_
      simpa only [hcoords.1, hcoords.2] using hn k
    have hh' := EReal.coe_le_coe_iff.mp (hl.trans hh)
    linarith [hc.2.1]
  obtain ⟨Cut, hCut, hPCut, hCutdef⟩ := exists_noncoalescence_defect_cutoff P x hA hg hB (δ₀ / 8) hmono hlarge
  obtain ⟨L, hC0, hL, hC0meas, hPC0, hC0def⟩ := hF609 P hP hμ hc A₀ hA₀
  let N : ℕ := (max |w.1| |w.2|).toNat + p.length + (max |x.1| |x.2|).toNat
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
    obtain ⟨ρ, B₂, he, _, hcoords, _, _⟩ := hdata ω ha.1
    have hρ := ((hEncl ω ρ).1 he).2.1
    obtain ⟨hn, hcn, _⟩ := hnlarge n ω ha.2
    have hmet := (hΩgood ω ha.1.1).2.2.2.2.2.2.1
    have hray := (hΩgood ω ha.1.1).2.2.2.2.2.2.2.1 ρ hρ x
    obtain ⟨F, hcard, hF⟩ := hF610 ω hmet hc.1 hc.2.2.1 hA0 Ms hMs n
      (hC0def n ω hcn).2.1 (hC0def n ω hcn).2.2 (by
        have hh : (N : ℤ) < n := by exact_mod_cast hn
        have hnorm : max |x.1| |x.2| ≤ ((max |x.1| |x.2|).toNat : ℤ) := by omega
        dsimp [N] at hh
        omega) hray
    refine ⟨F, ?_, by linarith⟩
    intro e he
    obtain ⟨hout', hin, ht, hMs', huse⟩ := hF e he
    exact ⟨hout', by simpa only [elig, mem_ofPred_eq, hcoords.1] using ⟨huse, hin, ht, hMs'⟩⟩
  have hmap : ∀ (n : ℕ) (e : Edge), ¬ PartB.IsBoxEdge n e → ∀ ω ∈ A ∩ Cn n ∩ elig n e,
      ∀ s : ℝ≥0, (s : ℝ) < t₀ - δ₀ → PartD.lowerEdge ω e s ∈ Ω →
      ∀ ρ₁, IsRhoStar C J ω w p ρ₁ → ρ₁ ∈ slopeSet P ∩ J.int μ →
        AnchoredExcessRedrawAux.outputCondition O x L n e (PartD.lowerEdge ω e s) ρ₁ ∧
          (IsRhoStar C J (PartD.lowerEdge ω e s) w p ρ₁ → PartD.lowerEdge ω e s ∉ A) := by
    intro n e hbox ω ha s hs hnew ρ₁ hρ₁ _
    let ω' := PartD.lowerEdge ω e s
    obtain ⟨ρ, B₂, he₀, hB₂, hcoords, _, hΦhi⟩ := hdata ω ha.1.1
    have he₀' := (hEncl ω ρ).1 he₀
    have hρρ : ρ = ρ₁ := (AnchoredExcessRedrawAux.rhoStar_unique hρ₁ he₀'.1).symm
    subst hρρ
    have hρ := he₀'.2.1
    obtain ⟨hn, hcn, hcut⟩ := hnlarge n ω ha.1.2
    have hnorm : max |x.1| |x.2| + max |w.1| |w.2| + (p.length : ℤ) < (n : ℤ) := by
      have hh : (N : ℤ) < n := by exact_mod_cast hn
      have hh' : max |w.1| |w.2| ≤ ((max |w.1| |w.2|).toNat : ℤ) := by omega
      dsimp [N] at hh
      have hx : max |x.1| |x.2| ≤ ((max |x.1| |x.2|).toNat : ℤ) := by omega
      omega
    obtain ⟨huses, hin, ht, hMs'⟩ := ha.2
    rw [hcoords.1] at huses
    obtain ⟨i, hi⟩ := huses
    have hsle : s ≤ ω e := by change (s : ℝ) ≤ (ω e : ℝ); linarith [hc.2.1]
    have hd : (ω e : ℝ) - (s : ℝ) ≤ Ms := by linarith [s.coe_nonneg]
    have hδd : δ₀ < (ω e : ℝ) - (s : ℝ) := by linarith
    have hm := hΩgood ω ha.1.1.1
    have hm' := hΩgood ω' hnew
    have hsame := h616 ω hm.2.2.1 ω' hm'.2.2.1 x w p ρ n e s hρ he₀'.1.1
      he₀'.2.2.1 he₀'.2.2.2.1 he₀'.2.2.2.2.1 he₀'.1.2.1 he₀'.2.2.2.2.2.1 hnorm rfl
      ⟨i, hi⟩ hbox hsle hd
    have hgray : O.Gp ρ ω x ∈ rays ω x := hm.2.2.2.2.2.2.2.1 ρ hρ x
    have hq : max |(O.Gp ρ ω x (i + 1)).1| |(O.Gp ρ ω x (i + 1)).2| ≤ ((2 * n : ℕ) : ℤ) := by
      apply hin
      rw [← hi]
      simp
    obtain ⟨l, hl⟩ := PartA.exists_isLastVisit_of_injective (R418.isRay_injective_of_pos hm.2.2.2.2.2.2.1.1 hgray.2)
      (n := 2 * n) (by
        rw [hgray.1]
        have hh : (N : ℤ) < n := by exact_mod_cast hn
        have hx : max |x.1| |x.2| ≤ ((max |x.1| |x.2|).toNat : ℤ) := by omega
        dsimp [N] at hh
        omega)
    have hil : i < l := by
      have hh : i + 1 ≤ l := by
        by_contra hh
        exact (not_lt_of_ge hq) (hl.2 (i + 1) (by omega))
      omega
    have hlen' : (l : ℝ) ≤ 2 * L * n := by
      have hh := hsame.2 L (hC0def n ω hcn).1 l hl.1
      push_cast at hh
      nlinarith
    have hS : AnchoredExcessRedrawAux.outputCondition O x L n e ω' ρ := by
      refine ⟨l, ?_, hlen', ?_⟩
      · simpa only [IsLastVisit, hsame.1] using hl
      · exact ⟨i, hil, by simpa only [hsame.1] using hi⟩
    have hnotA : IsRhoStar C J ω' w p ρ → ω' ∉ A := by
      intro hargs hA'
      obtain ⟨σ, B₃, he', hB₃, hΦlo', _⟩ := hA'.2
      have he'' := (hEncl ω' σ).1 he'
      have heqσ := AnchoredExcessRedrawAux.rhoStar_unique he''.1 hargs
      subst σ
      have hanch : IsAnchoredLeft P μ J O Ms ω x ρ := by
        refine ⟨hρ.1, hρ.2, w, ?_, he₀'.2.2.2.2.2.1⟩
        intro hh
        apply he₀'.2.2.2.1
        rw [hh, he₀'.2.2.1]
      have hacc := hm.2.2.2.2.2.2.2.2 x ρ (Or.inl hanch)
      rcases edge_use_or_avoiding_sequence hacc (fun q => C.G q ω' y) e with hb | haSeq
      · exact (h645 ω' hm'.2.2.2.2.1 ρ x y e hacc
          (by simpa only [hsame.1] using (show PartD.RayUsesEdge (O.Gp ρ ω x) e from ⟨i, hi⟩)) hb).2 he''.2.2.2.2.2.2
      · have hst := h646 ω hm.2.2.2.2.2.1 ω' hm'.2.2.2.2.2.1 x w p ρ n e s hρ he₀'.1.1
          he₀'.2.2.1 he₀'.2.2.2.1 he₀'.2.2.2.2.1 he₀'.1.2.1 he₀'.2.2.2.2.2.1 hnorm rfl
          ⟨i, hi⟩ hbox hsle hd y he₀'.2.2.2.2.2.2 haSeq
        have hB₃old : IsBusemann ω' (O.Gp ρ ω y) B₃ := by rwa [hst.1] at hB₃
        have hb : δ₀ / 8 < (passageTime ω x (O.Gp ρ ω x (i + 1)) : ℝ) - B₂ x (O.Gp ρ ω x (i + 1)) := by
          have hcut' := hCutdef n ω ⟨ha.1.1, hcut⟩
          have hmdef := hmono ω ha.1.1
          by_cases hqout : (n : ℤ) < max |(g ω (i + 1)).1| |(g ω (i + 1)).2|
          · simpa only [hcoords.1, hcoords.2] using hcut' (i + 1) hqout
          · have hpout : (n : ℤ) < max |(g ω i).1| |(g ω i).2| := by
              by_contra hh
              apply hbox
              intro v hv
              rw [← hi] at hv
              rcases (Sym2.mem_iff.mp hv) with hv | hv
              · subst v
                simpa only [hcoords.1] using (not_lt.mp hh)
              · subst v
                simpa only [hcoords.1] using (not_lt.mp hqout)
            have hh := (hcut' i hpout).trans_le (hmdef (Nat.le_succ i))
            simpa only [hcoords.1, hcoords.2] using hh
        have hmin : δ₀ / 8 ≤ min ((ω e : ℝ) - (s : ℝ))
            ((passageTime ω x (O.Gp ρ ω x (i + 1)) : ℝ) - B₂ x (O.Gp ρ ω x (i + 1))) :=
          le_min (by linarith [hc.2.1]) hb.le
        have hdrop := h648 ω hm.2.2.2.1 ω' hm'.2.2.2.1 x w p ρ n e s hρ he₀'.1.1
          he₀'.2.2.1 he₀'.2.2.2.1 he₀'.2.2.2.2.1 he₀'.1.2.1 he₀'.2.2.2.2.2.1 hnorm rfl
          ⟨i, hi⟩ hbox hsle hd y he₀'.2.2.2.2.2.2 haSeq B₂ B₃ hB₂ hB₃old i hi
        have hle : ((lo + δ₀ / 8 : ℝ) : EReal) ≤
            (⨆ z ∈ range (O.Gp ρ ω x), (((passageTime ω x z : ℝ) - B₂ x z : ℝ) : EReal)) := by
          rw [EReal.coe_add]
          exact (add_le_add hΦlo' (EReal.coe_le_coe_iff.mpr hmin)).trans hdrop
        exact not_lt_of_ge hle hΦhi
    exact ⟨hS, hnotA⟩
  have hnull : P A = 0 := hJ P hP hμ hQ hC hJc hO hc Ms w x p A hA Cn hCn hPCn elig helig
    (fun _ _ _ hω => ⟨hω.2.2.1, hω.2.2.2⟩) (γ / 2) L (div_pos hc.2.2.1 (by norm_num)) hL hcount
    (fun ω hω => by
      obtain ⟨ρ, -, he, -⟩ := hdata ω hω
      have he' := (hEncl ω ρ).1 he
      exact ⟨ρ, he'.1, he'.2.1, he'.2.2.2.2.2.1⟩)
    Ω hΩ hPΩ hmap
  have hsub : W ⊆ A ∪ Ωᶜ := by
    intro ω hω
    by_cases hΩω : ω ∈ Ω
    · exact Or.inl ⟨hΩω, hω⟩
    · exact Or.inr hΩω
  have hW : P W = 0 := measure_mono_null hsub (by
    apply le_antisymm _ zero_le
    exact (measure_union_le A Ωᶜ).trans (by
      rw [hnull, measure_compl hΩ (measure_ne_top P _), measure_univ, hPΩ]
      simp))

  exact hW

end JumpSelAux

end AhlbergHoffman.A2.PartF
