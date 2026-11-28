/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Stmt.Qbi
public import AhlbergHoffman.A2.PartF.Stmt.Chart
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartA.RealizedSlopesAuxMain
public import AhlbergHoffman.Bigeo.Core.Paths

/-!
# Compactness with a prescribed prefix

Intersect the directed compact families over all
rational bins, retaining a finite forward or backward coordinate window.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace PalmSystemAux

private theorem prefix_eq_iff (q : ℤ → Vertex) (φ : ℕ → ℤ) (p : List Vertex) :
    PartD.pathPrefix (fun n => q (φ n)) p.length = p ↔
      ∀ i (hi : i < p.length), q (φ (i + 1)) = p[i] := by
  constructor
  · intro h i hi
    have := congrArg (fun l : List Vertex => l[i]?) h
    simpa [PartD.pathPrefix, List.getElem?_range hi, List.getElem?_eq_getElem hi] using this
  · intro h
    apply List.ext_getElem
    · simp [PartD.pathPrefix]
    · intro i hi hj
      simpa only [PartD.getElem_pathPrefix] using h i hj

private theorem prefix_closed (φ : ℕ → ℤ) (p : List Vertex) :
    IsClosed {q : ℤ → Vertex | PartD.pathPrefix (fun n => q (φ n)) p.length = p} := by
  simp_rw [prefix_eq_iff]
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun hi =>
    isClosed_eq (continuous_apply (φ (i + 1))) continuous_const

private theorem qbi_mono {ω : Config} {x : Vertex} {I K : Set Slope}
    (h : I ⊆ K) : Qbi₀ ω x I ⊆ Qbi₀ ω x K := by
  rintro q ⟨h0, hi, hb, ⟨r, hr, hl⟩, hp⟩
  exact ⟨h0, hi, hb, ⟨r, h hr, hl⟩, hp⟩

private theorem exists_Qbi_prefix {μ : PlaneNorm} {D Q : Set Slope} {J : Chart}
    {ω : Config} {ρ : Slope} (hρ : ρ ∈ J.int μ)
    (ha : ∀ ε > 0, ∃ q ∈ Q ∩ J.arc μ, Chart.r ρ - ε < Chart.r q ∧ Chart.r q < Chart.r ρ)
    (hb : ∀ ε > 0, ∃ q ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r q ∧ Chart.r q < Chart.r ρ + ε)
    (hc : ∀ a b, IsRationalBin μ Q J a b → IsCompact (Qbi₀ ω 0 (J.openBin μ a b)))
    (hs : bigeoSlopes ω 0 ⊆ D)
    (hinter : {σ | σ ∈ D ∧ ∀ a ∈ Q ∩ J.arc μ,
      ∀ b ∈ Q ∩ J.arc μ, Chart.r a < Chart.r ρ → Chart.r ρ < Chart.r b →
      σ ∈ J.openBin μ a b} = {ρ})
    (φ : ℕ → ℤ) (p : List Vertex)
    (hn : ∀ a b, a ∈ Q ∩ J.arc μ → b ∈ Q ∩ J.arc μ →
      Chart.r a < Chart.r ρ → Chart.r ρ < Chart.r b →
      ∃ q ∈ Qbi₀ ω 0 (J.openBin μ a b), PartD.pathPrefix (fun n => q (φ n)) p.length = p) :
    ∃ q ∈ Qbi₀ ω 0 (J.int μ), BusemannLinearTo ω (fun n : ℕ => q n) ρ ∧
      PartD.pathPrefix (fun n => q (φ n)) p.length = p := by
  classical
  have hal : ∀ ε > 0, ∃ q ∈ Q ∩ J.arc μ,
      Chart.r ρ - ε < Chart.r q ∧ Chart.r q < Chart.r ρ := ha
  let B := {ab : Slope × Slope // ab.1 ∈ Q ∩ J.arc μ ∧ ab.2 ∈ Q ∩ J.arc μ ∧
    Chart.r ab.1 < Chart.r ρ ∧ Chart.r ρ < Chart.r ab.2}
  obtain ⟨a, ha, -, har⟩ := hal 1 zero_lt_one
  obtain ⟨b, hb, hrb, -⟩ := hb 1 zero_lt_one
  have : Nonempty B := ⟨⟨(a, b), ha, hb, har, hrb⟩⟩
  let T (ab : B) : Set (ℤ → Vertex) := Qbi₀ ω 0 (J.openBin μ ab.1.1 ab.1.2) ∩
    {q | PartD.pathPrefix (fun n => q (φ n)) p.length = p}
  have htc (ab : B) : IsCompact (T ab) :=
    (hc ab.1.1 ab.1.2 ⟨ab.2.1.1, ab.2.1.2, ab.2.2.1.1, ab.2.2.1.2,
      ab.2.2.2.1.trans ab.2.2.2.2⟩).inter_right (prefix_closed φ p)
  have htd : Directed (· ⊇ ·) T := by
    intro u v
    let a := if Chart.r u.1.1 ≤ Chart.r v.1.1 then v.1.1 else u.1.1
    let b := if Chart.r u.1.2 ≤ Chart.r v.1.2 then u.1.2 else v.1.2
    have ham : a ∈ Q ∩ J.arc μ := by
      dsimp [a]
      split
      · exact v.2.1
      · exact u.2.1
    have hbm : b ∈ Q ∩ J.arc μ := by
      dsimp [b]
      split
      · exact u.2.2.1
      · exact v.2.2.1
    have har : Chart.r a < Chart.r ρ := by
      dsimp [a]
      split
      · exact v.2.2.2.1
      · exact u.2.2.2.1
    have hrb : Chart.r ρ < Chart.r b := by
      dsimp [b]
      split
      · exact u.2.2.2.2
      · exact v.2.2.2.2
    refine ⟨⟨(a, b), ham, hbm, har, hrb⟩, ?_, ?_⟩
    all_goals
      rintro q ⟨hq, hp⟩
      refine ⟨qbi_mono (I := J.openBin μ a b) (by
        intro σ hσ
        refine ⟨hσ.1, ?_, ?_⟩
        · dsimp [a] at hσ; split_ifs at hσ <;> simp_all only <;> linarith [hσ.2.1]
        · dsimp [b] at hσ; split_ifs at hσ <;> simp_all only <;> linarith [hσ.2.2]) hq, hp⟩
  obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T htd
    (fun ab => hn _ _ ab.2.1 ab.2.2.1 ab.2.2.2.1 ab.2.2.2.2)
    htc (fun ab => (htc ab).isClosed)
  have hall : ∀ ab : B, q ∈ T ab := fun ab => mem_iInter.mp hq ab
  let ab : B := Classical.choice inferInstance
  obtain ⟨h0, hi, hg, ⟨σ, hσ, hl⟩, hp⟩ := (hall ab).1
  have hσD := hs ⟨q, hi, hg, h0, hl⟩
  have he : σ = ρ := by
    have hm : σ ∈ {ρ} := hinter ▸ (show σ ∈ {σ | σ ∈ D ∧
      ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ,
      Chart.r a < Chart.r ρ → Chart.r ρ < Chart.r b → σ ∈ J.openBin μ a b} from by
      refine ⟨hσD, ?_⟩
      intro a ha b hb har hrb
      obtain ⟨τ, hτ, ht⟩ := (hall ⟨(a, b), ha, hb, har, hrb⟩).1.2.2.2.1
      have he := PartA.busemannLinearTo_unique hl ht
      exact he ▸ hτ)
    exact hm
  subst σ
  exact ⟨q, ⟨h0, hi, hg, ⟨ρ, hρ, hl⟩, hp⟩, hl, (hall ab).2⟩

private theorem simple_prefix {g : Ray} (h0 : g 0 = 0) (hi : Function.Injective g)
    (ha : ∀ n, grid.Adj (g n) (g (n + 1))) (m : ℕ) :
    IsSimplePathFrom 0 (PartD.pathPrefix g m) := by
  have he : g 0 :: PartD.pathPrefix g m = (List.range (m + 1)).map g := by
    rw [List.range_succ_eq_map]
    simp [PartD.pathPrefix, List.map_map, Function.comp_def]
  unfold IsSimplePathFrom
  rw [← h0, he]
  constructor
  · exact List.nodup_range.map hi
  · rw [List.isChain_map, List.isChain_range_succ]
    exact fun n _ => ha n

private theorem prefix_agree_at {g h : Ray} {m i : ℕ} (hi : 0 < i) (him : i ≤ m)
    (he : PartD.pathPrefix g m = PartD.pathPrefix h m) : g i = h i := by
  have hm : i - 1 < m := by omega
  have hh := congrArg (fun p : List Vertex => p[i - 1]?) he
  have hi' : i - 1 + 1 = i := by omega
  simpa [PartD.pathPrefix, List.getElem?_range hm, hi'] using hh

private theorem exists_distinct_prefix {g a b : Ray} (h0a : g 0 = a 0) (h0b : g 0 = b 0)
    (ha : g ≠ a) (hb : g ≠ b) : ∃ m : ℕ, 1 ≤ m ∧
      PartD.pathPrefix g m ≠ PartD.pathPrefix a m ∧
      PartD.pathPrefix g m ≠ PartD.pathPrefix b m := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
  have hip : 0 < i := by
    by_contra h
    have he : i = 0 := by omega
    subst i
    exact hi h0a
  have hjp : 0 < j := by
    by_contra h
    have he : j = 0 := by omega
    subst j
    exact hj h0b
  exact ⟨max i j, by omega,
    fun he => hi (prefix_agree_at hip (le_max_left _ _) he),
    fun he => hj (prefix_agree_at hjp (le_max_right _ _) he)⟩

private theorem prefix_characterization {μ : PlaneNorm} {D Q : Set Slope} {J : Chart}
    {ω : Config} {ρ : Slope} (hρ : ρ ∈ J.int μ)
    (ha : ∀ ε > 0, ∃ q ∈ Q ∩ J.arc μ, Chart.r ρ - ε < Chart.r q ∧ Chart.r q < Chart.r ρ)
    (hb : ∀ ε > 0, ∃ q ∈ Q ∩ J.arc μ, Chart.r ρ < Chart.r q ∧ Chart.r q < Chart.r ρ + ε)
    (hc : ∀ a b, IsRationalBin μ Q J a b → IsCompact (Qbi₀ ω 0 (J.openBin μ a b)))
    (hs : bigeoSlopes ω 0 ⊆ D)
    (hinter : {σ | σ ∈ D ∧ ∀ a ∈ Q ∩ J.arc μ, ∀ b ∈ Q ∩ J.arc μ,
      Chart.r a < Chart.r ρ → Chart.r ρ < Chart.r b → σ ∈ J.openBin μ a b} = {ρ})
    (φ : ℕ → ℤ) (hφ : Function.Injective φ) (hφ0 : φ 0 = 0)
    (hadj : ∀ q ∈ Qbi₀ ω 0 (J.int μ), ∀ n, grid.Adj (q (φ n)) (q (φ (n + 1))))
    (a b : Ray) (ha0 : a 0 = 0) (hb0 : b 0 = 0) :
    (∃ q ∈ Qbi₀ ω 0 (J.int μ), BusemannLinearTo ω (fun n : ℕ => q n) ρ ∧
      (fun n => q (φ n)) ∉ ({a, b} : Set Ray)) ↔
    ∃ (m : ℕ) (p : List Vertex), 1 ≤ m ∧ p.length = m ∧ IsSimplePathFrom 0 p ∧
      p ≠ PartD.pathPrefix a m ∧ p ≠ PartD.pathPrefix b m ∧
      ∀ q₁ q₂, q₁ ∈ Q ∩ J.arc μ → q₂ ∈ Q ∩ J.arc μ →
      Chart.r q₁ < Chart.r ρ → Chart.r ρ < Chart.r q₂ →
      ∃ q ∈ Qbi₀ ω 0 (J.openBin μ q₁ q₂), PartD.pathPrefix (fun n => q (φ n)) m = p := by
  constructor
  · rintro ⟨q, hq, hl, hn⟩
    have hroot : q (φ 0) = 0 := by rw [hφ0]; exact Qbi.zero hq
    have hna : (fun n => q (φ n)) ≠ a := fun he => hn (by simp [he])
    have hnb : (fun n => q (φ n)) ≠ b := fun he => hn (by simp [he])
    obtain ⟨m, hm, hma, hmb⟩ := exists_distinct_prefix (hroot.trans ha0.symm)
      (hroot.trans hb0.symm) hna hnb
    refine ⟨m, PartD.pathPrefix (fun n => q (φ n)) m, hm, by simp,
      simple_prefix hroot ((Qbi.injective hq).comp hφ) (hadj q hq) m, hma, hmb, ?_⟩
    intro q₁ q₂ hq₁ hq₂ h₁ h₂
    refine ⟨q, ⟨Qbi.zero hq, Qbi.injective hq, Qbi.isBigeodesic hq,
      ⟨ρ, ⟨Chart.int_subset_arc μ J hρ, h₁, h₂⟩, hl⟩, by simp [PartD.pathPrefix]⟩, rfl⟩
  · rintro ⟨m, p, hm, hlen, hp, hpa, hpb, hn⟩
    obtain ⟨q, hq, hl, hpre⟩ := exists_Qbi_prefix hρ ha hb hc hs hinter φ p (by
      simpa only [hlen] using hn)
    refine ⟨q, hq, hl, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · intro he
      apply hpa
      simpa only [he, hlen] using hpre.symm
    · intro he
      apply hpb
      simpa only [he, hlen] using hpre.symm

end PalmSystemAux

/-- The prefix characterization, with all additional inputs explicit. -/
theorem Route.F514 (hF301 : Stmt.F301) (hF304 : Stmt.F304) (hF213 : Stmt.F213)
    (hF203 : Stmt.F203) (hF219 : Stmt.F219) : Stmt.F514 := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀
  have hcomp : ∀ᵐ ω ∂P, ∀ a ∈ Q, ∀ b ∈ Q, IsRationalBin μ Q J a b →
      IsCompact (Qbi₀ ω 0 (J.openBin μ a b)) := by
    apply (ae_ball_iff hQ.2.1).mpr
    intro a ha
    apply (ae_ball_iff hQ.2.1).mpr
    intro b hb
    by_cases hbin : IsRationalBin μ Q J a b
    · filter_upwards [hF301 P hP hμ hQ hC hJ.isChartArc hbin] with ω h _
      exact h 0 [] (by simp [IsSimplePathFrom])
    · exact Filter.Eventually.of_forall fun _ h => (hbin h).elim
  filter_upwards [hcomp, hF203 P hP hμ hQ, hF219 P hP hμ hQ hC hJ hO] with ω hcomp hs ho ρ hz
  have hρ : ρ ∈ J.int μ := hz.1
  obtain ⟨_, e, he, ht, q, hq, hl, hu⟩ := hz.2.2
  have hsm : ρ ∈ smoothSlopes μ (slopeSet P) Q :=
    hs 0 ⟨q, Qbi.injective hq, Qbi.isBigeodesic hq, Qbi.zero hq, hl⟩
  have hρD : ρ ∈ slopeSet P := hsm.1
  have hacc := (hF213 P hP hμ hQ hJ.isChartArc).1 ⟨hsm, hρ⟩
  have hinter := (hF304 P hP hμ hQ hJ.isChartArc hρ).1 hρD
  have hcompact (a b : Slope) (hbin : IsRationalBin μ Q J a b) :=
    hcomp a hbin.1 b hbin.2.2.1 hbin
  have hsD : bigeoSlopes ω 0 ⊆ slopeSet P := fun _ h => (hs 0 h).1
  have hroot (GB : (Vertex → Ray) × (Vertex → Vertex → ℝ))
      (hGB : GB ∈ ({(O.Gp ρ ω, O.Bp ρ ω), (O.Gm ρ ω, O.Bm ρ ω),
        (O.Gnp ρ ω, O.Bnp ρ ω), (O.Gnm ρ ω, O.Bnm ρ ω)} :
          Set ((Vertex → Ray) × (Vertex → Vertex → ℝ)))) : GB.1 0 0 = 0 :=
    ((ho ρ ⟨hρD, hρ⟩ GB hGB).2.2.1 0).1
  have hp := PalmSystemAux.prefix_characterization hρ hacc.1.2.2 hacc.2.2.2 hcompact hsD hinter
    (fun n : ℕ => (n : ℤ)) Nat.cast_injective (by simp)
    (fun q hq n => by simpa using (Qbi.isBigeodesic hq 0).1 n)
    (O.Gp ρ ω 0) (O.Gm ρ ω 0)
    (hroot (O.Gp ρ ω, O.Bp ρ ω) (by simp))
    (hroot (O.Gm ρ ω, O.Bm ρ ω) (by simp))
  have hm := PalmSystemAux.prefix_characterization hρ hacc.1.2.2 hacc.2.2.2 hcompact hsD hinter
    (fun n : ℕ => -(n : ℤ)) (neg_injective.comp Nat.cast_injective) (by simp)
    (fun q hq n => by simpa [Bigeo.lowerArm] using (Bigeo.isRay_lowerArm (Qbi.isBigeodesic hq)).1 n)
    (O.Gnp ρ ω 0) (O.Gnm ρ ω 0)
    (hroot (O.Gnp ρ ω, O.Bnp ρ ω) (by simp))
    (hroot (O.Gnm ρ ω, O.Bnm ρ ω) (by simp))
  constructor
  · constructor
    · intro h
      obtain ⟨m, p, hm, hlen, hsimple, hpa, hpb, hn⟩ := hp.mp h.2
      refine ⟨m, p, hm, hlen, hsimple, hpa, hpb, ?_⟩
      intro a b ha hb har hrb
      obtain ⟨q, hq, hpre⟩ := hn a b ha hb har hrb
      exact ⟨q, Qbi.zero hq, Qbi.injective hq, Qbi.isBigeodesic hq, hq.2.2.2.1,
        by simpa only [hlen] using hpre⟩
    · rintro ⟨m, p, hm, hlen, hsimple, hpa, hpb, hn⟩
      refine ⟨hz, hp.mpr ⟨m, p, hm, hlen, hsimple, hpa, hpb, ?_⟩⟩
      intro a b ha hb har hrb
      obtain ⟨q, hq⟩ := hn a b ha hb har hrb
      exact ⟨q, ⟨Qbi.zero hq, Qbi.injective hq, Qbi.isBigeodesic hq, hq.2.2.2.1,
        by simp [PartD.pathPrefix]⟩, by simpa only [hlen] using hq.2.2.2.2⟩
  · exact ⟨fun h => hm.mp h.2, fun h => ⟨hz, hm.mpr h⟩⟩

end AhlbergHoffman.A2.PartF
