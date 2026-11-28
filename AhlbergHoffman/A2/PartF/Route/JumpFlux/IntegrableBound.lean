/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.JumpFlux
public import AhlbergHoffman.A2.PartF.Stmt.OneSidedLimits
public import AhlbergHoffman.A2.PartF.Stmt.ConeConfinement
public import AhlbergHoffman.A2.PartF.Route.Chart.ArcCoverEvent
public import AhlbergHoffman.A2.PartF.Route.OneSidedLimits.LimitsExistVariation

/-!
# The total variation bound for the jumps

Part (1) of the summability of the flux: deterministic lemmas.
For one configuration at which the variation bound of the canonical cocycles and the
oscillation formula for the jumps hold, any finite family of jump slopes has total jump
`≤ 4 T(x, y)`. Each jump `d` exceeding `ε` produces a pair of slopes `q₁ < q₂` of `Q ∩ J` inside a
prescribed rational interval around its slope with `|B_{q₂} - B_{q₁}| > d - ε`; disjoint intervals
chain these pairs into one increasing sequence, to which the variation bound applies.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

namespace JumpFluxAux

variable {P : Measure Config} {μ : PlaneNorm} {Q : Set Slope} {C : Canon} {J : Chart} {O : OneSided}

/-- The jump at `(x, y)` of a slope `ρ` of `int J` exceeding `ε` produces a pair of slopes of `Q ∩ J`
inside the rational interval `(a, b)` around `r(ρ)` with an increment of the canonical cocycle
exceeding the jump minus `ε`. -/
theorem exists_pair_of_jump (x y : Vertex) (ω : Config)
    (hdom : ∀ ρ ∈ slopeSet P ∩ J.int μ, |O.Bp ρ ω x y| ≤ (passageTime ω x y : ℝ) ∧
      |O.Bm ρ ω x y| ≤ (passageTime ω x y : ℝ))
    (h532 : ∀ (a b : ℚ), Chart.r J.ρl ≤ a → a < b → (b : ℝ) ≤ Chart.r J.ρr →
      sSup {d : ℝ | ∃ ρ ∈ slopeSet P ∩ J.int μ, (a : ℝ) < Chart.r ρ ∧ Chart.r ρ < b ∧
          d = |O.Bp ρ ω x y - O.Bm ρ ω x y|} =
        sSup {d : ℝ | ∃ a' b' : ℚ, (a : ℝ) < a' ∧ (a' : ℝ) < b' ∧ (b' : ℝ) < b ∧
          d = ⨅ k : ℕ, sSup {e : ℝ | ∃ q₁ ∈ Q ∩ J.arc μ, ∃ q₂ ∈ Q ∩ J.arc μ, (a' : ℝ) ≤ Chart.r q₁ ∧
            Chart.r q₁ < Chart.r q₂ ∧ Chart.r q₂ ≤ b' ∧ Chart.r q₂ - Chart.r q₁ < 1 / ((k : ℝ) + 1) ∧
            e = |C.B q₂ ω x y - C.B q₁ ω x y|}})
    {ρ : Slope} (hρ : ρ ∈ slopeSet P ∩ J.int μ) {a b : ℚ} (ha : Chart.r J.ρl ≤ a) (hab : a < b)
    (hb : (b : ℝ) ≤ Chart.r J.ρr) (har : (a : ℝ) < Chart.r ρ) (hrb : Chart.r ρ < b) {ε : ℝ}
    (hε : 0 < ε) (hd : ε < |O.Bp ρ ω x y - O.Bm ρ ω x y|) :
    ∃ q₁ ∈ Q ∩ J.arc μ, ∃ q₂ ∈ Q ∩ J.arc μ, (a : ℝ) < Chart.r q₁ ∧ Chart.r q₁ < Chart.r q₂ ∧
      Chart.r q₂ < b ∧ |O.Bp ρ ω x y - O.Bm ρ ω x y| - ε < |C.B q₂ ω x y - C.B q₁ ω x y| := by
  set d := |O.Bp ρ ω x y - O.Bm ρ ω x y| with hd_def
  have hbdd : BddAbove {d : ℝ | ∃ ρ ∈ slopeSet P ∩ J.int μ, (a : ℝ) < Chart.r ρ ∧
      Chart.r ρ < b ∧ d = |O.Bp ρ ω x y - O.Bm ρ ω x y|} := by
    refine ⟨2 * (passageTime ω x y : ℝ), ?_⟩
    rintro _ ⟨ρ', hρ', -, -, rfl⟩
    obtain ⟨h1, h2⟩ := hdom ρ' hρ'
    calc |O.Bp ρ' ω x y - O.Bm ρ' ω x y| ≤ |O.Bp ρ' ω x y| + |O.Bm ρ' ω x y| := abs_sub _ _
      _ ≤ 2 * (passageTime ω x y : ℝ) := by linarith
  have hle : d ≤ sSup {d : ℝ | ∃ ρ ∈ slopeSet P ∩ J.int μ, (a : ℝ) < Chart.r ρ ∧
      Chart.r ρ < b ∧ d = |O.Bp ρ ω x y - O.Bm ρ ω x y|} :=
    le_csSup hbdd ⟨ρ, hρ, har, hrb, rfl⟩
  rw [h532 a b ha hab hb] at hle
  set SR := {d : ℝ | ∃ a' b' : ℚ, (a : ℝ) < a' ∧ (a' : ℝ) < b' ∧ (b' : ℝ) < b ∧
      d = ⨅ k : ℕ, sSup {e : ℝ | ∃ q₁ ∈ Q ∩ J.arc μ, ∃ q₂ ∈ Q ∩ J.arc μ, (a' : ℝ) ≤ Chart.r q₁ ∧
        Chart.r q₁ < Chart.r q₂ ∧ Chart.r q₂ ≤ b' ∧ Chart.r q₂ - Chart.r q₁ < 1 / ((k : ℝ) + 1) ∧
        e = |C.B q₂ ω x y - C.B q₁ ω x y|}} with hSR
  have hne : SR.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, Real.sSup_empty] at hle
    linarith
  obtain ⟨v, ⟨a', b', ha', ha'b', hb', rfl⟩, hv⟩ :=
    exists_lt_of_lt_csSup hne (show d - ε < sSup SR by linarith)
  set f : ℕ → ℝ := fun k => sSup {e : ℝ | ∃ q₁ ∈ Q ∩ J.arc μ, ∃ q₂ ∈ Q ∩ J.arc μ,
    (a' : ℝ) ≤ Chart.r q₁ ∧ Chart.r q₁ < Chart.r q₂ ∧ Chart.r q₂ ≤ b' ∧
      Chart.r q₂ - Chart.r q₁ < 1 / ((k : ℝ) + 1) ∧ e = |C.B q₂ ω x y - C.B q₁ ω x y|} with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => Real.sSup_nonneg (by rintro _ ⟨-, -, -, -, -, -, -, -, rfl⟩; exact abs_nonneg _)
  have hv0 : ⨅ k, f k ≤ f 0 := ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; exact hf0 i⟩ 0
  have hf0' : d - ε < f 0 := lt_of_lt_of_le hv hv0
  have hne0 : {e : ℝ | ∃ q₁ ∈ Q ∩ J.arc μ, ∃ q₂ ∈ Q ∩ J.arc μ, (a' : ℝ) ≤ Chart.r q₁ ∧
      Chart.r q₁ < Chart.r q₂ ∧ Chart.r q₂ ≤ b' ∧ Chart.r q₂ - Chart.r q₁ < 1 / (((0 : ℕ) : ℝ) + 1) ∧
      e = |C.B q₂ ω x y - C.B q₁ ω x y|}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have : f 0 = 0 := by
      rw [hf]
      beta_reduce
      rw [h, Real.sSup_empty]
    linarith
  obtain ⟨_, ⟨q₁, hq₁, q₂, hq₂, h1, h2, h3, -, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne0 hf0'
  exact ⟨q₁, hq₁, q₂, hq₂, lt_of_lt_of_le ha' h1, h2, lt_of_le_of_lt h3 hb', hlt⟩

/-- The total jump of a finite family of jump slopes at `(x, y)` is at most `4 T(x, y)`. -/
theorem sum_jumps_le (x y : Vertex) (ω : Config) (hinj : InjOn Chart.r (J.arc μ))
    (hlt : Chart.r J.ρl < Chart.r J.ρr) (hl : ∀ ρ ∈ J.int μ, Chart.r J.ρl < Chart.r ρ)
    (hr : ∀ ρ ∈ J.int μ, Chart.r ρ < Chart.r J.ρr) (hρl : J.ρl ∈ Q ∩ J.arc μ)
    (hdom : ∀ ρ ∈ slopeSet P ∩ J.int μ, |O.Bp ρ ω x y| ≤ (passageTime ω x y : ℝ) ∧
      |O.Bm ρ ω x y| ≤ (passageTime ω x y : ℝ))
    (h531 : ∀ (k : ℕ) (q : ℕ → Slope), (∀ i ≤ k, q i ∈ Q ∩ J.arc μ) →
      (∀ i < k, Chart.r (q i) < Chart.r (q (i + 1))) →
        ∑ i ∈ Finset.range k, |C.B (q (i + 1)) ω x y - C.B (q i) ω x y| ≤
          4 * (passageTime ω x y : ℝ))
    (h532 : ∀ (a b : ℚ), Chart.r J.ρl ≤ a → a < b → (b : ℝ) ≤ Chart.r J.ρr →
      sSup {d : ℝ | ∃ ρ ∈ slopeSet P ∩ J.int μ, (a : ℝ) < Chart.r ρ ∧ Chart.r ρ < b ∧
          d = |O.Bp ρ ω x y - O.Bm ρ ω x y|} =
        sSup {d : ℝ | ∃ a' b' : ℚ, (a : ℝ) < a' ∧ (a' : ℝ) < b' ∧ (b' : ℝ) < b ∧
          d = ⨅ k : ℕ, sSup {e : ℝ | ∃ q₁ ∈ Q ∩ J.arc μ, ∃ q₂ ∈ Q ∩ J.arc μ, (a' : ℝ) ≤ Chart.r q₁ ∧
            Chart.r q₁ < Chart.r q₂ ∧ Chart.r q₂ ≤ b' ∧ Chart.r q₂ - Chart.r q₁ < 1 / ((k : ℝ) + 1) ∧
            e = |C.B q₂ ω x y - C.B q₁ ω x y|}})
    (F : Finset Slope) (hF : ∀ ρ ∈ F, ρ ∈ slopeSet P ∩ J.int μ) :
    ∑ ρ ∈ F, |O.Bp ρ ω x y - O.Bm ρ ω x y| ≤ 4 * (passageTime ω x y : ℝ) := by
  classical
  have key : ∀ ε : ℝ, 0 < ε → ∀ F : Finset Slope, (∀ ρ ∈ F, ρ ∈ slopeSet P ∩ J.int μ) →
      ∀ c : ℝ, Chart.r J.ρl < c → (∀ ρ ∈ F, Chart.r ρ < c) →
        ∃ (k : ℕ) (q : ℕ → Slope), (∀ i ≤ k, q i ∈ Q ∩ J.arc μ) ∧
          (∀ i < k, Chart.r (q i) < Chart.r (q (i + 1))) ∧ (∀ i ≤ k, Chart.r (q i) < c) ∧
          ∑ ρ ∈ F, |O.Bp ρ ω x y - O.Bm ρ ω x y| ≤
            ∑ i ∈ Finset.range k, |C.B (q (i + 1)) ω x y - C.B (q i) ω x y| + F.card * ε := by
    intro ε hε F
    induction F using Finset.induction_on_max_value Chart.r with
    | empty =>
      intro _ c hc _
      refine ⟨0, fun _ => J.ρl, fun _ _ => hρl, fun i hi => absurd hi (Nat.not_lt_zero _),
        fun _ _ => hc, by simp⟩
    | insert a F haF hmax ih =>
      intro hF' c hc hFc
      have haJ := hF' a (Finset.mem_insert_self a F)
      have hFJ : ∀ ρ ∈ F, ρ ∈ slopeSet P ∩ J.int μ := fun ρ hρ =>
        hF' ρ (Finset.mem_insert_of_mem hρ)
      have hlt_a : ∀ ρ ∈ F, Chart.r ρ < Chart.r a := fun ρ hρ =>
        lt_of_le_of_ne (hmax ρ hρ) (fun h => haF (by
          have := hinj (J.int_subset_arc μ (hFJ ρ hρ).2) (J.int_subset_arc μ haJ.2) h
          rwa [this] at hρ))
      have hlow : Chart.r J.ρl < Chart.r a := hl a haJ.2
      have hne : (insert J.ρl F).Nonempty := ⟨J.ρl, Finset.mem_insert_self _ _⟩
      have hm : (insert J.ρl F).sup' hne Chart.r < Chart.r a := by
        rw [Finset.sup'_lt_iff]
        intro ρ hρ
        rcases Finset.mem_insert.1 hρ with rfl | hρ
        · exact hlow
        · exact hlt_a ρ hρ
      obtain ⟨c₀, hc₀1, hc₀2⟩ := exists_rat_btwn hm
      have hle_c₀ : ∀ ρ ∈ insert J.ρl F, Chart.r ρ < c₀ := fun ρ hρ =>
        lt_of_le_of_lt (Finset.le_sup' Chart.r hρ) hc₀1
      have hlc₀ : Chart.r J.ρl < c₀ := hle_c₀ _ (Finset.mem_insert_self _ _)
      have hFc₀ : ∀ ρ ∈ F, Chart.r ρ < c₀ := fun ρ hρ => hle_c₀ ρ (Finset.mem_insert_of_mem hρ)
      have hac : Chart.r a < c := hFc a (Finset.mem_insert_self a F)
      obtain ⟨k, q, hq1, hq2, hq3, hq4⟩ := ih hFJ c₀ hlc₀ hFc₀
      have hcard : (insert a F).card = F.card + 1 := Finset.card_insert_of_notMem haF
      rw [Finset.sum_insert haF, hcard]
      by_cases hd : |O.Bp a ω x y - O.Bm a ω x y| ≤ ε
      · refine ⟨k, q, hq1, hq2, fun i hi => (hq3 i hi).trans (hc₀2.trans hac), ?_⟩
        push_cast
        linarith
      · rw [not_le] at hd
        obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn
          (show Chart.r a < min c (Chart.r J.ρr) from lt_min hac (hr a haJ.2))
        have hbc : (b : ℝ) < c := hb2.trans_le (min_le_left _ _)
        have hbr : (b : ℝ) < Chart.r J.ρr := hb2.trans_le (min_le_right _ _)
        obtain ⟨q₁, hq₁, q₂, hq₂, h1, h2, h3, h4⟩ := exists_pair_of_jump (C := C) x y ω hdom h532
          haJ (a := c₀) (b := b) hlc₀.le (by exact_mod_cast hc₀2.trans hb1) hbr.le hc₀2 hb1 hε hd
        let q' : ℕ → Slope := fun i => if i ≤ k then q i else if i = k + 1 then q₁ else q₂
        have e1 : ∀ i ≤ k, q' i = q i := fun i hi => by simp [q', hi]
        have e2 : q' (k + 1) = q₁ := by simp [q']
        have e3 : q' (k + 2) = q₂ := by simp [q']
        have hq'mem : ∀ i ≤ k + 2, q' i ∈ Q ∩ J.arc μ := by
          intro i hi
          by_cases h : i ≤ k
          · rw [e1 i h]; exact hq1 i h
          · by_cases h' : i = k + 1
            · rw [h', e2]; exact hq₁
            · have : i = k + 2 := by omega
              rw [this, e3]; exact hq₂
        have hk1 : Chart.r (q k) < Chart.r q₁ := (hq3 k le_rfl).trans h1
        refine ⟨k + 2, q', hq'mem, ?_, ?_, ?_⟩
        · intro i hi
          by_cases h : i < k
          · rw [e1 i h.le, e1 (i + 1) (by omega)]; exact hq2 i h
          · by_cases h' : i = k
            · subst h'
              rw [e1 i le_rfl, e2]; exact hk1
            · have : i = k + 1 := by omega
              subst this
              rw [e2, show k + 1 + 1 = k + 2 from rfl, e3]; exact h2
        · intro i hi
          by_cases h : i ≤ k
          · rw [e1 i h]; exact (hq3 i h).trans (hc₀2.trans hac)
          · by_cases h' : i = k + 1
            · rw [h', e2]; exact (h2.trans h3).trans hbc
            · have : i = k + 2 := by omega
              rw [this, e3]; exact h3.trans hbc
        · have hsum : ∑ i ∈ Finset.range k, |C.B (q' (i + 1)) ω x y - C.B (q' i) ω x y| =
              ∑ i ∈ Finset.range k, |C.B (q (i + 1)) ω x y - C.B (q i) ω x y| :=
            Finset.sum_congr rfl (fun i hi => by
              have hik : i < k := Finset.mem_range.1 hi
              rw [e1 i hik.le, e1 (i + 1) hik])
          rw [show k + 2 = k + 1 + 1 from rfl, Finset.sum_range_succ, Finset.sum_range_succ, hsum,
            e3, e2, e1 k le_rfl]
          have hpos : 0 ≤ |C.B q₁ ω x y - C.B (q k) ω x y| := abs_nonneg _
          push_cast
          linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / (F.card + 1) := by positivity
  obtain ⟨k, q, hq1, hq2, -, hsum⟩ := key (ε / (F.card + 1)) hε' F hF (Chart.r J.ρr) hlt
    (fun ρ hρ => hr ρ (hF ρ hρ).2)
  have h := h531 k q hq1 hq2
  have hc : (F.card : ℝ) * (ε / (F.card + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end JumpFluxAux

end AhlbergHoffman.A2.PartF
