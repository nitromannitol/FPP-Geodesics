/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow.RouteShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotSlots.CrossingShift
import Mathlib.Tactic

/-! # Localized primary walks of two samples whose primary inputs agree

Under `PrimaryInputsAgree` the total cuts move by the baseline renumbering, so the cut vertices
agree (`cutVertex_eq_of_shift`). The total baseline piece and total crossing read the baseline
and the walls only at occurrences of the shift ranges: the canonical cut pairs and the link's
occurrences. So both move with the renumberings and keep their supports
(`totalPrimaryBaseline_siPath`, `totalPrimaryCrossing_siPath`; the branches are the lemmas
`crossing_eq_of_*`). The tie rule compares costs on the slot box, where the environments agree, so
the selected walks agree. The bounded slot path depends only on the two vertices and the selected
walk (`boundedSlotPath_siPath`). The slot link agrees by the link shift (`LinkAgreement`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement
open AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement (WindowShift)
open AhlbergHoffman.Strict.R415.Deterministic.Slots (forwardPortion forwardPortion_support
  primaryCutOccurrence totalPrimaryCrossing totalPrimaryBaseline totalPrimaryVertex)

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Deterministic transport -/

/-- Forward portions whose positions agree on their range have the same support. -/
theorem forwardPortion_support_window {R R' : ParametrizedWalk} {a b a₁ b₁ d : ℤ}
    (hv : ∀ k ∈ Icc a b, R'.1.1 (k + d) = R.1.1 k) (ha : a₁ = a + d) (hb : b₁ = b + d)
    (hab : a ≤ b) (hab₁ : a₁ ≤ b₁) :
    (forwardPortion R' a₁ b₁ hab₁).support = (forwardPortion R a b hab).support := by
  subst ha hb
  rw [forwardPortion_support, forwardPortion_support, show b + d - (a + d) = b - a by ring]
  refine List.map_congr_left fun m hm => ?_
  rw [List.mem_range] at hm
  rw [show a + d + (m : ℤ) = (a + m) + d by ring]
  exact hv _ ⟨by omega, by omega⟩

theorem canonicalWindowPair_congr {a b c e c' e' : ℝ} {x : ParametrizedWalk × ParametrizedWalk}
    (hc : c' = c) (he : e' = e) (h : ∃ i j, P1.windowMeeting a b c e x i j)
    (h' : ∃ i j, P1.windowMeeting a b c' e' x i j) :
    P1.canonicalWindowPair a b c' e' ⟨x, h'⟩ = P1.canonicalWindowPair a b c e ⟨x, h⟩ := by
  subst hc he
  rfl

/-- The wall occurrence of a canonical cut lies in the shift range of the wall window. -/
theorem canonical_snd_range (R W : ParametrizedWalk) {a b c e : ℝ} (hc : -3 ≤ c) (he : e ≤ 3)
    (h : ∃ i j, P1.windowMeeting a b c e (R, W) i j) :
    ⌊cutParameter W (-3)⌋ ≤ (P1.canonicalWindowPair a b c e ⟨(R, W), h⟩).2 ∧
      (P1.canonicalWindowPair a b c e ⟨(R, W), h⟩).2 ≤ ⌈P1.lastParameter W 3⌉ := by
  obtain ⟨hE, -, -⟩ := P1.canonicalWindowPair_spec a b c e ⟨(R, W), h⟩
  obtain ⟨-, -, h3, h4, -⟩ := hE
  have c1 : cutParameter W (-3) ≤ _ := (P1.cutParameter_le_iff W (-3) _).mpr (hc.trans h3)
  have c2 : _ ≤ P1.lastParameter W 3 := (P1.le_lastParameter_iff W 3 _).mpr (h4.trans he)
  exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩

section Pieces

variable {R R' : ParametrizedWalk} {W W' : ℤ → ParametrizedWalk} {s ε δ : ℝ} {o o' : ℤ → ℝ}
  (hε : 2 * ε < 1) (i : ℤ) {A B : ℝ} {d₀ e₀ e₁ : ℤ}
  (hR : WindowShift R R' A B d₀) (hA : A ≤ (i : ℝ) - ε) (hB : ((i + 1 : ℤ) : ℝ) + ε ≤ B)
  (hε0 : 0 ≤ ε)
  (hW0 : WindowShift (W i) (W' i) (-3) 3 e₀) (hW1 : WindowShift (W (i + 1)) (W' (i + 1)) (-3) 3 e₁)
  (ho0 : o' i = o i) (ho1 : o' (i + 1) = o (i + 1))
  (hw0 : -3 ≤ (i : ℝ) * s - o i - δ) (hw0' : (i : ℝ) * s - o i + δ ≤ 3)
  (hw1 : -3 ≤ ((i + 1 : ℤ) : ℝ) * s - o (i + 1) - δ)
  (hw1' : ((i + 1 : ℤ) : ℝ) * s - o (i + 1) + δ ≤ 3)
include hR hA hB hε0 hW0 hW1 ho0 ho1 hw0 hw0' hw1 hw1'

/-- **det8's total baseline pieces of shifted inputs agree.** -/
theorem totalPrimaryBaseline_siPath :
    (⟨_, _, totalPrimaryBaseline R' W' s ε δ o' hε i⟩ : SIPath) =
      ⟨_, _, totalPrimaryBaseline R W s ε δ o hε i⟩ := by
  have hB' : (i : ℝ) + ε ≤ B := by push_cast at hB; linarith
  have hA' : A ≤ ((i + 1 : ℤ) : ℝ) - ε := by push_cast; linarith
  have c0 : primaryCutOccurrence R' (W' i) i s (o' i) ε δ =
      primaryCutOccurrence R (W i) i s (o i) ε δ + d₀ := by
    rw [ho0]
    exact primaryCutOccurrence_shift2 hR hW0 hA (by linarith) hB' hw0 hw0'
  have c1 : primaryCutOccurrence R' (W' (i + 1)) ((i + 1 : ℤ) : ℝ) s (o' (i + 1)) ε δ =
      primaryCutOccurrence R (W (i + 1)) ((i + 1 : ℤ) : ℝ) s (o (i + 1)) ε δ + d₀ := by
    rw [ho1]
    exact primaryCutOccurrence_shift2 hR hW1 hA' (by linarith) hB hw1 hw1'
  have m0 := primaryCutOccurrence_mem R (W i) (s := s) (offset := o i) (δ := δ) hA
    (by linarith) hB'
  have m1 := primaryCutOccurrence_mem R (W (i + 1)) (s := s) (offset := o (i + 1)) (δ := δ) hA'
    (by linarith) hB
  unfold totalPrimaryBaseline
  refine siPath_eq_of_support _ _ ?_ ?_ ?_
  · change R'.1.1 (primaryCutOccurrence R' (W' i) i s (o' i) ε δ) =
      R.1.1 (primaryCutOccurrence R (W i) i s (o i) ε δ)
    rw [c0]
    exact hR.pos _ m0.1 m0.2
  · change R'.1.1 (primaryCutOccurrence R' (W' (i + 1)) ((i + 1 : ℤ) : ℝ) s (o' (i + 1)) ε δ) =
      R.1.1 (primaryCutOccurrence R (W (i + 1)) ((i + 1 : ℤ) : ℝ) s (o (i + 1)) ε δ)
    rw [c1]
    exact hR.pos _ m1.1 m1.2
  · exact forwardPortion_support_window (fun k hk => hR.pos k (m0.1.trans hk.1) (hk.2.trans m1.2))
      c0 c1 _ _

/-- **det8's total crossings of shifted inputs agree**, the route's occurrences moved by the wall
renumberings. -/
theorem totalPrimaryCrossing_siPath (q : Option ((ℤ × ℤ) × SIPath))
    (hq : ∀ x ∈ q, ⌊cutParameter (W i) (-3)⌋ ≤ x.1.1 ∧ x.1.1 ≤ ⌈P1.lastParameter (W i) 3⌉ ∧
      ⌊cutParameter (W (i + 1)) (-3)⌋ ≤ x.1.2 ∧ x.1.2 ≤ ⌈P1.lastParameter (W (i + 1)) 3⌉) :
    (⟨_, _, totalPrimaryCrossing R' W' s ε δ o' hε i
        (q.map fun x => ((x.1.1 + e₀, x.1.2 + e₁), x.2))⟩ : SIPath) =
      ⟨_, _, totalPrimaryCrossing R W s ε δ o hε i q⟩ := by
  have hbase := totalPrimaryBaseline_siPath hε i hR hA hB hε0 hW0 hW1 ho0 ho1 hw0 hw0' hw1 hw1'
  have hB' : (i : ℝ) + ε ≤ B := by push_cast at hB; linarith
  have hA' : A ≤ ((i + 1 : ℤ) : ℝ) - ε := by push_cast; linarith
  rcases q with _ | ⟨⟨a, b⟩, P⟩
  · exact hbase
  obtain ⟨ha1, ha2, hb1, hb2⟩ := hq _ rfl
  simp only [Option.map_some]
  have hiff₀ : (∃ l r, P1.windowMeeting ((i : ℝ) - ε) (i + ε) (i * s - o' i - δ)
      (i * s - o' i + δ) (R', W' i) l r) ↔ ∃ l r, P1.windowMeeting ((i : ℝ) - ε) (i + ε)
      (i * s - o i - δ) (i * s - o i + δ) (R, W i) l r := by
    rw [ho0]
    exact exists_windowMeeting_shift2 hR hW0 hA hB' hw0 hw0'
  have hiff₁ : (∃ l r, P1.windowMeeting ((i + 1 : ℤ) - ε) ((i + 1 : ℤ) + ε)
      ((i + 1 : ℤ) * s - o' (i + 1) - δ) ((i + 1 : ℤ) * s - o' (i + 1) + δ)
      (R', W' (i + 1)) l r) ↔ ∃ l r, P1.windowMeeting ((i + 1 : ℤ) - ε) ((i + 1 : ℤ) + ε)
      ((i + 1 : ℤ) * s - o (i + 1) - δ) ((i + 1 : ℤ) * s - o (i + 1) + δ)
      (R, W (i + 1)) l r := by
    rw [ho1]
    exact exists_windowMeeting_shift2 hR hW1 hA' hB hw1 hw1'
  by_cases h₀ : ∃ l r, P1.windowMeeting ((i : ℝ) - ε) (i + ε) (i * s - o i - δ)
      (i * s - o i + δ) (R, W i) l r
  swap
  · have h₀' := fun h => h₀ (hiff₀.mp h)
    rw [PilotSlots.crossing_eq_of_not₀ R' W' s ε δ o' hε i _ _ P h₀',
      PilotSlots.crossing_eq_of_not₀ R W s ε δ o hε i a b P h₀]
    exact hbase
  have h₀' := hiff₀.mpr h₀
  by_cases h₁ : ∃ l r, P1.windowMeeting ((i + 1 : ℤ) - ε) ((i + 1 : ℤ) + ε)
      ((i + 1 : ℤ) * s - o (i + 1) - δ) ((i + 1 : ℤ) * s - o (i + 1) + δ) (R, W (i + 1)) l r
  swap
  · have h₁' := fun h => h₁ (hiff₁.mp h)
    rw [PilotSlots.crossing_eq_of_not₁ R' W' s ε δ o' hε i _ _ P h₀' h₁',
      PilotSlots.crossing_eq_of_not₁ R W s ε δ o hε i a b P h₀ h₁]
    exact hbase
  have h₁' := hiff₁.mpr h₁
  have hl : (P1.canonicalWindowPair _ _ _ _ ⟨(R', W' i), h₀'⟩).2 =
      (P1.canonicalWindowPair _ _ _ _ ⟨(R, W i), h₀⟩).2 + e₀ := by
    have h₀'' : ∃ l r, P1.windowMeeting ((i : ℝ) - ε) (i + ε) (i * s - o i - δ)
        (i * s - o i + δ) (R', W' i) l r := by rw [← ho0]; exact h₀'
    rw [canonicalWindowPair_congr (by rw [ho0]) (by rw [ho0]) h₀'' h₀',
      canonicalWindowPair_shift2 hR hW0 hA hB' hw0 hw0' h₀ h₀'', Prod.snd_add]
  have hr : (P1.canonicalWindowPair _ _ _ _ ⟨(R', W' (i + 1)), h₁'⟩).2 =
      (P1.canonicalWindowPair _ _ _ _ ⟨(R, W (i + 1)), h₁⟩).2 + e₁ := by
    have h₁'' : ∃ l r, P1.windowMeeting ((i + 1 : ℤ) - ε) ((i + 1 : ℤ) + ε)
        ((i + 1 : ℤ) * s - o (i + 1) - δ) ((i + 1 : ℤ) * s - o (i + 1) + δ)
        (R', W' (i + 1)) l r := by rw [← ho1]; exact h₁'
    rw [canonicalWindowPair_congr (by rw [ho1]) (by rw [ho1]) h₁'' h₁',
      canonicalWindowPair_shift2 hR hW1 hA' hB hw1 hw1' h₁ h₁'', Prod.snd_add]
  obtain ⟨hl1, hl2⟩ := canonical_snd_range R (W i) hw0 hw0' h₀
  obtain ⟨hr1, hr2⟩ := canonical_snd_range R (W (i + 1)) hw1 hw1' h₁
  have hwa : (W' i).1.1 (a + e₀) = (W i).1.1 a := hW0.pos a ha1 ha2
  have hwb : (W' (i + 1)).1.1 (b + e₁) = (W (i + 1)).1.1 b := hW1.pos b hb1 hb2
  by_cases ht : P.start = (W i).1.1 a ∧ P.finish = (W (i + 1)).1.1 b ∧
      (P1.canonicalWindowPair _ _ _ _ ⟨(R, W i), h₀⟩).2 ≤ a ∧
      b ≤ (P1.canonicalWindowPair _ _ _ _ ⟨(R, W (i + 1)), h₁⟩).2
  · have ht' : P.start = (W' i).1.1 (a + e₀) ∧ P.finish = (W' (i + 1)).1.1 (b + e₁) ∧
        (P1.canonicalWindowPair _ _ _ _ ⟨(R', W' i), h₀'⟩).2 ≤ a + e₀ ∧
        b + e₁ ≤ (P1.canonicalWindowPair _ _ _ _ ⟨(R', W' (i + 1)), h₁'⟩).2 := by
      rw [hwa, hwb, hl, hr]
      exact ⟨ht.1, ht.2.1, by have := ht.2.2.1; omega, by have := ht.2.2.2; omega⟩
    rw [PilotSlots.crossing_eq_of_pass R' W' s ε δ o' hε i _ _ P h₀' h₁' ht',
      PilotSlots.crossing_eq_of_pass R W s ε δ o hε i a b P h₀ h₁ ht]
    refine siPath_eq_of_support _ _ (congrArg SIPath.start hbase) (congrArg SIPath.finish hbase) ?_
    erw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_copy]
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_append,
      SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_append,
      SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_copy]
    rw [forwardPortion_support_window (R := W i) (R' := W' i) (d := e₀)
        (fun k hk => hW0.pos k (hl1.trans hk.1) (hk.2.trans ha2)) hl rfl ht.2.2.1 ht'.2.2.1,
      forwardPortion_support_window (R := W (i + 1)) (R' := W' (i + 1)) (d := e₁)
        (fun k hk => hW1.pos k (hb1.trans hk.1) (hk.2.trans hr2)) rfl hr ht.2.2.2 ht'.2.2.2]
  · have ht' : ¬(P.start = (W' i).1.1 (a + e₀) ∧ P.finish = (W' (i + 1)).1.1 (b + e₁) ∧
        (P1.canonicalWindowPair _ _ _ _ ⟨(R', W' i), h₀'⟩).2 ≤ a + e₀ ∧
        b + e₁ ≤ (P1.canonicalWindowPair _ _ _ _ ⟨(R', W' (i + 1)), h₁'⟩).2) := by
      rw [hwa, hwb, hl, hr]
      exact fun h => ht ⟨h.1, h.2.1, by have := h.2.2.1; omega, by have := h.2.2.2; omega⟩
    rw [PilotSlots.crossing_eq_of_not_t R' W' s ε δ o' hε i _ _ P h₀' h₁' ht',
      PilotSlots.crossing_eq_of_not_t R W s ε δ o hε i a b P h₀ h₁ ht]
    exact hbase

end Pieces

/-- The bounded slot path depends only on the two vertices and the candidate walk. -/
theorem boundedSlotPath_siPath (A : ℤ → Set (ℤ × ℤ)) (anchor : ∀ i, A i) (E : ℤ → Set Edge)
    (fallback : ∀ i, ∀ u : A i, ∀ v : A (i + 1), grid.Walk u.val v.val)
    {v v' : ℤ → ℤ × ℤ} {q q' : ℤ → SIPath} (i : ℤ) (h0 : v' i = v i) (h1 : v' (i + 1) = v (i + 1))
    (hq : q' i = q i) :
    (⟨_, _, Deterministic.Slots.boundedSlotPath A anchor E fallback v' q' i⟩ : SIPath) =
      ⟨_, _, Deterministic.Slots.boundedSlotPath A anchor E fallback v q i⟩ := by
  unfold Deterministic.Slots.boundedSlotPath Deterministic.Slots.boundedSlotVertex
  rw [h0, h1, hq]

/-! ### The primary world of two samples -/

section Run

variable (I : Run P p S)

/-- The primary row of slot `j` is within `2` of both walls of its link. -/
theorem primaryRow_near (hI : Side I) (o : Fin 2) (j : ℤ) (ω : I.Ω) :
    |Recipes.Primary.primaryRow I j - wallHeight I (primaryKey o) j ω| ≤ 2 ∧
      |Recipes.Primary.primaryRow I j - wallHeight I (primaryKey o) (j + 1) ω| ≤ 2 := by
  have hPE := Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o
  rw [PilotPrimary.wallHeight_primary I o j hPE ω, PilotPrimary.wallHeight_primary I o (j + 1) hPE ω]
  have hφ0 := PilotPrimary.phase_div_mem I (Gauges.wallCopy I (primaryKey o) j) ω
  have hφ1 := PilotPrimary.phase_div_mem I (Gauges.wallCopy I (primaryKey o) (j + 1)) ω
  have hs0 : 0 < Recipes.Primary.slope I := PilotPrimary.slope_pos I
  have hs1 := Recipes.Primary.slope_lt_quarter I
  unfold Recipes.Primary.primaryRow
  push_cast
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- The box of the slot link lies in the slot box. -/
theorem linkBox_subset_slotBox (o : Fin 2) (j : ℤ) :
    linkBox I (primaryKey o) j (Recipes.Primary.primaryRow I j) ⊆ slotBox I (primaryKey o) j := by
  have hs0 : (0 : ℝ) < I.plan.g.s := PilotPrimary.slope_pos I
  have hs1 : (I.plan.g.s : ℝ) < 1 / 4 := Recipes.Primary.slope_lt_quarter I
  unfold linkBox slotBox
  rw [PilotReplacement.columnCoordinate_primaryKey]
  apply PilotGeometry.coordBox_mono I _ le_rfl le_rfl
  · unfold Recipes.Primary.primaryRow Recipes.Primary.slope
    linarith
  · unfold Recipes.Primary.primaryRow Recipes.Primary.slope
    linarith

/-- **The cut vertices agree.** -/
theorem cutVertex_eq_of_shift (hI : Side I) (o : Fin 2) (i : ℤ) {ω ω' : I.Ω} {A B : ℝ}
    {d₀ dW : ℤ} (hb : WindowShift (baselineRoad I o ω) (baselineRoad I o ω') A B d₀)
    (hA : A ≤ (i : ℝ) - Recipes.Primary.cutRadius I)
    (hB : (i : ℝ) + Recipes.Primary.cutRadius I ≤ B)
    (hW : Output.WindowAgree (Links.wall I (primaryKey o) i ω) (Links.wall I (primaryKey o) i ω')
      (-3) 3 dW)
    (hh : wallHeight I (primaryKey o) i ω = wallHeight I (primaryKey o) i ω') :
    Output.cutVertex I o i ω' = Output.cutVertex I o i ω := by
  have hc := totalCut_shift I hI o i hb hA hB hW hh
  obtain ⟨r1, r2⟩ := totalCut_range I o i ω hA hB
  change (baselineRoad I o ω').1.1 (Output.totalCut I o i ω') =
    (baselineRoad I o ω).1.1 (Output.totalCut I o i ω)
  rw [hc]
  exact hb.pos _ r1 r2

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

section Slot

variable (hI : Side I) (o : Fin 2) (s₀ s₁ i : ℤ) (hi : i ∈ Icc s₀ s₁) {ω ω' : I.Ω}
  (hP : Output.PrimaryInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁) {d₀ : ℤ}
  (hb : WindowShift (baselineRoad I o ω) (baselineRoad I o ω') ((s₀ : ℝ) - 3) ((s₁ : ℝ) + 3) d₀)
include hI hi hP hb

theorem baselinePiece_siPath :
    (⟨_, _, Output.baselinePiece I o i ω'⟩ : SIPath) = ⟨_, _, Output.baselinePiece I o i ω⟩ := by
  obtain ⟨hi0, hi1⟩ := hi
  have hi0' : (s₀ : ℝ) ≤ i := by exact_mod_cast hi0
  have hi1' : (i : ℝ) ≤ s₁ := by exact_mod_cast hi1
  have hcr0 := PilotPrimary.cutRadius_nonneg I
  have hcr1 := PilotPrimary.cutRadius_le I
  have hw0 := hP.walls i ⟨by omega, by omega⟩
  have hw1 := hP.walls (i + 1) ⟨by omega, by omega⟩
  obtain ⟨e₀, he₀⟩ := hw0.wall
  obtain ⟨e₁, he₁⟩ := hw1.wall
  obtain ⟨c1, c2⟩ := primaryCut_window I hI o i ω
  obtain ⟨c3, c4⟩ := primaryCut_window I hI o (i + 1) ω
  exact totalPrimaryBaseline_siPath (Recipes.Output.two_cutRadius_lt_one I) i hb (by linarith)
    (by push_cast; linarith) hcr0 ⟨he₀.left, he₀.right, he₀.pos, he₀.clock⟩
    ⟨he₁.left, he₁.right, he₁.pos, he₁.clock⟩ hw0.height.symm hw1.height.symm c1 c2 c3 c4

theorem localCrossingPiece_siPath (hX : LinkAgreement hPF hp hMoment hμ I ω ω') :
    (⟨_, _, Output.localCrossingPiece hPF hp hMoment hμ I o i ω'⟩ : SIPath) =
      ⟨_, _, Output.localCrossingPiece hPF hp hMoment hμ I o i ω⟩ := by
  obtain ⟨hi0, hi1⟩ := hi
  have hi0' : (s₀ : ℝ) ≤ i := by exact_mod_cast hi0
  have hi1' : (i : ℝ) ≤ s₁ := by exact_mod_cast hi1
  have hcr0 := PilotPrimary.cutRadius_nonneg I
  have hcr1 := PilotPrimary.cutRadius_le I
  have hw0 := hP.walls i ⟨by omega, by omega⟩
  have hw1 := hP.walls (i + 1) ⟨by omega, by omega⟩
  obtain ⟨e₀, he₀⟩ := hw0.wall
  obtain ⟨e₁, he₁⟩ := hw1.wall
  obtain ⟨r0, r1⟩ := primaryRow_near I hI o i ω
  have hroute : Output.localPrimaryRoute hPF hp hMoment hμ I o i ω' =
      (Output.localPrimaryRoute hPF hp hMoment hμ I o i ω).map
        fun q => ((q.1.1 + e₀, q.1.2 + e₁), q.2) :=
    hX (primaryKey o) i (Recipes.Primary.primaryRow I i) e₀ e₁ he₀ he₁ hw0.height hw1.height r0 r1
      hw0.gauge hw1.gauge
      (fun x hx => hP.env i ⟨by omega, by omega⟩ x (linkBox_subset_slotBox I o i hx))
  obtain ⟨c1, c2⟩ := primaryCut_window I hI o i ω
  obtain ⟨c3, c4⟩ := primaryCut_window I hI o (i + 1) ω
  have hq : ∀ x ∈ Output.localPrimaryRoute hPF hp hMoment hμ I o i ω,
      ⌊cutParameter (Output.walls I o ω i) (-3)⌋ ≤ x.1.1 ∧
        x.1.1 ≤ ⌈P1.lastParameter (Output.walls I o ω i) 3⌉ ∧
        ⌊cutParameter (Output.walls I o ω (i + 1)) (-3)⌋ ≤ x.1.2 ∧
        x.1.2 ≤ ⌈P1.lastParameter (Output.walls I o ω (i + 1)) 3⌉ :=
    fun x hx => selectedLink_range hPF hp hMoment hμ I (primaryKey o) i _ ω r0 r1 hx
  have hW0 : WindowShift (Output.walls I o ω i) (Output.walls I o ω' i) (-3) 3 e₀ :=
    ⟨he₀.left, he₀.right, he₀.pos, he₀.clock⟩
  have hW1 : WindowShift (Output.walls I o ω (i + 1)) (Output.walls I o ω' (i + 1)) (-3) 3 e₁ :=
    ⟨he₁.left, he₁.right, he₁.pos, he₁.clock⟩
  have key := totalPrimaryCrossing_siPath (R := baselineRoad I o ω) (R' := baselineRoad I o ω')
    (W := Output.walls I o ω) (W' := Output.walls I o ω') (s := Recipes.Primary.slope I)
    (ε := Recipes.Primary.cutRadius I) (δ := Recipes.Primary.heightRadius I)
    (o := Output.offsets I o ω) (o' := Output.offsets I o ω')
    (Recipes.Output.two_cutRadius_lt_one I) i hb (by linarith) (by push_cast; linarith) hcr0 hW0 hW1
    hw0.height.symm hw1.height.symm c1 c2 c3 c4 _ hq
  unfold Output.localCrossingPiece
  rw [hroute]
  exact key

theorem localSelectedPrimary_siPath (hX : LinkAgreement hPF hp hMoment hμ I ω ω') :
    (⟨_, _, Output.localSelectedPrimary hPF hp hMoment hμ I o i ω'⟩ : SIPath) =
      ⟨_, _, Output.localSelectedPrimary hPF hp hMoment hμ I o i ω⟩ := by
  have hbp := baselinePiece_siPath I hPF hp hMoment hμ hI o s₀ s₁ i hi hP hb
  have hcp := localCrossingPiece_siPath I hPF hp hMoment hμ hI o s₀ s₁ i hi hP hb hX
  have henv : maskedEnvironment I (primaryKey o) (slotBox I (primaryKey o) i) ω' =
      maskedEnvironment I (primaryKey o) (slotBox I (primaryKey o) i) ω :=
    maskedEnvironment_eq I (primaryKey o) _ (hP.env i ⟨by have := hi.1; omega,
      by have := hi.2; omega⟩)
  have hcost : ∀ (c : Config) {x y x' y' : ℤ × ℤ} (w : grid.Walk x y) (w' : grid.Walk x' y'),
      (⟨x, y, w⟩ : SIPath) = ⟨x', y', w'⟩ → walkCost c w = walkCost c w' := by
    intro c x y x' y' w w' h
    cases h
    rfl
  unfold Output.localSelectedPrimary
  rw [henv, hcost _ _ _ hbp, hcost _ _ _ hcp]
  unfold Deterministic.Slots.selectPrimary
  split_ifs
  · exact hbp
  · exact hcp

end Slot

/-- **The localized primary walks of two samples agree**, with the link agreement as input. -/
theorem localPrimary_agree_of (hI : Side I) (o : Fin 2) (ω ω' : I.Ω) (s₀ s₁ : ℤ)
    (hX : LinkAgreement hPF hp hMoment hμ I ω ω')
    (hP : Output.PrimaryInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁) :
    (∀ j ∈ Icc s₀ s₁, (Output.localPieces hPF hp hMoment hμ I o ω).vertex j =
      (Output.localPieces hPF hp hMoment hμ I o ω').vertex j) ∧
    (∀ j ∈ Icc s₀ s₁, Recipes.Output.WalkShift ((Output.localPieces hPF hp hMoment hμ I o ω).primary j)
      ((Output.localPieces hPF hp hMoment hμ I o ω').primary j) 0) := by
  obtain ⟨d₀, hd₀⟩ := hP.baseline
  have hb : WindowShift (baselineRoad I o ω) (baselineRoad I o ω') ((s₀ : ℝ) - 3) ((s₁ : ℝ) + 3)
      d₀ := ⟨hd₀.left, hd₀.right, hd₀.pos, hd₀.clock⟩
  have hcr0 := PilotPrimary.cutRadius_nonneg I
  have hcr1 := PilotPrimary.cutRadius_le I
  have hcut : ∀ j ∈ Icc s₀ (s₁ + 1), Output.cutVertex I o j ω' = Output.cutVertex I o j ω := by
    intro j hj
    have hj0 : (s₀ : ℝ) ≤ j := by exact_mod_cast hj.1
    have hj1 : (j : ℝ) ≤ s₁ + 1 := by exact_mod_cast hj.2
    have hw := hP.walls j ⟨by have := hj.1; omega, by have := hj.2; omega⟩
    obtain ⟨e, he⟩ := hw.wall
    exact cutVertex_eq_of_shift I hI o j hb (by linarith) (by linarith) he hw.height
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · change (Output.primaryVertex I o j ω).val = (Output.primaryVertex I o j ω').val
    unfold Output.primaryVertex Deterministic.Slots.boundedSlotVertex
    dsimp only
    rw [hcut j ⟨hj.1, by have := hj.2; omega⟩]
  · refine PilotSlots.walkShift_of_eq ?_
    symm
    exact boundedSlotPath_siPath (Recipes.Output.slotRegion I o) (Recipes.Output.slotAnchor I o)
      (Recipes.Output.slotEdges I o)
      (fun _ u v => Deterministic.Slots.latticeSegment u.val v.val)
      (v := fun j => Output.cutVertex I o j ω) (v' := fun j => Output.cutVertex I o j ω')
      (q := fun j => ⟨_, _, Output.localSelectedPrimary hPF hp hMoment hμ I o j ω⟩)
      (q' := fun j => ⟨_, _, Output.localSelectedPrimary hPF hp hMoment hμ I o j ω'⟩) j
      (hcut j ⟨hj.1, by have := hj.2; omega⟩)
      (hcut (j + 1) ⟨by have := hj.1; omega, by have := hj.2; omega⟩)
      (localSelectedPrimary_siPath I hPF hp hMoment hμ hI o s₀ s₁ j hj hP hb hX)

end Run

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow
