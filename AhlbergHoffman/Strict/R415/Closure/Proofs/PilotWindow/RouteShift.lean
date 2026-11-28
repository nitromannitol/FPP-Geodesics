/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow.LinkShift
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.ZLocal
public import AhlbergHoffman.Strict.R415.Deterministic.Slots.Covariance
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.TransitionRestPieces
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotPrimary.Arms
public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotGeometry.LocalFields
import Mathlib.Tactic

/-! # Meetings and forward portions of two window-shifted roads

`WindowShift.localMeetPair_eq` shifts the road and keeps the wall. Here both are shifted:
a window meeting of `(R', W')` at `(i + d_R, j + d_W)` is one of `(R, W)` at `(i, j)` when both
windows lie in the agreement windows (`windowMeeting_shift2`); the first pair moves with the
shifts, and so do the local fallbacks (`localMeetPair_shift2`), the primary cut occurrence
(`primaryCutOccurrence_shift2`) and forward portions between occurrences of the agreement range
(`forwardSI_shift`).
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Closure.Improvement
open AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement (WindowShift)

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-! ### Vertices of a window-shifted road -/

theorem shift_vertex {R R' : ParametrizedWalk} {A B : ℝ} {d : ℤ} (hw : WindowShift R R' A B d)
    {k : ℤ} (h1 : A ≤ R.1.2 k) (h2 : R.1.2 k ≤ B) :
    R'.1.2 ((k + d : ℤ) : ℝ) = R.1.2 k ∧ R'.1.1 (k + d) = R.1.1 k := by
  have c1 : cutParameter R A ≤ k := (P1.cutParameter_le_iff R A _).mpr h1
  have c2 : (k : ℝ) ≤ P1.lastParameter R B := (P1.le_lastParameter_iff R B _).mpr h2
  refine ⟨?_, hw.pos k (Int.floor_le_iff.mpr (by linarith)) (Int.le_ceil_iff.mpr (by linarith))⟩
  have := hw.clock k c1 c2
  push_cast
  exact this

theorem shift_vertex' {R R' : ParametrizedWalk} {A B : ℝ} {d : ℤ} (hw : WindowShift R R' A B d)
    {k : ℤ} (h1 : A ≤ R'.1.2 ((k + d : ℤ) : ℝ)) (h2 : R'.1.2 ((k + d : ℤ) : ℝ) ≤ B) :
    R'.1.2 ((k + d : ℤ) : ℝ) = R.1.2 k := by
  have c1 : cutParameter R' A ≤ ((k + d : ℤ) : ℝ) := (P1.cutParameter_le_iff R' A _).mpr h1
  have c2 : ((k + d : ℤ) : ℝ) ≤ P1.lastParameter R' B := (P1.le_lastParameter_iff R' B _).mpr h2
  rw [hw.left] at c1
  rw [hw.right] at c2
  push_cast at c1 c2 ⊢
  exact hw.clock k (by linarith) (by linarith)

/-- **Window meetings of two shifted roads.** -/
theorem windowMeeting_shift2 {R R' W W' : ParametrizedWalk} {A B C D : ℝ} {dR dW : ℤ}
    (hR : WindowShift R R' A B dR) (hW : WindowShift W W' C D dW) {a b c e : ℝ} (haA : A ≤ a)
    (hbB : b ≤ B) (hcC : C ≤ c) (heD : e ≤ D) (i j : ℤ) :
    P1.windowMeeting a b c e (R', W') (i + dR) (j + dW) ↔ P1.windowMeeting a b c e (R, W) i j := by
  unfold P1.windowMeeting
  dsimp only
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have e1 := shift_vertex' hR (k := i) (by linarith) (by linarith)
    have e2 := shift_vertex' hW (k := j) (by linarith) (by linarith)
    rw [e1] at h1 h2
    rw [e2] at h3 h4
    have p1 := (shift_vertex hR (k := i) (by linarith) (by linarith)).2
    have p2 := (shift_vertex hW (k := j) (by linarith) (by linarith)).2
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [← p1, ← p2]
    exact h5
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨c1, p1⟩ := shift_vertex hR (k := i) (by linarith) (by linarith)
    obtain ⟨c2, p2⟩ := shift_vertex hW (k := j) (by linarith) (by linarith)
    rw [c1, c2, p1, p2]
    exact ⟨h1, h2, h3, h4, h5⟩

theorem exists_windowMeeting_shift2 {R R' W W' : ParametrizedWalk} {A B C D : ℝ} {dR dW : ℤ}
    (hR : WindowShift R R' A B dR) (hW : WindowShift W W' C D dW) {a b c e : ℝ} (haA : A ≤ a)
    (hbB : b ≤ B) (hcC : C ≤ c) (heD : e ≤ D) :
    (∃ i j, P1.windowMeeting a b c e (R', W') i j) ↔ ∃ i j, P1.windowMeeting a b c e (R, W) i j := by
  have hiff := windowMeeting_shift2 hR hW haA hbB hcC heD
  constructor
  · rintro ⟨i, j, hij⟩
    refine ⟨i - dR, j - dW, (hiff (i - dR) (j - dW)).mp ?_⟩
    rwa [sub_add_cancel, sub_add_cancel]
  · rintro ⟨i, j, hij⟩
    exact ⟨i + dR, j + dW, (hiff i j).mpr hij⟩

/-- **The canonical window pair of two shifted roads moves with the shifts.** -/
theorem canonicalWindowPair_shift2 {R R' W W' : ParametrizedWalk} {A B C D : ℝ} {dR dW : ℤ}
    (hR : WindowShift R R' A B dR) (hW : WindowShift W W' C D dW) {a b c e : ℝ} (haA : A ≤ a)
    (hbB : b ≤ B) (hcC : C ≤ c) (heD : e ≤ D) (h : ∃ i j, P1.windowMeeting a b c e (R, W) i j)
    (h' : ∃ i j, P1.windowMeeting a b c e (R', W') i j) :
    P1.canonicalWindowPair a b c e ⟨(R', W'), h'⟩ =
      P1.canonicalWindowPair a b c e ⟨(R, W), h⟩ + (dR, dW) := by
  have hiff := windowMeeting_shift2 hR hW haA hbB hcC heD
  set q := P1.canonicalWindowPair a b c e ⟨(R, W), h⟩ with hq
  obtain ⟨hE, hfst, hsnd⟩ := P1.canonicalWindowPair_spec a b c e ⟨(R, W), h⟩
  rw [P1.canonicalWindowPair_eq_iff]
  simp only [Prod.fst_add, Prod.snd_add]
  refine ⟨(hiff _ _).mpr hE, ?_, ?_⟩
  · intro k l hkl
    have := hfst (k - dR) (l - dW) ((hiff (k - dR) (l - dW)).mp (by rwa [sub_add_cancel, sub_add_cancel]))
    change q.1 + dR ≤ k
    linarith
  · intro l hl
    have := hsnd (l - dW) ((hiff q.1 (l - dW)).mp (by rwa [sub_add_cancel]))
    change q.2 + dW ≤ l
    linarith

/-- **Local meetings of two shifted roads move with the shifts** (canonical or fallback). -/
theorem localMeetPair_shift2 {R R' W W' : ParametrizedWalk} {A B C D : ℝ} {dR dW : ℤ}
    (hR : WindowShift R R' A B dR) (hW : WindowShift W W' C D dW) {a b c e : ℝ} (haA : A ≤ a)
    (hab : a ≤ b) (hbB : b ≤ B) (hcC : C ≤ c) (hce : c ≤ e) (heD : e ≤ D) :
    localMeetPair R' W' a b c e = localMeetPair R W a b c e + (dR, dW) := by
  have hex := exists_windowMeeting_shift2 hR hW haA hbB hcC heD
  unfold localMeetPair
  by_cases h : ∃ i j, P1.windowMeeting a b c e (R, W) i j
  · have h' := hex.mpr h
    simp only [h', h, ↓reduceDIte]
    exact canonicalWindowPair_shift2 hR hW haA hbB hcC heD h h'
  · have h' : ¬ ∃ i j, P1.windowMeeting a b c e (R', W') i j := fun hh => h (hex.mp hh)
    simp only [h', h, ↓reduceDIte]
    rw [hR.cutParameter_eq (by linarith) (by linarith), hW.cutParameter_eq (by linarith) (by linarith),
      Int.ceil_add_intCast, Int.ceil_add_intCast, Prod.mk_add_mk]

theorem localMeetPair_snd_mem (R W : ParametrizedWalk) {C D a b c e : ℝ} (hcC : C ≤ c)
    (hce : c ≤ e) (heD : e ≤ D) :
    ⌊cutParameter W C⌋ ≤ (localMeetPair R W a b c e).2 ∧
      (localMeetPair R W a b c e).2 ≤ ⌈P1.lastParameter W D⌉ := by
  unfold localMeetPair
  split_ifs with hm
  · obtain ⟨hE, -, -⟩ := P1.canonicalWindowPair_spec a b c e ⟨(R, W), hm⟩
    obtain ⟨-, -, h3, h4, -⟩ := hE
    have c1 : cutParameter W C ≤ _ := (P1.cutParameter_le_iff W C _).mpr (hcC.trans h3)
    have c2 : _ ≤ P1.lastParameter W D := (P1.le_lastParameter_iff W D _).mpr (h4.trans heD)
    exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩
  · have hm1 : cutParameter W C ≤ cutParameter W ((c + e) / 2) :=
      P1.cutParameter_mono W (by linarith)
    have hm2 : cutParameter W ((c + e) / 2) ≤ P1.lastParameter W D :=
      P1.cutParameter_le_lastParameter W (by linarith)
    exact ⟨(Int.floor_le_floor hm1).trans (Int.floor_le_ceil _), Int.ceil_mono hm2⟩

theorem localMeetPair_fst_mem (R W : ParametrizedWalk) {A B a b c e : ℝ} (haA : A ≤ a)
    (hab : a ≤ b) (hbB : b ≤ B) :
    ⌊cutParameter R A⌋ ≤ (localMeetPair R W a b c e).1 ∧
      (localMeetPair R W a b c e).1 ≤ ⌈P1.lastParameter R B⌉ := by
  unfold localMeetPair
  split_ifs with hm
  · obtain ⟨hE, -, -⟩ := P1.canonicalWindowPair_spec a b c e ⟨(R, W), hm⟩
    obtain ⟨h1, h2, -, -, -⟩ := hE
    have c1 : cutParameter R A ≤ _ := (P1.cutParameter_le_iff R A _).mpr (haA.trans h1)
    have c2 : _ ≤ P1.lastParameter R B := (P1.le_lastParameter_iff R B _).mpr (h2.trans hbB)
    exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩
  · have hm1 : cutParameter R A ≤ cutParameter R ((a + b) / 2) :=
      P1.cutParameter_mono R (by linarith)
    have hm2 : cutParameter R ((a + b) / 2) ≤ P1.lastParameter R B :=
      P1.cutParameter_le_lastParameter R (by linarith)
    exact ⟨(Int.floor_le_floor hm1).trans (Int.floor_le_ceil _), Int.ceil_mono hm2⟩

/-- **The primary cut occurrence of two shifted roads moves with the road's shift.** -/
theorem primaryCutOccurrence_shift2 {R R' W W' : ParametrizedWalk} {A B C D : ℝ} {dR dW : ℤ}
    (hR : WindowShift R R' A B dR) (hW : WindowShift W W' C D dW) {t s offset ε δ : ℝ}
    (h1 : A ≤ t - ε) (h2 : t - ε ≤ t) (h4 : t + ε ≤ B)
    (h5 : C ≤ t * s - offset - δ) (h6 : t * s - offset + δ ≤ D) :
    Deterministic.Slots.primaryCutOccurrence R' W' t s offset ε δ =
      Deterministic.Slots.primaryCutOccurrence R W t s offset ε δ + dR := by
  have hex := exists_windowMeeting_shift2 hR hW h1 h4 h5 h6
  unfold Deterministic.Slots.primaryCutOccurrence
  by_cases h : ∃ i j, P1.windowMeeting (t - ε) (t + ε) (t * s - offset - δ) (t * s - offset + δ)
      (R, W) i j
  · have h' := hex.mpr h
    simp only [h', h, ↓reduceDIte]
    rw [canonicalWindowPair_shift2 hR hW h1 h4 h5 h6 h h', Prod.fst_add]
  · have h' : ¬ ∃ i j, P1.windowMeeting (t - ε) (t + ε) (t * s - offset - δ)
        (t * s - offset + δ) (R', W') i j := fun hh => h (hex.mp hh)
    simp only [h', h, ↓reduceDIte]
    rw [hR.cutParameter_eq (by linarith) (by linarith), Int.ceil_add_intCast]

theorem primaryCutOccurrence_mem (R W : ParametrizedWalk) {A B t s offset ε δ : ℝ}
    (h1 : A ≤ t - ε) (h2 : t - ε ≤ t) (h4 : t + ε ≤ B) :
    ⌊cutParameter R A⌋ ≤ Deterministic.Slots.primaryCutOccurrence R W t s offset ε δ ∧
      Deterministic.Slots.primaryCutOccurrence R W t s offset ε δ ≤ ⌈P1.lastParameter R B⌉ := by
  unfold Deterministic.Slots.primaryCutOccurrence
  split_ifs with hm
  · obtain ⟨hE, -, -⟩ := P1.canonicalWindowPair_spec _ _ _ _ ⟨(R, W), hm⟩
    obtain ⟨g1, g2, -, -, -⟩ := hE
    have c1 : cutParameter R A ≤ _ := (P1.cutParameter_le_iff R A _).mpr (h1.trans g1)
    have c2 : _ ≤ P1.lastParameter R B := (P1.le_lastParameter_iff R B _).mpr (g2.trans h4)
    exact ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩
  · have hm1 : cutParameter R A ≤ cutParameter R t := P1.cutParameter_mono R (by linarith)
    have hm2 : cutParameter R t ≤ P1.lastParameter R B :=
      P1.cutParameter_le_lastParameter R (by linarith)
    exact ⟨(Int.floor_le_floor hm1).trans (Int.floor_le_ceil _), Int.ceil_mono hm2⟩

/-! ### Forward portions -/

/-- **Forward portions of a road between occurrences of its agreement range move with the
shift.** -/
theorem forwardSI_shift {R R' : ParametrizedWalk} {a b d : ℤ}
    (hv : ∀ k ∈ Icc a b, R'.1.1 (k + d) = R.1.1 k) :
    Recipes.Output.forwardSI R' (a + d) (b + d) = Recipes.Output.forwardSI R a b := by
  unfold Recipes.Output.forwardSI
  by_cases hab : a ≤ b
  · have hab' : a + d ≤ b + d := by omega
    rw [dite_eq_left hab', dite_eq_left hab]
    congr 1
    refine siPath_eq_of_support _ _ (hv a ⟨le_rfl, hab⟩) (hv b ⟨hab, le_rfl⟩) ?_
    rw [Deterministic.Slots.forwardPortion_support, Deterministic.Slots.forwardPortion_support,
      show b + d - (a + d) = b - a by ring]
    refine List.map_congr_left fun m hm => ?_
    rw [List.mem_range] at hm
    rw [show a + d + (m : ℤ) = (a + m) + d by ring]
    exact hv _ ⟨by omega, by omega⟩
  · have hab' : ¬ a + d ≤ b + d := by omega
    rw [dite_eq_right hab', dite_eq_right hab]

/-- Forward portions of a window-shifted road between occurrences of its range. -/
theorem forwardSI_windowShift {R R' : ParametrizedWalk} {A B : ℝ} {d : ℤ}
    (hw : WindowShift R R' A B d) {a b : ℤ} (ha : ⌊cutParameter R A⌋ ≤ a)
    (hb : b ≤ ⌈P1.lastParameter R B⌉) :
    Recipes.Output.forwardSI R' (a + d) (b + d) = Recipes.Output.forwardSI R a b :=
  forwardSI_shift fun k hk => hw.pos k (ha.trans hk.1) (hk.2.trans hb)

/-! ### Ranges of selected links -/

section Chain

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

theorem windowAgree_refl (R : ParametrizedWalk) (a b : ℝ) : Output.WindowAgree R R a b 0 :=
  ⟨by simp, by simp, fun k _ _ => by simp, fun u _ _ => by simp⟩

/-- **The occurrences of a selected link lie in the shift ranges of the wall windows `[−3, 3]`.** -/
theorem selectedLink_range (I : Run P p S) (w : WorldKey) (j : ℤ) (row : ℝ) (ω : I.Ω)
    (hr0 : |row - wallHeight I w j ω| ≤ 2) (hr1 : |row - wallHeight I w (j + 1) ω| ≤ 2)
    {q : (ℤ × ℤ) × SIPath}
    (hq : Output.localSelectedLink hPF hp hMoment hμ I w j row ω = some q) :
    ⌊cutParameter (Links.wall I w j ω) (-3)⌋ ≤ q.1.1 ∧
      q.1.1 ≤ ⌈P1.lastParameter (Links.wall I w j ω) 3⌉ ∧
      ⌊cutParameter (Links.wall I w (j + 1) ω) (-3)⌋ ≤ q.1.2 ∧
      q.1.2 ≤ ⌈P1.lastParameter (Links.wall I w (j + 1) ω) 3⌉ := by
  have hs := linkShift_of_agree I w j row ω ω 0 0 (windowAgree_refl _ _ _) (windowAgree_refl _ _ _)
    rfl rfl hr0 hr1
  unfold Output.localSelectedLink at hq
  obtain ⟨κ, -, hq⟩ := Option.bind_eq_some_iff.mp hq
  by_cases hκ : Output.VertexEligible I w j row ω κ
  · rw [dite_eq_left hκ] at hq
    cases hq
    obtain ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ := code_window hs hκ
    obtain ⟨-, -, -, -, hfa1, hfa2⟩ := range_of_clock _ ha1 ha2
    obtain ⟨-, -, -, -, hfb1, hfb2⟩ := range_of_clock _ hb1 hb2
    exact ⟨by exact_mod_cast hfa1, by exact_mod_cast hfa2, by exact_mod_cast hfb1,
      by exact_mod_cast hfb2⟩
  · rw [dite_eq_right hκ] at hq
    cases hq

/-! ### Chains of transition links -/

variable {I : Run P p S} {o side : Fin 2} {i k : ℤ} {row : ℤ → ℝ} {ω ω' : I.Ω}

theorem localTChain_last {m : ℕ} {c : (ℤ × ℤ) × (ℤ × ℤ) × SIPath}
    (h : Output.localTChain hPF hp hMoment hμ I o side i k row ω m = some c) :
    ∃ q, Output.localTLink hPF hp hMoment hμ I o side i (k + 1 + m) (row (k + 1 + m)) ω = some q ∧
      c.2.1 = q.1 := by
  cases m with
  | zero =>
    simp only [Output.localTChain, Nat.cast_zero, add_zero] at h ⊢
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨q, hq, rfl⟩
  | succ m =>
    simp only [Output.localTChain] at h
    obtain ⟨c', -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨arm, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨path, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨l, hl, rfl⟩

theorem localTChain_first {m : ℕ} {c : (ℤ × ℤ) × (ℤ × ℤ) × SIPath}
    (h : Output.localTChain hPF hp hMoment hμ I o side i k row ω m = some c) :
    ∃ q, Output.localTLink hPF hp hMoment hμ I o side i (k + 1) (row (k + 1)) ω = some q ∧
      c.1 = q.1 := by
  induction m generalizing c with
  | zero =>
    simp only [Output.localTChain] at h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨q, hq, rfl⟩
  | succ m ih =>
    simp only [Output.localTChain] at h
    obtain ⟨c', hc', h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨arm, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨path, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ih (c := c') hc'

/-- **A chain of transition links whose links and walls move with the wall renumberings `e`.** -/
theorem localTChain_shift (e : ℤ → ℤ)
    (hlink : ∀ J ∈ Icc (k + 1) (k + 62),
      Output.localTLink hPF hp hMoment hμ I o side i J (row J) ω' =
        (Output.localTLink hPF hp hMoment hμ I o side i J (row J) ω).map
          fun q => ((q.1.1 + e J, q.1.2 + e (J + 1)), q.2))
    (hrange : ∀ J ∈ Icc (k + 1) (k + 62), ∀ q,
      Output.localTLink hPF hp hMoment hμ I o side i J (row J) ω = some q →
        ⌊cutParameter (transitionWall I o side i J ω) (-3)⌋ ≤ q.1.1 ∧
        q.1.1 ≤ ⌈P1.lastParameter (transitionWall I o side i J ω) 3⌉ ∧
        ⌊cutParameter (transitionWall I o side i (J + 1) ω) (-3)⌋ ≤ q.1.2 ∧
        q.1.2 ≤ ⌈P1.lastParameter (transitionWall I o side i (J + 1) ω) 3⌉)
    (hwall : ∀ J ∈ Icc (k + 1) (k + 63),
      WindowShift (transitionWall I o side i J ω) (transitionWall I o side i J ω') (-3) 3 (e J)) :
    ∀ m : ℕ, m ≤ 61 → Output.localTChain hPF hp hMoment hμ I o side i k row ω' m =
      (Output.localTChain hPF hp hMoment hμ I o side i k row ω m).map fun c =>
        ((c.1.1 + e (k + 1), c.1.2 + e (k + 1 + 1)),
          (c.2.1.1 + e (k + 1 + m), c.2.1.2 + e (k + 1 + m + 1)), c.2.2) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [Output.localTChain, Nat.cast_zero, add_zero]
    rw [hlink (k + 1) ⟨le_rfl, by omega⟩, Option.map_map, Option.map_map]
    rfl
  | succ m ih =>
    intro hm
    have hJ : k + 1 + ((m + 1 : ℕ) : ℤ) = k + 1 + (m : ℤ) + 1 := by push_cast; ring
    simp only [Output.localTChain]
    rw [hJ, ih (by omega), hlink (k + 1 + (m : ℤ) + 1) ⟨by omega, by omega⟩]
    cases hc : Output.localTChain hPF hp hMoment hμ I o side i k row ω m with
    | none => rfl
    | some c =>
      cases hl : Output.localTLink hPF hp hMoment hμ I o side i (k + 1 + (m : ℤ) + 1)
          (row (k + 1 + (m : ℤ) + 1)) ω with
      | none => rfl
      | some l =>
        obtain ⟨q, hq, hcq⟩ := localTChain_last hPF hp hMoment hμ hc
        obtain ⟨-, -, hq1, -⟩ := hrange _ ⟨by omega, by omega⟩ q hq
        obtain ⟨-, hl2, -, -⟩ := hrange _ ⟨by omega, by omega⟩ l hl
        have h1 : ⌊cutParameter (transitionWall I o side i (k + 1 + (m : ℤ) + 1) ω) (-3)⌋ ≤
            c.2.1.2 := by rw [hcq]; exact hq1
        simp only [Option.map_some, Option.bind_some]
        rw [forwardSI_windowShift (hwall _ ⟨by omega, by omega⟩) h1 hl2]
        cases Recipes.Output.forwardSI (transitionWall I o side i (k + 1 + (m : ℤ) + 1) ω)
            c.2.1.2 l.1.1 with
        | none => rfl
        | some arm =>
          simp only [Option.bind_some]
          cases Recipes.Output.chainSI c.2.2 [arm, l.2] with
          | none => rfl
          | some path => rfl

end Chain

/-! ### Geometry of the meetings, cuts and link rows -/

section Geometry

variable (I : Run P p S)

theorem slope_lt_tenth (hI : Side I) : Recipes.Primary.slope I < 1 / 10 := by
  have h := I.request.hsη
  unfold Recipes.Primary.slope
  rw [hI.geometry_s]
  exact h.trans_le (min_le_right _ _)

/-- A transition meeting reads wall `J` at clocks `lift − φ_J ± r_h ⊂ [−3, 3]`. -/
theorem transitionMeeting_window (hI : Side I) (o side : Fin 2) (i J : ℤ) {lift : ℝ}
    (h0 : 0 ≤ lift) (h1 : lift ≤ 1) (ω : I.Ω) :
    (-3 : ℝ) ≤ ((J - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift -
        wallHeight I (transitionKey I o side i) J ω - Recipes.Primary.heightRadius I ∧
      ((J - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift -
        wallHeight I (transitionKey I o side i) J ω + Recipes.Primary.heightRadius I ≤ 3 := by
  rw [PilotPrimary.transitionWallHeight I hI o side i J ω]
  have hφ := PilotPrimary.wallPhase_mem I (transitionKey I o side i) J ω
  have hr := Recipes.Primary.heightRadius_le I
  have hr0 := Recipes.Primary.heightRadius_nonneg I
  have hs := Recipes.Primary.slope_lt_quarter I
  push_cast
  constructor <;> linarith

/-- The primary cut of slot `i` reads wall `i` at clocks `−φ_i ± r_h ⊂ [−3, 3]`. -/
theorem primaryCut_window (hI : Side I) (o : Fin 2) (i : ℤ) (ω : I.Ω) :
    (-3 : ℝ) ≤ (i : ℝ) * Recipes.Primary.slope I - wallHeight I (primaryKey o) i ω -
        Recipes.Primary.heightRadius I ∧
      (i : ℝ) * Recipes.Primary.slope I - wallHeight I (primaryKey o) i ω +
        Recipes.Primary.heightRadius I ≤ 3 := by
  rw [PilotPrimary.wallHeight_primary I o i (Recipes.Primary.phaseExact_of_dvd I hI.phase_divisor o) ω]
  have hφ := PilotPrimary.phase_div_mem I (Gauges.wallCopy I (primaryKey o) i) ω
  have hr := Recipes.Primary.heightRadius_le I
  have hr0 := Recipes.Primary.heightRadius_nonneg I
  have hs := Recipes.Primary.slope_lt_quarter I
  constructor <;> linarith

/-- The rows of an incoming chain are within `2` of both walls of each link. -/
theorem incomingRow_near (hI : Side I) (o : Fin 2) (i J : ℤ) (h1 : i ≤ J) (h2 : J ≤ i + 63)
    (ω : I.Ω) :
    |transitionRow I 0 i J - wallHeight I (transitionKey I o 0 i) J ω| ≤ 2 ∧
      |transitionRow I 0 i J - wallHeight I (transitionKey I o 0 i) (J + 1) ω| ≤ 2 := by
  have e0 : transitionRow I 0 i J = Deterministic.Slots.incomingRow (Recipes.Primary.slope I) i J -
      (i : ℝ) * Recipes.Primary.slope I := by simp [transitionRow, transitionRowAbs]
  rw [e0, PilotPrimary.transitionWallHeight I hI o 0 i J ω,
    PilotPrimary.transitionWallHeight I hI o 0 i (J + 1) ω]
  have hφ0 := PilotPrimary.wallPhase_mem I (transitionKey I o 0 i) J ω
  have hφ1 := PilotPrimary.wallPhase_mem I (transitionKey I o 0 i) (J + 1) ω
  have hs0 : 0 < Recipes.Primary.slope I := PilotPrimary.slope_pos I
  have hs1 := slope_lt_tenth I hI
  have ht0 : (0 : ℝ) ≤ (J : ℝ) - i := by
    have : (i : ℝ) ≤ J := by exact_mod_cast h1
    linarith
  have ht1 : (J : ℝ) - i ≤ 63 := by
    have : (J : ℝ) ≤ i + 63 := by exact_mod_cast h2
    linarith
  have p1 := mul_nonneg hs0.le ht0
  have p2 := mul_le_mul_of_nonneg_left ht1 hs0.le
  unfold Deterministic.Slots.incomingRow
  push_cast
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- The rows of an outgoing chain are within `2` of both walls of each link. -/
theorem outgoingRow_near (hI : Side I) (o : Fin 2) (j J : ℤ) (h1 : j - 63 ≤ J) (h2 : J ≤ j)
    (ω : I.Ω) :
    |transitionRow I 1 j J - wallHeight I (transitionKey I o 1 j) J ω| ≤ 2 ∧
      |transitionRow I 1 j J - wallHeight I (transitionKey I o 1 j) (J + 1) ω| ≤ 2 := by
  have e0 : transitionRow I 1 j J =
      Deterministic.Slots.outgoingRow (Recipes.Primary.slope I) (j - 63) J -
        (j : ℝ) * Recipes.Primary.slope I := by simp [transitionRow, transitionRowAbs]
  rw [e0, PilotPrimary.transitionWallHeight I hI o 1 j J ω,
    PilotPrimary.transitionWallHeight I hI o 1 j (J + 1) ω]
  have hφ0 := PilotPrimary.wallPhase_mem I (transitionKey I o 1 j) J ω
  have hφ1 := PilotPrimary.wallPhase_mem I (transitionKey I o 1 j) (J + 1) ω
  have hs0 : 0 < Recipes.Primary.slope I := PilotPrimary.slope_pos I
  have hs1 := slope_lt_tenth I hI
  have ht0 : (0 : ℝ) ≤ (J : ℝ) - j + 63 := by
    have : (j : ℝ) - 63 ≤ J := by exact_mod_cast h1
    linarith
  have ht1 : (J : ℝ) - j + 63 ≤ 63 := by
    have : (J : ℝ) ≤ j := by exact_mod_cast h2
    linarith
  have p1 := mul_nonneg hs0.le ht0
  have p2 := mul_le_mul_of_nonneg_left ht1 hs0.le
  unfold Deterministic.Slots.outgoingRow
  push_cast
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- The box of a transition link lies in the transition box. -/
theorem linkBox_subset (o side : Fin 2) (i J : ℤ) (h1 : -62 ≤ J - i) (h2 : J - i ≤ 62) :
    linkBox I (transitionKey I o side i) J (transitionRow I side i J) ⊆ transitionBox I o side i := by
  have hrow := abs_le.mp (PilotGeometry.abs_transitionRow_le I side i J h1 h2)
  have hcol : Links.columnCoordinate I (transitionKey I o side i) J = (J : ℝ) - i :=
    Links.columnCoordinate_transitionWorld I o side i J
  have hs := Recipes.Primary.slope_lt_quarter I
  have hs0 : 0 < Recipes.Primary.slope I := PilotPrimary.slope_pos I
  have ha : 0 < wallSpacing I := by
    unfold wallSpacing
    have : (I.plan.g.s : ℝ) < 1 / 4 := hs
    have : (0 : ℝ) < I.plan.g.s := hs0
    nlinarith
  have hJ1 : (-62 : ℝ) ≤ (J : ℝ) - i := by
    have : ((-62 : ℤ) : ℝ) ≤ ((J - i : ℤ) : ℝ) := by exact_mod_cast h1
    push_cast at this; linarith
  have hJ2 : (J : ℝ) - i ≤ 62 := by
    have : ((J - i : ℤ) : ℝ) ≤ ((62 : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at this; linarith
  unfold linkBox transitionBox
  rw [hcol]
  apply PilotGeometry.coordBox_mono
  · nlinarith
  · nlinarith
  · linarith
  · linarith

end Geometry

/-! ### Meetings and cuts of two samples -/

section Meetings

variable (I : Run P p S)

/-- **Transition meetings move with the road and wall renumberings.** -/
theorem localTransitionMeeting_shift (hI : Side I) (o side : Fin 2) (i J : ℤ)
    {R R' : ParametrizedWalk} {A B : ℝ} {dR : ℤ} (hR : WindowShift R R' A B dR)
    (hA : A ≤ (J : ℝ) - Recipes.Primary.cutRadius I)
    (hB : (J : ℝ) + Recipes.Primary.cutRadius I ≤ B) {lift : ℝ} (hl0 : 0 ≤ lift) (hl1 : lift ≤ 1)
    {ω ω' : I.Ω} {dW : ℤ}
    (hW : Output.WindowAgree (Links.wall I (transitionKey I o side i) J ω)
      (Links.wall I (transitionKey I o side i) J ω') (-3) 3 dW)
    (hh : wallHeight I (transitionKey I o side i) J ω = wallHeight I (transitionKey I o side i) J ω') :
    localTransitionMeeting I o side i R' lift J ω' =
      localTransitionMeeting I o side i R lift J ω + (dR, dW) := by
  have hcr := PilotPrimary.cutRadius_nonneg I
  have hr0 := Recipes.Primary.heightRadius_nonneg I
  obtain ⟨w1, w2⟩ := transitionMeeting_window I hI o side i J hl0 hl1 ω
  unfold localTransitionMeeting localWallMeeting
  rw [← hh]
  exact localMeetPair_shift2 hR ⟨hW.left, hW.right, hW.pos, hW.clock⟩ hA (by linarith) hB w1
    (by linarith) w2

theorem localTransitionMeeting_range (hI : Side I) (o side : Fin 2) (i J : ℤ) (R : ParametrizedWalk)
    {A B : ℝ} (hA : A ≤ (J : ℝ) - Recipes.Primary.cutRadius I)
    (hB : (J : ℝ) + Recipes.Primary.cutRadius I ≤ B) {lift : ℝ} (hl0 : 0 ≤ lift) (hl1 : lift ≤ 1)
    (ω : I.Ω) :
    ⌊cutParameter R A⌋ ≤ (localTransitionMeeting I o side i R lift J ω).1 ∧
      (localTransitionMeeting I o side i R lift J ω).1 ≤ ⌈P1.lastParameter R B⌉ ∧
      ⌊cutParameter (transitionWall I o side i J ω) (-3)⌋ ≤
        (localTransitionMeeting I o side i R lift J ω).2 ∧
      (localTransitionMeeting I o side i R lift J ω).2 ≤
        ⌈P1.lastParameter (transitionWall I o side i J ω) 3⌉ := by
  have hcr := PilotPrimary.cutRadius_nonneg I
  have hr0 := Recipes.Primary.heightRadius_nonneg I
  obtain ⟨w1, w2⟩ := transitionMeeting_window I hI o side i J hl0 hl1 ω
  unfold localTransitionMeeting localWallMeeting
  obtain ⟨f1, f2⟩ := localMeetPair_fst_mem R (Links.wall I (transitionKey I o side i) J ω)
    (c := ((J - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift -
      wallHeight I (transitionKey I o side i) J ω - Recipes.Primary.heightRadius I)
    (e := ((J - i : ℤ) : ℝ) * Recipes.Primary.slope I + lift -
      wallHeight I (transitionKey I o side i) J ω + Recipes.Primary.heightRadius I)
    hA (by linarith) hB
  obtain ⟨g1, g2⟩ := localMeetPair_snd_mem R (Links.wall I (transitionKey I o side i) J ω)
    (a := (J : ℝ) - Recipes.Primary.cutRadius I) (b := (J : ℝ) + Recipes.Primary.cutRadius I)
    w1 (by linarith) w2
  exact ⟨f1, f2, g1, g2⟩

/-- **The total cut moves with the baseline renumbering.** -/
theorem totalCut_shift (hI : Side I) (o : Fin 2) (i : ℤ) {ω ω' : I.Ω} {A B : ℝ} {d₀ dW : ℤ}
    (hb : WindowShift (baselineRoad I o ω) (baselineRoad I o ω') A B d₀)
    (hA : A ≤ (i : ℝ) - Recipes.Primary.cutRadius I)
    (hB : (i : ℝ) + Recipes.Primary.cutRadius I ≤ B)
    (hW : Output.WindowAgree (Links.wall I (primaryKey o) i ω) (Links.wall I (primaryKey o) i ω')
      (-3) 3 dW)
    (hh : wallHeight I (primaryKey o) i ω = wallHeight I (primaryKey o) i ω') :
    Output.totalCut I o i ω' = Output.totalCut I o i ω + d₀ := by
  have hcr := PilotPrimary.cutRadius_nonneg I
  obtain ⟨w1, w2⟩ := primaryCut_window I hI o i ω
  have hoff : Output.offsets I o ω' i = Output.offsets I o ω i := hh.symm
  unfold Output.totalCut
  rw [hoff]
  exact primaryCutOccurrence_shift2 hb ⟨hW.left, hW.right, hW.pos, hW.clock⟩ hA (by linarith)
    hB w1 w2

theorem totalCut_range (o : Fin 2) (i : ℤ) (ω : I.Ω) {A B : ℝ}
    (hA : A ≤ (i : ℝ) - Recipes.Primary.cutRadius I)
    (hB : (i : ℝ) + Recipes.Primary.cutRadius I ≤ B) :
    ⌊cutParameter (baselineRoad I o ω) A⌋ ≤ Output.totalCut I o i ω ∧
      Output.totalCut I o i ω ≤ ⌈P1.lastParameter (baselineRoad I o ω) B⌉ := by
  have hcr := PilotPrimary.cutRadius_nonneg I
  exact primaryCutOccurrence_mem _ _ hA (by linarith) hB

end Meetings

/-! ### Transition routes of two samples -/

section Routes

variable {F : Measure ℝ≥0} [IsProbabilityMeasure F]
  (hPF : IsIIDWeights P F) (hp : 1 < p)
  (hMoment : ∫⁻ t, (t : ℝ≥0∞)^p ∂F < ∞) (hμ : IsShapeNorm P μ)

variable (I : Run P p S)

/-- The link part of the link agreement for the samples `ω, ω'` (`localCrossing_agree`): walls agreeing near their
origins, with equal heights, marked gauges and link-box environment, give the same selected link up
to the renumberings. -/
def LinkAgreement (ω ω' : I.Ω) : Prop :=
  ∀ (w : WorldKey) (j : ℤ) (row : ℝ) (d₀ d₁ : ℤ),
    Output.WindowAgree (Links.wall I w j ω) (Links.wall I w j ω') (-3) 3 d₀ →
    Output.WindowAgree (Links.wall I w (j + 1) ω) (Links.wall I w (j + 1) ω') (-3) 3 d₁ →
    wallHeight I w j ω = wallHeight I w j ω' →
    wallHeight I w (j + 1) ω = wallHeight I w (j + 1) ω' →
    |row - wallHeight I w j ω| ≤ 2 → |row - wallHeight I w (j + 1) ω| ≤ 2 →
    (∀ k ∈ Icc (-4 : ℤ) 4, phasedMarkedGauge hPF hp hMoment hμ I w j ω k =
      phasedMarkedGauge hPF hp hMoment hμ I w j ω' k) →
    (∀ k ∈ Icc (-4 : ℤ) 4, phasedMarkedGauge hPF hp hMoment hμ I w (j + 1) ω k =
      phasedMarkedGauge hPF hp hMoment hμ I w (j + 1) ω' k) →
    (∀ e ∈ linkBox I w j row, Gauges.environment I w ω e = Gauges.environment I w ω' e) →
    Output.localSelectedLink hPF hp hMoment hμ I w j row ω' =
      (Output.localSelectedLink hPF hp hMoment hμ I w j row ω).map
        fun q => ((q.1.1 + d₀, q.1.2 + d₁), q.2)

/-- **The chain of a transition whose wall and box inputs agree** moves with the wall renumberings,
and its end occurrences lie in the shift ranges of its end walls. -/
theorem tChain_shift (o side : Fin 2) (i k : ℤ) {ω ω' : I.Ω}
    (hX : LinkAgreement hPF hp hMoment hμ I ω ω') (e : ℤ → ℤ) (hk1 : i - 63 ≤ k) (hk2 : k ≤ i)
    (hnear : ∀ J ∈ Icc (k + 1) (k + 62),
      |transitionRow I side i J - wallHeight I (transitionKey I o side i) J ω| ≤ 2 ∧
        |transitionRow I side i J - wallHeight I (transitionKey I o side i) (J + 1) ω| ≤ 2)
    (htw : ∀ J ∈ Icc (i - 70) (i + 70),
      Output.WallInputsAgree hPF hp hMoment hμ I (transitionKey I o side i) J ω ω')
    (he : ∀ J ∈ Icc (i - 70) (i + 70),
      Output.WindowAgree (Links.wall I (transitionKey I o side i) J ω)
        (Links.wall I (transitionKey I o side i) J ω') (-3) 3 (e J))
    (henv : ∀ x ∈ transitionBox I o side i,
      Gauges.environment I (transitionKey I o side i) ω x =
        Gauges.environment I (transitionKey I o side i) ω' x) :
    (Output.localTChain hPF hp hMoment hμ I o side i k (transitionRow I side i) ω' 61 =
      (Output.localTChain hPF hp hMoment hμ I o side i k (transitionRow I side i) ω 61).map
        fun c => ((c.1.1 + e (k + 1), c.1.2 + e (k + 1 + 1)),
          (c.2.1.1 + e (k + 1 + ((61 : ℕ) : ℤ)), c.2.1.2 + e (k + 63)), c.2.2)) ∧
    (∀ c, Output.localTChain hPF hp hMoment hμ I o side i k (transitionRow I side i) ω 61 = some c →
      c.1.1 ≤ ⌈P1.lastParameter (transitionWall I o side i (k + 1) ω) 3⌉ ∧
        ⌊cutParameter (transitionWall I o side i (k + 63) ω) (-3)⌋ ≤ c.2.1.2) ∧
    (∀ J ∈ Icc (k + 1) (k + 63),
      WindowShift (transitionWall I o side i J ω) (transitionWall I o side i J ω') (-3) 3 (e J)) := by
  have hlink : ∀ J ∈ Icc (k + 1) (k + 62),
      Output.localTLink hPF hp hMoment hμ I o side i J (transitionRow I side i J) ω' =
        (Output.localTLink hPF hp hMoment hμ I o side i J (transitionRow I side i J) ω).map
          fun q => ((q.1.1 + e J, q.1.2 + e (J + 1)), q.2) := by
    intro J hJ
    have hJm : J ∈ Icc (i - 70) (i + 70) := ⟨by have := hJ.1; omega, by have := hJ.2; omega⟩
    have hJm' : J + 1 ∈ Icc (i - 70) (i + 70) := ⟨by have := hJ.1; omega, by have := hJ.2; omega⟩
    obtain ⟨r0, r1⟩ := hnear J hJ
    exact hX (transitionKey I o side i) J (transitionRow I side i J) (e J) (e (J + 1)) (he J hJm)
      (he (J + 1) hJm') (htw J hJm).height (htw (J + 1) hJm').height r0 r1 (htw J hJm).gauge
      (htw (J + 1) hJm').gauge (fun x hx => henv x (linkBox_subset I o side i J
        (by have := hJ.1; omega) (by have := hJ.2; omega) hx))
  have hrange : ∀ J ∈ Icc (k + 1) (k + 62), ∀ q,
      Output.localTLink hPF hp hMoment hμ I o side i J (transitionRow I side i J) ω = some q →
        ⌊cutParameter (transitionWall I o side i J ω) (-3)⌋ ≤ q.1.1 ∧
        q.1.1 ≤ ⌈P1.lastParameter (transitionWall I o side i J ω) 3⌉ ∧
        ⌊cutParameter (transitionWall I o side i (J + 1) ω) (-3)⌋ ≤ q.1.2 ∧
        q.1.2 ≤ ⌈P1.lastParameter (transitionWall I o side i (J + 1) ω) 3⌉ := by
    intro J hJ q hq
    obtain ⟨r0, r1⟩ := hnear J hJ
    exact selectedLink_range hPF hp hMoment hμ I (transitionKey I o side i) J _ ω r0 r1 hq
  have hwall : ∀ J ∈ Icc (k + 1) (k + 63),
      WindowShift (transitionWall I o side i J ω) (transitionWall I o side i J ω') (-3) 3 (e J) := by
    intro J hJ
    have h := he J ⟨by have := hJ.1; omega, by have := hJ.2; omega⟩
    exact ⟨h.left, h.right, h.pos, h.clock⟩
  have h63 : k + 1 + ((61 : ℕ) : ℤ) + 1 = k + 63 := by push_cast; ring
  have hchain := localTChain_shift hPF hp hMoment hμ (k := k) (row := transitionRow I side i) e
    hlink hrange hwall 61 le_rfl
  rw [h63] at hchain
  refine ⟨hchain, fun c hc => ?_, hwall⟩
  obtain ⟨q, hq, hcq⟩ := localTChain_first hPF hp hMoment hμ hc
  obtain ⟨q', hq', hcq'⟩ := localTChain_last hPF hp hMoment hμ hc
  obtain ⟨-, h1, -, -⟩ := hrange (k + 1) ⟨le_rfl, by omega⟩ q hq
  obtain ⟨-, -, h2, -⟩ := hrange (k + 1 + ((61 : ℕ) : ℤ)) ⟨by omega, by omega⟩ q' hq'
  rw [h63] at h2
  rw [hcq, hcq']
  exact ⟨h1, h2⟩

/-- **Incoming routes of two samples whose inputs agree.** -/
theorem localIncomingRoute_shift (hI : Side I) (o : Fin 2) (s₀ s₁ i : ℤ) (hi : i ∈ Icc s₀ s₁)
    {ω ω' : I.Ω} (hX : LinkAgreement hPF hp hMoment hμ I ω ω') {d₀ d : ℤ} (e : ℤ → ℤ)
    (hb : WindowShift (baselineRoad I o ω) (baselineRoad I o ω') ((s₀ : ℝ) - 3) ((s₁ : ℝ) + 3) d₀)
    (hsp : WindowShift (spareRoad I o ω) (spareRoad I o ω') ((s₀ : ℝ) - 70) ((s₁ : ℝ) + 70) d)
    (hpw : Output.WallInputsAgree hPF hp hMoment hμ I (primaryKey o) i ω ω')
    (htw : ∀ J ∈ Icc (i - 70) (i + 70),
      Output.WallInputsAgree hPF hp hMoment hμ I (transitionKey I o 0 i) J ω ω')
    (he : ∀ J ∈ Icc (i - 70) (i + 70),
      Output.WindowAgree (Links.wall I (transitionKey I o 0 i) J ω)
        (Links.wall I (transitionKey I o 0 i) J ω') (-3) 3 (e J))
    (henv : ∀ x ∈ transitionBox I o 0 i,
      Gauges.environment I (transitionKey I o 0 i) ω x =
        Gauges.environment I (transitionKey I o 0 i) ω' x) :
    Output.localIncomingRoute hPF hp hMoment hμ I o i ω' =
      (Output.localIncomingRoute hPF hp hMoment hμ I o i ω).map fun q => (q.1 + d, q.2) := by
  obtain ⟨hi0, hi1⟩ := hi
  have hi0' : (s₀ : ℝ) ≤ i := by exact_mod_cast hi0
  have hi1' : (i : ℝ) ≤ s₁ := by exact_mod_cast hi1
  have hcr0 := PilotPrimary.cutRadius_nonneg I
  have hcr1 := PilotPrimary.cutRadius_le I
  have hs0 : 0 < Recipes.Primary.slope I := PilotPrimary.slope_pos I
  have hs1 := slope_lt_tenth I hI
  obtain ⟨hchain, hends, hwall⟩ := tChain_shift hPF hp hMoment hμ I o 0 i i hX e (by omega) le_rfl
    (fun J hJ => incomingRow_near I hI o i J (by have := hJ.1; omega) (by have := hJ.2; omega) ω)
    htw he henv
  have mfirst := localTransitionMeeting_shift I hI o 0 i (i + 1) hb (lift := 0)
    (by push_cast; linarith) (by push_cast; linarith) le_rfl zero_le_one
    (he (i + 1) ⟨by omega, by omega⟩) (htw (i + 1) ⟨by omega, by omega⟩).height
  have mlast := localTransitionMeeting_shift I hI o 0 i (i + 63) hsp
    (lift := 10 * Recipes.Primary.slope I) (by push_cast; linarith) (by push_cast; linarith)
    (by linarith) (by linarith) (he (i + 63) ⟨by omega, by omega⟩)
    (htw (i + 63) ⟨by omega, by omega⟩).height
  have rfirst := localTransitionMeeting_range I hI o 0 i (i + 1) (baselineRoad I o ω)
    (A := (s₀ : ℝ) - 3) (B := (s₁ : ℝ) + 3) (lift := 0) (by push_cast; linarith)
    (by push_cast; linarith) le_rfl zero_le_one ω
  have rlast := localTransitionMeeting_range I hI o 0 i (i + 63) (spareRoad I o ω)
    (A := (s₀ : ℝ) - 70) (B := (s₁ : ℝ) + 70) (lift := 10 * Recipes.Primary.slope I)
    (by push_cast; linarith) (by push_cast; linarith) (by linarith) (by linarith) ω
  obtain ⟨dW, hdW⟩ := hpw.wall
  have hcut := totalCut_shift I hI o i hb (by linarith) (by linarith) hdW hpw.height
  have rcut := totalCut_range I o i ω (A := (s₀ : ℝ) - 3) (B := (s₁ : ℝ) + 3) (by linarith)
    (by linarith)
  unfold Output.localIncomingRoute
  dsimp only
  rw [hchain, mfirst, mlast, hcut]
  cases hc : Output.localTChain hPF hp hMoment hμ I o 0 i i (transitionRow I 0 i) ω 61 with
  | none => rfl
  | some c =>
    obtain ⟨hc1, hc2⟩ := hends c hc
    simp only [Option.map_some, Option.bind_some, Prod.fst_add, Prod.snd_add]
    rw [forwardSI_windowShift hb rcut.1 rfirst.2.1,
      forwardSI_windowShift (hwall (i + 1) ⟨le_rfl, by omega⟩) rfirst.2.2.1 hc1,
      forwardSI_windowShift (hwall (i + 63) ⟨by omega, le_rfl⟩) hc2 rlast.2.2.2]
    simp only [Option.map_bind, Option.map_map, Function.comp_def]

/-- **Outgoing routes of two samples whose inputs agree.** -/
theorem localOutgoingRoute_shift (hI : Side I) (o : Fin 2) (s₀ s₁ j : ℤ) (hj : j ∈ Icc s₀ s₁)
    {ω ω' : I.Ω} (hX : LinkAgreement hPF hp hMoment hμ I ω ω') {d₀ d : ℤ} (e : ℤ → ℤ)
    (hb : WindowShift (baselineRoad I o ω) (baselineRoad I o ω') ((s₀ : ℝ) - 3) ((s₁ : ℝ) + 3) d₀)
    (hsp : WindowShift (spareRoad I o ω) (spareRoad I o ω') ((s₀ : ℝ) - 70) ((s₁ : ℝ) + 70) d)
    (hpw : Output.WallInputsAgree hPF hp hMoment hμ I (primaryKey o) (j + 1) ω ω')
    (htw : ∀ J ∈ Icc (j - 70) (j + 70),
      Output.WallInputsAgree hPF hp hMoment hμ I (transitionKey I o 1 j) J ω ω')
    (he : ∀ J ∈ Icc (j - 70) (j + 70),
      Output.WindowAgree (Links.wall I (transitionKey I o 1 j) J ω)
        (Links.wall I (transitionKey I o 1 j) J ω') (-3) 3 (e J))
    (henv : ∀ x ∈ transitionBox I o 1 j,
      Gauges.environment I (transitionKey I o 1 j) ω x =
        Gauges.environment I (transitionKey I o 1 j) ω' x) :
    Output.localOutgoingRoute hPF hp hMoment hμ I o j ω' =
      (Output.localOutgoingRoute hPF hp hMoment hμ I o j ω).map fun q => (q.1 + d, q.2) := by
  obtain ⟨hj0, hj1⟩ := hj
  have hj0' : (s₀ : ℝ) ≤ j := by exact_mod_cast hj0
  have hj1' : (j : ℝ) ≤ s₁ := by exact_mod_cast hj1
  have hcr0 := PilotPrimary.cutRadius_nonneg I
  have hcr1 := PilotPrimary.cutRadius_le I
  have hs0 : 0 < Recipes.Primary.slope I := PilotPrimary.slope_pos I
  have hs1 := slope_lt_tenth I hI
  obtain ⟨hchain, hends, hwall⟩ := tChain_shift hPF hp hMoment hμ I o 1 j (j - 63) hX e
    (by omega) (by omega)
    (fun J hJ => outgoingRow_near I hI o j J (by have := hJ.1; omega) (by have := hJ.2; omega) ω)
    htw he henv
  have mfirst := localTransitionMeeting_shift I hI o 1 j (j - 63 + 1) hsp
    (lift := 10 * Recipes.Primary.slope I) (by push_cast; linarith) (by push_cast; linarith)
    (by linarith) (by linarith) (he (j - 63 + 1) ⟨by omega, by omega⟩)
    (htw (j - 63 + 1) ⟨by omega, by omega⟩).height
  have mlast := localTransitionMeeting_shift I hI o 1 j (j - 63 + 63) hb (lift := 0)
    (by push_cast; linarith) (by push_cast; linarith) le_rfl zero_le_one
    (he (j - 63 + 63) ⟨by omega, by omega⟩) (htw (j - 63 + 63) ⟨by omega, by omega⟩).height
  have rfirst := localTransitionMeeting_range I hI o 1 j (j - 63 + 1) (spareRoad I o ω)
    (A := (s₀ : ℝ) - 70) (B := (s₁ : ℝ) + 70) (lift := 10 * Recipes.Primary.slope I)
    (by push_cast; linarith) (by push_cast; linarith) (by linarith) (by linarith) ω
  have rlast := localTransitionMeeting_range I hI o 1 j (j - 63 + 63) (baselineRoad I o ω)
    (A := (s₀ : ℝ) - 3) (B := (s₁ : ℝ) + 3) (lift := 0) (by push_cast; linarith)
    (by push_cast; linarith) le_rfl zero_le_one ω
  obtain ⟨dW, hdW⟩ := hpw.wall
  have hcut := totalCut_shift I hI o (j + 1) hb (by push_cast; linarith) (by push_cast; linarith)
    hdW hpw.height
  have rcut := totalCut_range I o (j + 1) ω (A := (s₀ : ℝ) - 3) (B := (s₁ : ℝ) + 3)
    (by push_cast; linarith) (by push_cast; linarith)
  unfold Output.localOutgoingRoute
  dsimp only
  rw [hchain, mfirst, mlast, hcut]
  cases hc : Output.localTChain hPF hp hMoment hμ I o 1 j (j - 63) (transitionRow I 1 j) ω 61 with
  | none => rfl
  | some c =>
    obtain ⟨hc1, hc2⟩ := hends c hc
    simp only [Option.map_some, Option.bind_some, Prod.fst_add, Prod.snd_add]
    rw [forwardSI_windowShift (hwall (j - 63 + 1) ⟨le_rfl, by omega⟩) rfirst.2.2.1 hc1,
      forwardSI_windowShift (hwall (j - 63 + 63) ⟨by omega, le_rfl⟩) hc2 rlast.2.2.2,
      forwardSI_windowShift hb rlast.1 rcut.2]
    simp only [Option.map_bind, Option.map_map, Function.comp_def]

/-- **The meetings and forward portions of two window-shifted roads agree**, with the link
agreement as input. -/
theorem localRoutes_agree_of (hI : Side I) (o : Fin 2) (ω ω' : I.Ω) (s₀ s₁ : ℤ)
    (hX : LinkAgreement hPF hp hMoment hμ I ω ω')
    (hP : Output.PrimaryInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁)
    (hT : Output.TransitionInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁)
    (hS : Output.SpareInputsAgree hPF hp hMoment hμ I o ω ω' s₀ s₁) :
    ∃ d : ℤ, Output.WindowAgree (spareRoad I o ω) (spareRoad I o ω') ((s₀ : ℝ) - 70)
        ((s₁ : ℝ) + 70) d ∧
      (∀ j ∈ Icc s₀ s₁, Output.localIncomingRoute hPF hp hMoment hμ I o j ω' =
        (Output.localIncomingRoute hPF hp hMoment hμ I o j ω).map fun q => (q.1 + d, q.2)) ∧
      (∀ j ∈ Icc s₀ s₁, Output.localOutgoingRoute hPF hp hMoment hμ I o j ω' =
        (Output.localOutgoingRoute hPF hp hMoment hμ I o j ω).map fun q => (q.1 + d, q.2)) := by
  obtain ⟨d, hd⟩ := hS.road
  obtain ⟨d₀, hd₀⟩ := hP.baseline
  have hsp : WindowShift (spareRoad I o ω) (spareRoad I o ω') ((s₀ : ℝ) - 70) ((s₁ : ℝ) + 70) d :=
    ⟨hd.left, hd.right, hd.pos, hd.clock⟩
  have hb : WindowShift (baselineRoad I o ω) (baselineRoad I o ω') ((s₀ : ℝ) - 3) ((s₁ : ℝ) + 3)
      d₀ := ⟨hd₀.left, hd₀.right, hd₀.pos, hd₀.clock⟩
  refine ⟨d, hd, fun j hj => ?_, fun j hj => ?_⟩
  · have hj' : j ∈ Icc (s₀ - 1) (s₁ + 1) := ⟨by have := hj.1; omega, by have := hj.2; omega⟩
    choose! e he using fun J (hJ : J ∈ Icc (j - 70) (j + 70)) => (hT.walls 0 j hj' J hJ).wall
    exact localIncomingRoute_shift hPF hp hMoment hμ I hI o s₀ s₁ j hj hX e hb hsp
      (hP.walls j ⟨by have := hj.1; omega, by have := hj.2; omega⟩) (hT.walls 0 j hj') he
      (hT.env 0 j hj')
  · have hj' : j ∈ Icc (s₀ - 1) (s₁ + 1) := ⟨by have := hj.1; omega, by have := hj.2; omega⟩
    choose! e he using fun J (hJ : J ∈ Icc (j - 70) (j + 70)) => (hT.walls 1 j hj' J hJ).wall
    exact localOutgoingRoute_shift hPF hp hMoment hμ I hI o s₀ s₁ j hj hX e hb hsp
      (hP.walls (j + 1) ⟨by have := hj.1; omega, by have := hj.2; omega⟩) (hT.walls 1 j hj') he
      (hT.env 1 j hj')

end Routes

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotWindow
