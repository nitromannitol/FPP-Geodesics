/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement.SpareRoad
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Records.P1_Coding_EntryLookup
public import AhlbergHoffman.Strict.R415.Recipes.Integrator.LocalComparison.Records.P1_Coding_Portion
import Mathlib.Tactic

/-! # Roads agreeing on a window up to an index shift

Window records are relative: they keep edges, fractions and clocks, not absolute occurrence
numbers. Two roads with the same record entries on a window agree there up to one index shift
(`windowShift_of_entries`); world roads agreeing on the tube inputs of a window have the same
entries (`worldRoad_windowShift`, from `AdmissibleRoad.locality`); two normalized roads
agreeing on every window are equal (`eq_of_windowShift`). Under a window shift the first cuts, the
canonical window meetings with their local fallbacks (`localMeetPair`) and the raw costs between
integer occurrences move with the shift.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal Classical

namespace AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement

open AhlbergHoffman.Strict.R415.Integrator AhlbergHoffman.Strict.R415.Recipes
  AhlbergHoffman.Strict.R415.Recipes.Output AhlbergHoffman.Strict.R415.Closure.Improvement
  AhlbergHoffman.Strict.R415.Recipes.Integrator.LinkCoding.MomentEstimates

variable {P : Measure Config} [IsProbabilityMeasure P] {p : ℝ} {μ : PlaneNorm}
  {S : Schedule μ}

/-- `R'` agrees with `R` on the occurrence portion of the nominal window `[a, b]`, up to the index
shift `d`. -/
structure WindowShift (R R' : ParametrizedWalk) (a b : ℝ) (d : ℤ) : Prop where
  left : cutParameter R' a = cutParameter R a + d
  right : P1.lastParameter R' b = P1.lastParameter R b + d
  pos : ∀ k : ℤ, ⌊cutParameter R a⌋ ≤ k → k ≤ ⌈P1.lastParameter R b⌉ → R'.1.1 (k + d) = R.1.1 k
  clock : ∀ u : ℝ, cutParameter R a ≤ u → u ≤ P1.lastParameter R b → R'.1.2 (u + d) = R.1.2 u

/-! ### Decoding records -/

theorem default_roadEntry_fractions : (default : P1.RoadEntry).2.1 = (0, 0) := rfl

/-- Two roads with the same record entries on `[a, b]` agree there up to an index shift. -/
theorem windowShift_of_entries {R R' : ParametrizedWalk} {a b : ℝ} (hab : a < b)
    (h : ∀ k : ℕ, P1.recordEntry (roadRecord R a b hab.le).2 k =
      P1.recordEntry (roadRecord R' a b hab.le).2 k) :
    WindowShift R R' a b (⌊cutParameter R' a⌋ - ⌊cutParameter R a⌋) := by
  set l := cutParameter R a
  set r := P1.lastParameter R b
  set l' := cutParameter R' a
  set r' := P1.lastParameter R' b
  set d := ⌊l'⌋ - ⌊l⌋
  have hlr : l < r := P1.cutParameter_lt_lastParameter R hab
  have hlr' : l' < r' := P1.cutParameter_lt_lastParameter R' hab
  set N := P1.portionLength l r
  set N' := P1.portionLength l' r'
  have hN := P1.portionLength_cast hlr
  have hN' := P1.portionLength_cast hlr'
  -- entries inside the portion
  have hin (k : ℕ) (hk : k < N) : P1.recordEntry (roadRecord R a b hab.le).2 k =
      P1.occurrenceEntry (R, l, r) k := P1.recordEntry_roadRecord R hab k hk
  have hin' (k : ℕ) (hk : k < N') : P1.recordEntry (roadRecord R' a b hab.le).2 k =
      P1.occurrenceEntry (R', l', r') k := P1.recordEntry_roadRecord R' hab k hk
  have hout (k : ℕ) (hk : N ≤ k) : P1.recordEntry (roadRecord R a b hab.le).2 k = default := by
    have hl := P1.roadRecord_length R hab
    simp only [P1.recordEntry, List.getElem?_eq_none (hl ▸ hk : (roadRecord R a b hab.le).2.length ≤ k),
      Option.getD_none]
  have hout' (k : ℕ) (hk : N' ≤ k) : P1.recordEntry (roadRecord R' a b hab.le).2 k = default := by
    have hl := P1.roadRecord_length R' hab
    simp only [P1.recordEntry,
      List.getElem?_eq_none (hl ▸ hk : (roadRecord R' a b hab.le).2.length ≤ k), Option.getD_none]
  have hfrac (x : P1.RecordDomain) (k : ℕ) :
      (P1.occurrenceEntry x k).2.1 = (P1.occurrenceLeft x k - P1.occurrenceIndex x k,
        P1.occurrenceRight x k - P1.occurrenceIndex x k) := rfl
  -- equal lengths
  have hNN : N = N' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have e := h N
      rw [hout N le_rfl, hin' N hlt] at e
      have hp := P1.occurrence_positive R' hlr' N hlt
      have e2 := congrArg (fun x : P1.RoadEntry => x.2.1) e
      simp only [default_roadEntry_fractions, hfrac, Prod.mk.injEq] at e2
      linarith [e2.1, e2.2]
    · have e := h N'
      rw [hout' N' le_rfl, hin N' hlt] at e
      have hp := P1.occurrence_positive R hlr N' hlt
      have e2 := congrArg (fun x : P1.RoadEntry => x.2.1) e
      simp only [default_roadEntry_fractions, hfrac, Prod.mk.injEq] at e2
      linarith [e2.1, e2.2]
  have hent (k : ℕ) (hk : k < N) : P1.occurrenceEntry (R, l, r) k =
      P1.occurrenceEntry (R', l', r') k := by
    rw [← hin k hk, ← hin' k (hNN ▸ hk)]
    exact h k
  have hNpos : 0 < N := by
    have : (0 : ℤ) < N := by rw [hN]; exact sub_pos.mpr (Int.floor_lt_ceil_of_lt hlr)
    exact_mod_cast this
  -- components of equal entries
  have hidx (k : ℕ) : P1.occurrenceIndex (R', l', r') k = P1.occurrenceIndex (R, l, r) k + d := by
    simp only [P1.occurrenceIndex, d]
    ring
  have hL (k : ℕ) (hk : k < N) :
      P1.occurrenceLeft (R', l', r') k = P1.occurrenceLeft (R, l, r) k + d := by
    have e := congrArg (fun x : P1.RoadEntry => x.2.1.1) (hent k hk)
    simp only [hfrac] at e
    rw [hidx] at e
    push_cast at e
    linarith
  have hR (k : ℕ) (hk : k < N) :
      P1.occurrenceRight (R', l', r') k = P1.occurrenceRight (R, l, r) k + d := by
    have e := congrArg (fun x : P1.RoadEntry => x.2.1.2) (hent k hk)
    simp only [hfrac] at e
    rw [hidx] at e
    push_cast at e
    linarith
  have hP0 (k : ℕ) (hk : k < N) :
      R'.1.1 (P1.occurrenceIndex (R, l, r) k + d) = R.1.1 (P1.occurrenceIndex (R, l, r) k) := by
    have e := congrArg (fun x : P1.RoadEntry => x.1.1) (hent k hk)
    simp only [P1.occurrenceEntry] at e
    rw [hidx] at e
    exact e.symm
  have hP1 (k : ℕ) (hk : k < N) :
      R'.1.1 (P1.occurrenceIndex (R, l, r) k + 1 + d) =
        R.1.1 (P1.occurrenceIndex (R, l, r) k + 1) := by
    have e := congrArg (fun x : P1.RoadEntry => x.1.2) (hent k hk)
    simp only [P1.occurrenceEntry] at e
    rw [hidx] at e
    rw [show P1.occurrenceIndex (R, l, r) k + 1 + d = P1.occurrenceIndex (R, l, r) k + d + 1 by ring]
    exact e.symm
  have hC (k : ℕ) (hk : k < N) :
      P1.segmentClock R (P1.occurrenceLeft (R, l, r) k) (P1.occurrenceRight (R, l, r) k) =
        P1.segmentClock R' (P1.occurrenceLeft (R', l', r') k) (P1.occurrenceRight (R', l', r') k) :=
    congrArg (fun x : P1.RoadEntry => x.2.2) (hent k hk)
  -- the window ends
  have hl0 : P1.occurrenceLeft (R, l, r) 0 = l := by
    simp only [P1.occurrenceLeft, P1.occurrenceIndex, Nat.cast_zero, add_zero]
    exact max_eq_left (Int.floor_le l)
  have hl0' : P1.occurrenceLeft (R', l', r') 0 = l' := by
    simp only [P1.occurrenceLeft, P1.occurrenceIndex, Nat.cast_zero, add_zero]
    exact max_eq_left (Int.floor_le l')
  have hleft : l' = l + d := by
    have := hL 0 hNpos
    rw [hl0, hl0'] at this
    exact this
  have hlast (x : P1.RecordDomain) (hx : x.2.1 < x.2.2) :
      P1.occurrenceRight x (P1.portionLength x.2.1 x.2.2 - 1) = x.2.2 := by
    have hc := P1.portionLength_cast hx
    have hpos : 0 < P1.portionLength x.2.1 x.2.2 := by
      have : (0 : ℤ) < P1.portionLength x.2.1 x.2.2 := by
        rw [hc]; exact sub_pos.mpr (Int.floor_lt_ceil_of_lt hx)
      exact_mod_cast this
    simp only [P1.occurrenceRight, P1.occurrenceIndex]
    have hi : ⌊x.2.1⌋ + ((P1.portionLength x.2.1 x.2.2 - 1 : ℕ) : ℤ) + 1 = ⌈x.2.2⌉ := by
      push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hpos.ne')]
      omega
    have hi' : ((⌊x.2.1⌋ + ((P1.portionLength x.2.1 x.2.2 - 1 : ℕ) : ℤ) : ℤ) : ℝ) + 1 =
        (⌈x.2.2⌉ : ℝ) := by exact_mod_cast hi
    rw [hi']
    exact min_eq_left (Int.le_ceil _)
  have hright : r' = r + d := by
    have h1 := hlast (R, l, r) hlr
    have h2 := hlast (R', l', r') hlr'
    simp only at h1 h2
    have h2' : P1.occurrenceRight (R', l', r') (N - 1) = r' := by
      rw [hNN]; exact h2
    have := hR (N - 1) (Nat.sub_lt hNpos one_pos)
    rw [h1, h2'] at this
    exact this
  refine ⟨hleft, hright, ?_, ?_⟩
  · intro k hk1 hk2
    change ⌊l⌋ ≤ k at hk1
    change k ≤ ⌈r⌉ at hk2
    have hNz : ((N : ℕ) : ℤ) = ⌈r⌉ - ⌊l⌋ := hN
    by_cases hkN : k < ⌈r⌉
    · set m := (k - ⌊l⌋).toNat
      have hm : (m : ℤ) = k - ⌊l⌋ := Int.toNat_of_nonneg (by omega)
      have hmN : m < N := by
        have : (m : ℤ) < N := by rw [hm, hNz]; omega
        exact_mod_cast this
      have e := hP0 m hmN
      have hkidx : P1.occurrenceIndex (R, l, r) m = k := by
        simp only [P1.occurrenceIndex]
        omega
      rw [hkidx] at e
      exact e
    · have hk : k = ⌈r⌉ := le_antisymm hk2 (not_lt.mp hkN)
      have e := hP1 (N - 1) (Nat.sub_lt hNpos one_pos)
      have hkidx : P1.occurrenceIndex (R, l, r) (N - 1) + 1 = k := by
        simp only [P1.occurrenceIndex]
        push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hNpos.ne')]
        omega
      rw [hkidx] at e
      exact e
  · intro u hu1 hu2
    change l ≤ u at hu1
    change u ≤ r at hu2
    set m := min (⌊u⌋ - ⌊l⌋).toNat (N - 1)
    have hmN : m < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hNpos one_pos)
    have hfl : ⌊l⌋ ≤ ⌊u⌋ := Int.floor_mono hu1
    have hmle : (m : ℤ) ≤ ⌊u⌋ - ⌊l⌋ := by
      have := min_le_left (⌊u⌋ - ⌊l⌋).toNat (N - 1)
      have h3 : (((⌊u⌋ - ⌊l⌋).toNat : ℕ) : ℤ) = ⌊u⌋ - ⌊l⌋ := Int.toNat_of_nonneg (by omega)
      have : (m : ℤ) ≤ (((⌊u⌋ - ⌊l⌋).toNat : ℕ) : ℤ) := by exact_mod_cast this
      omega
    have hum : P1.occurrenceLeft (R, l, r) m ≤ u := by
      simp only [P1.occurrenceLeft, P1.occurrenceIndex]
      refine max_le hu1 ?_
      push_cast
      have : ((⌊l⌋ + (m : ℤ) : ℤ) : ℝ) ≤ (⌊u⌋ : ℝ) := by exact_mod_cast (by omega : ⌊l⌋ + (m : ℤ) ≤ ⌊u⌋)
      push_cast at this
      linarith [Int.floor_le u]
    have hvm : u ≤ P1.occurrenceRight (R, l, r) m := by
      simp only [P1.occurrenceRight, P1.occurrenceIndex]
      refine le_min hu2 ?_
      push_cast
      by_cases hcase : (⌊u⌋ - ⌊l⌋).toNat ≤ N - 1
      · have hmeq : m = (⌊u⌋ - ⌊l⌋).toNat := min_eq_left hcase
        have h3 : ((m : ℕ) : ℤ) = ⌊u⌋ - ⌊l⌋ := by rw [hmeq]; exact Int.toNat_of_nonneg (by omega)
        have : ((⌊l⌋ + (m : ℤ) : ℤ) : ℝ) = (⌊u⌋ : ℝ) := by exact_mod_cast (by omega : ⌊l⌋ + (m : ℤ) = ⌊u⌋)
        push_cast at this
        linarith [Int.lt_floor_add_one u]
      · have hmeq : m = N - 1 := min_eq_right (by omega)
        have h3 : ((m : ℕ) : ℤ) = N - 1 := by
          rw [hmeq]; push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hNpos.ne')]; ring
        have : ((⌊l⌋ + (m : ℤ) : ℤ) : ℝ) + 1 = (⌈r⌉ : ℝ) := by
          exact_mod_cast (by omega : ⌊l⌋ + (m : ℤ) + 1 = ⌈r⌉)
        push_cast at this
        linarith [Int.le_ceil r]
    have hpos := P1.occurrence_positive R hlr m hmN
    set u₀ := P1.occurrenceLeft (R, l, r) m
    set v₀ := P1.occurrenceRight (R, l, r) m
    set t : ℝ := (u - u₀) / (v₀ - u₀)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have e := congrArg (fun f : C(unitInterval, ℝ) => f ⟨t, ht0, ht1⟩) (hC m hmN)
    simp only [P1.segmentClock, ContinuousMap.coe_mk] at e
    rw [hL m hmN, hR m hmN] at e
    have hne : v₀ - u₀ ≠ 0 := (sub_pos.mpr hpos).ne'
    have hu : u₀ + t * (v₀ - u₀) = u := by
      simp only [t]
      rw [div_mul_cancel₀ _ hne]
      ring
    have hu' : u₀ + d + t * (v₀ + d - (u₀ + d)) = u + d := by
      rw [show v₀ + d - (u₀ + d) = v₀ - u₀ by ring]
      linarith
    rw [hu, hu'] at e
    exact e.symm

/-! ### World roads -/

/-- **World roads agreeing on the tube inputs of a window agree there up to an index shift**
(`AdmissibleRoad.locality`, entry by entry). -/
theorem worldRoad_windowShift (I : Run P p S) {v : Plane} {radius : ℝ}
    (R : AdmissibleRoad P I.n I.plan.g.frame v radius I.U) (T : Set Edge) (w : WorldKey)
    (r : RoadCopy I.periods I.plan.phaseSize) (z : ℤ × ℤ) {a b : ℝ} (hab : a < b)
    (J : Set I.Coord)
    (hE : ∀ e ∈ localityEdges I v a b,
      World.environmentCoordinate T w (Bridge.edgeShift z e) ∈ J)
    (hJ : ∀ i ∈ localityPrivate I v a b, (.inr (.inl (r, I.U.shift z i)) : I.Coord) ∈ J)
    (ω ω' : I.Ω) (h : ∀ q ∈ J, ω q = ω' q) :
    ∃ d, WindowShift (World.road R T w r z ω) (World.road R T w r z ω') a b d := by
  have hm := measurable_world_record_of_support I R T w r z a b hab.le J hE hJ
  refine ⟨_, windowShift_of_entries hab fun k => ?_⟩
  have hk := @Access.eq_of_measurable_iSup_comap _ _ _ J _ _ _ _
    ((P1.measurable_recordEntry k).comp (measurable_snd.comp hm)) ω ω' h
  exact hk

/-! ### Normalized roads agreeing on every window -/

theorem windowShift_zero_of_normalized {R R' : ParametrizedWalk} {a b : ℝ} {d : ℤ}
    (hw : WindowShift R R' a b d) (ha : a ≤ R.1.2 (-1)) (hb : R.1.2 0 ≤ b) : d = 0 := by
  have hm1 : cutParameter R a ≤ (-1 : ℝ) := (P1.cutParameter_le_iff R a _).mpr (by exact_mod_cast ha)
  have h0 : (0 : ℝ) ≤ P1.lastParameter R b := (P1.le_lastParameter_iff R b 0).mpr (by exact_mod_cast hb)
  have hc1 := hw.clock (-1) hm1 (by linarith)
  have hc0 := hw.clock 0 (by linarith) h0
  have hR1 : R.1.2 (-1) < 0 := by
    exact R.2.2.2.2.2.2.1
  have hR0 : (0 : ℝ) ≤ R.1.2 0 := by
    exact R.2.2.2.2.2.2.2
  have hR'1 : R'.1.2 (-1) < 0 := by
    exact R'.2.2.2.2.2.2.1
  have hR'0 : (0 : ℝ) ≤ R'.1.2 0 := by
    exact R'.2.2.2.2.2.2.2
  by_contra hd
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · have hle : ((0 : ℝ) + d) ≤ -1 := by
      have : (d : ℝ) ≤ -1 := by exact_mod_cast (by omega : d ≤ -1)
      linarith
    have := P1.clock_monotone R' hle
    linarith
  · have hle : (0 : ℝ) ≤ -1 + d := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
      linarith
    have := P1.clock_monotone R' hle
    linarith

/-- **Two normalized roads agreeing on every window up to some shift are equal.** -/
theorem eq_of_windowShift {R R' : ParametrizedWalk}
    (h : ∀ T : ℕ, ∃ d, WindowShift R R' (-(T : ℝ) - 1) ((T : ℝ) + 1) d) : R = R' := by
  have big (x : ℝ) : ∃ T : ℕ, |x| ≤ T := ⟨⌈|x|⌉₊, Nat.le_ceil _⟩
  have hpos : ∀ k : ℤ, R'.1.1 k = R.1.1 k := by
    intro k
    obtain ⟨T, hT⟩ := big (|R.1.2 (-1)| + |R.1.2 0| + |R.1.2 k|)
    obtain ⟨d, hd⟩ := h T
    have a1 := abs_nonneg (R.1.2 (-1))
    have a2 := abs_nonneg (R.1.2 0)
    have a3 := abs_nonneg (R.1.2 k)
    have hT' := (le_abs_self _).trans hT
    have hd0 : d = 0 := windowShift_zero_of_normalized hd
      (by linarith [neg_abs_le (R.1.2 (-1))]) (by linarith [le_abs_self (R.1.2 0)])
    subst hd0
    have hk1 : cutParameter R (-(T : ℝ) - 1) ≤ k :=
      (P1.cutParameter_le_iff R _ _).mpr (by linarith [neg_abs_le (R.1.2 k)])
    have hk2 : (k : ℝ) ≤ P1.lastParameter R ((T : ℝ) + 1) :=
      (P1.le_lastParameter_iff R _ _).mpr (by linarith [le_abs_self (R.1.2 k)])
    have := hd.pos k (Int.floor_le_iff.mpr (by linarith)) (Int.le_ceil_iff.mpr (by linarith))
    simpa only [Int.cast_zero, add_zero] using this
  have hclock : ∀ u : ℝ, R'.1.2 u = R.1.2 u := by
    intro u
    obtain ⟨T, hT⟩ := big (|R.1.2 (-1)| + |R.1.2 0| + |R.1.2 u|)
    obtain ⟨d, hd⟩ := h T
    have a1 := abs_nonneg (R.1.2 (-1))
    have a2 := abs_nonneg (R.1.2 0)
    have a3 := abs_nonneg (R.1.2 u)
    have hT' := (le_abs_self _).trans hT
    have hd0 : d = 0 := windowShift_zero_of_normalized hd
      (by linarith [neg_abs_le (R.1.2 (-1))]) (by linarith [le_abs_self (R.1.2 0)])
    subst hd0
    have hk1 : cutParameter R (-(T : ℝ) - 1) ≤ u :=
      (P1.cutParameter_le_iff R _ _).mpr (by linarith [neg_abs_le (R.1.2 u)])
    have hk2 : u ≤ P1.lastParameter R ((T : ℝ) + 1) :=
      (P1.le_lastParameter_iff R _ _).mpr (by linarith [le_abs_self (R.1.2 u)])
    simpa only [Int.cast_zero, add_zero] using hd.clock u hk1 hk2
  apply Subtype.ext
  apply Prod.ext
  · funext k
    exact (hpos k).symm
  · ext u
    exact (hclock u).symm

/-! ### Shifted cuts, meetings and costs -/

theorem WindowShift.cutParameter_eq {R R' : ParametrizedWalk} {A B : ℝ} {d : ℤ}
    (hw : WindowShift R R' A B d) {t : ℝ} (htA : A ≤ t) (htB : t ≤ B) :
    cutParameter R' t = cutParameter R t + d := by
  set u := cutParameter R t
  have hu1 : cutParameter R A ≤ u := P1.cutParameter_mono R htA
  have hu2 : u ≤ P1.lastParameter R B :=
    (P1.le_lastParameter_iff R B u).mpr ((P1.clock_cutParameter R t).trans_le htB)
  have hcu := hw.clock u hu1 hu2
  apply le_antisymm
  · exact (P1.cutParameter_le_iff R' t _).mpr (by rw [hcu, P1.clock_cutParameter])
  · by_contra hlt
    push Not at hlt
    set x := cutParameter R' t
    have hxt : R'.1.2 x = t := P1.clock_cutParameter R' t
    by_cases hxA : x < cutParameter R' A
    · have := (P1.lt_cutParameter_iff R' A x).mp hxA
      linarith
    · push Not at hxA
      rw [hw.left] at hxA
      have h1 : cutParameter R A ≤ x - d := by linarith
      have h2 : x - d ≤ P1.lastParameter R B := by linarith
      have e := hw.clock (x - d) h1 h2
      rw [sub_add_cancel, hxt] at e
      have : u ≤ x - d := (P1.cutParameter_le_iff R t _).mpr (by linarith)
      linarith

/-- A meeting of the window of the shifted road is a shifted meeting. -/
theorem WindowShift.windowMeeting_iff {R R' W : ParametrizedWalk} {A B : ℝ} {d : ℤ}
    (hw : WindowShift R R' A B d) {a b c e : ℝ} (haA : A ≤ a) (hbB : b ≤ B) (i j : ℤ) :
    P1.windowMeeting a b c e (R', W) (i + d) j ↔ P1.windowMeeting a b c e (R, W) i j := by
  have key : ∀ k : ℤ, a ≤ R.1.2 k → R.1.2 k ≤ b →
      R'.1.2 ((k + d : ℤ) : ℝ) = R.1.2 k ∧ R'.1.1 (k + d) = R.1.1 k := by
    intro k hk1 hk2
    have h1 : cutParameter R A ≤ k := (P1.cutParameter_le_iff R A _).mpr (haA.trans hk1)
    have h2 : (k : ℝ) ≤ P1.lastParameter R B := (P1.le_lastParameter_iff R B _).mpr (hk2.trans hbB)
    refine ⟨?_, hw.pos k (Int.floor_le_iff.mpr (by linarith)) (Int.le_ceil_iff.mpr (by linarith))⟩
    have := hw.clock k h1 h2
    push_cast
    exact this
  have key' : ∀ k : ℤ, a ≤ R'.1.2 ((k + d : ℤ) : ℝ) → R'.1.2 ((k + d : ℤ) : ℝ) ≤ b →
      R'.1.2 ((k + d : ℤ) : ℝ) = R.1.2 k := by
    intro k hk1 hk2
    have h1 : cutParameter R' A ≤ ((k + d : ℤ) : ℝ) :=
      (P1.cutParameter_le_iff R' A _).mpr (haA.trans hk1)
    have h2 : ((k + d : ℤ) : ℝ) ≤ P1.lastParameter R' B :=
      (P1.le_lastParameter_iff R' B _).mpr (hk2.trans hbB)
    rw [hw.left] at h1
    rw [hw.right] at h2
    push_cast at h1 h2 ⊢
    exact hw.clock k (by linarith) (by linarith)
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hc := key' i h1 h2
    rw [hc] at h1 h2
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [← (key i h1 h2).2]
    exact h5
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨hc, hp⟩ := key i h1 h2
    refine ⟨?_, ?_, h3, h4, ?_⟩
    · change a ≤ R'.1.2 ((i + d : ℤ) : ℝ)
      rw [hc]; exact h1
    · change R'.1.2 ((i + d : ℤ) : ℝ) ≤ b
      rw [hc]; exact h2
    · change R'.1.1 (i + d) = W.1.1 j
      rw [hp]; exact h5

/-- **The local meeting of a shifted road is shifted** (canonical meeting or local fallback). -/
theorem WindowShift.localMeetPair_eq {R R' W : ParametrizedWalk} {A B : ℝ} {d : ℤ}
    (hw : WindowShift R R' A B d) {a b c e : ℝ} (haA : A ≤ a) (hab : a ≤ b) (hbB : b ≤ B) :
    localMeetPair R' W a b c e = localMeetPair R W a b c e + (d, 0) := by
  have hiff := hw.windowMeeting_iff (W := W) (c := c) (e := e) haA hbB
  have hex : (∃ i j, P1.windowMeeting a b c e (R', W) i j) ↔
      ∃ i j, P1.windowMeeting a b c e (R, W) i j := by
    constructor
    · rintro ⟨i, j, hij⟩
      refine ⟨i - d, j, (hiff (i - d) j).mp ?_⟩
      rwa [sub_add_cancel]
    · rintro ⟨i, j, hij⟩
      exact ⟨i + d, j, (hiff i j).mpr hij⟩
  unfold localMeetPair
  by_cases h : ∃ i j, P1.windowMeeting a b c e (R, W) i j
  · have h' := hex.mpr h
    simp only [h', h, ↓reduceDIte]
    set q := P1.canonicalWindowPair a b c e ⟨(R, W), h⟩ with hq
    have hspec := P1.canonicalWindowPair_spec a b c e ⟨(R, W), h⟩
    rw [P1.canonicalWindowPair_eq_iff]
    obtain ⟨hE, hfst, hsnd⟩ := hspec
    simp only [Prod.fst_add, Prod.snd_add, add_zero]
    refine ⟨(hiff _ _).mpr hE, ?_, ?_⟩
    · intro k l hkl
      have := hfst (k - d) l ((hiff (k - d) l).mp (by rwa [sub_add_cancel]))
      change q.1 + d ≤ k
      linarith
    · intro l hl
      exact hsnd l ((hiff q.1 l).mp hl)
  · have h' : ¬ ∃ i j, P1.windowMeeting a b c e (R', W) i j := fun hh => h (hex.mp hh)
    simp only [h', h, ↓reduceDIte]
    have hm : A ≤ (a + b) / 2 := by linarith
    have hm' : (a + b) / 2 ≤ B := by linarith
    rw [hw.cutParameter_eq hm hm', Int.ceil_add_intCast, Prod.mk_add_mk, add_zero]

/-- Positions of a window shift, at integer occurrences between two occurrences of the portion. -/
theorem costPrimitive_shift {R R' : ParametrizedWalk} (env : Config) {d u : ℤ} (n : ℕ)
    (hp : ∀ k : ℤ, u ≤ k → k ≤ u + n → R'.1.1 (k + d) = R.1.1 k) :
    Roads.costPrimitive env R' (u + n + d) - Roads.costPrimitive env R' (u + d) =
      Roads.costPrimitive env R (u + n) - Roads.costPrimitive env R u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun k hk1 hk2 => hp k hk1 (by push_cast; omega))
    have e1 := hp (u + n) (by omega) (by push_cast; omega)
    have e2 := hp (u + n + 1) (by omega) (by push_cast; omega)
    have hedge : (⟨s(R'.1.1 (u + n + d), R'.1.1 (u + n + d + 1)), R'.2.1 _⟩ : Edge) =
        ⟨s(R.1.1 (u + n), R.1.1 (u + n + 1)), R.2.1 _⟩ := by
      apply Subtype.ext
      change s(R'.1.1 (u + n + d), R'.1.1 (u + n + d + 1)) = s(R.1.1 (u + n), R.1.1 (u + n + 1))
      rw [e1, show u + (n : ℤ) + d + 1 = u + n + 1 + d by ring, e2]
    have hx : u + ((n + 1 : ℕ) : ℤ) + d = (u + n + d) + 1 := by push_cast; ring
    have hy : u + ((n + 1 : ℕ) : ℤ) = (u + n) + 1 := by push_cast; ring
    rw [hx, hy]
    simp only [Roads.costPrimitive] at ih' ⊢
    rw [Roads.integerPrimitive_add_one, Roads.integerPrimitive_add_one, hedge]
    linarith

/-- **Raw costs between integer occurrences of a window move with the shift.** -/
theorem WindowShift.rawOccurrenceCost_int {R R' : ParametrizedWalk} {A B : ℝ} {d : ℤ}
    (hw : WindowShift R R' A B d) (h : Plane →L[ℝ] ℝ) (env : Config) {u v : ℤ}
    (hu1 : ⌊cutParameter R A⌋ ≤ u) (hu2 : u ≤ ⌈P1.lastParameter R B⌉)
    (hv1 : ⌊cutParameter R A⌋ ≤ v) (hv2 : v ≤ ⌈P1.lastParameter R B⌉) :
    P2.rawOccurrenceCost h env R' ((u + d : ℤ) : ℝ) ((v + d : ℤ) : ℝ) =
      P2.rawOccurrenceCost h env R (u : ℝ) (v : ℝ) := by
  have hint (Q : ParametrizedWalk) (k : ℤ) : P2.signedOccurrencePrimitive h env Q (k : ℝ) =
      Roads.costPrimitive env Q k - h (toPlane (Q.1.1 k)) := by
    rw [P2.signedOccurrencePrimitive, Roads.walkPoint_int]
    simp [Roads.interpolateSequence]
  have hdiff : ∀ x y : ℤ, ⌊cutParameter R A⌋ ≤ x → x ≤ y → y ≤ ⌈P1.lastParameter R B⌉ →
      Roads.costPrimitive env R' (y + d) - Roads.costPrimitive env R' (x + d) =
        Roads.costPrimitive env R y - Roads.costPrimitive env R x := by
    intro x y hx hxy hy
    have e := costPrimitive_shift (R := R) (R' := R') env (d := d) (u := x) (y - x).toNat
      (fun k hk1 hk2 => hw.pos k (by omega) (by omega))
    rwa [show x + ((y - x).toNat : ℤ) = y by omega] at e
  simp only [P2.rawOccurrenceCost, hint, hw.pos u hu1 hu2, hw.pos v hv1 hv2]
  rcases le_total u v with huv | hvu
  · linarith [hdiff u v hu1 huv hv2]
  · linarith [hdiff v u hv1 hvu hu2]

end AhlbergHoffman.Strict.R415.Closure.Proofs.PilotReplacement
