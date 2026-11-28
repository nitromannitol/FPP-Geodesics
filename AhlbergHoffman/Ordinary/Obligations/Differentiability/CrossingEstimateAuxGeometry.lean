/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Crossing
public import AhlbergHoffman.Statements.IsShapeNorm
public import AhlbergHoffman.Ordinary.Obligations.Differentiability.MeanPassageTime

/-!
# Geometry and measurable events for the prescribed-column crossing estimate
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Ordinary.CrossingEstimateAux

/-- A defective path in a strip with arbitrary transverse centre. -/
def stripEvent (m₀ a b R ε t : ℝ) (s : ℕ) (i j : ℤ) : Set Config :=
  {ω | ∃ (z : ℕ → ℤ × ℤ) (n : ℕ), R413.IsLPath z n ∧ (z 0).1 = i ∧ (z n).1 = j ∧
    (∀ k ≤ n, |R413.rc b (z k) - t| ≤ R * s) ∧
    R413.segCost ω z 0 n < R413.linZ m₀ a b (z n) - R413.linZ m₀ a b (z 0) - ε * s}

/-- Finite path prefixes suffice to describe the defective-path event. -/
theorem measurableSet_stripEvent (m₀ a b R ε t : ℝ) (s : ℕ) (i j : ℤ) :
    MeasurableSet (stripEvent m₀ a b R ε t s i j) := by
  let ext : (n : ℕ) → (Fin (n + 1) → ℤ × ℤ) → ℕ → ℤ × ℤ :=
    fun n w k => w ⟨min k n, by omega⟩
  have hext : stripEvent m₀ a b R ε t s i j =
      ⋃ (n : ℕ) (w : Fin (n + 1) → ℤ × ℤ),
        {ω : Config | (R413.IsLPath (ext n w) n ∧ ((ext n w) 0).1 = i ∧
          ((ext n w) n).1 = j ∧ ∀ k ≤ n, |R413.rc b (ext n w k) - t| ≤ R * s) ∧
          R413.segCost ω (ext n w) 0 n <
            R413.linZ m₀ a b (ext n w n) - R413.linZ m₀ a b (ext n w 0) - ε * s} := by
    ext ω
    simp only [stripEvent, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨z, n, hz, h0, hn, hw, hc⟩
      have hk : ∀ k ≤ n, ext n (fun k => z k) k = z k :=
        fun k hk => by simp only [ext, Nat.min_eq_left hk]
      refine ⟨n, fun k => z k, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro k hkn
        rw [hk k hkn.le, hk (k + 1) hkn]
        exact hz k hkn
      · rw [hk 0 (Nat.zero_le _)]; exact h0
      · rw [hk n le_rfl]; exact hn
      · intro k hkn
        rw [hk k hkn]; exact hw k hkn
      · rw [hk n le_rfl, hk 0 (Nat.zero_le _)]
        have hcost : R413.segCost ω (ext n (fun k => z k)) 0 n = R413.segCost ω z 0 n := by
          unfold R413.segCost
          refine Finset.sum_congr rfl fun k hkm => ?_
          have hkn : k < n := (Finset.mem_Ico.1 hkm).2
          rw [hk k hkn.le, hk (k + 1) hkn]
        rwa [hcost]
    · rintro ⟨n, w, ⟨hz, h0, hn, hw⟩, hc⟩
      exact ⟨ext n w, n, hz, h0, hn, hw, hc⟩
  rw [hext]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun w => ?_
  exact (MeasurableSet.const _).inter
    (measurableSet_lt (measurable_segCost _ _ _) measurable_const)

/-- The left end site has exact horizontal coordinate and transverse rounding error below one. -/
noncomputable def leftSite (b σ : ℝ) (M D s : ℕ) (i : ℤ) : ℤ × ℤ :=
  (i - (D * s : ℕ), ⌊b * (i - (D * s : ℕ) : ℤ) - σ * M * s⌋)

/-- The right end site has exact horizontal coordinate and transverse rounding error below one. -/
noncomputable def rightSite (b σ : ℝ) (M D s : ℕ) (j : ℤ) : ℤ × ℤ :=
  (j + (D * s : ℕ), ⌊b * (j + (D * s : ℕ) : ℤ) + σ * M * s⌋)

theorem leftSite_rc (b σ : ℝ) (M D s : ℕ) (i : ℤ) :
    |R413.rc b (leftSite b σ M D s i) + σ * M * s| ≤ 1 := by
  have h₁ := Int.floor_le (b * (i - (D * s : ℕ) : ℤ) - σ * M * s)
  have h₂ := Int.lt_floor_add_one (b * (i - (D * s : ℕ) : ℤ) - σ * M * s)
  dsimp [R413.rc, leftSite]
  simp only [Nat.cast_mul] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

theorem rightSite_rc (b σ : ℝ) (M D s : ℕ) (j : ℤ) :
    |R413.rc b (rightSite b σ M D s j) - σ * M * s| ≤ 1 := by
  have h₁ := Int.floor_le (b * (j + (D * s : ℕ) : ℤ) + σ * M * s)
  have h₂ := Int.lt_floor_add_one (b * (j + (D * s : ℕ) : ℤ) + σ * M * s)
  dsimp [R413.rc, rightSite]
  simp only [Nat.cast_mul] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

theorem sub_leftSite_fst (b σ : ℝ) (M D s : ℕ) {i : ℤ} {p : ℤ × ℤ} (hp : p.1 = i) :
    (p - leftSite b σ M D s i).1 = ((D * s : ℕ) : ℤ) := by
  simp only [Prod.fst_sub, leftSite, hp]
  omega

theorem rightSite_sub_fst (b σ : ℝ) (M D s : ℕ) {j : ℤ} {p : ℤ × ℤ} (hp : p.1 = j) :
    (rightSite b σ M D s j - p).1 = ((D * s : ℕ) : ℤ) := by
  simp only [Prod.fst_sub, rightSite, hp]
  omega

/-- The plus-centred alternative in the norm-excess estimate applies at the left end. -/
theorem sub_leftSite_rc (b σ R : ℝ) (M D s l h : ℕ) (i : ℤ) {p : ℤ × ℤ}
    (hp : |R413.rc b p - ((l * h : ℕ) : ℝ)| ≤ R * s) :
    |R413.rc b (p - leftSite b σ M D s i) -
      (σ * M * s + ((l * h : ℕ) : ℝ))| ≤ R * s + 1 := by
  rw [R413.rc_sub]
  have heq : R413.rc b p - R413.rc b (leftSite b σ M D s i) -
      (σ * M * s + ((l * h : ℕ) : ℝ)) =
      (R413.rc b p - ((l * h : ℕ) : ℝ)) -
        (R413.rc b (leftSite b σ M D s i) + σ * M * s) := by ring
  rw [heq]
  exact (abs_sub _ _).trans (add_le_add hp (leftSite_rc b σ M D s i))

/-- The minus-centred alternative in the norm-excess estimate applies at the right end. -/
theorem rightSite_sub_rc (b σ R : ℝ) (M D s l h : ℕ) (j : ℤ) {p : ℤ × ℤ}
    (hp : |R413.rc b p - ((l * h : ℕ) : ℝ)| ≤ R * s) :
    |R413.rc b (rightSite b σ M D s j - p) -
      (σ * M * s - ((l * h : ℕ) : ℝ))| ≤ R * s + 1 := by
  rw [R413.rc_sub]
  have heq : R413.rc b (rightSite b σ M D s j) - R413.rc b p -
      (σ * M * s - ((l * h : ℕ) : ℝ)) =
      (R413.rc b (rightSite b σ M D s j) - σ * M * s) -
        (R413.rc b p - ((l * h : ℕ) : ℝ)) := by ring
  rw [heq]
  exact (abs_sub _ _).trans ((add_le_add (rightSite_rc b σ M D s j) hp).trans_eq (add_comm _ _))

/-- The integer interval containing every endpoint on a prescribed column. -/
theorem mem_column_interval (b R t : ℝ) (s : ℕ) {i : ℤ} {p : ℤ × ℤ}
    (hi : p.1 = i) (hp : |R413.rc b p - t| ≤ R * s) :
    p.2 ∈ Finset.Icc ⌈b * i + t - R * s⌉ ⌊b * i + t + R * s⌋ := by
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  rw [abs_le] at hp
  dsimp [R413.rc] at hp
  rw [hi] at hp
  constructor <;> linarith

/-- Column interval bounds depend on the displacement from the root, not its absolute position. -/
theorem column_interval_bounds (b R t s d m : ℝ) (A : ℤ × ℤ) (c : ℤ)
    (hb : |b| ≤ 1) (hRs : 0 ≤ R * s) (hd : |((c - A.1 : ℤ) : ℝ)| ≤ d)
    (hm : |R413.rc b A| ≤ m) :
    |((⌈b * c + t - R * s⌉ - A.2 : ℤ) : ℝ)| ≤ d + |t| + m + R * s + 1 ∧
    ((⌊b * c + t + R * s⌋ - ⌈b * c + t - R * s⌉ : ℤ) : ℝ) ≤ 2 * R * s ∧
    ∀ y ∈ Finset.Icc ⌈b * c + t - R * s⌉ ⌊b * c + t + R * s⌋,
      |((y - A.2 : ℤ) : ℝ)| ≤ d + |t| + m + R * s := by
  have hmul : |b * ((c - A.1 : ℤ) : ℝ)| ≤ d := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans (by simpa only [one_mul] using hd)
  have hcentre : |b * c + t - A.2| ≤ d + |t| + m := by
    have heq : b * c + t - A.2 = b * ((c - A.1 : ℤ) : ℝ) + t - R413.rc b A := by
      simp only [Int.cast_sub, R413.rc]
      ring
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hmul (le_refl |t|))) hm)
  have hlo₁ := Int.le_ceil (b * c + t - R * s)
  have hlo₂ := Int.ceil_lt_add_one (b * c + t - R * s)
  have hhi := Int.floor_le (b * c + t + R * s)
  rw [abs_le] at hcentre
  refine ⟨?_, ?_, ?_⟩
  · rw [Int.cast_sub, abs_le]
    constructor <;> linarith only [hcentre.1, hcentre.2, hlo₁, hlo₂, hRs]
  · rw [Int.cast_sub]
    linarith only [hhi, hlo₁]
  · intro y hy
    obtain ⟨hy₁, hy₂⟩ := Finset.mem_Icc.1 hy
    have hy₁' : (⌈b * c + t - R * s⌉ : ℝ) ≤ y := by exact_mod_cast hy₁
    have hy₂' : (y : ℝ) ≤ ⌊b * c + t + R * s⌋ := by exact_mod_cast hy₂
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith only [hcentre.1, hcentre.2, hlo₁, hhi, hy₁', hy₂']

/-- The lattice functional is the supporting continuous linear functional. -/
theorem linZ_sub_eq_suppFun (μ : PlaneNorm) (a b : ℝ) (A B : ℤ × ℤ) :
    R413.linZ (μ.1 (R413.dirVec b)) a b B - R413.linZ (μ.1 (R413.dirVec b)) a b A =
      R413.suppFun μ.1 b a (toPlane (B - A)) := by
  rw [R413.suppFun_apply]
  simp only [R413.linZ, toPlane, Prod.fst_sub, Prod.snd_sub, Int.cast_sub,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The mean passage time has nonnegative excess over either endpoint support. -/
theorem linZ_sub_le_integral (P : Measure Config) [IsProbabilityMeasure P] (hP : BroaderLaw P)
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ) (a b : ℝ)
    (ha : a = R413.aLeft μ.1 b ∨ a = R413.aRight μ.1 b) (A B : ℤ × ℤ) :
    R413.linZ (μ.1 (R413.dirVec b)) a b B - R413.linZ (μ.1 (R413.dirVec b)) a b A ≤
      ∫ ω, (passageTime ω A B : ℝ) ∂P := by
  rw [linZ_sub_eq_suppFun]
  apply le_trans _ (le_integral_passageTime P hP μ hμ A B)
  rcases ha with rfl | rfl
  · exact R413.suppFun_aLeft_le b _
  · exact R413.suppFun_aRight_le b _

end AhlbergHoffman.Ordinary.CrossingEstimateAux
