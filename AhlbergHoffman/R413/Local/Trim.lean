/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.R413.Local.Events

/-!
# Trimming paths to usable vertices

Under small holes, a lattice path whose vertices all lie outside `𝒞` stays near its start
(`near_of_forall_notMem`), and a path meeting `𝒞` can be trimmed to its first and last
vertices in `𝒞`, which lie within sup distance `2h + 1` of the original endpoints
(`exists_trim`). Trimming does not increase the cost; the linear functionals change by a
bounded amount (`abs_linZ_sub_le`).

We also record walks along sequences, horizontal sequences and the cost of a straight run.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped NNReal ENNReal

namespace AhlbergHoffman.R413

open AhlbergHoffman.Planar AhlbergHoffman.Bridge

/-- The walk along a lattice path, in `squareLattice`. -/
def sqWalkOfSeq (z : ℕ → ℤ × ℤ) (l : ℕ) (hz : IsLPath z l) : squareLattice.Walk (z 0) (z l) :=
  (walkOfSeq z l fun k hk => hz k hk).mapLe grid_eq_squareLattice.le

theorem support_sqWalkOfSeq (z : ℕ → ℤ × ℤ) (l : ℕ) (hz : IsLPath z l) :
    (sqWalkOfSeq z l hz).support = (List.range (l + 1)).map z := by
  rw [sqWalkOfSeq, Walk.support_mapLe_eq_support, support_walkOfSeq]

theorem mem_support_sqWalkOfSeq {z : ℕ → ℤ × ℤ} {l : ℕ} {hz : IsLPath z l} {x : ℤ × ℤ}
    (hx : x ∈ (sqWalkOfSeq z l hz).support) : ∃ k ≤ l, z k = x := by
  rw [support_sqWalkOfSeq, List.mem_map] at hx
  obtain ⟨k, hk, rfl⟩ := hx
  exact ⟨k, by rw [List.mem_range] at hk; omega, rfl⟩

theorem IsLPath.mono {z : ℕ → ℤ × ℤ} {l l' : ℕ} (hz : IsLPath z l) (h : l' ≤ l) : IsLPath z l' :=
  fun k hk => hz k (by omega)

theorem grid_adj_symm' {x y : ℤ × ℤ} (h : grid.Adj x y) : grid.Adj y x := h.symm

/-- The reversed tail of a lattice path. -/
theorem isLPath_rev {z : ℕ → ℤ × ℤ} {l : ℕ} (hz : IsLPath z l) {j : ℕ} (hj : j ≤ l) :
    IsLPath (fun k => z (l - k)) (l - j) := by
  intro k hk
  have := hz (l - k - 1) (by omega)
  have e : l - k - 1 + 1 = l - k := by omega
  rw [e] at this
  have e2 : l - (k + 1) = l - k - 1 := by omega
  simp only [e2]
  exact this.symm

theorem abs_sub_le_of_adj {x y : ℤ × ℤ} (h : grid.Adj x y) :
    |y.1 - x.1| ≤ 1 ∧ |y.2 - x.2| ≤ 1 := by
  rcases grid_adj_iff.1 h with rfl | rfl | rfl | rfl <;> simp

variable {Bd : Set (ℤ × ℤ)} {h : ℕ}

/-- Under small holes at its start, a path with no vertex in `𝒞` stays within
sup distance `2h` of its start. -/
theorem near_of_forall_notMem {z : ℕ → ℤ × ℤ} {l : ℕ} (hz : IsLPath z l)
    (hsm : SmallAt Bd h (z 0)) (hnot : ∀ k ≤ l, z k ∉ usableSet Bd) :
    ∀ k ≤ l, |(z k).1 - (z 0).1| ≤ 2 * h ∧ |(z k).2 - (z 0).2| ≤ 2 * h := by
  intro k hk
  have hzk : IsLPath z k := hz.mono hk
  refine run_near hsm (sqWalkOfSeq z k hzk) (fun x hx => ?_) _ ?_
  · obtain ⟨i, hi, rfl⟩ := mem_support_sqWalkOfSeq hx
    exact hnot i (by omega)
  · rw [support_sqWalkOfSeq]
    exact List.mem_map.2 ⟨k, List.mem_range.2 (by omega), rfl⟩

/-- **Trimming**: a path meeting `𝒞`, with small holes at its endpoints, has a
first and a last vertex in `𝒞`, within sup distance `2h + 1` of its start and end. -/
theorem exists_trim {z : ℕ → ℤ × ℤ} {l : ℕ} (hz : IsLPath z l) (hsm0 : SmallAt Bd h (z 0))
    (hsml : SmallAt Bd h (z l)) (hC : ∃ k ≤ l, z k ∈ usableSet Bd) :
    ∃ i j, i ≤ j ∧ j ≤ l ∧ z i ∈ usableSet Bd ∧ z j ∈ usableSet Bd ∧
      |(z i).1 - (z 0).1| ≤ 2 * h + 1 ∧ |(z i).2 - (z 0).2| ≤ 2 * h + 1 ∧
      |(z j).1 - (z l).1| ≤ 2 * h + 1 ∧ |(z j).2 - (z l).2| ≤ 2 * h + 1 := by
  classical
  -- the first vertex in `𝒞`
  have hC' : ∃ k, k ≤ l ∧ z k ∈ usableSet Bd := hC
  set i := Nat.find hC' with hi
  have hil : i ≤ l := (Nat.find_spec hC').1
  have hiC : z i ∈ usableSet Bd := (Nat.find_spec hC').2
  have hbef : ∀ k < i, z k ∉ usableSet Bd := fun k hk hzk =>
    Nat.find_min hC' hk ⟨by omega, hzk⟩
  -- the last vertex in `𝒞`
  set j := Nat.findGreatest (fun k => z k ∈ usableSet Bd) l with hj
  have hjC : z j ∈ usableSet Bd := by
    obtain ⟨k, hkl, hk⟩ := hC
    exact Nat.findGreatest_spec (P := fun k => z k ∈ usableSet Bd) hkl hk
  have hjl : j ≤ l := Nat.findGreatest_le l
  have hij : i ≤ j := Nat.find_min' hC' ⟨hjl, hjC⟩
  have haft : ∀ k, j < k → k ≤ l → z k ∉ usableSet Bd := fun k hk hkl =>
    Nat.findGreatest_is_greatest hk hkl
  refine ⟨i, j, hij, hjl, hiC, hjC, ?_⟩
  have hfirst : |(z i).1 - (z 0).1| ≤ 2 * h + 1 ∧ |(z i).2 - (z 0).2| ≤ 2 * h + 1 := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0]; simp only [sub_self, abs_zero]; constructor <;> omega
    · obtain ⟨a1, a2⟩ := near_of_forall_notMem (hz.mono (show i - 1 ≤ l by omega)) hsm0
        (fun k hk => hbef k (by omega)) (i - 1) le_rfl
      have hadj := hz (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at hadj
      obtain ⟨b1, b2⟩ := abs_sub_le_of_adj hadj
      constructor
      · calc |(z i).1 - (z 0).1|
            ≤ |(z i).1 - (z (i - 1)).1| + |(z (i - 1)).1 - (z 0).1| := abs_sub_le _ _ _
          _ ≤ 1 + 2 * h := add_le_add b1 a1
          _ = 2 * h + 1 := by ring
      · calc |(z i).2 - (z 0).2|
            ≤ |(z i).2 - (z (i - 1)).2| + |(z (i - 1)).2 - (z 0).2| := abs_sub_le _ _ _
          _ ≤ 1 + 2 * h := add_le_add b2 a2
          _ = 2 * h + 1 := by ring
  have hlast : |(z j).1 - (z l).1| ≤ 2 * h + 1 ∧ |(z j).2 - (z l).2| ≤ 2 * h + 1 := by
    rcases eq_or_lt_of_le hjl with hjl' | hjl'
    · rw [hjl']; simp only [sub_self, abs_zero]; constructor <;> omega
    · have hrev := isLPath_rev hz (show j + 1 ≤ l by omega)
      have hsm' : SmallAt Bd h ((fun k => z (l - k)) 0) := by simpa using hsml
      obtain ⟨a1, a2⟩ := near_of_forall_notMem hrev hsm'
        (fun k hk => haft (l - k) (by omega) (by omega)) (l - (j + 1)) le_rfl
      simp only [Nat.sub_zero, show l - (l - (j + 1)) = j + 1 by omega] at a1 a2
      have hadj := hz j (by omega)
      obtain ⟨b1, b2⟩ := abs_sub_le_of_adj hadj
      constructor
      · calc |(z j).1 - (z l).1|
            ≤ |(z j).1 - (z (j + 1)).1| + |(z (j + 1)).1 - (z l).1| := abs_sub_le _ _ _
          _ ≤ 1 + 2 * h := by
              refine add_le_add ?_ a1
              rw [abs_sub_comm]; exact b1
          _ = 2 * h + 1 := by ring
      · calc |(z j).2 - (z l).2|
            ≤ |(z j).2 - (z (j + 1)).2| + |(z (j + 1)).2 - (z l).2| := abs_sub_le _ _ _
          _ ≤ 1 + 2 * h := by
              refine add_le_add ?_ a2
              rw [abs_sub_comm]; exact b2
          _ = 2 * h + 1 := by ring
  exact ⟨hfirst.1, hfirst.2, hlast.1, hlast.2⟩

/-- A Lipschitz bound for the lattice functionals. -/
theorem abs_linZ_sub_le (m₀ a b : ℝ) (hb : |b| ≤ 1) (y y' : ℤ × ℤ) {c : ℝ}
    (h1 : |((y'.1 - y.1 : ℤ) : ℝ)| ≤ c) (h2 : |((y'.2 - y.2 : ℤ) : ℝ)| ≤ c) :
    |linZ m₀ a b y' - linZ m₀ a b y| ≤ (|m₀| + 2 * |a|) * c := by
  have e : linZ m₀ a b y' - linZ m₀ a b y =
      (m₀ - a * b) * ((y'.1 - y.1 : ℤ) : ℝ) + a * ((y'.2 - y.2 : ℤ) : ℝ) := by
    simp only [linZ]; push_cast; ring
  rw [e]
  have hc : 0 ≤ c := (abs_nonneg _).trans h1
  calc |(m₀ - a * b) * ((y'.1 - y.1 : ℤ) : ℝ) + a * ((y'.2 - y.2 : ℤ) : ℝ)|
      ≤ |m₀ - a * b| * |((y'.1 - y.1 : ℤ) : ℝ)| + |a| * |((y'.2 - y.2 : ℤ) : ℝ)| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ (|m₀| + |a|) * c + |a| * c := by
        have : |m₀ - a * b| ≤ |m₀| + |a| := by
          calc |m₀ - a * b| ≤ |m₀| + |a * b| := abs_sub _ _
            _ ≤ |m₀| + |a| := by
                rw [abs_mul]
                have := mul_le_mul_of_nonneg_left hb (abs_nonneg a)
                linarith
        gcongr
    _ = (|m₀| + 2 * |a|) * c := by ring

theorem abs_int_cast_le {x : ℤ} {c : ℕ} (h : |x| ≤ c) : |((x : ℤ) : ℝ)| ≤ c := by
  rw [← Int.cast_abs]; exact_mod_cast h

/-! ### Straight runs -/

/-- The horizontal sequence from `z`. -/
def hseq (z : ℤ × ℤ) : ℕ → ℤ × ℤ := fun k => z + ((k : ℤ), 0)

theorem isLPath_hseq (z : ℤ × ℤ) (n : ℕ) : IsLPath (hseq z) n := by
  intro k _
  rw [grid_adj_iff]
  left
  simp only [hseq, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  push_cast
  constructor <;> ring

theorem hseq_sub (z : ℤ × ℤ) (k : ℕ) : hseq z k - z = hseq 0 k := by
  simp [hseq]

/-- The cost of a horizontal run, translated to the origin. -/
theorem segCost_hseq (ω : Config) (z : ℤ × ℤ) (n : ℕ) :
    segCost ω (hseq z) 0 n = segCost (ω ∘ edgeShift z) (hseq 0) 0 n := by
  have := segCost_comp_edgeShift ω z (hseq z) (i := 0) (l := n)
    (fun k hk => by simpa using isLPath_hseq z n k (by omega))
  simp only [zero_add] at this
  rw [← this]
  congr 1
  funext k
  exact hseq_sub z k

/-- A straight run has finite cost: `P(cost > x) → 0` as `x → ∞`, uniformly in its start. -/
theorem tendsto_measure_segCost_hseq {P : Measure Config} [IsProbabilityMeasure P]
    {F : Measure ℝ≥0} [IsProbabilityMeasure F] (hP : IsIIDWeights P F) (n : ℕ) :
    Filter.Tendsto (fun x : ℝ => ⨆ z : ℤ × ℤ, P {ω | x < segCost ω (hseq z) 0 n})
      Filter.atTop (nhds 0) := by
  have heq : ∀ x : ℝ, ∀ z : ℤ × ℤ, P {ω | x < segCost ω (hseq z) 0 n} =
      P {ω | x < segCost ω (hseq 0) 0 n} := by
    intro x z
    have : {ω : Config | x < segCost ω (hseq z) 0 n} =
        (fun ω : Config => ω ∘ edgeShift z) ⁻¹' {ω | x < segCost ω (hseq 0) 0 n} := by
      ext ω; rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, segCost_hseq]
    rw [this, measure_preimage_comp_edgeShift hP]
  simp_rw [heq, ciSup_const]
  have hmeas : ∀ x : ℝ, MeasurableSet {ω : Config | x < segCost ω (hseq 0) 0 n} := by
    intro x
    refine measurableSet_lt measurable_const ?_
    unfold segCost
    exact Finset.measurable_sum _ fun k _ =>
      measurable_coe_nnreal_real.comp (measurable_pi_apply _)
  have h := tendsto_measure_iInter_atTop (μ := P)
    (s := fun x : ℝ => {ω | x < segCost ω (hseq 0) 0 n})
    (fun x => (hmeas x).nullMeasurableSet)
    (fun x x' h ω hω => lt_of_le_of_lt h hω) ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ x : ℝ, {ω : Config | x < segCost ω (hseq 0) 0 n}) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact ⟨_, le_rfl⟩
  rw [hempty, measure_empty] at h
  exact h

end AhlbergHoffman.R413
