/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.LatticeShift
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.EndBoundary.Core.Blocks
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.OccupiedMeasurable
public import AhlbergHoffman.A2.EndBoundary.Obligations.Lines.LineShift

/-!
# Auxiliary lemmas for the collection of the selected ends

The index set `ℕ` is enumerated as `ℤ² × {+, -}` (site and sign), and `ℤ²` is enumerated by `d` with `d 0 = 0`.
For a configuration `ω` and a site `o`, the *filled site* `o + d r` uses the least index `r` such that `o + d r` is
occupied (and `r = 0` when nothing is occupied). An occupied site is its own filled site, the filled site is
translation covariant (`site (θ_z ω) (o - z) = site ω o - z`), and it depends measurably on `ω` in the sense that
`ω ↦ G (site ω o) ω` is measurable whenever each `G v` is.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.EndBoundary

/-- An enumeration of `ℤ²` by `ℕ` with `d 0 = 0`. -/
noncomputable def endCollectionFillDiff (r : ℕ) : ℤ × ℤ :=
  (Denumerable.eqv (ℤ × ℤ)).symm r - (Denumerable.eqv (ℤ × ℤ)).symm 0

theorem endCollectionFillDiff_zero : endCollectionFillDiff 0 = 0 := sub_self _

theorem endCollectionFillDiff_surj (v : ℤ × ℤ) : ∃ r, endCollectionFillDiff r = v := by
  refine ⟨Denumerable.eqv (ℤ × ℤ) (v + (Denumerable.eqv (ℤ × ℤ)).symm 0), ?_⟩
  simp [endCollectionFillDiff]

/-- The predicate selecting the index `r`: the site `o + d r` is occupied, or no site is occupied at all
(so that the predicate is satisfiable and the least index is `0` in the latter case). -/
def endCollectionFillStep (ω : Config) (o : ℤ × ℤ) (n : ℕ) : Prop :=
  IsOccupied ω (o + endCollectionFillDiff n) ∨ ¬ ∃ m, IsOccupied ω (o + endCollectionFillDiff m)

theorem endCollectionFillStep_exists (ω : Config) (o : ℤ × ℤ) : ∃ n, endCollectionFillStep ω o n := by
  by_cases h : ∃ m, IsOccupied ω (o + endCollectionFillDiff m)
  · obtain ⟨m, hm⟩ := h
    exact ⟨m, Or.inl hm⟩
  · exact ⟨0, Or.inr h⟩

open Classical in
/-- The least index `r` such that `o + d r` is occupied (`0` if there is none). -/
noncomputable def endCollectionFillIndex (ω : Config) (o : ℤ × ℤ) : ℕ :=
  Nat.find (endCollectionFillStep_exists ω o)

/-- The filled site of `o`: the occupied site `o + d r` for the least index `r` (`o` itself if `o` is occupied). -/
noncomputable def endCollectionFillSite (ω : Config) (o : ℤ × ℤ) : ℤ × ℤ :=
  o + endCollectionFillDiff (endCollectionFillIndex ω o)

theorem endCollectionFillSite_occupied {ω : Config} (hω : ∃ o, IsOccupied ω o) (o : ℤ × ℤ) :
    IsOccupied ω (endCollectionFillSite ω o) := by
  classical
  have hex : ∃ m, IsOccupied ω (o + endCollectionFillDiff m) := by
    obtain ⟨o', ho'⟩ := hω
    obtain ⟨r, hr⟩ := endCollectionFillDiff_surj (o' - o)
    exact ⟨r, by rw [hr]; simpa using ho'⟩
  have hspec := Nat.find_spec (endCollectionFillStep_exists ω o)
  rcases hspec with h | h
  · exact h
  · exact absurd hex h

theorem endCollectionFillSite_of_occupied {ω : Config} {o : ℤ × ℤ} (ho : IsOccupied ω o) :
    endCollectionFillSite ω o = o := by
  classical
  have h0 : endCollectionFillIndex ω o = 0 := by
    unfold endCollectionFillIndex
    exact (Nat.find_eq_zero _).2 (Or.inl (by simpa [endCollectionFillDiff_zero] using ho))
  simp [endCollectionFillSite, h0, endCollectionFillDiff_zero]

theorem endCollectionFillSite_shift (ω : Config) (z o : ℤ × ℤ) :
    endCollectionFillSite (latticeShift z ω) (o - z) = endCollectionFillSite ω o - z := by
  classical
  have hocc : ∀ n, IsOccupied (latticeShift z ω) (o - z + endCollectionFillDiff n) ↔
      IsOccupied ω (o + endCollectionFillDiff n) := by
    intro n
    rw [(latticeShift_line_iff ω z).2.2]
    rw [show o - z + endCollectionFillDiff n + z = o + endCollectionFillDiff n by abel]
  have hstep : ∀ {n}, endCollectionFillStep (latticeShift z ω) (o - z) n ↔
      endCollectionFillStep ω o n := by
    intro n
    unfold endCollectionFillStep
    simp only [hocc]
  have hidx : endCollectionFillIndex (latticeShift z ω) (o - z) = endCollectionFillIndex ω o := by
    unfold endCollectionFillIndex
    exact Nat.find_congr' hstep
  simp only [endCollectionFillSite, hidx]
  abel

/-- The measurability of `ω ↦ G (site ω o) ω` when every `G v` is measurable. -/
theorem endCollectionFillSite_measurable {β : Type*} [MeasurableSpace β] (G : ℤ × ℤ → Config → β)
    (hG : ∀ v, Measurable (G v)) (o : ℤ × ℤ) :
    Measurable fun ω => G (endCollectionFillSite ω o) ω := by
  classical
  have hp : ∀ n, MeasurableSet {ω : Config | endCollectionFillStep ω o n} := by
    intro n
    have : {ω : Config | endCollectionFillStep ω o n} =
        {ω | IsOccupied ω (o + endCollectionFillDiff n)} ∪
          (⋃ m, {ω | IsOccupied ω (o + endCollectionFillDiff m)})ᶜ := by
      ext ω
      simp [endCollectionFillStep]
    rw [this]
    exact (measurableSet_isOccupied _).union
      (MeasurableSet.iUnion fun m => measurableSet_isOccupied _).compl
  exact Measurable.find (f := fun n ω => G (o + endCollectionFillDiff n) ω)
    (p := fun n ω => endCollectionFillStep ω o n) (fun n => hG _) hp
    (fun ω => endCollectionFillStep_exists ω o)

/-- Some site is occupied: a Borel event. -/
theorem endCollectionFill_measurableSet_exists :
    MeasurableSet {ω : Config | ∃ o, IsOccupied ω o} := by
  have : {ω : Config | ∃ o, IsOccupied ω o} = ⋃ o, {ω | IsOccupied ω o} := by
    ext ω
    simp
  rw [this]
  exact MeasurableSet.iUnion fun o => measurableSet_isOccupied o

/-- The enumeration of the indices `ℕ ≃ ℤ² × {+, -}` (site and sign). -/
noncomputable def endCollectionFillIdx : ℕ ≃ (ℤ × ℤ) × Bool :=
  (nonempty_equiv_of_countable (α := ℕ) (β := (ℤ × ℤ) × Bool)).some

/-- The sign `±1` encoded by a Boolean. -/
def endCollectionFillSign (b : Bool) : ℤ := if b then 1 else -1

theorem endCollectionFillSign_cases (b : Bool) :
    endCollectionFillSign b = 1 ∨ endCollectionFillSign b = -1 := by
  cases b <;> simp [endCollectionFillSign]

theorem endCollectionFillSign_exists {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ b, endCollectionFillSign b = s := by
  rcases hs with rfl | rfl
  · exact ⟨true, by simp [endCollectionFillSign]⟩
  · exact ⟨false, by simp [endCollectionFillSign]⟩

/-- The representatives of the `i`-th index: the arm of the line at the filled site. -/
noncomputable def endCollectionFillH (H : ℤ × ℤ → ℤ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (i : ℕ)
    (ω : Config) : ℤ × ℤ → ℕ → ℤ × ℤ :=
  H (endCollectionFillSite ω (endCollectionFillIdx i).1) (endCollectionFillSign (endCollectionFillIdx i).2) ω

/-- The Busemann functions of the `i`-th index. -/
noncomputable def endCollectionFillB (B : ℤ × ℤ → ℤ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (i : ℕ)
    (ω : Config) : ℤ × ℤ → ℤ × ℤ → ℝ :=
  B (endCollectionFillSite ω (endCollectionFillIdx i).1) (endCollectionFillSign (endCollectionFillIdx i).2) ω

theorem endCollectionFillH_measurable (H : ℤ × ℤ → ℤ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (hHm : ∀ o s y k, Measurable fun ω => H o s ω y k) (i : ℕ) :
    Measurable (endCollectionFillH H i) := by
  refine measurable_pi_iff.2 fun y => measurable_pi_iff.2 fun k => ?_
  exact endCollectionFillSite_measurable (fun v ω => H v (endCollectionFillSign (endCollectionFillIdx i).2) ω y k)
    (fun _ => hHm _ _ _ _) _

theorem endCollectionFillB_measurable (B : ℤ × ℤ → ℤ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hBm : ∀ o s x y, Measurable fun ω => B o s ω x y) (i : ℕ) (x y : ℤ × ℤ) :
    Measurable fun ω => endCollectionFillB B i ω x y :=
  endCollectionFillSite_measurable (fun v ω => B v (endCollectionFillSign (endCollectionFillIdx i).2) ω x y)
    (fun _ => hBm _ _ _ _) _

/-- Covariance of the filled representatives and Busemann functions at one configuration. -/
theorem endCollectionFill_cov_pt (H : ℤ × ℤ → ℤ → Config → ℤ × ℤ → ℕ → ℤ × ℤ)
    (B : ℤ × ℤ → ℤ → Config → ℤ × ℤ → ℤ × ℤ → ℝ) (ω : Config) (hE : ∃ o, IsOccupied ω o)
    (hcov : ∀ (z o : ℤ × ℤ) (s : ℤ), IsOccupied ω (o + z) → (s = 1 ∨ s = -1) →
        (∀ x k, H o s (latticeShift z ω) x k = H (o + z) s ω (x + z) k - z) ∧
        ∀ x y, B o s (latticeShift z ω) x y = B (o + z) s ω (x + z) (y + z))
    (z : ℤ × ℤ) {i j : ℕ} (hj : (endCollectionFillIdx j).1 = (endCollectionFillIdx i).1 - z)
    (hs : (endCollectionFillIdx j).2 = (endCollectionFillIdx i).2) :
    (∀ x k, endCollectionFillH H j (latticeShift z ω) x k = endCollectionFillH H i ω (x + z) k - z) ∧
      ∀ x y, endCollectionFillB B j (latticeShift z ω) x y = endCollectionFillB B i ω (x + z) (y + z) := by
  have hsite : endCollectionFillSite (latticeShift z ω) (endCollectionFillIdx j).1 =
      endCollectionFillSite ω (endCollectionFillIdx i).1 - z := by
    rw [hj]
    exact endCollectionFillSite_shift ω z _
  have hocc : IsOccupied ω (endCollectionFillSite ω (endCollectionFillIdx i).1 - z + z) := by
    rw [sub_add_cancel]
    exact endCollectionFillSite_occupied hE _
  obtain ⟨h1, h2⟩ := hcov z (endCollectionFillSite ω (endCollectionFillIdx i).1 - z)
    (endCollectionFillSign (endCollectionFillIdx i).2) hocc (endCollectionFillSign_cases _)
  simp only [sub_add_cancel] at h1 h2
  refine ⟨fun x k => ?_, fun x y => ?_⟩
  · unfold endCollectionFillH
    rw [hsite, hs]
    exact h1 x k
  · unfold endCollectionFillB
    rw [hsite, hs]
    exact h2 x y

end AhlbergHoffman.A2.EndBoundary
