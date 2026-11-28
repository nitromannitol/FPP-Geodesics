/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.GapSetAux.Prefix
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Order
public import AhlbergHoffman.A2.PartB.TransferAux.Select
public import AhlbergHoffman.A2.PartB.TransferAux.CodeOrder
public import AhlbergHoffman.A2.PartB.TransferAux.Trap
public import AhlbergHoffman.A2.PartB.CornerAux.Endpoint
public import AhlbergHoffman.A2.PartA.EndCongrAux
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder
public import AhlbergHoffman.A2.PartA.CyclicOrderAux
public import AhlbergHoffman.A2.PartB.GapSetAux.SectorCompact

/-!
# Order bookkeeping for inward cofinality

Basic transitivity at a cut, prefix agreement monotonicity, and the rooted data of a gap with its
reference sector `[L, U]` and exterior cut `E`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartB.B09

/-- Transitivity of the strict order cut at `E`, for arbitrary ends. -/
theorem endsCCW_trans_cut {E a b c : ℕ → ℤ × ℤ} (h1 : EndsCCW E a b) (h2 : EndsCCW E b c) :
    EndsCCW E a c :=
  (Transfer.endsCCW_trans_at_cut (E := b) h2.rotate h1.rotate.rotate).rotate

theorem agreeUpTo_mono {p q : ℕ → ℤ × ℤ} {m m' : ℕ} (h : AgreeUpTo p q m') (hm : m ≤ m') :
    AgreeUpTo p q m := fun i hi => h i (hi.trans hm)

theorem agreeUpTo_symm {p q : ℕ → ℤ × ℤ} {m : ℕ} (h : AgreeUpTo p q m) : AgreeUpTo q p m :=
  fun i hi => (h i hi).symm

theorem agreeUpTo_trans {p q r : ℕ → ℤ × ℤ} {m : ℕ} (h : AgreeUpTo p q m) (h' : AgreeUpTo q r m) :
    AgreeUpTo p r m := fun i hi => (h i hi).trans (h' i hi)

/-- Distinct sequences eventually disagree on every prefix. -/
theorem exists_not_agreeUpTo {p q : ℕ → ℤ × ℤ} (h : p ≠ q) :
    ∃ m, ∀ m' ≥ m, ¬ AgreeUpTo p q m' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact ⟨i, fun m' hm' hag => hi (hag i hm')⟩

theorem eq_of_forall_agreeUpTo {p q : ℕ → ℤ × ℤ} (h : ∀ m, AgreeUpTo p q m) : p = q :=
  funext fun i => h i i le_rfl

theorem rays_zero {ω : Config} {g : ℕ → ℤ × ℤ} {r : ℤ × ℤ} (h : g ∈ rays ω r) :
    g ∈ rays ω (g 0) := by
  have := h.1
  rw [this]
  exact h

theorem not_coalesce_outer {ω : Config} (hω : IsMetricConfig ω) {f g h : ℕ → ℤ × ℤ} {r s : ℤ × ℤ}
    (hf : f ∈ rays ω r) (hh : h ∈ rays ω s) (ho : EndsCCW f g h) : ¬ Coalesce f h :=
  PartA.not_coalesce_of_endsCCW (Glue.isRay_planar hω.1 hf.2) (Glue.isRay_planar hω.1 hh.2) ho

/-- The rooted data of a gap `(L, H)` inside the reference sector `[L, U]` with exterior cut `E`. -/
structure GapData (ω : Config) where
  L : ℤ × ℤ → ℕ → ℤ × ℤ
  H : ℤ × ℤ → ℕ → ℤ × ℤ
  U : ℤ × ℤ → ℕ → ℤ × ℤ
  E : ℤ × ℤ → ℕ → ℤ × ℤ
  hLr : ∀ y, L y ∈ rays ω y
  hHr : ∀ y, H y ∈ rays ω y
  hUr : ∀ y, U y ∈ rays ω y
  hEr : ∀ y, E y ∈ rays ω y
  hLco : ∀ x y, Coalesce (L x) (L y)
  hHco : ∀ x y, Coalesce (H x) (H y)
  hLUE : ∀ y, EndsCCW (L y) (U y) (E y)
  hLHU : ∀ y, EndsCCW (L y) (H y) (U y) ∨ H y = U y

namespace GapData

variable {ω : Config} (gd : GapData ω)

theorem lhe (y : ℤ × ℤ) : EndsCCW (gd.L y) (gd.H y) (gd.E y) := by
  rcases gd.hLHU y with h | h
  · exact endsCCW_trans_cut h (gd.hLUE y)
  · rw [h]; exact gd.hLUE y

theorem gE {y : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : EndsCCW (gd.L y) g (gd.H y)) :
    EndsCCW (gd.L y) g (gd.E y) := endsCCW_trans_cut hg (gd.lhe y)

theorem gU {y : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : EndsCCW (gd.L y) g (gd.H y)) :
    EndsCCW (gd.L y) g (gd.U y) := by
  rcases gd.hLHU y with h | h
  · exact endsCCW_trans_cut hg h
  · rw [← h]; exact hg

end GapData

end AhlbergHoffman.A2.PartB.B09
