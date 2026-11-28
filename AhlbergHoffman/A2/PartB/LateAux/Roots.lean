/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.Sector
public import AhlbergHoffman.A2.Surface.IsCoalescingFamily

/-!
# Transferring late witnesses between reference roots

The root reduction of the late-witness lemma.
Coalescence suffices: a late vertex of a reference from zero is also a late
vertex of that reference from any root. The class and property are evaluated
in the same environment throughout, so this step needs no covariance event.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.A2.PartB.Late

theorem late_witnesses_of_coalesce
    {C Pr : Set (ℕ → ℤ × ℤ)} {L U H L' U' H' : ℕ → ℤ × ℤ}
    (hL : Coalesce L L') (hU : Coalesce U U') (hH : Coalesce H H')
    (hlate : ∀ R M : ℕ, ∃ k ≥ M, ∃ g ∈ C, g ∈ Pr ∧ g 0 = H k ∧
      EndsIcc L U g ∧ ∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) :
    ∀ R M : ℕ, ∃ k ≥ M, ∃ g ∈ C, g ∈ Pr ∧ g 0 = H' k ∧
      EndsIcc L' U' g ∧ ∀ i, (R : ℤ) < max |(g i).1| |(g i).2| := by
  obtain ⟨a, b, hab⟩ := hH
  intro R M
  obtain ⟨k, hk, g, hgC, hgP, hg0, hgsect, hgavoid⟩ := hlate R (a + M)
  refine ⟨b + (k - a), by omega, g, hgC, hgP, ?_, ?_, hgavoid⟩
  · rw [hg0]
    have he := hab (k - a)
    rwa [Nat.add_sub_of_le (by omega : a ≤ k)] at he
  · exact (endsIcc_congr_coalesce hL hU ⟨0, 0, fun _ => rfl⟩).mp hgsect

/-- One root-zero full event supplies the witness conclusion at every root. -/
theorem ae_late_witnesses_of_zero (P : Measure Config)
    {FL FU : Config → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hL : IsCoalescingFamily P FL) (hU : IsCoalescingFamily P FU)
    (C Pr : Config → Set (ℕ → ℤ × ℤ))
    (hzero : ∀ᵐ ω ∂P, ∀ R M : ℕ,
      (∃ k ≥ M, ∃ g ∈ C ω, g ∈ Pr ω ∧ g 0 = FL ω 0 k ∧
        EndsIcc (FL ω 0) (FU ω 0) g ∧ ∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) ∧
      ∃ k ≥ M, ∃ g ∈ C ω, g ∈ Pr ω ∧ g 0 = FU ω 0 k ∧
        EndsIcc (FL ω 0) (FU ω 0) g ∧ ∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) :
    ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (R M : ℕ),
      (∃ k ≥ M, ∃ g ∈ C ω, g ∈ Pr ω ∧ g 0 = FL ω x k ∧
        EndsIcc (FL ω x) (FU ω x) g ∧ ∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) ∧
      ∃ k ≥ M, ∃ g ∈ C ω, g ∈ Pr ω ∧ g 0 = FU ω x k ∧
        EndsIcc (FL ω x) (FU ω x) g ∧ ∀ i, (R : ℤ) < max |(g i).1| |(g i).2| := by
  filter_upwards [hzero, hL.2.2.2, hU.2.2.2] with ω hzero hLc hUc x R M
  exact ⟨late_witnesses_of_coalesce (hLc 0 x) (hUc 0 x) (hLc 0 x)
      (fun R M => (hzero R M).1) R M,
    late_witnesses_of_coalesce (hLc 0 x) (hUc 0 x) (hUc 0 x)
      (fun R M => (hzero R M).2) R M⟩

end AhlbergHoffman.A2.PartB.Late
