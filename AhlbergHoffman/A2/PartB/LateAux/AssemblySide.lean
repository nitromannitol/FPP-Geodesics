/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.LateAux.AssemblyCase2
public import AhlbergHoffman.A2.PartB.LateAux.Contact

/-!
# From sources and contact to late witnesses

Contact extraction of the late-witness lemma: a source whose witness
ray makes a contact with the reference beyond a box yields a late witness suffix.
-/

@[expose] public section

namespace AhlbergHoffman.A2.PartB.Late

open AhlbergHoffman AhlbergHoffman.A2

theorem exists_prefix_box_bound (H : ℕ → ℤ × ℤ) (M : ℕ) :
    ∃ B : ℕ, ∀ j < M, max |(H j).1| |(H j).2| ≤ (B : ℤ) := by
  refine ⟨∑ j ∈ Finset.range M, (max |(H j).1| |(H j).2|).toNat, fun j hj => ?_⟩
  have h1 : (max |(H j).1| |(H j).2|).toNat ≤
      ∑ j ∈ Finset.range M, (max |(H j).1| |(H j).2|).toNat :=
    Finset.single_le_sum (f := fun j => (max |(H j).1| |(H j).2|).toNat)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hj)
  have h2 : max |(H j).1| |(H j).2| ≤ (((max |(H j).1| |(H j).2|).toNat : ℕ) : ℤ) :=
    Int.self_le_toNat _
  exact h2.trans (by exact_mod_cast h1)

theorem late_of_sources {ω : Config} {C Pr : Set (ℕ → ℤ × ℤ)}
    (hCtail : ∀ g ∈ C, ∀ i, (fun k => g (i + k)) ∈ C)
    (hPr : ∀ g g' : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) → g' ∈ rays ω (g' 0) → Coalesce g g' →
      (g ∈ Pr ↔ g' ∈ Pr))
    {L U H : ℕ → ℤ × ℤ} {B : Plane ≃ₗᵢ[ℝ] Plane}
    (hsrc : ∀ R : ℕ, SourceClaim ω C Pr L U H B R)
    (hcont : ∀ (v : ℤ × ℤ) (g : ℕ → ℤ × ℤ), g ∈ rays ω v → EndsIcc L U g →
      (B (toPlane v)) 1 ≤ -10 →
      (∀ k, (B (toPlane (H k))) 0 ≤ (B (toPlane v)) 0 + 3 →
        3 < |(B (toPlane (H k))) 1 - (B (toPlane v)) 1|) →
      (∀ i, (B (toPlane (g i))) 0 ≤ 3 → 3 < |(B (toPlane (g i))) 1|) →
      ∃ i k, g i = H k ∧ ∀ j, i ≤ j → InSector L U (g j)) :
    ∀ R M : ℕ, ∃ k ≥ M, ∃ g ∈ C, g ∈ Pr ∧ g 0 = H k ∧ EndsIcc L U g ∧
      (∀ i, (R : ℤ) < max |(g i).1| |(g i).2|) ∧ ∀ i, InSector L U (g i) := by
  intro R M
  obtain ⟨B0, hB0⟩ := exists_prefix_box_bound H M
  obtain ⟨v, g, hgr, hg0, hgC, hgP, hgs, hv, hΓ, hP, havoid⟩ := hsrc (max R B0)
  obtain ⟨i, k, hik, hconf⟩ := hcont v g hgr hgs hv hΓ hP
  have hgr' : g ∈ rays ω (g 0) := by rwa [hg0]
  have hM : M ≤ k := contact_index_ge_of_avoids_prefix (B := max R B0) (i := i)
    (fun j hj => (hB0 j hj).trans (by exact_mod_cast le_max_right R B0))
    (fun j => havoid j) hik
  obtain ⟨hC, hP'⟩ := suffix_mem_class_property hCtail hPr hgr' hgC hgP i
  refine ⟨k, hM, fun j => g (i + j), hC, hP', ?_, ?_, fun j =>
    lt_of_le_of_lt (by exact_mod_cast le_max_left R B0) (havoid (i + j)), fun j =>
    hconf (i + j) (Nat.le_add_right i j)⟩
  · simpa only [Nat.add_zero] using hik
  · exact (endsIcc_congr_coalesce ⟨0, 0, fun _ => rfl⟩
      ⟨0, 0, fun _ => rfl⟩ (coalesce_suffix g i)).mp hgs

end AhlbergHoffman.A2.PartB.Late
