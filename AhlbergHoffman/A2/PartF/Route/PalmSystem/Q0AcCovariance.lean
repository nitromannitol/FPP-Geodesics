/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Route.Telescoping.BasicShift

/-!
# Covariance of the ordered Palm sites

Translate an enumeration
and apply the defining specification of the site data.
-/

@[expose] public section
open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace PalmSystemAux

theorem horizontalSet_base_eq {μ : PlaneNorm} {C : Canon} {J : Chart} {t₀ H₀ : ℝ}
    {x : Vertex} (hx : x ∈ horizLattice H₀) (ω : Config) (ρ : Slope) :
    horizontalSet μ C J t₀ H₀ x ρ ω = horizontalSet μ C J t₀ H₀ 0 ρ ω := by
  ext y
  have hlat : y - x ∈ horizLattice H₀ ↔ y ∈ horizLattice H₀ := by
    constructor
    · intro h
      simpa only [sub_add_cancel] using TelescopingAux.horizLattice_add h hx
    · exact fun h => TelescopingAux.horizLattice_sub h hx
  simp only [horizontalSet, mem_ofPred_eq, sub_zero, hlat]

end PalmSystemAux

theorem Route.F509 (hF500 : Stmt.F500) (hF508 : Stmt.F508) : Stmt.F509 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc H₀ hH₀ X hX
  obtain ⟨hheavy, hcov⟩ := hF500 P hP hμ hQ hC hJ (t₀ := t₀)
  filter_upwards [hcov, hF508 P hP hμ hQ hC hJ hc H₀ hH₀ hX] with ω hcov henum
  intro ρ hρ m
  have he := henum ρ hρ
  have hm : X ω ρ m ∈ horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ ω := by
    rw [← he.2.2]
    exact mem_range_self m
  have hlat : X ω ρ m ∈ horizLattice (H₀ : ℝ) := by
    simpa only [sub_zero] using hm.1
  have hmem : (latticeShift (X ω ρ m) ω, ρ) ∈ palmSpace μ C J t₀ (H₀ : ℝ) := by
    exact ⟨hρ.1, (hcov (H₀ : ℝ) (X ω ρ m)).1.mp hm.2.1,
      by rw [hheavy]; exact hm.2.2⟩
  refine ⟨hmem, ?_⟩
  have hr : horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ ω =
      (fun y : Vertex => y + X ω ρ m) ''
        horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ (latticeShift (X ω ρ m) ω) := by
    rw [← PalmSystemAux.horizontalSet_base_eq hlat ω ρ]
    exact (hcov (H₀ : ℝ) (X ω ρ m)).2 ρ
  have htrans : IsSiteEnumeration μ C J t₀ (H₀ : ℝ)
      (latticeShift (X ω ρ m) ω) ρ (fun k => X ω ρ (m + k) - X ω ρ m) := by
    refine ⟨by simp, ?_, ?_⟩
    · intro k
      have h := he.2.1 (m + k)
      simpa only [Prod.fst_sub, add_assoc, sub_lt_sub_iff_right] using h
    · ext y
      constructor
      · rintro ⟨k, rfl⟩
        have hmk : X ω ρ (m + k) ∈ horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ ω := by
          rw [← he.2.2]; exact mem_range_self _
        obtain ⟨z, hz, heq⟩ := hr ▸ hmk
        have heq' : z = X ω ρ (m + k) - X ω ρ m := by rw [← heq]; simp
        change X ω ρ (m + k) - X ω ρ m ∈ _
        rw [← heq']
        exact hz
      · intro hy
        have hya : y + X ω ρ m ∈ horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ ω :=
          hr.symm ▸ mem_image_of_mem _ hy
        obtain ⟨j, hj⟩ := he.2.2.symm ▸ hya
        refine ⟨j - m, ?_⟩
        change X ω ρ (m + (j - m)) - X ω ρ m = y
        have hi : m + (j - m) = j := by omega
        rw [hi, hj, add_sub_cancel_right]
  intro k
  exact congrFun (hX _ ρ _ htrans) k

end AhlbergHoffman.A2.PartF
