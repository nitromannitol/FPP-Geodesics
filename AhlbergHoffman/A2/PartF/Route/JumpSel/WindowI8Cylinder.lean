/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.JumpSel.WindowI8

/-!
# The cylinder excess window has measure zero

Escape from the cylinder excess window follows from the cylinder lowering statements,
and the common anchored resampling count gives measure zero.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace JumpSelAux

theorem F643_of_count (hJ : JumpSelectedCount) (hF641 : Stmt.F641) (hF642 : Stmt.F642)
    (hF616 : Stmt.F616) (hF609 : Stmt.F609)
    (hF610 : Stmt.F610) (hF635 : Stmt.F635) (hF219 : Stmt.F219) : Stmt.F643 := by
  intro P _ hP μ hμ Q hQ C hC J hchart O hO t δ γ hc A₀ Ms hMs hA₀ w p p₁ r _ H hH
  obtain ⟨M, hM, hMP, -, hmwin⟩ := hF641 P hP hμ hQ hC hchart hO hc A₀ Ms hMs w p p₁ H hH
  let A : Set Config := M ∩ {ω | ∃ ρ, H ω ρ ∧
    PartE.excessPhi (fun ω'' x' => O.Gp ρ ω'' x') ω 0 p₁ ∈ Icc (r : EReal) ((r + δ / 2 : ℝ) : EReal)}
  have hA : MeasurableSet A := hmwin _ measurableSet_Icc
  obtain ⟨E, hE, hEP, hdrop⟩ := hF642 P hP hμ hQ hC hchart hO hc A₀ Ms hMs
  let N := (max |w.1| |w.2|).toNat + p.length + p₁.length
  have hw0 : 0 ≤ max |w.1| |w.2| := (abs_nonneg _).trans (le_max_left _ _)
  have hN : max |w.1| |w.2| + (p.length : ℤ) ≤ (N : ℤ) := by
    dsimp [N]; rw [Int.toNat_of_nonneg hw0]; omega
  have hz := measure_zero_of_anchored_lowering_jump hJ
    hF609 hF610 hF616 hF635 hF219 P hP hμ hQ hC hchart hO hc A₀ Ms hMs hA₀ w p
    A E hA hE hEP
    (fun ω ρ => H ω ρ ∧ PartE.excessPhi (fun ω'' x' => O.Gp ρ ω'' x') ω 0 p₁ ∈
      Icc (r : EReal) ((r + δ / 2 : ℝ) : EReal))
    (fun ω hω => hω.2) (fun ω ρ hh => by
      obtain ⟨hr, hρ, hp, hne, hl, hj, -⟩ := (hH ω ρ).1 hh.1
      exact ⟨hr, hρ, hp, hne, hl, hj⟩) N hN (by
      intro ω hω ρ hh n hn e s hω' hr' huse hout hs hδ hcap hmem
      obtain ⟨hr, hρ, hp, hne, hl, hj, hlen, hcyl, hprefix, hinterval⟩ := (hH ω ρ).1 hh.1
      have hn' : max |(0 : Vertex).1| |(0 : Vertex).2| + max |w.1| |w.2| +
          (p.length : ℤ) < (n : ℤ) := by
        simp only [Prod.fst_zero, Prod.snd_zero, abs_zero, max_self, zero_add]
        omega
      have hn₁ : max |(0 : Vertex).1| |(0 : Vertex).2| + (p₁.length : ℤ) < (n : ℤ) := by
        simp only [Prod.fst_zero, Prod.snd_zero, abs_zero, max_self, zero_add]
        dsimp [N] at hn; omega
      have hp₁ : p₁ ≠ PartD.pathPrefix (O.Gp ρ ω 0) p₁.length := by
        intro heq
        apply hprefix
        simp only [List.mem_cons]
        exact Or.inl heq
      have hlt := (hdrop ω hω _ hω' 0 w p ρ n e s hρ hr.1 hp hne hl hr.2.1 hj hn'
        rfl huse hout hs hcap p₁ r hn₁ hp₁ hδ hh.2.2).2.2
      obtain ⟨σ, hσ, hbound⟩ := hmem.2
      have hσρ : σ = ρ := AnchoredExcessRedrawAux.rhoStar_unique ((hH _ σ).1 hσ).1 hr'
      subst σ
      exact (not_lt_of_ge hbound.1) hlt)
  have hfull : ∀ᵐ ω ∂P, ω ∈ M := (mem_ae_iff_prob_eq_one hM).2 hMP
  have heq : A =ᵐ[P] {ω | ∃ ρ, H ω ρ ∧
      PartE.excessPhi (fun ω'' x' => O.Gp ρ ω'' x') ω 0 p₁ ∈ Icc (r : EReal) ((r + δ / 2 : ℝ) : EReal)} := by
    filter_upwards [hfull] with ω hω
    exact propext (and_iff_right hω)
  exact (measure_congr heq).symm.trans hz

end JumpSelAux

end AhlbergHoffman.A2.PartF
