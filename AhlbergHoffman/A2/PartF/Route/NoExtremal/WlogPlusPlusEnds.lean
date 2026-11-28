/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.NoExtremal
public import AhlbergHoffman.A2.PartE.Infra.Coalescence
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Reduction to two positive ends

Pigeonhole the two signs, then compare coalescence classes.
All inputs from the rest of the proof are explicit conditional hypotheses.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

/-- Infinitely many site indices force two ends of one sign. -/
theorem Route.F522 (hF519 : Stmt.F519) (hF521 : Stmt.F521) : Stmt.F522 := by
  classical
  intro P _ hP μ hμ Q hQ C hC J hJ O hO t₀ δ₀ γ hc H₀ hH₀ X hX R hR q₀ hq₀
  filter_upwards [hF519 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀,
    hF521 P hP hμ hQ hC hJ hO hc H₀ hH₀ hX hR hq₀] with ω hs hn ρ hz
  have hp (m : ℤ) := (hs ρ hz m).2.2.1
  have hm (m : ℤ) := (hs ρ hz m).2.2.2
  choose a ha using hp
  choose b hb using hm
  obtain ⟨m, n, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun m => (a m, b m))
  have hea : a m = a n := congrArg Prod.fst he
  have heb : b m = b n := congrArg Prod.snd he
  have han : IsSignPlus O X R q₀ n (a m) (ω, ρ) := hea.symm ▸ ha n
  have hbn : IsSignMinus O X R q₀ n (b m) (ω, ρ) := heb.symm ▸ hb n
  by_contra h
  have hsmall (σ : Bool) :
      (endSetPlus O X R q₀ σ (ω, ρ)).encard ≤ 1 ∧
      (endSetMinus O X R q₀ σ (ω, ρ)).encard ≤ 1 := by
    have hh : ¬ (2 ≤ (endSetPlus O X R q₀ σ (ω, ρ)).encard ∨
        2 ≤ (endSetMinus O X R q₀ σ (ω, ρ)).encard) := fun hh => h ⟨σ, hh⟩
    exact ⟨ENat.lt_two_iff.mp (lt_of_not_ge (fun hp => hh (Or.inl hp))),
      ENat.lt_two_iff.mp (lt_of_not_ge (fun hm => hh (Or.inr hm)))⟩
  have hep := Set.encard_le_one_iff.mp (hsmall (a m)).1 _ _
    ⟨m, ha m, rfl⟩ ⟨n, han, rfl⟩
  have hem := Set.encard_le_one_iff.mp (hsmall (b m)).2 _ _
    ⟨m, hb m, rfl⟩ ⟨n, hbn, rfl⟩
  have hcp := PartE.coalesce_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact hep)
  have hcm := PartE.coalesce_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact hem)
  apply hn ρ hz m n hne
  rw [show (fun k : ℕ => palmBigeo X R q₀ m (ω, ρ) k) = _ from ha m,
    show (fun k : ℕ => palmBigeo X R q₀ n (ω, ρ) k) = _ from han,
    show (fun k : ℕ => palmBigeo X R q₀ m (ω, ρ) (-(k : ℤ))) = _ from hb m,
    show (fun k : ℕ => palmBigeo X R q₀ n (ω, ρ) (-(k : ℤ))) = _ from hbn]
  exact ⟨hcp, hcm⟩

end AhlbergHoffman.A2.PartF
