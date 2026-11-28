/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.PalmSystem
public import AhlbergHoffman.A2.PartF.Stmt.TwoSided
public import Mathlib.Order.SuccPred.LinearLocallyFinite

/-!
# Existence of the ordered horizontal sites

A two-sided unbounded subset of
the horizontal integer axis has order type `ℤ`.
-/

@[expose] public section
open MeasureTheory Filter Set

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux
namespace PalmSystemAux

theorem exists_orderedEnumeration_horizontal {S : Set Vertex} (hz : (0 : Vertex) ∈ S)
    (hs : ∀ y ∈ S, y.2 = 0)
    (hp : {y ∈ S | (0 : ℤ) < y.1}.Infinite)
    (hm : {y ∈ S | y.1 < (0 : ℤ)}.Infinite) :
    ∃ x, IsOrderedEnumeration S x := by
  classical
  let T : Set ℤ := {n | (n, 0) ∈ S}
  have hcoord (y : Vertex) (hy : y ∈ S) : (y.1, 0) = y := by
    ext <;> simp [hs y hy]
  have hup (b : ℤ) : ∃ n ∈ T, b < n := by
    by_contra! h
    apply hp
    apply ((Set.finite_Icc (0 : ℤ) b).image (fun n => (n, (0 : ℤ)))).subset
    intro y hy
    exact ⟨y.1, ⟨le_of_lt hy.2, h y.1 (hcoord y hy.1 ▸ hy.1)⟩, hcoord y hy.1⟩
  have hdown (b : ℤ) : ∃ n ∈ T, n < b := by
    by_contra! h
    apply hm
    apply ((Set.finite_Icc b (0 : ℤ)).image (fun n => (n, (0 : ℤ)))).subset
    intro y hy
    exact ⟨y.1, ⟨h y.1 (hcoord y hy.1 ▸ hy.1), le_of_lt hy.2⟩, hcoord y hy.1⟩
  let : Nonempty T := ⟨⟨0, hz⟩⟩
  let : NoMaxOrder T := ⟨fun a => by
    obtain ⟨b, hb, hab⟩ := hup a
    exact ⟨⟨b, hb⟩, hab⟩⟩
  let : NoMinOrder T := ⟨fun a => by
    obtain ⟨b, hb, hba⟩ := hdown a
    exact ⟨⟨b, hb⟩, hba⟩⟩
  let : SuccOrder T := LinearLocallyFiniteOrder.succOrder T
  let : PredOrder T := LinearLocallyFiniteOrder.predOrder T
  let e : T ≃o ℤ := orderIsoIntOfLinearSuccPredArch
  let a : T := ⟨0, hz⟩
  let x : ℤ → Vertex := fun n => ((e.symm (n + e a) : T).val, 0)
  refine ⟨x, ?_, ?_, ?_⟩
  · change (((e.symm (0 + e a) : T) : ℤ), (0 : ℤ)) = 0
    simp only [zero_add, OrderIso.symm_apply_apply]
    rfl
  · intro m
    change ((e.symm (m + e a) : T) : ℤ) < ((e.symm (m + 1 + e a) : T) : ℤ)
    exact e.symm.strictMono (by omega)
  · ext y
    constructor
    · rintro ⟨n, rfl⟩
      exact (e.symm (n + e a)).property
    · intro hy
      let v : T := ⟨y.1, hcoord y hy ▸ hy⟩
      refine ⟨e v - e a, ?_⟩
      change (((e.symm (e v - e a + e a) : T) : ℤ), (0 : ℤ)) = y
      simp only [sub_add_cancel, OrderIso.symm_apply_apply]
      exact hcoord y hy

end PalmSystemAux

theorem Route.F508 (hF430 : Stmt.F430) : Stmt.F508 := by
  intro P _ hP μ hμ Q hQ C hC J hJ t₀ δ₀ γ hc H₀ hH₀ X hX
  filter_upwards [hF430 P hP hμ hQ hC hJ hc] with ω hω
  intro ρ hρ
  have hs := hω.2 H₀ hH₀ 0 hρ.2.1 ρ hρ.2.2
  have hz : (0 : Vertex) ∈ horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ ω := by
    refine ⟨?_, hρ.2.1, hρ.2.2⟩
    exact ⟨0, by ext <;> simp⟩
  have haxis : ∀ y ∈ horizontalSet μ C J t₀ (H₀ : ℝ) 0 ρ ω, y.2 = 0 := by
    intro y hy
    obtain ⟨k, hk⟩ := hy.1
    simpa only [sub_zero] using congrArg Prod.snd hk
  obtain ⟨x, hx⟩ := PalmSystemAux.exists_orderedEnumeration_horizontal hz haxis hs.1 hs.2
  rw [hX ω ρ x hx]
  exact hx

end AhlbergHoffman.A2.PartF
