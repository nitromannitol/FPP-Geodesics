/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.R418.Back.Main
public import AhlbergHoffman.R418.Basic.Extension
public import AhlbergHoffman.R418.Geometry.Frame
public import AhlbergHoffman.Infra.Shape.Cylinder

/-!
# Helpers for "no line of a prescribed slope": finite ancestry of a covariant family

Source: Part I, Section 9 (on every fixed row the probabilities of being the
rightmost such site are equal and sum to at most one).

`ae_finite_anc`: a measurable covariant family `G` of paths that is almost surely rooted, consistent along itself,
coalescing, and whose first frame coordinate tends to `+∞` along every path, has almost surely finite ancestor sets
`{z | ∃ n, G ω z n = v}`. This is the finite-ancestry lemma `R418.Back.ae_forall_finite_anc` for the successor graph
`y ↦ R (G (R⁻¹ y) 1)` in the coordinates of the frame.
-/

@[expose] public section

open MeasureTheory Filter Set Topology NNReal ENNReal

namespace AhlbergHoffman.Ordinary.NoLineOfSlopeAux

/-- **Finite ancestry of a covariant family** (the rightmost-site count of Part I, Section 9). -/
theorem ae_finite_anc {P : Measure Config} [IsProbabilityMeasure P] (hP : AssumptionA1 P) (F : R418.Frame)
    (G : Config → ℤ × ℤ → ℕ → ℤ × ℤ) (hmeas : ∀ x n, Measurable fun ω => G ω x n)
    (hcov : ∀ (z : ℤ × ℤ) (ω : Config) (x : ℤ × ℤ) (n : ℕ), G (Shape.shift z ω) x n = G ω (x + z) n - z)
    (hroot : ∀ᵐ ω ∂P, ∀ x, G ω x 0 = x)
    (hcons : ∀ᵐ ω ∂P, ∀ (x : ℤ × ℤ) (n : ℕ), G ω (G ω x n) = fun k => G ω x (n + k))
    (hcoal : ∀ᵐ ω ∂P, ∀ x y, ∃ m n : ℕ, ∀ k : ℕ, G ω x (m + k) = G ω y (n + k))
    (hs : ∀ᵐ ω ∂P, ∀ x, Tendsto (fun n => (F.R (G ω x n)).1) atTop atTop) :
    ∀ᵐ ω ∂P, ∀ v, {z | ∃ n, G ω z n = v}.Finite := by
  classical
  have hE := R418.isStationaryExtension_self_of_assumptionA1 hP
  set τ' : ℤ × ℤ → Config → Config := fun z => R418.envAct (F.R.symm z)
  set succ : Config → ℤ × ℤ → ℤ × ℤ := fun ω y => F.R (G ω (F.R.symm y) 1)
  have hiter : ∀ᵐ ω ∂P, ∀ x n, (succ ω)^[n] (F.R x) = F.R (G ω x n) := by
    filter_upwards [hroot, hcons] with ω h0 h1 x n
    induction n with
    | zero => simp [succ, h0 x]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [succ, AddEquiv.symm_apply_apply]
      rw [h1 x n]
  have hanc := R418.Back.ae_forall_finite_anc (P := P) (τ := τ') (succ := succ)
    (fun z => hE.measurePreserving_act _)
    (fun y => (Measurable.of_discrete (f := ⇑F.R)).comp (hmeas _ 1))
    (fun ω z y => by
      simp only [succ, τ', R418.envAct, hcov, map_sub, AddEquiv.apply_symm_apply, map_add])
    (by
      filter_upwards [hiter, hcoal] with ω hit hc y y'
      obtain ⟨a, b, hab⟩ := hc (F.R.symm y) (F.R.symm y')
      refine ⟨a, b, ?_⟩
      have e1 := hit (F.R.symm y) a
      have e2 := hit (F.R.symm y') b
      rw [AddEquiv.apply_symm_apply] at e1 e2
      rw [e1, e2]
      exact congrArg F.R (by simpa using hab 0))
    (by
      filter_upwards [hiter, hs] with ω hit hs' y
      have := hit (F.R.symm y)
      simp only [AddEquiv.apply_symm_apply] at this
      simp only [this]
      exact hs' _)
  filter_upwards [hiter, hanc] with ω hit hfin v
  refine ((hfin (F.R v)).preimage F.injective.injOn).subset fun z ⟨n, hn⟩ => ⟨n, ?_⟩
  rw [hit z n, hn]

end AhlbergHoffman.Ordinary.NoLineOfSlopeAux
