/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartB.IdealAux.Suffix
public import AhlbergHoffman.A2.PartB.IdealAux.Order
public import AhlbergHoffman.A2.PartB.TransferAux.Select
public import AhlbergHoffman.A2.PartB.TransferAux.Resample.Order

/-!
# Cut-order bookkeeping for the compatibility of the rooted infimum

Cyclic-order consequences of the reference triple `(U, E, L)` for rays of the
closed sector, and the construction of the maximum of a refined cylinder around
an ideal ray which stays strictly below a fixed ray.
-/

@[expose] public section

open Set
open AhlbergHoffman.Planar

namespace AhlbergHoffman.A2.PartB.Ideal

/-- The environment of the pathwise compatibility argument at one configuration. -/
structure CompatEnv (ω : Config) (𝒰 : Set (ℕ → ℤ × ℤ))
    (FL FU FE G : ℤ × ℤ → ℕ → ℤ × ℤ) : Prop where
  metric : IsMetricConfig ω
  refs : ∀ x, FL x ∈ rays ω x ∧ FU x ∈ rays ω x ∧ FE x ∈ rays ω x
  ext : ∀ x, EndsCCW (FU x) (FE x) (FL x)
  Lc : ∀ x y, Coalesce (FL x) (FL y)
  Uc : ∀ x y, Coalesce (FU x) (FU y)
  Ec : ∀ x y, Coalesce (FE x) (FE y)
  tail : ∀ g g' : ℕ → ℤ × ℤ, g ∈ rays ω (g 0) → g' ∈ rays ω (g' 0) →
    Coalesce g g' → (g ∈ 𝒰 ↔ g' ∈ 𝒰)
  up : ∀ g ∈ 𝒰, ∀ h : ℕ → ℤ × ℤ, h ∈ rays ω (h 0) →
    EndsIcc (FL (h 0)) (FU (h 0)) h → EndsCCW (FE (g 0)) g h → h ∈ 𝒰
  sub : ∀ g ∈ 𝒰, g ∈ rays ω (g 0) ∧ EndsIcc (FL (g 0)) (FU (g 0)) g
  notL : ∀ x, FL x ∉ 𝒰
  hG : ∀ x, G x ∈ rays ω x ∧ EndsIcc (FL x) (FU x) (G x) ∧
    (∀ m, ∃ g ∈ 𝒰, g ∈ rays ω x ∧ AgreeUpTo g (G x) m) ∧
    (∀ g ∈ 𝒰, g ∈ rays ω x → G x = g ∨ EndsCCW (FE x) (G x) g)

theorem cut_trans {E a b c : ℕ → ℤ × ℤ} (h1 : EndsCCW E a b) (h2 : EndsCCW E b c) :
    EndsCCW E a c :=
  (Transfer.endsCCW_trans_at_cut (E := b) h2.rotate h1.rotate.rotate).rotate

theorem cut_FL_lt {FL FU FE b : ℕ → ℤ × ℤ} (hext : EndsCCW FU FE FL)
    (hb : EndsCCW FL b FU) : EndsCCW FE FL b :=
  Transfer.endsCCW_trans_at_cut (E := FU) hext hb.rotate.rotate

theorem cut_lt_FU {FL FU FE b : ℕ → ℤ × ℤ} (hext : EndsCCW FU FE FL)
    (hb : EndsCCW FL b FU) : EndsCCW FE b FU :=
  (Transfer.endsCCW_trans_at_cut (E := FL) hb hext.rotate.rotate).rotate.rotate

theorem agreeUpTo_mono' {p q : ℕ → ℤ × ℤ} {m m' : ℕ} (h : AgreeUpTo p q m')
    (hm : m ≤ m') : AgreeUpTo p q m := fun i hi => h i (hi.trans hm)

theorem agreeUpTo_symm' {p q : ℕ → ℤ × ℤ} {m : ℕ} (h : AgreeUpTo p q m) :
    AgreeUpTo q p m := fun i hi => (h i hi).symm

theorem agreeUpTo_trans' {p q r : ℕ → ℤ × ℤ} {m : ℕ} (h : AgreeUpTo p q m)
    (h' : AgreeUpTo q r m) : AgreeUpTo p r m := fun i hi => (h i hi).trans (h' i hi)

/-- A ray in a long cylinder around `g` does not agree with a different ray `T` that long. -/
theorem not_agreeUpTo_of_cylinder {q g T : ℕ → ℤ × ℤ} {M : ℕ} (h0 : T 0 = g 0)
    (hne : T ≠ g) (hM : splitIndex T g + 1 ≤ M) (hq : AgreeUpTo q g M) :
    ¬ AgreeUpTo q T M := by
  intro hqT
  obtain ⟨-, hs⟩ := splitIndex_spec h0 hne
  exact hs ((hqT _ hM).symm.trans (hq _ hM))

/-- Rooted sector membership away from the two boundary rays is strict betweenness. -/
theorem endsCCW_of_endsIcc {ω : Config} (hω : IsMetricConfig ω) {x : ℤ × ℤ}
    {L U b : ℕ → ℤ × ℤ} (hL : L ∈ rays ω x) (hU : U ∈ rays ω x) (hb : b ∈ rays ω x)
    (hs : EndsIcc L U b) (hbL : b ≠ L) (hbU : b ≠ U) : EndsCCW L b U := by
  rcases hs with hc | hc | ho
  · exact (hbL (eq_of_coalesce_of_mem_rays hω hb hL hc)).elim
  · exact (hbU (eq_of_coalesce_of_mem_rays hω hb hU hc)).elim
  · exact ho

end AhlbergHoffman.A2.PartB.Ideal
