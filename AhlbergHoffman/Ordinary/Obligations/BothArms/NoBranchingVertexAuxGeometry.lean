/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.R418.Sector.Bigeodesic

/-!
# Pathwise part of the no-branching statement

The reversal and index shifts of bigeodesics, and the deterministic fact that on the event with no
branching vertex two injective bigeodesics sharing an ordered infinite tail coincide up to an index
shift (the first departure in reverse order would be a branching vertex).
-/

@[expose] public section

namespace AhlbergHoffman.Ordinary.NoBranchingVertexAux

/-- The configurations with a branching vertex at `x`: two injective bigeodesics through `x` that
share their past and leave `x` by different steps. -/
def BranchAt (ω : Config) (x : ℤ × ℤ) : Prop :=
  ∃ p q : ℤ → ℤ × ℤ, Function.Injective p ∧ IsBigeodesic ω p ∧
    Function.Injective q ∧ IsBigeodesic ω q ∧ p 0 = x ∧ q 0 = x ∧ (∀ i : ℤ, i ≤ 0 → p i = q i) ∧
    p 1 ≠ q 1

/-- An index shift of a bigeodesic is a bigeodesic. -/
theorem isBigeodesic_comp_add {ω : Config} {g : ℤ → ℤ × ℤ} (hg : IsBigeodesic ω g) (c : ℤ) :
    IsBigeodesic ω (fun n => g (n + c)) := by
  intro i
  have := hg (i + c)
  simpa [add_assoc, add_comm c] using this

/-- The reversal `n ↦ g (c - n)` of a bigeodesic is a bigeodesic. -/
theorem isBigeodesic_comp_sub {ω : Config} {g : ℤ → ℤ × ℤ} (hg : IsBigeodesic ω g) (c : ℤ) :
    IsBigeodesic ω (fun n => g (c - n)) := by
  have h := isBigeodesic_comp_add (R418.Sector.isBigeodesic_neg hg) (-c)
  convert h using 2 with n
  congr 1
  ring

/-- Two injective bigeodesics that agree at all indices `≥ 0` agree everywhere, when no site is a
branching vertex. -/
theorem eq_of_forall_nat_eq {ω : Config} (hnb : ∀ x, ¬ BranchAt ω x) {p q : ℤ → ℤ × ℤ}
    (hp : Function.Injective p) (hpb : IsBigeodesic ω p) (hq : Function.Injective q)
    (hqb : IsBigeodesic ω q) (h : ∀ i : ℕ, p i = q i) (i : ℤ) : p i = q i := by
  classical
  by_contra hne
  have hex : ∃ j : ℤ, p j ≠ q j := ⟨i, hne⟩
  have hbdd : ∃ b : ℤ, ∀ z : ℤ, p z ≠ q z → z ≤ b := by
    refine ⟨0, fun z hz => ?_⟩
    by_contra hz0
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z by omega)
    exact hz (h n)
  obtain ⟨i₁, hi₁, hgr⟩ := Int.exists_greatest_of_bdd hbdd hex
  have hgt : ∀ k : ℤ, i₁ < k → p k = q k := fun k hk => by
    by_contra hk'
    exact absurd (hgr k hk') (by omega)
  refine hnb (p (i₁ + 1)) ⟨fun j => p (i₁ + 1 - j), fun j => q (i₁ + 1 - j), ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro a b hab
    have := hp hab
    omega
  · exact isBigeodesic_comp_sub hpb _
  · intro a b hab
    have := hq hab
    omega
  · exact isBigeodesic_comp_sub hqb _
  · simp
  · simpa using (hgt (i₁ + 1) (by omega)).symm
  · intro k hk
    exact hgt _ (by omega)
  · simpa using hi₁

/-- With no branching vertex, injective bigeodesics `p`, `q` with `p (a + i) = q (b + i)` for all
`i ≥ 0` satisfy `p i = q (i - a + b)` for all `i`. -/
theorem eq_comp_add_of_tail_eq {ω : Config} (hnb : ∀ x, ¬ BranchAt ω x) {p q : ℤ → ℤ × ℤ}
    (hp : Function.Injective p) (hpb : IsBigeodesic ω p) (hq : Function.Injective q)
    (hqb : IsBigeodesic ω q) (a b : ℤ) (h : ∀ i : ℕ, p (a + i) = q (b + i)) (i : ℤ) :
    p i = q (i - a + b) := by
  have key := eq_of_forall_nat_eq hnb (p := fun n => p (n + a)) (q := fun n => q (n + b))
    (fun x y hxy => add_right_cancel (hp hxy)) (isBigeodesic_comp_add hpb a)
    (fun x y hxy => add_right_cancel (hq hxy)) (isBigeodesic_comp_add hqb b)
    (fun n => by simpa [add_comm] using h n) (i - a)
  simpa using key

end AhlbergHoffman.Ordinary.NoBranchingVertexAux
