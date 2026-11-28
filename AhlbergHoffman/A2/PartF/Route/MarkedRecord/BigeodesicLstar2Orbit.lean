/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.MarkedRecord.BigeodesicLstar2
public import AhlbergHoffman.A2.PartE.Infra.Trajectory

/-!
# An ordered successor orbit

The deterministic part of the construction of the limiting line: successor closure, unique predecessors,
simple forward orbits, and comparability give one injective integer orbit.
-/

@[expose] public section
open Set
namespace AhlbergHoffman.A2.PartF.MarkedRecordAux

theorem exists_integer_orbit {V : Type*} {A : Set V} {s : V → V}
    (hclosed : ∀ v ∈ A, s v ∈ A)
    (hpred : ∀ v ∈ A, ∃! u, u ∈ A ∧ s u = v)
    (hinj : ∀ v ∈ A, Function.Injective (fun k : ℕ => s^[k] v))
    (hconn : ∀ v ∈ A, ∀ w ∈ A,
      (∃ k : ℕ, s^[k] v = w) ∨ ∃ k : ℕ, s^[k] w = v)
    (hne : A.Nonempty) :
    ∃ ℓ : ℤ → V, Function.Injective ℓ ∧ (∀ k : ℤ, ℓ (k + 1) = s (ℓ k)) ∧ range ℓ = A := by
  classical
  obtain ⟨p₀⟩ := hne.to_subtype
  let f : A → A := fun u => ⟨s u, hclosed u u.2⟩
  have hfi : Function.Injective f := by
    intro u w h
    obtain ⟨v, -, hv⟩ := hpred (s u) (hclosed u u.2)
    exact Subtype.ext ((hv u ⟨u.2, rfl⟩).trans (hv w ⟨w.2, (congrArg Subtype.val h).symm⟩).symm)
  have hfs : Function.Surjective f := by
    intro v
    obtain ⟨u, hu, -⟩ := hpred v v.2
    exact ⟨⟨u, hu.1⟩, Subtype.ext hu.2⟩
  let e : Equiv.Perm A := Equiv.ofBijective f ⟨hfi, hfs⟩
  have he : ∀ u, ((e u : A) : V) = s u := fun _ => rfl
  have he_iter : ∀ (j : ℕ) (u : A), (((e ^ j) u : A) : V) = s^[j] (u : V) := by
    intro j
    induction j with
    | zero => intro u; rfl
    | succ j ih =>
      intro u
      rw [pow_succ', Equiv.Perm.mul_apply, he, ih, Function.iterate_succ_apply']
  refine ⟨fun k => (((e ^ k) p₀ : A) : V), ?_, ?_, ?_⟩
  · intro k k' h
    have h' : (e ^ k) p₀ = (e ^ k') p₀ := Subtype.ext h
    wlog hkk : k ≤ k' generalizing k k'
    · exact (this h.symm h'.symm (le_of_not_ge hkk)).symm
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k' - k)
    have hk' : k' = (n : ℤ) + k := by omega
    subst hk'
    have hq : (e ^ (n : ℤ)) ((e ^ k) p₀) = (e ^ k) p₀ := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add]
      exact h'.symm
    have hcyc : s^[n] (((e ^ k) p₀ : A) : V) = s^[0] (((e ^ k) p₀ : A) : V) := by
      rw [← he_iter, ← zpow_natCast]
      exact congrArg Subtype.val hq
    have hn0 := hinj _ ((e ^ k) p₀).2 hcyc
    omega
  · intro k
    have hk : e ^ (k + 1) = e * e ^ k := by rw [add_comm, zpow_add, zpow_one]
    change (((e ^ (k + 1)) p₀ : A) : V) = s (((e ^ k) p₀ : A) : V)
    rw [hk, Equiv.Perm.mul_apply, he]
  · apply Subset.antisymm
    · rintro _ ⟨k, rfl⟩
      exact ((e ^ k) p₀).2
    · intro v hv
      rcases hconn p₀ p₀.2 v hv with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨(k : ℤ), ?_⟩
        change (((e ^ (k : ℤ)) p₀ : A) : V) = v
        rw [zpow_natCast, he_iter, hk]
      · have hvp : (e ^ k) ⟨v, hv⟩ = p₀ := by
          apply Subtype.ext
          rw [he_iter]
          exact hk
        refine ⟨-(k : ℤ), ?_⟩
        change (((e ^ (-(k : ℤ))) p₀ : A) : V) = v
        rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq.2 hvp.symm]

end AhlbergHoffman.A2.PartF.MarkedRecordAux
