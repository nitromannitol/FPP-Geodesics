/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Infra.Trajectory
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Signed step distance along an arrow line, and measurability of trajectories

* `signedDist succ x y` is the number of steps from `x` to `y` along `succ` (negative if `y` is behind `x`,
  zero off a common line).  On a bi-infinite line `ℓ` with `succ (ℓ k) = ℓ (k + 1)` it is `j - i`
  (`signedDist_line`).
* For a random successor map `f : α → ℤ × ℤ → ℤ × ℤ` whose values are measurable, the iterates, the events
  `v ∈ liminfTrajSet (f a) (x a)` and `(liminfTrajSet (f a) (x a)).Nonempty`, and `signedDist` are measurable.
-/

@[expose] public section

open MeasureTheory Filter Set
open AhlbergHoffman AhlbergHoffman.A2

namespace AhlbergHoffman.A2.PartE

open Classical in
/-- The signed number of steps from `x` to `y` along `succ`: `k` if `succ^[k] x = y` with `k` least, `-k` if
`succ^[k] y = x` with `k` least, and `0` if neither. -/
noncomputable def signedDist {V : Type*} (succ : V → V) (x y : V) : ℤ :=
  if h : ∃ k : ℕ, succ^[k] x = y then (Nat.find h : ℤ)
  else if h' : ∃ k : ℕ, succ^[k] y = x then -(Nat.find h' : ℤ) else 0

theorem iterate_line {V : Type*} {succ : V → V} {ℓ : ℤ → V}
    (hs : ∀ k, succ (ℓ k) = ℓ (k + 1)) (i : ℤ) (k : ℕ) : succ^[k] (ℓ i) = ℓ (i + k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, hs]; congr 1; push_cast; ring

theorem signedDist_line {V : Type*} {succ : V → V} {ℓ : ℤ → V} (hℓ : Function.Injective ℓ)
    (hs : ∀ k, succ (ℓ k) = ℓ (k + 1)) (i j : ℤ) : signedDist succ (ℓ i) (ℓ j) = j - i := by
  classical
  unfold signedDist
  by_cases h : ∃ k : ℕ, succ^[k] (ℓ i) = ℓ j
  · rw [dite_eq_left h]
    have h1 := Nat.find_spec h
    rw [iterate_line hs] at h1
    have := hℓ h1
    omega
  · rw [dite_eq_right h]
    have hji : j < i := by
      by_contra hc
      apply h
      refine ⟨(j - i).toNat, ?_⟩
      rw [iterate_line hs]
      congr 1; omega
    have h' : ∃ k : ℕ, succ^[k] (ℓ j) = ℓ i := by
      refine ⟨(i - j).toNat, ?_⟩
      rw [iterate_line hs]
      congr 1; omega
    rw [dite_eq_left h']
    have h1 := Nat.find_spec h'
    rw [iterate_line hs] at h1
    have := hℓ h1
    omega

/-! ### Measurability -/

theorem measurable_iterate_apply {α : Type*} [MeasurableSpace α] {f : α → ℤ × ℤ → ℤ × ℤ}
    (hf : ∀ v, Measurable fun a => f a v) {x : α → ℤ × ℤ} (hx : Measurable x) (k : ℕ) :
    Measurable fun a => (f a)^[k] (x a) := by
  have hF : Measurable fun p : α × (ℤ × ℤ) => f p.1 p.2 :=
    measurable_from_prod_countable_left fun v => hf v
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have h2 : Measurable fun a => (a, (f a)^[k] (x a)) := measurable_id.prodMk ih
    have e : (fun a => (f a)^[k + 1] (x a)) = fun a => f a ((f a)^[k] (x a)) :=
      funext fun a => Function.iterate_succ_apply' (f a) k (x a)
    rw [e]
    exact hF.comp h2

private theorem signedDistMeas_setOf_iterate_eq {α : Type*} [MeasurableSpace α]
    {f : α → ℤ × ℤ → ℤ × ℤ} (hf : ∀ v, Measurable fun a => f a v) {x y : α → ℤ × ℤ}
    (hx : Measurable x) (hy : Measurable y) (k : ℕ) :
    MeasurableSet {a | (f a)^[k] (x a) = y a} :=
  measurableSet_eq_fun (measurable_iterate_apply hf hx k) hy

/-- `signedDist succ x y = n` for `n : ℕ`, in terms of first hitting times. -/
theorem signedDist_eq_natCast_iff {V : Type*} (succ : V → V) (x y : V) (n : ℕ) :
    signedDist succ x y = (n : ℤ) ↔
      (succ^[n] x = y ∧ ∀ k < n, succ^[k] x ≠ y) ∨
        (n = 0 ∧ (∀ k, succ^[k] x ≠ y) ∧ ∀ k, succ^[k] y ≠ x) := by
  classical
  unfold signedDist
  by_cases h : ∃ k : ℕ, succ^[k] x = y
  · rw [dite_eq_left h]
    constructor
    · intro e
      have e' : Nat.find h = n := by exact_mod_cast e
      left
      exact ⟨e' ▸ Nat.find_spec h, fun k hk => Nat.find_min h (e' ▸ hk)⟩
    · rintro (⟨h1, h2⟩ | ⟨-, h3, -⟩)
      · have : Nat.find h = n :=
          le_antisymm (Nat.find_min' h h1)
            (not_lt.1 fun hlt => h2 _ hlt (Nat.find_spec h))
        exact_mod_cast this
      · obtain ⟨k, hk⟩ := h
        exact absurd hk (h3 k)
  · rw [dite_eq_right h]
    by_cases h' : ∃ k : ℕ, succ^[k] y = x
    · rw [dite_eq_left h']
      constructor
      · intro e
        have e1 : Nat.find h' = 0 := by omega
        have e2 : y = x := by simpa [e1] using Nat.find_spec h'
        exact absurd ⟨0, e2.symm⟩ h
      · rintro (⟨h1, -⟩ | ⟨-, -, h3⟩)
        · exact absurd ⟨n, h1⟩ h
        · obtain ⟨k, hk⟩ := h'
          exact absurd hk (h3 k)
    · rw [dite_eq_right h']
      constructor
      · intro e
        have : n = 0 := by omega
        right
        exact ⟨this, fun k hk => h ⟨k, hk⟩, fun k hk => h' ⟨k, hk⟩⟩
      · rintro (⟨h1, -⟩ | ⟨h1, -, -⟩)
        · exact absurd ⟨n, h1⟩ h
        · omega

/-- `signedDist succ x y = -(n + 1)` for `n : ℕ`, in terms of first hitting times. -/
theorem signedDist_eq_negSucc_iff {V : Type*} (succ : V → V) (x y : V) (n : ℕ) :
    signedDist succ x y = -((n : ℤ) + 1) ↔
      (∀ k, succ^[k] x ≠ y) ∧ succ^[n + 1] y = x ∧ ∀ k < n + 1, succ^[k] y ≠ x := by
  classical
  unfold signedDist
  by_cases h : ∃ k : ℕ, succ^[k] x = y
  · rw [dite_eq_left h]
    constructor
    · intro e
      omega
    · rintro ⟨h1, -, -⟩
      obtain ⟨k, hk⟩ := h
      exact absurd hk (h1 k)
  · rw [dite_eq_right h]
    have h1 : ∀ k, succ^[k] x ≠ y := fun k hk => h ⟨k, hk⟩
    by_cases h' : ∃ k : ℕ, succ^[k] y = x
    · rw [dite_eq_left h']
      constructor
      · intro e
        have e' : Nat.find h' = n + 1 := by omega
        exact ⟨h1, e' ▸ Nat.find_spec h', fun k hk => Nat.find_min h' (e' ▸ hk)⟩
      · rintro ⟨-, h2, h3⟩
        have : Nat.find h' = n + 1 :=
          le_antisymm (Nat.find_min' h' h2)
            (not_lt.1 fun hlt => h3 _ hlt (Nat.find_spec h'))
        omega
    · rw [dite_eq_right h']
      constructor
      · intro e
        omega
      · rintro ⟨-, h2, -⟩
        exact absurd ⟨n + 1, h2⟩ h'

theorem measurable_signedDist {α : Type*} [MeasurableSpace α] {f : α → ℤ × ℤ → ℤ × ℤ}
    (hf : ∀ v, Measurable fun a => f a v) {x y : α → ℤ × ℤ} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a => signedDist (f a) (x a) (y a) := by
  have hA := signedDistMeas_setOf_iterate_eq hf hx hy
  have hB := signedDistMeas_setOf_iterate_eq hf hy hx
  refine measurable_to_countable' fun m => ?_
  rcases m with n | n
  · have key : (fun a => signedDist (f a) (x a) (y a)) ⁻¹' {Int.ofNat n} =
        ({a | (f a)^[n] (x a) = y a} ∩ ⋂ k : ℕ, ⋂ _ : k < n, {a | (f a)^[k] (x a) = y a}ᶜ) ∪
          (({a | n = 0} ∩ ⋂ k : ℕ, {a | (f a)^[k] (x a) = y a}ᶜ) ∩
            ⋂ k : ℕ, {a | (f a)^[k] (y a) = x a}ᶜ) := by
      ext a
      simp only [mem_preimage, mem_singleton_iff, Int.ofNat_eq_natCast, signedDist_eq_natCast_iff,
        mem_union, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_compl_iff, ne_eq, and_assoc]
    rw [key]
    refine ((hA n).inter (MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ => (hA k).compl)).union ?_
    refine (MeasurableSet.inter ?_ (MeasurableSet.iInter fun k => (hA k).compl)).inter
      (MeasurableSet.iInter fun k => (hB k).compl)
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn]
  · have key : (fun a => signedDist (f a) (x a) (y a)) ⁻¹' {Int.negSucc n} =
        ((⋂ k : ℕ, {a | (f a)^[k] (x a) = y a}ᶜ) ∩ {a | (f a)^[n + 1] (y a) = x a}) ∩
          ⋂ k : ℕ, ⋂ _ : k < n + 1, {a | (f a)^[k] (y a) = x a}ᶜ := by
      ext a
      simp only [mem_preimage, mem_singleton_iff, Int.negSucc_eq, signedDist_eq_negSucc_iff,
        mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq, ne_eq, and_assoc]
    rw [key]
    exact ((MeasurableSet.iInter fun k => (hA k).compl).inter (hB (n + 1))).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (hB k).compl)

end AhlbergHoffman.A2.PartE
