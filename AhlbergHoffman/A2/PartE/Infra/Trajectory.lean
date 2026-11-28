/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Function.Iterate

/-!
# Trajectories of an arrow field with the trapping property

Generic combinatorics behind the contour bigeodesic lemma.  The rays `g_n^σ` are
trajectories of one successor map `succ : V → V` from starting points `x : ℤ → V`.  The trapping property
(from the interior-graph proposition) says that for `m₁ < n < m₂` the first common vertex of the
trajectories from `x m₁` and `x m₂` lies on the trajectory from `x n`.

* `mem_trajSet_of_le_of_le`: a common vertex of the trajectories from `x m₁` and `x m₂` lies on the
  trajectory from `x n` for `m₁ ≤ n ≤ m₂`.
* `mem_trajSet_of_frequently`: a vertex hit by the trajectory from `x (-N)` for infinitely many `N` is hit
  for all `N` from the first hit on.
* `succ_mem_liminfTrajSet`: the liminf set is successor-closed.
* `existsUnique_pred_mem_liminfTrajSet`: every point of the liminf set has a unique predecessor in it
  (finite fibres, simple trajectories, and the starting points eventually avoid any given vertex).
* `exists_biInfinite_liminfTrajSet`: a nonempty liminf set is the vertex set of one bi-infinite trajectory.
-/

@[expose] public section

open Filter Set

namespace AhlbergHoffman.A2.PartE

variable {V : Type*}

/-- The vertex set of the trajectory of `succ` from `v`. -/
def trajSet (succ : V → V) (v : V) : Set V := Set.range fun k : ℕ => succ^[k] v

/-- The liminf of the trajectory vertex sets from `x (-N)` as `N → ∞`. -/
def liminfTrajSet (succ : V → V) (x : ℤ → V) : Set V :=
  {v | ∀ᶠ N : ℕ in atTop, v ∈ trajSet succ (x (-(N : ℤ)))}

/-- The trapping property: for `m₁ < n < m₂`, the first vertex of the trajectory from `x m₁` lying on the
trajectory from `x m₂` lies on the trajectory from `x n`. -/
def IsTrapping (succ : V → V) (x : ℤ → V) : Prop :=
  ∀ m₁ n m₂ : ℤ, m₁ < n → n < m₂ → ∀ i : ℕ, succ^[i] (x m₁) ∈ trajSet succ (x m₂) →
    (∀ i' < i, succ^[i'] (x m₁) ∉ trajSet succ (x m₂)) → succ^[i] (x m₁) ∈ trajSet succ (x n)

theorem mem_liminfTrajSet_iff {succ : V → V} {x : ℤ → V} {v : V} :
    v ∈ liminfTrajSet succ x ↔ ∀ᶠ N : ℕ in atTop, v ∈ trajSet succ (x (-(N : ℤ))) := Iff.rfl

theorem mem_trajSet_of_le_of_le {succ : V → V} {x : ℤ → V} (htrap : IsTrapping succ x)
    {m₁ n m₂ : ℤ} (h₁ : m₁ ≤ n) (h₂ : n ≤ m₂) {v : V} (hv₁ : v ∈ trajSet succ (x m₁))
    (hv₂ : v ∈ trajSet succ (x m₂)) : v ∈ trajSet succ (x n) := by
  classical
  rcases h₁.eq_or_lt with rfl | h₁'
  · exact hv₁
  rcases h₂.eq_or_lt with rfl | h₂'
  · exact hv₂
  obtain ⟨a, rfl⟩ := hv₁
  have hex : ∃ i : ℕ, succ^[i] (x m₁) ∈ trajSet succ (x m₂) := ⟨a, hv₂⟩
  have hle : Nat.find hex ≤ a := Nat.find_min' hex hv₂
  obtain ⟨c, hc⟩ := htrap m₁ n m₂ h₁' h₂' (Nat.find hex) (Nat.find_spec hex)
    (fun i' hi' => Nat.find_min hex hi')
  replace hc : succ^[c] (x n) = succ^[Nat.find hex] (x m₁) := hc
  refine ⟨a - Nat.find hex + c, ?_⟩
  show succ^[a - Nat.find hex + c] (x n) = succ^[a] (x m₁)
  rw [Function.iterate_add_apply, hc, ← Function.iterate_add_apply, Nat.sub_add_cancel hle]

theorem mem_trajSet_of_frequently {succ : V → V} {x : ℤ → V} (htrap : IsTrapping succ x)
    {v : V} {N₁ : ℕ} (hN₁ : v ∈ trajSet succ (x (-(N₁ : ℤ))))
    (hfreq : ∃ᶠ N : ℕ in atTop, v ∈ trajSet succ (x (-(N : ℤ)))) :
    ∀ N : ℕ, N₁ ≤ N → v ∈ trajSet succ (x (-(N : ℤ))) := by
  intro N hN
  obtain ⟨N₂, hN₂, hmem⟩ := (Filter.frequently_atTop.1 hfreq) N
  exact mem_trajSet_of_le_of_le htrap (m₁ := -(N₂ : ℤ)) (n := -(N : ℤ)) (m₂ := -(N₁ : ℤ))
    (by omega) (by omega) hmem hN₁

theorem succ_mem_liminfTrajSet {succ : V → V} {x : ℤ → V} {v : V}
    (hv : v ∈ liminfTrajSet succ x) : succ v ∈ liminfTrajSet succ x := by
  filter_upwards [mem_liminfTrajSet_iff.1 hv] with N hN
  obtain ⟨k, rfl⟩ := hN
  exact ⟨k + 1, Function.iterate_succ_apply' succ k _⟩

/-- Every point of the liminf set has a predecessor in it (no injectivity needed). -/
theorem exists_pred_mem_liminfTrajSet {succ : V → V} {x : ℤ → V} (htrap : IsTrapping succ x)
    (hfin : ∀ v, {u | succ u = v}.Finite) (hesc : ∀ v, ∀ᶠ N : ℕ in atTop, x (-(N : ℤ)) ≠ v)
    {v : V} (hv : v ∈ liminfTrajSet succ x) :
    ∃ u, u ∈ liminfTrajSet succ x ∧ succ u = v := by
  have hcover : ∀ᶠ N : ℕ in atTop, ∃ u, succ u = v ∧ u ∈ trajSet succ (x (-(N : ℤ))) := by
    filter_upwards [mem_liminfTrajSet_iff.1 hv, hesc v] with N hN hne
    obtain ⟨k, hk⟩ := hN
    cases k with
    | zero => exact absurd hk hne
    | succ k =>
      exact ⟨succ^[k] (x (-(N : ℤ))), (Function.iterate_succ_apply' succ k _).symm.trans hk,
        ⟨k, rfl⟩⟩
  have hex : ∃ u, succ u = v ∧ ∃ᶠ N : ℕ in atTop, u ∈ trajSet succ (x (-(N : ℤ))) := by
    by_contra hcon
    have hall : ∀ u ∈ {u | succ u = v}, ∀ᶠ N : ℕ in atTop, u ∉ trajSet succ (x (-(N : ℤ))) := by
      intro u hu
      by_contra h
      exact hcon ⟨u, hu, h⟩
    have hall' := (Filter.eventually_all_finite (hfin v)).2 hall
    obtain ⟨N, hN1, hN2⟩ := (hcover.and hall').exists
    obtain ⟨u, hu1, hu2⟩ := hN1
    exact hN2 u hu1 hu2
  obtain ⟨u, hu, hfreq⟩ := hex
  refine ⟨u, ?_, hu⟩
  obtain ⟨N₁, hN₁⟩ := hfreq.exists
  exact mem_liminfTrajSet_iff.2 (eventually_atTop.2 ⟨N₁, mem_trajSet_of_frequently htrap hN₁ hfreq⟩)

/-- Two points of the liminf set with the same successor coincide. -/
theorem eq_of_succ_eq_of_mem_liminfTrajSet {succ : V → V} {x : ℤ → V}
    (hinj : ∀ n, Function.Injective fun k : ℕ => succ^[k] (x n))
    {u u' : V} (hu : u ∈ liminfTrajSet succ x) (hu' : u' ∈ liminfTrajSet succ x)
    (h : succ u = succ u') : u = u' := by
  obtain ⟨N, hN, hN'⟩ := ((mem_liminfTrajSet_iff.1 hu).and (mem_liminfTrajSet_iff.1 hu')).exists
  obtain ⟨a, rfl⟩ := hN
  obtain ⟨b, rfl⟩ := hN'
  have h1 : succ^[a + 1] (x (-(N : ℤ))) = succ^[b + 1] (x (-(N : ℤ))) := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h
  have h2 : a + 1 = b + 1 := hinj (-(N : ℤ)) h1
  have hab : a = b := by omega
  rw [hab]

/-- A point of the liminf set is not periodic. -/
theorem iterate_eq_self_of_mem_liminfTrajSet {succ : V → V} {x : ℤ → V}
    (hinj : ∀ n, Function.Injective fun k : ℕ => succ^[k] (x n))
    {w : V} (hw : w ∈ liminfTrajSet succ x) {m : ℕ} (h : succ^[m] w = w) : m = 0 := by
  obtain ⟨N, hN⟩ := (mem_liminfTrajSet_iff.1 hw).exists
  obtain ⟨a, rfl⟩ := hN
  have h1 : succ^[m + a] (x (-(N : ℤ))) = succ^[a] (x (-(N : ℤ))) := by
    rw [Function.iterate_add_apply]
    exact h
  have h2 : m + a = a := hinj (-(N : ℤ)) h1
  omega

theorem existsUnique_pred_mem_liminfTrajSet {succ : V → V} {x : ℤ → V}
    (hinj : ∀ n, Function.Injective fun k : ℕ => succ^[k] (x n)) (htrap : IsTrapping succ x)
    (hfin : ∀ v, {u | succ u = v}.Finite) (hesc : ∀ v, ∀ᶠ N : ℕ in atTop, x (-(N : ℤ)) ≠ v)
    {v : V} (hv : v ∈ liminfTrajSet succ x) :
    ∃! u, u ∈ liminfTrajSet succ x ∧ succ u = v := by
  obtain ⟨u, hu, hsu⟩ := exists_pred_mem_liminfTrajSet htrap hfin hesc hv
  exact ⟨u, ⟨hu, hsu⟩, fun u' hu' =>
    eq_of_succ_eq_of_mem_liminfTrajSet hinj hu'.1 hu (hu'.2.trans hsu.symm)⟩

theorem exists_biInfinite_liminfTrajSet {succ : V → V} {x : ℤ → V}
    (hinj : ∀ n, Function.Injective fun k : ℕ => succ^[k] (x n)) (htrap : IsTrapping succ x)
    (hfin : ∀ v, {u | succ u = v}.Finite) (hesc : ∀ v, ∀ᶠ N : ℕ in atTop, x (-(N : ℤ)) ≠ v)
    (hne : (liminfTrajSet succ x).Nonempty) :
    ∃ ℓ : ℤ → V, Function.Injective ℓ ∧ Set.range ℓ = liminfTrajSet succ x ∧
      ∀ k, succ (ℓ k) = ℓ (k + 1) := by
  classical
  obtain ⟨p₀⟩ := hne.to_subtype
  let s : liminfTrajSet succ x → liminfTrajSet succ x := fun u =>
    ⟨succ u, succ_mem_liminfTrajSet u.2⟩
  have hs_inj : Function.Injective s := by
    intro u u' h
    exact Subtype.ext (eq_of_succ_eq_of_mem_liminfTrajSet hinj u.2 u'.2 (congrArg Subtype.val h))
  have hs_surj : Function.Surjective s := by
    intro v
    obtain ⟨u, hu, hsu⟩ := exists_pred_mem_liminfTrajSet htrap hfin hesc v.2
    exact ⟨⟨u, hu⟩, Subtype.ext hsu⟩
  let e : Equiv.Perm (liminfTrajSet succ x) := Equiv.ofBijective s ⟨hs_inj, hs_surj⟩
  have he : ∀ u, ((e u : liminfTrajSet succ x) : V) = succ u := fun u => rfl
  have he_iter : ∀ (j : ℕ) (u : liminfTrajSet succ x),
      (((e ^ j) u : liminfTrajSet succ x) : V) = succ^[j] (u : V) := by
    intro j
    induction j with
    | zero => intro u; rfl
    | succ j ih =>
      intro u
      rw [pow_succ', Equiv.Perm.mul_apply, he, ih, Function.iterate_succ_apply']
  refine ⟨fun k => (((e ^ k) p₀ : liminfTrajSet succ x) : V), ?_, ?_, ?_⟩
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
    have hcyc : succ^[n] (((e ^ k) p₀ : liminfTrajSet succ x) : V) =
        (((e ^ k) p₀ : liminfTrajSet succ x) : V) := by
      rw [← he_iter, ← zpow_natCast]
      exact congrArg Subtype.val hq
    have := iterate_eq_self_of_mem_liminfTrajSet hinj ((e ^ k) p₀).2 hcyc
    omega
  · apply Set.Subset.antisymm
    · rintro _ ⟨k, rfl⟩
      exact ((e ^ k) p₀).2
    · intro v hv
      obtain ⟨N, hN, hN'⟩ := ((mem_liminfTrajSet_iff.1 hv).and
        (mem_liminfTrajSet_iff.1 p₀.2)).exists
      obtain ⟨a, ha⟩ := hN
      obtain ⟨b, hb⟩ := hN'
      replace ha : succ^[a] (x (-(N : ℤ))) = v := ha
      replace hb : succ^[b] (x (-(N : ℤ))) = (p₀ : V) := hb
      rcases le_total b a with hba | hab
      · refine ⟨((a - b : ℕ) : ℤ), ?_⟩
        show (((e ^ ((a - b : ℕ) : ℤ)) p₀ : liminfTrajSet succ x) : V) = v
        rw [zpow_natCast, he_iter, ← hb, ← Function.iterate_add_apply, Nat.sub_add_cancel hba, ha]
      · refine ⟨-((b - a : ℕ) : ℤ), ?_⟩
        have hvp : (e ^ (b - a)) ⟨v, hv⟩ = p₀ := by
          apply Subtype.ext
          rw [he_iter]
          show succ^[b - a] v = _
          rw [← ha, ← Function.iterate_add_apply, Nat.sub_add_cancel hab, hb]
        show (((e ^ (-((b - a : ℕ) : ℤ))) p₀ : liminfTrajSet succ x) : V) = v
        rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq.2 hvp.symm]
  · intro k
    have hk : e ^ (k + 1) = e * e ^ k := by
      rw [add_comm, zpow_add, zpow_one]
    show succ (((e ^ k) p₀ : liminfTrajSet succ x) : V) = (((e ^ (k + 1)) p₀ : liminfTrajSet succ x) : V)
    rw [hk, Equiv.Perm.mul_apply]
    rfl

end AhlbergHoffman.A2.PartE
