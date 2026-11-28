/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Infra.Shape.Cylinder
public import AhlbergHoffman.R418.Basic.Geodesic
public import AhlbergHoffman.R418.Trap.Shift

/-!
# A measurable covariant version of the prescribed family: the deterministic part

Source: Part I, Section 9 ("finite uniqueness gives suffix consistency, and
translation cofinality gives covariance; use empty paths on the invariant complement").

For a supporting form `f`, a root `x` and a configuration `ω`, the unique ray from `x` that is Busemann-linear to `f`
(when there is exactly one, and the constant path at `x` otherwise) is covariant under translation of the
configuration, because the property of being the unique such ray is. Restricted to an invariant set `Ω₀` (constant
paths off it) the resulting family is covariant for every configuration. Tails of Busemann-linear rays are
Busemann-linear.
-/

@[expose] public section

open Filter Set Topology

namespace AhlbergHoffman.Ordinary.ExistsMeasurableCovariantFamilyAux

/-- A path is Busemann-linear to `ρ` in the shifted configuration iff its translate is in the original one. -/
theorem busemannLinearTo_shift_iff (ω : Config) (v : ℤ × ℤ) (g : ℕ → ℤ × ℤ) (ρ : Plane →L[ℝ] ℝ) :
    BusemannLinearTo (Shape.shift v ω) g ρ ↔ BusemannLinearTo ω (fun n => g n + v) ρ := by
  constructor
  · intro h
    exact R418.busemannLinearTo_of_envAct (x := v) (g := fun n => g n + v)
      (by simpa only [add_sub_cancel_right] using h)
  · intro h
    have e : Shape.shift (-v) (Shape.shift v ω) = ω := by
      rw [Shape.shift_shift, add_neg_cancel, Shape.shift_zero]
    refine R418.busemannLinearTo_of_envAct (x := -v) (g := g) ?_
    show BusemannLinearTo (Shape.shift (-v) (Shape.shift v ω)) _ ρ
    rw [e]
    simpa only [sub_neg_eq_add] using h

/-- Tails of Busemann-linear paths are Busemann-linear (with the same Busemann function). -/
theorem busemannLinearTo_suffix {ω : Config} {g : ℕ → ℤ × ℤ} {ρ : Plane →L[ℝ] ℝ}
    (h : BusemannLinearTo ω g ρ) (s : ℕ) : BusemannLinearTo ω (fun k => g (s + k)) ρ := by
  obtain ⟨B, hB, hlim⟩ := h
  have ht : Tendsto (fun k : ℕ => s + k) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩
  exact ⟨B, fun x y => (hB x y).comp ht, hlim⟩

/-- `g` is a ray from `x` Busemann-linear to `f`. -/
def IsFixedRay (f : Plane →L[ℝ] ℝ) (ω : Config) (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ) : Prop :=
  g ∈ rays ω x ∧ BusemannLinearTo ω g f

/-- Translating the configuration translates the fixed-slope rays. -/
theorem isFixedRay_shift_iff (f : Plane →L[ℝ] ℝ) (z : ℤ × ℤ) (ω : Config) (x : ℤ × ℤ) (g : ℕ → ℤ × ℤ) :
    IsFixedRay f (Shape.shift z ω) x g ↔ IsFixedRay f ω (x + z) (fun n => g n + z) :=
  and_congr (R418.Trap.mem_rays_envAct_iff z ω x g) (busemannLinearTo_shift_iff ω z g f)

/-- Tails of fixed-slope rays are fixed-slope rays from the visited site. -/
theorem IsFixedRay.suffix {f : Plane →L[ℝ] ℝ} {ω : Config} {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ}
    (h : IsFixedRay f ω x g) (s : ℕ) : IsFixedRay f ω (g s) (fun k => g (s + k)) :=
  ⟨R418.Trap.mem_rays_suffix h.1 s, busemannLinearTo_suffix h.2 s⟩

/-- Exactly one fixed-slope ray from `x` exists in the shifted configuration iff in the original one at `x + z`. -/
theorem existsUnique_isFixedRay_shift_iff (f : Plane →L[ℝ] ℝ) (z : ℤ × ℤ) (ω : Config) (x : ℤ × ℤ) :
    (∃! g, IsFixedRay f (Shape.shift z ω) x g) ↔ ∃! g, IsFixedRay f ω (x + z) g := by
  constructor
  · rintro ⟨g, hg, hu⟩
    refine ⟨fun n => g n + z, (isFixedRay_shift_iff f z ω x g).1 hg, fun g' hg' => ?_⟩
    have h1 : IsFixedRay f (Shape.shift z ω) x (fun n => g' n - z) := by
      refine (isFixedRay_shift_iff f z ω x _).2 ?_
      simpa only [sub_add_cancel] using hg'
    have h2 := hu _ h1
    funext n
    rw [← h2]
    simp
  · rintro ⟨g, hg, hu⟩
    refine ⟨fun n => g n - z, ?_, fun g' hg' => ?_⟩
    · refine (isFixedRay_shift_iff f z ω x _).2 ?_
      simpa only [sub_add_cancel] using hg
    · have h2 := hu _ ((isFixedRay_shift_iff f z ω x g').1 hg')
      funext n
      rw [← h2]
      simp

open Classical in
/-- The unique ray from `x` Busemann-linear to `f`, if there is exactly one; the constant path at `x` otherwise. -/
noncomputable def uniqueRay (f : Plane →L[ℝ] ℝ) (ω : Config) (x : ℤ × ℤ) : ℕ → ℤ × ℤ :=
  if h : ∃! g, IsFixedRay f ω x g then Classical.choose h.exists else fun _ => x

theorem uniqueRay_spec {f : Plane →L[ℝ] ℝ} {ω : Config} {x : ℤ × ℤ} (h : ∃! g, IsFixedRay f ω x g) :
    IsFixedRay f ω x (uniqueRay f ω x) := by
  unfold uniqueRay
  simp only [h, dite_true]
  exact Classical.choose_spec h.exists

theorem uniqueRay_eq {f : Plane →L[ℝ] ℝ} {ω : Config} {x : ℤ × ℤ} {g : ℕ → ℤ × ℤ} (hg : IsFixedRay f ω x g)
    (hu : ∀ g', IsFixedRay f ω x g' → g' = g) : uniqueRay f ω x = g := by
  have h : ∃! g, IsFixedRay f ω x g := ⟨g, hg, hu⟩
  exact hu _ (uniqueRay_spec h)

theorem uniqueRay_of_not {f : Plane →L[ℝ] ℝ} {ω : Config} {x : ℤ × ℤ} (h : ¬ ∃! g, IsFixedRay f ω x g) :
    uniqueRay f ω x = fun _ => x := by
  unfold uniqueRay
  simp only [h, dite_false]

/-- The unique fixed-slope ray is covariant, for every configuration. -/
theorem uniqueRay_shift (f : Plane →L[ℝ] ℝ) (z : ℤ × ℤ) (ω : Config) (x : ℤ × ℤ) (n : ℕ) :
    uniqueRay f (Shape.shift z ω) x n = uniqueRay f ω (x + z) n - z := by
  by_cases h : ∃! g, IsFixedRay f ω (x + z) g
  · have h' := (existsUnique_isFixedRay_shift_iff f z ω x).2 h
    have hs := (isFixedRay_shift_iff f z ω x _).1 (uniqueRay_spec h')
    have e := h.unique hs (uniqueRay_spec h)
    rw [← e]
    simp
  · have h' : ¬ ∃! g, IsFixedRay f (Shape.shift z ω) x g := fun h' =>
      h ((existsUnique_isFixedRay_shift_iff f z ω x).1 h')
    rw [uniqueRay_of_not h, uniqueRay_of_not h']
    simp

open Classical in
/-- The family: the unique fixed-slope ray on `Ω₀`, the constant path off it. -/
noncomputable def famRay (f : Plane →L[ℝ] ℝ) (Ω₀ : Set Config) (ω : Config) (x : ℤ × ℤ) : ℕ → ℤ × ℤ :=
  if ω ∈ Ω₀ then uniqueRay f ω x else fun _ => x

theorem famRay_of_mem {f : Plane →L[ℝ] ℝ} {Ω₀ : Set Config} {ω : Config} (h : ω ∈ Ω₀) (x : ℤ × ℤ) :
    famRay f Ω₀ ω x = uniqueRay f ω x := by
  simp [famRay, h]

theorem famRay_of_not_mem {f : Plane →L[ℝ] ℝ} {Ω₀ : Set Config} {ω : Config} (h : ω ∉ Ω₀) (x : ℤ × ℤ) :
    famRay f Ω₀ ω x = fun _ => x := by
  simp [famRay, h]

/-- On a shift-invariant set the family is covariant for every configuration. -/
theorem famRay_shift {f : Plane →L[ℝ] ℝ} {Ω₀ : Set Config} (hinv : ∀ z ω, Shape.shift z ω ∈ Ω₀ ↔ ω ∈ Ω₀)
    (z : ℤ × ℤ) (ω : Config) (x : ℤ × ℤ) (n : ℕ) :
    famRay f Ω₀ (Shape.shift z ω) x n = famRay f Ω₀ ω (x + z) n - z := by
  by_cases h : ω ∈ Ω₀
  · rw [famRay_of_mem ((hinv z ω).2 h), famRay_of_mem h, uniqueRay_shift]
  · have h' : Shape.shift z ω ∉ Ω₀ := fun h' => h ((hinv z ω).1 h')
    rw [famRay_of_not_mem h, famRay_of_not_mem h']
    simp

/-- On a configuration where the fixed-slope ray at every root is unique, the family is any family of fixed-slope
rays. -/
theorem famRay_eq_of_mem {f : Plane →L[ℝ] ℝ} {Ω₀ : Set Config} {ω : Config} (hω : ω ∈ Ω₀)
    {G : ℤ × ℤ → ℕ → ℤ × ℤ} (h1 : ∀ x, IsFixedRay f ω x (G x))
    (h2 : ∀ x, ∀ g, IsFixedRay f ω x g → g = G x) (x : ℤ × ℤ) : famRay f Ω₀ ω x = G x := by
  rw [famRay_of_mem hω]
  exact uniqueRay_eq (h1 x) (h2 x)

end AhlbergHoffman.Ordinary.ExistsMeasurableCovariantFamilyAux
