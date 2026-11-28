/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartE.Core.Param
public import AhlbergHoffman.A2.PartD.Core.Paths
public import Mathlib.Data.EReal.Basic
public import AhlbergHoffman.Infra.Shape.Radial
public import AhlbergHoffman.R418.Basic.Geodesic

/-!
# Divergent canonical excess

Definitions for the lemma on the divergence of the excess over the canonical rays.

* `rayBusemann ω ρ x z h` — the Busemann function `B_ρ^ω(x, z) = lim_k [T(x, ρ_k) - T(z, ρ_k)]` of a geodesic ray
  `ρ` from `x` (`h : ρ ∈ rays ω x`, its domain); for such a ray the sequence is nondecreasing and bounded by
  `T(x, z)`, so the limit is its supremum (lemma `tendsto_rayBusemann`);
* `excessPsi ω x P₁ z` — `Ψ_{x,P₁}(z; ω) = sup_{ρ ∈ Cyl_x(P₁; ω)} (T(x, z) - B_ρ(x, z))`, a supremum in
  `[-∞, ∞]` (it is evaluated on `E_{x,P₁}`, where the cylinder is nonempty);
* `excessPhi Ga ω x P₁` — `Φ_{x,P₁}(ω) = sup_{z ∈ V(G_a(x; ω))} Ψ_{x,P₁}(z; ω)`;
* `excessEvent Ωs Gm Ga Gb x P₁` — `E_{x,P₁}`: `ω ∈ Ω_*` (`Ωs`), the prefixes of length `|P₁|` of
  `G_{-a}(x)` (`Gm`), `G_a(x)`, `G_b(x)` and `P₁` pairwise distinct, and `∅ ≠ Cyl_x(P₁; ω) ⊆ 𝒪_J(x)`;
* `CanonicalDiverge Ga Gb D ω` — the two limits expressing divergence of the canonical rays at `ω`, for
  every root `x`, every ray `h ∈ 𝒪_J(x)` and every `u ∈ K(ω) ∩ (0, 𝔏(ω))`, with `B_a = b_0`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartE

open PartB.CornerFlux PartD

/-- The Busemann function `B_ρ^ω(x, z) = lim_k [T(x, ρ_k) - T(z, ρ_k)]` of a geodesic ray `ρ` from `x`:
along such a ray the sequence is nondecreasing and bounded above by `T(x, z)`, and its limit is its supremum. -/
noncomputable def rayBusemann (ω : Config) (ρ : Ray) (x z : Vertex) (_ : ρ ∈ rays ω x) : ℝ :=
  ⨆ k : ℕ, ((passageTime ω x (ρ k) : ℝ) - passageTime ω z (ρ k))

/-- `Ψ_{x,P₁}(z; ω) = sup_{ρ ∈ Cyl_x(P₁; ω)} (T_ω(x, z) - B_ρ^ω(x, z))`, in `[-∞, ∞]`. -/
noncomputable def excessPsi (ω : Config) (x : Vertex) (P₁ : List Vertex) (z : Vertex) : EReal :=
  ⨆ (ρ : Ray) (h : ρ ∈ cyl ω x P₁),
    (((passageTime ω x z : ℝ) - rayBusemann ω ρ x z h.1 : ℝ) : EReal)

/-- `Φ_{x,P₁}(ω) = sup_{z ∈ V(G_a(x; ω))} Ψ_{x,P₁}(z; ω)`, in `[-∞, ∞]`. -/
noncomputable def excessPhi (Ga : Config → Vertex → Ray) (ω : Config) (x : Vertex) (P₁ : List Vertex) :
    EReal :=
  ⨆ m : ℕ, excessPsi ω x P₁ (Ga ω x m)

/-- The event `E_{x,P₁} ⊆ Ω_*`: `G_{-a}(x)[0, m₀]`, `G_a(x)[0, m₀]`, `G_b(x)[0, m₀]` and `P₁`
(`m₀ = |P₁|`) are pairwise distinct and `∅ ≠ Cyl_x(P₁; ω) ⊆ 𝒪_J(x)`. Paths from `x` are written by their
vertices after the root (`PartD.cyl`, `PartD.pathPrefix`). -/
def excessEvent (Ωs : Set Config) (Gm Ga Gb : Config → Vertex → Ray) (x : Vertex) (P₁ : List Vertex) :
    Set Config :=
  {ω | ω ∈ Ωs ∧
    [pathPrefix (Gm ω x) P₁.length, pathPrefix (Ga ω x) P₁.length,
      pathPrefix (Gb ω x) P₁.length, P₁].Pairwise (· ≠ ·) ∧
    (cyl ω x P₁).Nonempty ∧ cyl ω x P₁ ⊆ gapRays Ga Gb ω x}

/-- The divergence of the canonical excess at `ω` (the divergence lemma): for every root `x`, every ray
`h ∈ 𝒪_J(x)` and every `u ∈ K(ω) ∩ (0, 𝔏(ω))`, `B_a(x, z) - B_h(x, z) → +∞` and `B_a(x, z) - b_u(x, z) → +∞`
as `|z| → ∞` with `z ∈ V(G_a(x; ω))`; here `B_a = b_0` (parametrization lemma). -/
def CanonicalDiverge (Ga Gb : Config → Vertex → Ray) (D : VarData) (ω : Config) : Prop :=
  ∀ x : Vertex,
    (∀ (h : Ray) (hh : h ∈ gapRays Ga Gb ω x),
      Tendsto (fun z => D.b ω 0 x z - rayBusemann ω h x z hh.1)
        (cofinite ⊓ 𝓟 (range (Ga ω x))) atTop) ∧
    ∀ u ∈ D.nodes ω ∩ Ioo 0 (D.L ω),
      Tendsto (fun z => D.b ω 0 x z - D.b ω u x z) (cofinite ⊓ 𝓟 (range (Ga ω x))) atTop

/-! ### Basic API -/

section API

variable {ω : Config} {ρ : Ray} {x z : Vertex}

theorem passage_sub_le (ω : Config) (x z y : Vertex) :
    (passageTime ω x y : ℝ) - passageTime ω z y ≤ passageTime ω x z := by
  have h := Shape.passageTime_triangle ω x z y
  have : ((passageTime ω x y : NNReal) : ℝ) ≤ (passageTime ω x z : ℝ) + passageTime ω z y := by
    exact_mod_cast h
  linarith

theorem bddAbove_busemann_seq (ω : Config) (ρ : Ray) (x z : Vertex) :
    BddAbove (range fun k : ℕ => ((passageTime ω x (ρ k) : ℝ) - passageTime ω z (ρ k))) :=
  ⟨passageTime ω x z, by rintro _ ⟨k, rfl⟩; exact passage_sub_le ω x z (ρ k)⟩

theorem rayBusemann_le (h : ρ ∈ rays ω x) : rayBusemann ω ρ x z h ≤ passageTime ω x z :=
  ciSup_le fun k => passage_sub_le ω x z (ρ k)

theorem le_rayBusemann (h : ρ ∈ rays ω x) (k : ℕ) :
    (passageTime ω x (ρ k) : ℝ) - passageTime ω z (ρ k) ≤ rayBusemann ω ρ x z h :=
  le_ciSup (bddAbove_busemann_seq ω ρ x z) k

/-- Along a geodesic ray `ρ` from `x`, `k ↦ T(x, ρ_k) - T(z, ρ_k)` is nondecreasing. -/
theorem monotone_busemann_seq (h : ρ ∈ rays ω x) :
    Monotone fun k : ℕ => (passageTime ω x (ρ k) : ℝ) - passageTime ω z (ρ k) := by
  refine monotone_nat_of_le_succ fun k => ?_
  have hadd := R418.passageTime_ray_add h (Nat.zero_le k) (Nat.le_succ k)
  rw [h.1] at hadd
  have htri := R418.passageTime_tri ω z (ρ k) (ρ (k + 1))
  linarith

/-- `rayBusemann` is a limit: for a geodesic ray `ρ` from `x`,
`T(x, ρ_k) - T(z, ρ_k) → B_ρ(x, z)`. -/
theorem tendsto_rayBusemann (h : ρ ∈ rays ω x) :
    Tendsto (fun k : ℕ => (passageTime ω x (ρ k) : ℝ) - passageTime ω z (ρ k)) atTop
      (𝓝 (rayBusemann ω ρ x z h)) :=
  tendsto_atTop_ciSup (monotone_busemann_seq h) (bddAbove_busemann_seq ω ρ x z)

theorem mem_excessEvent {Ωs : Set Config} {Gm Ga Gb : Config → Vertex → Ray} {P₁ : List Vertex} :
    ω ∈ excessEvent Ωs Gm Ga Gb x P₁ ↔ ω ∈ Ωs ∧
      [pathPrefix (Gm ω x) P₁.length, pathPrefix (Ga ω x) P₁.length,
        pathPrefix (Gb ω x) P₁.length, P₁].Pairwise (· ≠ ·) ∧
      (cyl ω x P₁).Nonempty ∧ cyl ω x P₁ ⊆ gapRays Ga Gb ω x :=
  Iff.rfl

end API

end AhlbergHoffman.A2.PartE
