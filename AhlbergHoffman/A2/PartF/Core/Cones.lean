/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Core.Slopes

/-!
# The cone height `H_J` and its notation

Definitions for the cone-height lemma of the proof of the absence of bigeodesics. Every definition is the mathematical object on
its natural domain; no definition assumes what that lemma proves (that `H_J(z; ω) ∈ [0, ∞)`, that rays lie in the
cones, the translation covariance of `H_J` and the cone-separation claims are proved separately).

* `cubeK R`, `boxK R x` — `K_R = [-R, R]² ∩ ℤ²` and `K_R(x) = x + K_R` (`R ≥ 0`);
* `bDefect ω b x y` — the `b`-defect `d_b(x, y) = T_ω(x, y) - b(x, y)` of a cocycle `b`;
* `Qplus z H`, `Qminus z H` — the cones `Q^±(z, H) = {w ∈ ℤ² : ±(w₂ - z₂) ≥ s_J |w₁ - z₁| - H}`;
* `coneHeight C J ω z` — `H_J(z; ω)`, the maximum of two suprema over the vertices of the four
  canonical rays `G_{ρ_ℓ}(z)`, `G_{ρ_r}(z)`, `G_{-ρ_ℓ}(z)`, `G_{-ρ_r}(z)`, with values in `[-∞, ∞]`;
* `ell H₀` — the lattice spacing `ℓ(H₀) = ⌈(2 H₀ + 10) / s_J⌉ + 2`;
* `IsFirstVertexAbove g x c z` — `z` is the first vertex of the ray `g` with `z₂ - x₂ ≥ c` (the vertices
  `z^±(x, y)`, with `c = ½ s_J (y₁ - x₁) - H₀`).
-/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux

/-! ### Notation of lines 64–66 -/

/-- `K_R = [-R, R]² ∩ ℤ²` (`R ≥ 0`): the lattice points whose two coordinates lie in `[-R, R]`. -/
def cubeK (R : ℝ) : Set Vertex :=
  {z | -R ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ R ∧ -R ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ R}

/-- `K_R(x) = x + K_R`: the lattice points `z` with `z - x ∈ K_R`. -/
def boxK (R : ℝ) (x : Vertex) : Set Vertex :=
  {z | z - x ∈ cubeK R}

/-- The `b`-defect `d_b(x, y) = T_ω(x, y) - b(x, y)` of an additive cocycle `b` between `x` and `y`
(its nonnegativity for a cocycle dominated by `T_ω` is a property, not part of the definition). -/
noncomputable def bDefect (ω : Config) (b : Vertex → Vertex → ℝ) (x y : Vertex) : ℝ :=
  (passageTime ω x y : ℝ) - b x y

/-! ### The cones `Q^±(z, H)` and the height `H_J(z; ω)` of the chart lemma -/

/-- The upward cone `Q^+(z, H) = {w ∈ ℤ² : w₂ - z₂ ≥ s_J |w₁ - z₁| - H}`, `H ∈ ℝ`. -/
def Qplus (z : Vertex) (H : ℝ) : Set Vertex :=
  {w | sJ * |(w.1 : ℝ) - z.1| - H ≤ (w.2 : ℝ) - z.2}

/-- The downward cone `Q^-(z, H) = {w ∈ ℤ² : -(w₂ - z₂) ≥ s_J |w₁ - z₁| - H}`, `H ∈ ℝ`. -/
def Qminus (z : Vertex) (H : ℝ) : Set Vertex :=
  {w | sJ * |(w.1 : ℝ) - z.1| - H ≤ -((w.2 : ℝ) - z.2)}

/-- **The cone height** `H_J(z; ω)`:
`max( sup_{w ∈ G_{ρ_ℓ}(z) ∪ G_{ρ_r}(z)} (s_J |w₁ - z₁| - (w₂ - z₂)),
      sup_{w ∈ G_{-ρ_ℓ}(z) ∪ G_{-ρ_r}(z)} (s_J |w₁ - z₁| + (w₂ - z₂)) )`,
the suprema over the vertices `w` of the canonical rays `C.G ρ ω z` from `z`, in
`[-∞, ∞]`. That `H_J(z; ω)` is finite and `≥ 0`, Borel, and equals `H_J(0; θ_z ω)` is part of the cone-height lemma. -/
noncomputable def coneHeight (C : Canon) (J : Chart) (ω : Config) (z : Vertex) : EReal :=
  max (⨆ w ∈ range (C.G J.ρl ω z) ∪ range (C.G J.ρr ω z),
        ((sJ * |(w.1 : ℝ) - z.1| - ((w.2 : ℝ) - z.2) : ℝ) : EReal))
    (⨆ w ∈ range (C.G (-J.ρl) ω z) ∪ range (C.G (-J.ρr) ω z),
        ((sJ * |(w.1 : ℝ) - z.1| + ((w.2 : ℝ) - z.2) : ℝ) : EReal))

/-- The lattice spacing `ℓ(H₀) = ⌈(2 H₀ + 10) / s_J⌉ + 2` (a natural number), for the real
parameter `H₀ ≥ 1` (it is also applied to `H₀ ∈ ℕ`;
`ell (H₀ : ℕ)` is then `ell` of the cast). -/
noncomputable def ell (H₀ : ℝ) : ℕ :=
  ⌈(2 * H₀ + 10) / sJ⌉₊ + 2

/-- `z` is the first vertex of the ray `g` with `z₂ - x₂ ≥ c`: `z = g k` has height at least `c`
above `x` and every earlier vertex `g j`, `j < k`, has height below `c`. The vertices `z^+(x, y)` of `G_{ρ+}(x)` and
`z^-(x, y)` of `G_{ρ-}(y)` are the `z` with `IsFirstVertexAbove _ _ (½ s_J (y₁ - x₁) - H₀) z`; the
existence of such a first vertex is a property of the rays, not part of the definition. -/
def IsFirstVertexAbove (g : Ray) (x : Vertex) (c : ℝ) (z : Vertex) : Prop :=
  ∃ k : ℕ, g k = z ∧ c ≤ (z.2 : ℝ) - x.2 ∧ ∀ j < k, (g j).2 - x.2 < c

/-! ### Basic API -/

theorem mem_cubeK {R : ℝ} {z : Vertex} :
    z ∈ cubeK R ↔ -R ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ R ∧ -R ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ R :=
  Iff.rfl

theorem mem_boxK {R : ℝ} {x z : Vertex} : z ∈ boxK R x ↔ z - x ∈ cubeK R :=
  Iff.rfl

theorem mem_Qplus {z w : Vertex} {H : ℝ} :
    w ∈ Qplus z H ↔ sJ * |(w.1 : ℝ) - z.1| - H ≤ (w.2 : ℝ) - z.2 :=
  Iff.rfl

theorem mem_Qminus {z w : Vertex} {H : ℝ} :
    w ∈ Qminus z H ↔ sJ * |(w.1 : ℝ) - z.1| - H ≤ -((w.2 : ℝ) - z.2) :=
  Iff.rfl

theorem Qplus_mono (z : Vertex) {H H' : ℝ} (h : H ≤ H') : Qplus z H ⊆ Qplus z H' := by
  intro w hw
  rw [mem_Qplus] at hw ⊢
  linarith

theorem Qminus_mono (z : Vertex) {H H' : ℝ} (h : H ≤ H') : Qminus z H ⊆ Qminus z H' := by
  intro w hw
  rw [mem_Qminus] at hw ⊢
  linarith

end AhlbergHoffman.A2.PartF
