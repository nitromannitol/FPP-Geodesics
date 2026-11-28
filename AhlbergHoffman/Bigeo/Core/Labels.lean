/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Core.Cone

/-!
# Exceptional labels, forks, edge–label multiplicities, Busemann gaps

* `exceptionalIn S ω`: the labels `ρ ∈ S` such that (i) two distinct rays of label `ρ` start at
  the same vertex, or (ii) two rays of label `ρ` have distinct Busemann functions. `exceptional J ω = E_J(ω)`
  (`S = J`) and `exceptionalNeg J ω = E_{-J}(ω)` (`S = -J`). They are defined for `ω ∈ Ω₀`;
  the formula is used here for every configuration, and the statements about them are almost sure.
* `IsUpperFork J ω x`, `IsLowerFork J ω x`: two oriented bigeodesics with a common label in `J`
  that agree on their backward arms and split at `x` forward (upper fork), or agree on their forward arms and
  split at `x` backward, with a common lower label in `-J` (lower fork: the orientation reversed).
* `Traverses g e`, `edgeLabels J ω e`, `edgeMult S J b₀ H ω e`: the multiplicity `N_e(H)` for the
  data `S` (`Core/Omega`): `0` if `ω ∉ Ω₀ ∩ R̃_e(H)` (`R̃_e(H) = R̃_x(H) ∩ R̃_{x+v}(H)`, the canonical-tree events
  `S.tildeR`) or `t_e < b₀`, and otherwise the number of distinct labels `ρ ∈ J` of oriented bigeodesics
  traversing the edge `e`. Values in `ℕ∞` (`N_e(H) = ∞` is allowed).
* `GainBound ω α β y k b` (`b ≤ B_α(y, k) + B_{-β}(y, k)`), where
  `B_α`, `B_{-β}` are the Busemann functions of the base comparator rays from `y` of labels `α` and `-β`
  (`G_α(y)` and `G_{-β}(y)` on `Ω₀`); stated for every such ray.
-/

@[expose] public section

open Set

namespace AhlbergHoffman.Bigeo

variable {μ : PlaneNorm} {D₀ : Set (Plane →L[ℝ] ℝ)}

/-- **Exceptional labels** in a label set `S` (line 1302): `ρ ∈ S` such that (i) two distinct rays of
label `ρ` start at the same vertex, or (ii) two rays of label `ρ` have distinct Busemann functions. -/
def exceptionalIn (S : Set (Plane →L[ℝ] ℝ)) (ω : Config) : Set (Plane →L[ℝ] ℝ) :=
  {ρ | ρ ∈ S ∧
    ((∃ x : ℤ × ℤ, ∃ g ∈ rays ω x, ∃ h ∈ rays ω x, g ≠ h ∧
        BusemannLinearTo ω g ρ ∧ BusemannLinearTo ω h ρ) ∨
      ∃ x y : ℤ × ℤ, ∃ g ∈ rays ω x, ∃ h ∈ rays ω y,
        BusemannLinearTo ω g ρ ∧ BusemannLinearTo ω h ρ ∧
          ∃ Bg Bh : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g Bg ∧ IsBusemann ω h Bh ∧ Bg ≠ Bh)}

/-- `E_J(ω)`: the exceptional labels of the chart's arc `J` (line 1302). -/
def exceptional (J : Chart μ D₀) (ω : Config) : Set (Plane →L[ℝ] ℝ) :=
  exceptionalIn J.arc ω

/-- `E_{-J}(ω)`: the exceptional labels of the opposite arc `-J` (line 1302). -/
def exceptionalNeg (J : Chart μ D₀) (ω : Config) : Set (Plane →L[ℝ] ℝ) :=
  exceptionalIn J.negArc ω

/-- An **upper fork** at `x` in the chart (line 1418): two oriented (self-avoiding) bigeodesics `p, q` with
a common upper label `ρ_{p⁺} = ρ_{q⁺} ∈ J`, `p_n = q_n` for all `n ≤ 0`, `p₀ = q₀ = x`, and `p₁ ≠ q₁`. -/
def IsUpperFork (J : Chart μ D₀) (ω : Config) (x : ℤ × ℤ) : Prop :=
  ∃ p q : ℤ → ℤ × ℤ, Function.Injective p ∧ IsBigeodesic ω p ∧ Function.Injective q ∧
    IsBigeodesic ω q ∧
    (∃ ρ ∈ J.arc, BusemannLinearTo ω (upperArm p) ρ ∧ BusemannLinearTo ω (upperArm q) ρ) ∧
    (∀ n : ℤ, n ≤ 0 → p n = q n) ∧ p 0 = x ∧ p 1 ≠ q 1

/-- A **lower fork** at `x` in the chart (line 1418, "a lower fork reverses orientation"): two oriented
bigeodesics `p, q` with a common lower label `ρ_{p⁻} = ρ_{q⁻} ∈ -J`, `p_n = q_n` for all `n ≥ 0`,
`p₀ = q₀ = x`, and `p_{-1} ≠ q_{-1}`. -/
def IsLowerFork (J : Chart μ D₀) (ω : Config) (x : ℤ × ℤ) : Prop :=
  ∃ p q : ℤ → ℤ × ℤ, Function.Injective p ∧ IsBigeodesic ω p ∧ Function.Injective q ∧
    IsBigeodesic ω q ∧
    (∃ ρ ∈ J.arc, BusemannLinearTo ω (lowerArm p) (-ρ) ∧ BusemannLinearTo ω (lowerArm q) (-ρ)) ∧
    (∀ n : ℤ, 0 ≤ n → p n = q n) ∧ p 0 = x ∧ p (-1) ≠ q (-1)

/-- The bi-infinite path `g` **traverses** the edge `e`: `e = {g_n, g_{n+1}}` for some `n`. -/
def Traverses (g : ℤ → ℤ × ℤ) (e : Edge) : Prop :=
  ∃ n : ℤ, (e : Sym2 (ℤ × ℤ)) = s(g n, g (n + 1))

/-- The labels `ρ ∈ J` of oriented (self-avoiding) bigeodesics traversing `e` (line 1408). -/
def edgeLabels (J : Chart μ D₀) (ω : Config) (e : Edge) : Set (Plane →L[ℝ] ℝ) :=
  {ρ | ρ ∈ J.arc ∧ ∃ g : ℤ → ℤ × ℤ, Function.Injective g ∧ IsBigeodesic ω g ∧ Traverses g e ∧
    BusemannLinearTo ω (upperArm g) ρ}

open Classical in
/-- **The edge–label multiplicity `N_e(H)`** of the canonical data `S`: `0` if `ω ∉ Ω₀ ∩ R̃_e(H)`
(`R̃_e(H) = R̃_x(H) ∩ R̃_{x+v}(H)` for `e = {x, x + v}`) or `t_e < b₀`; otherwise the number of distinct labels
`ρ ∈ J` of oriented bigeodesics traversing `e` (possibly `∞`). -/
noncomputable def edgeMult (S : CanonicalData μ D₀) (J : Chart μ D₀) (b₀ : NNReal) (H : ℝ) (ω : Config)
    (e : Edge) : ℕ∞ :=
  if ω ∈ S.Ω₀ ∧ (∀ w ∈ (e : Sym2 (ℤ × ℤ)), ω ∈ S.tildeR J w H) ∧ b₀ ≤ ω e then (edgeLabels J ω e).encard
  else 0

/-- **The Busemann gap bound** (display `eq:fin-inc-bound`): `b ≤ B_α(y, k) + B_{-β}(y, k)` for the
Busemann functions of the base comparator rays from `y` of labels `α` and `-β`. -/
def GainBound (ω : Config) (α β : Plane →L[ℝ] ℝ) (y k : ℤ × ℤ) (b : ℝ) : Prop :=
  ∀ g ∈ rays ω y, BusemannLinearTo ω g α → ∀ h ∈ rays ω y, BusemannLinearTo ω h (-β) →
    ∀ Bg Bh : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω g Bg → IsBusemann ω h Bh → b ≤ Bg y k + Bh y k

theorem exceptional_subset_arc (J : Chart μ D₀) (ω : Config) : exceptional J ω ⊆ J.arc :=
  fun _ h => h.1

theorem exceptionalNeg_subset (J : Chart μ D₀) (ω : Config) : exceptionalNeg J ω ⊆ J.negArc :=
  fun _ h => h.1

theorem edgeLabels_subset_arc (J : Chart μ D₀) (ω : Config) (e : Edge) : edgeLabels J ω e ⊆ J.arc :=
  fun _ h => h.1

theorem edgeMult_eq_zero_of_lt {S : CanonicalData μ D₀} {J : Chart μ D₀} {b₀ : NNReal} {H : ℝ}
    {ω : Config} {e : Edge} (h : ω e < b₀) : edgeMult S J b₀ H ω e = 0 := by
  simp only [edgeMult, ite_eq_right_iff]
  exact fun h' => absurd h'.2.2 (not_le.2 h)

theorem edgeMult_eq_zero_of_not_mem {S : CanonicalData μ D₀} {J : Chart μ D₀} {b₀ : NNReal} {H : ℝ}
    {ω : Config} {e : Edge} (h : ω ∉ S.Ω₀) : edgeMult S J b₀ H ω e = 0 := by
  simp only [edgeMult, ite_eq_right_iff]
  exact fun h' => absurd h'.1 h

end AhlbergHoffman.Bigeo
