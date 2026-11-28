/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Route.Telescoping.BasicIdentity
public import AhlbergHoffman.A2.PartF.Route.ConeConfinement.Basic
public import AhlbergHoffman.R418.Rayb.Busemann

/-!
# Linear growth of the horizontal Busemann sums

Almost surely, for every `ε > 0` there is `N₀`
such that for `N ≥ N₀` and `k₁ ≤ k₂ < N` the crossing sum of `(k₁ℓe₁, k₂ℓe₁)` is `ℓ (r(β) - r(α)) (k₂ - k₁)` up to
`ε N`. The Busemann function of the canonical family is `r(z) + o(|z|)` uniformly (`IsCanonicalFamily`), hence
`B_r(0, z) = r(z) + e_r(z)` with `|e_r(z)| ≤ ε'|z| + K_{ε'}` (finitely many `z` are exceptional); the cocycle identity
`B_r(y, x) = B_r(0, x) - B_r(0, y)` and the linearity of `r` on the horizontal lattice finish the proof.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux

namespace TelescopingAux

/-- An `o(|z|)` error is bounded by `ε |z| + K` for a constant `K`, since only finitely many `z` are exceptional. -/
theorem exists_linear_error {ρ : Slope} {b : Vertex → Vertex → ℝ}
    (h : Tendsto (fun y : Vertex => |b 0 y - ρ (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Vertex, |b 0 z - ρ (toPlane z)| ≤ ε * ‖toPlane z‖ + K := by
  have hev : ∀ᶠ y in cofinite, |b 0 y - ρ (toPlane y)| / ‖toPlane y‖ < ε :=
    h.eventually (gt_mem_nhds hε)
  have hfin : {y : Vertex | ¬ (|b 0 y - ρ (toPlane y)| / ‖toPlane y‖ < ε)}.Finite :=
    Filter.eventually_cofinite.1 hev
  have hfin' : (insert (0 : Vertex) {y : Vertex | ¬ (|b 0 y - ρ (toPlane y)| / ‖toPlane y‖ < ε)}).Finite :=
    hfin.insert 0
  refine ⟨∑ z ∈ hfin'.toFinset, |b 0 z - ρ (toPlane z)|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun z => ?_⟩
  have hK : 0 ≤ ∑ z ∈ hfin'.toFinset, |b 0 z - ρ (toPlane z)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases hz : z ∈ insert (0 : Vertex) {y : Vertex | ¬ (|b 0 y - ρ (toPlane y)| / ‖toPlane y‖ < ε)}
  · have hle : |b 0 z - ρ (toPlane z)| ≤ ∑ z ∈ hfin'.toFinset, |b 0 z - ρ (toPlane z)| :=
      Finset.single_le_sum (f := fun z => |b 0 z - ρ (toPlane z)|) (fun _ _ => abs_nonneg _)
        (hfin'.mem_toFinset.2 hz)
    have : 0 ≤ ε * ‖toPlane z‖ := mul_nonneg hε.le (norm_nonneg _)
    linarith
  · have hz0 : z ≠ 0 := fun h0 => hz (Set.mem_insert_iff.2 (Or.inl h0))
    have hlt : |b 0 z - ρ (toPlane z)| / ‖toPlane z‖ < ε := by
      by_contra hcon
      exact hz (Set.mem_insert_iff.2 (Or.inr hcon))
    have hpos : 0 < ‖toPlane z‖ := norm_pos_iff.2 (Shape.toPlane_ne_zero hz0)
    have := (div_lt_iff₀ hpos).1 hlt
    linarith

theorem norm_toPlane_horizontal (a : ℤ) : ‖toPlane (a, 0)‖ = |(a : ℝ)| := by
  rw [EuclideanSpace.norm_eq]
  simp [toPlane, Fin.sum_univ_two]
  exact Real.sqrt_sq_eq_abs _

theorem toPlane_horizontal_eq (a : ℤ) : toPlane (a, 0) = (a : ℝ) • toPlane (1, 0) := by
  ext i
  fin_cases i <;> simp [toPlane]

theorem slope_apply_horizontal (ρ : Slope) (a : ℤ) : ρ (toPlane (a, 0)) = (a : ℝ) * Chart.r ρ := by
  rw [toPlane_horizontal_eq, map_smul, smul_eq_mul]
  rfl

/-- The Busemann cocycle is the difference of its values at the origin. -/
theorem busemann_eq_sub {ω : Config} {g : ℕ → Vertex} {b : Vertex → Vertex → ℝ} (hb : IsBusemann ω g b)
    (y x : Vertex) : b y x = b 0 x - b 0 y := by
  have h := R418.isBusemann_add hb y 0 x
  rw [h, busemann_swap hb y 0]
  ring

/-- Linear growth of one Busemann cocycle along the horizontal lattice: with `x = (ℓk₁, 0)`, `y = (ℓk₂, 0)`. -/
theorem busemann_horizontal_error {ρ : Slope} {b : Vertex → Vertex → ℝ}
    (hb : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Vertex, |b 0 z - ρ (toPlane z)| ≤ ε * ‖toPlane z‖ + K) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ (ℓ N k : ℕ), k ≤ N →
      |b 0 (((ℓ : ℤ) * k, 0) : Vertex) - (ℓ : ℝ) * k * Chart.r ρ| ≤ ε * (ℓ * N) + K := by
  intro ε hε
  obtain ⟨K, hK, h⟩ := hb ε hε
  refine ⟨K, hK, fun ℓ N k hk => ?_⟩
  have h1 := h (((ℓ : ℤ) * k, 0) : Vertex)
  have h2 := slope_apply_horizontal ρ ((ℓ : ℤ) * k)
  have h3 := norm_toPlane_horizontal ((ℓ : ℤ) * k)
  have h4 : |(((ℓ : ℤ) * k : ℤ) : ℝ)| ≤ ℓ * N := by
    push_cast
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity)
  have h5 : ρ (toPlane (((ℓ : ℤ) * k, 0) : Vertex)) = (ℓ : ℝ) * k * Chart.r ρ := by
    rw [h2]; push_cast; ring
  rw [h5, h3] at h1
  have : ε * |(((ℓ : ℤ) * k : ℤ) : ℝ)| ≤ ε * (ℓ * N) := mul_le_mul_of_nonneg_left h4 hε.le
  linarith

end TelescopingAux

/-- **Linear growth of the horizontal Busemann sums.** No input from the rest of the proof is used: the bound is the uniform `o(|z|)` of the Busemann function of the canonical
families of `α` and `-β` together with additivity. -/
theorem Route.F318 : Stmt.F318 := by
  intro P _ _ μ _ Q hQ C hC J _ α β hαβ H₀ _
  have hα : α ∈ slopeSet P := hQ.1 hαβ.1
  have hβ : -β ∈ slopeSet P := hQ.1 (ConeConfinementAux.neg_mem_slopeNet hQ hαβ.2.2.1)
  have hCα := hC α hα
  have hCβ := hC (-β) hβ
  filter_upwards [hCα.1.2, hCα.2, hCβ.1.2, hCβ.2] with ω hlα hbα hlβ hbβ
  have hLα : Tendsto (fun y : Vertex => |C.B α ω 0 y - α (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0) := by
    obtain ⟨b', hb', ht⟩ := hlα
    rw [R418.isBusemann_unique (hbα 0) hb']
    exact ht
  have hLβ : Tendsto (fun y : Vertex => |C.B (-β) ω 0 y - (-β) (toPlane y)| / ‖toPlane y‖) cofinite (𝓝 0) := by
    obtain ⟨b', hb', ht⟩ := hlβ
    rw [R418.isBusemann_unique (hbβ 0) hb']
    exact ht
  have hEα := TelescopingAux.busemann_horizontal_error
    (fun ε hε => TelescopingAux.exists_linear_error hLα hε)
  have hEβ := TelescopingAux.busemann_horizontal_error
    (fun ε hε => TelescopingAux.exists_linear_error hLβ hε)
  intro ε hε
  set ℓ : ℕ := ell H₀ with hℓ
  have hℓpos : (0 : ℝ) < ℓ := by
    have : 2 ≤ ℓ := by
      rw [hℓ]; unfold ell; omega
    exact_mod_cast (by omega : 0 < ℓ)
  have hε' : 0 < ε / (8 * ℓ) := by positivity
  obtain ⟨Kα, hKα, hα'⟩ := hEα (ε / (8 * ℓ)) hε'
  obtain ⟨Kβ, hKβ, hβ'⟩ := hEβ (ε / (8 * ℓ)) hε'
  refine ⟨⌈(2 * Kα + 2 * Kβ) * 2 / ε⌉₊, fun N hN k₁ k₂ hk hk₂ => ?_⟩
  have hNreal : (2 * Kα + 2 * Kβ) * 2 / ε ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hNK : 2 * Kα + 2 * Kβ ≤ ε * N / 2 := by
    have := (div_le_iff₀ hε).1 hNreal
    linarith
  have a1 := hα' ℓ N k₁ (by omega)
  have a2 := hα' ℓ N k₂ (by omega)
  have b1 := hβ' ℓ N k₁ (by omega)
  have b2 := hβ' ℓ N k₂ (by omega)
  have hcross : crossingSum C α β ω (((ℓ : ℤ) * k₁, 0) : Vertex) (((ℓ : ℤ) * k₂, 0) : Vertex) =
      (C.B α ω 0 (((ℓ : ℤ) * k₁, 0) : Vertex) - C.B α ω 0 (((ℓ : ℤ) * k₂, 0) : Vertex)) +
        (C.B (-β) ω 0 (((ℓ : ℤ) * k₁, 0) : Vertex) - C.B (-β) ω 0 (((ℓ : ℤ) * k₂, 0) : Vertex)) := by
    unfold crossingSum
    rw [TelescopingAux.busemann_eq_sub (hbα 0), TelescopingAux.busemann_eq_sub (hbβ 0)]
  have hrβ : Chart.r (-β) = -Chart.r β := by
    unfold Chart.r; simp
  rw [hrβ] at b1 b2
  rw [hcross]
  have hℓne : (ℓ : ℝ) ≠ 0 := hℓpos.ne'
  have hmain : ε / (8 * ℓ) * (ℓ * N) = ε * N / 8 := by
    field_simp
  rw [hmain] at a1 a2 b1 b2
  have hsplit :
      (C.B α ω 0 (((ℓ : ℤ) * k₁, 0) : Vertex) - C.B α ω 0 (((ℓ : ℤ) * k₂, 0) : Vertex)) +
        (C.B (-β) ω 0 (((ℓ : ℤ) * k₁, 0) : Vertex) - C.B (-β) ω 0 (((ℓ : ℤ) * k₂, 0) : Vertex)) -
        (ℓ : ℝ) * (Chart.r β - Chart.r α) * ((k₂ : ℝ) - k₁) =
      (C.B α ω 0 (((ℓ : ℤ) * k₁, 0) : Vertex) - (ℓ : ℝ) * k₁ * Chart.r α) -
        (C.B α ω 0 (((ℓ : ℤ) * k₂, 0) : Vertex) - (ℓ : ℝ) * k₂ * Chart.r α) +
      ((C.B (-β) ω 0 (((ℓ : ℤ) * k₁, 0) : Vertex) - (ℓ : ℝ) * k₁ * -Chart.r β) -
        (C.B (-β) ω 0 (((ℓ : ℤ) * k₂, 0) : Vertex) - (ℓ : ℝ) * k₂ * -Chart.r β)) := by
    ring
  rw [hsplit]
  rw [abs_le] at a1 a2 b1 b2 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2]

end AhlbergHoffman.A2.PartF
