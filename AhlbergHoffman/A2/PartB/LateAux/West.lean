/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartB.LateAux.West.Cycle.Core
public import AhlbergHoffman.A2.PartB.LateAux.West.Cycle.Last
public import AhlbergHoffman.A2.PartB.LateAux.West.Cycle.Setup
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.A2.Core.Metric
/-!
# A westward lattice ray is not strictly between `L` and `U`
-/
@[expose] public section
open Filter AhlbergHoffman AhlbergHoffman.A2 AhlbergHoffman.A2.PartB.Late
namespace AhlbergHoffman.A2.PartB

theorem not_endsCCW_west_of_rot {ω : Config} (hω : IsMetricConfig ω) {L U : ℕ → ℤ × ℤ} {v : ℤ × ℤ}
    (hL : L ∈ rays ω v) (hU : U ∈ rays ω v) (hLU : ¬ Coalesce L U)
    (A : Plane ≃ₗᵢ[ℝ] Plane) (hdet : LinearMap.det A.toLinearMap = 1)
    (hLd : ∀ u ∈ dir L, 0 ≤ (A u) 0 ∧ (A u) 1 ≤ 0)
    (hUd : ∀ u ∈ dir U, 0 ≤ (A u) 0 ∧ 0 ≤ (A u) 1)
    (hrot : dir U = planeRot '' dir L)
    {h : ℕ → ℤ × ℤ}
    (hwestb : ∃ B κ : ℝ, 0 < κ ∧ ∀ k, (A (toPlane (h k))) 0 + |(A (toPlane (h k))) 1| ≤ B - κ * k) :
    ¬ EndsCCW L h U := by
  intro hE
  have hLr := Glue.isRay_planar hω.1 hL.2
  have hUr := Glue.isRay_planar hω.1 hU.2
  obtain ⟨-, -, hS⟩ := east_south_of_endsCCW hLr.injective hUr.injective A hdet hLd hUd hrot hwestb hE
  have htl := Glue.treeLike_of_mem_rays hω.2.2 hL hU
  have hne : L ≠ U := fun e => hLU ⟨0, 0, fun k => by rw [e]⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Planar.splitIndex L U := ⟨_, rfl⟩
  obtain ⟨-, hσ2⟩ := Planar.splitIndex_spec (hL.1.trans hU.1.symm) hne
  rw [← hσ] at hσ2
  have hdis : ∀ k j, σ < k → L k ≠ U j := by
    intro k j hk e
    obtain ⟨rfl, hk'⟩ := htl k j e
    exact hσ2 (hk' (σ + 1) hk)
  obtain ⟨KL, hKL⟩ := exists_L_range hLr.injective A hdet hLd
  obtain ⟨KU, hKU⟩ := exists_U_range hUr.injective A hdet hUd
  obtain ⟨u₀, u₁, hu₀, hu₁, hdot, k₀, hk₀⟩ := exists_west_stair A hdet
  have hWray := isRay_stairRay (z := (0 : ℤ × ℤ)) hu₀ hu₁ hdot
  obtain ⟨e, he, hec⟩ := exists_axis_south A
  have hfreq := frequently_south_cone A hdet hS
  obtain ⟨Bn, hBn⟩ := Planar.exists_bound_range (fun k => nrm (stairRay 0 u₀ u₁ k)) k₀
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp
    (eventually_lastVisit_lt hLr.injective hUr.injective A hdet hLd hUd hwestb hE
      (max (σ + 1) (max KL KU)))
  set n : ℕ := max n0 (max Bn.toNat 1) with hn
  obtain ⟨kL, kP, hlvL, hlvU, hKL', hKP', -, -, -, -, hord⟩ := hn0 n (le_max_left _ _)
  have hnB : Bn ≤ n := by have := Int.self_le_toNat Bn; omega
  have hn1 : 1 ≤ (n : ℤ) := by omega
  obtain ⟨hLP, hLgt⟩ := lastVisit_nrm hLr hlvL
  obtain ⟨hUP, hUgt⟩ := lastVisit_nrm hUr hlvU
  obtain ⟨k, hk, hq⟩ := Filter.frequently_atTop.1 hfreq (kL + 1)
  obtain ⟨m, rfl⟩ : ∃ m, k = kL + m := ⟨k - kL, by omega⟩
  obtain ⟨Bs, hBs⟩ := Planar.exists_bound_range (fun j => nrm (L j)) (kL + m)
  have hSn : (n : ℤ) < max Bs (n + 1) := by omega
  have h0W : nrm (stairRay 0 u₀ u₁ 0) ≤ n := by
    rw [stairRay_zero]; have : nrm (0 : ℤ × ℤ) = 0 := by simp [nrm]
    omega
  obtain ⟨kn, hWn, hWgt⟩ := exists_last_eq hWray h0W
  have hkn : k₀ ≤ kn := by
    by_contra hlt
    have := hWgt k₀ (by omega)
    have := hBn k₀ le_rfl
    omega
  obtain ⟨kW, hkW, hWS, hWlt⟩ := exists_first_eq hWray (S := max Bs (n + 1)) (k₀ := kn)
    (by rw [hWn]; exact hSn)
  exact false_of_west_config (rotW_ne_zero A) hn1 hSn hUr hUP hUgt
    (fun j hj => hKU j (by omega)) hLr (by omega) hLP hLgt
    (fun j hj => lt_of_lt_of_le (hBs j hj) (le_max_left _ _))
    (fun j hj => hKL j (by omega))
    hord hq (fun a b ha _ => hdis a b (by omega)) hu₀ hu₁ hdot hkW hWn hWgt hWS hWlt
    (fun j hj => hk₀ j (by omega)) he hec

end AhlbergHoffman.A2.PartB
