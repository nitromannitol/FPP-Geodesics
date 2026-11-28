/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module
public import AhlbergHoffman.A2.PartB.LateAux.West.NoOvertake.Core
public import AhlbergHoffman.A2.PartB.LateAux.West.NoOvertake.Cone
public import AhlbergHoffman.A2.PartB.LateAux.West.Cycle.Last
public import Mathlib.Analysis.Real.Pi.Bounds
/-!
# The frame statement: a ray cannot dip below the angles of its predecessor

In the rotated frame `z ↦ w * cc z`, with west the cut `±π`: the ray `U` stays at angles above `α`,
the ray `L` is clockwise of ... no: at every large scale `U` leaves `K_n` clockwise of `L`, yet `L` has
far points with angles in a window `[g₁, g₂]` below the angles of `U`. This is impossible.
-/
@[expose] public section
open Filter Complex Real AhlbergHoffman AhlbergHoffman.Planar AhlbergHoffman.A2
namespace AhlbergHoffman.A2.PartB.Late

theorem false_of_frame {w : ℂ} (hw : ‖w‖ = 1) {e₁ e₂ α g₁ g₂ : ℝ} (he1 : 0 < e₁) (h12 : e₁ < e₂)
    (hg1 : -π + e₂ ≤ g₁) (hgg : g₁ < g₂) (hg2 : g₂ ≤ α) (hg3 : g₂ - g₁ < 3)
    {U L W : ℕ → ℤ × ℤ} (hU : Planar.IsRay squareLattice U) (hL : Planar.IsRay squareLattice L)
    (hW : Planar.IsRay squareLattice W)
    (hWc : ∀ᶠ k in atTop, π - e₁ < |psi w (W k)|)
    (hUc : ∀ᶠ k in atTop, α < psi w (U k) ∧ psi w (U k) ≤ π - e₂)
    (hLc : ∀ᶠ k in atTop, -π + e₂ ≤ psi w (L k) ∧ psi w (L k) ≤ π - e₂)
    (hLq : ∃ᶠ k in atTop, g₁ + (g₂ - g₁) / 4 < psi w (L k) ∧ psi w (L k) < g₂ - (g₂ - g₁) / 4)
    (hdis : ∃ K : ℕ, ∀ k j, K ≤ k → K ≤ j → L k ≠ U j)
    (hord : ∀ᶠ n : ℕ in atTop, ∃ kU kL : ℕ, IsLastVisit U n kU ∧ IsLastVisit L n kL ∧
      psi w (U kU) < psi w (L kL)) : False := by
  have hp := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hw0 : w ≠ 0 := by intro h; rw [h] at hw; simp at hw
  set β : ℝ := (g₂ - g₁) / 2 with hβ
  set β₀ : ℝ := (g₂ - g₁) / 4 with hβ₀
  set θ : ℝ := (g₁ + g₂) / 2 with hθ
  have hβ0 : 0 < β₀ := by linarith only [hgg, hβ₀]
  have hββ : β₀ < β := by linarith only [hgg, hβ₀, hβ]
  have hβπ : β < π / 2 := by linarith only [hg3, hβ, hpi3]
  have hβ₀π : β₀ < π / 2 := by linarith only [hg3, hβ₀, hpi3]
  have hαπ : α ≤ π := by
    obtain ⟨k, hk⟩ := hUc.exists
    linarith only [hk.1, hk.2, he1, h12]
  have hwin1 : -π < θ - β := by linarith only [he1, h12, hg1, hθ, hβ]
  have hwin2 : θ + β ≤ π := by linarith only [hg2, hαπ, hθ, hβ]
  set T : ℝ := Real.tan β with hTdef
  set T₀ : ℝ := Real.tan β₀ with hT₀def
  have hT₀0 : 0 < T₀ := Real.tan_pos_of_pos_of_lt_pi_div_two hβ0 hβ₀π
  have hTT : T₀ < T := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith only [hβ0, hp]) hβπ hββ
  have hT0 : 0 < T := hT₀0.trans hTT
  set μ : ℂ := w * rotm θ with hμdef
  have hμ : ‖μ‖ = 1 := by rw [hμdef, norm_mul, hw, norm_rotm, one_mul]
  obtain ⟨σ, τ, t, c, hσ, hτ, ht0, ht1, hc, hB⟩ := exists_bres_xi hμ
  have hBray : ∀ z, Planar.IsRay squareLattice (bres σ τ t z) := fun z => isRay_bres hσ hτ ht0 ht1 z
  -- eventual bounds
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, ∀ k, K₀ ≤ k → (π - e₁ < |psi w (W k)|) ∧
      (α < psi w (U k) ∧ psi w (U k) ≤ π - e₂) ∧
      (-π + e₂ ≤ psi w (L k) ∧ psi w (L k) ≤ π - e₂) :=
    eventually_atTop.mp (hWc.and (hUc.and hLc))
  obtain ⟨K₁, hK₁⟩ := hdis
  set K : ℕ := max K₀ K₁ with hKdef
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hord
  obtain ⟨NU, hNU⟩ := exists_forall_lastVisit_ge U K
  obtain ⟨NL, hNL⟩ := exists_forall_lastVisit_ge L K
  obtain ⟨Bn, hBn⟩ := Planar.exists_bound_range (fun k => nrm (W k)) K
  obtain ⟨n, hn0, hnU, hnL, hnT, hnB, hn1⟩ : ∃ n : ℕ, N₀ ≤ n ∧ NU ≤ n ∧ NL ≤ n ∧
      ⌈2 / T⌉₊ + 5 ≤ n ∧ Bn.toNat ≤ n ∧ 1 ≤ n :=
    ⟨N₀ + NU + NL + (⌈2 / T⌉₊ + 5) + Bn.toNat + 1, by omega, by omega, by omega, by omega,
      by omega, by omega⟩
  obtain ⟨kU, kL, hlvU, hlvL, hordn⟩ := hN₀ n hn0
  have hkU : K ≤ kU := hNU n hnU kU hlvU
  have hkL : K ≤ kL := hNL n hnL kL hlvL
  obtain ⟨hUP, hUgt⟩ := lastVisit_nrm hU hlvU
  obtain ⟨hLP, hLgt⟩ := lastVisit_nrm hL hlvL
  have hnT' : 4 + 2 / T ≤ (n : ℝ) := by
    have h1 : 2 / T ≤ (⌈2 / T⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2 / T⌉₊ + 5 : ℕ) : ℝ) ≤ n := by exact_mod_cast hnT
    push_cast at h2
    linarith only [h1, h2]
  -- the far vertex `q` of `L` in the window, with an escape staircase
  have hcb0 : 0 < Real.cos β₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hβ0, hp], hβ₀π⟩
  set cb : ℝ := Real.cos β₀ with hcb
  have hTT' : 0 < T - T₀ := by linarith only [hTT]
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℤ, 2 * (1 + T) / ((T - T₀) * cb) ≤ M ∧ (2 * n + 4) / cb ≤ M :=
    ⟨⌈max (2 * (1 + T) / ((T - T₀) * cb)) ((2 * n + 4) / cb)⌉,
      (le_max_left _ _).trans (Int.le_ceil _), (le_max_right _ _).trans (Int.le_ceil _)⟩
  have hM1' : 2 * (1 + T) ≤ (T - T₀) * cb * M := by
    rw [div_le_iff₀ (mul_pos hTT' hcb0)] at hM1; linarith only [hM1]
  have hM2' : 2 * n + 4 ≤ cb * M := by
    rw [div_le_iff₀ hcb0] at hM2; linarith only [hM2]
  have hMpos : 1 ≤ M := by
    have : (0 : ℝ) < M := by
      by_contra h
      push Not at h
      have h0 : cb * (M : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcb0.le h
      linarith only [hM2', h0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact_mod_cast this
  have hfq := (hLq.and_eventually (eventually_le_nrm hL M)).and_eventually
    (eventually_ge_atTop (kL + 1))
  obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := hfq.exists
  obtain ⟨m, rfl⟩ : ∃ m, k = kL + m := ⟨k - kL, by omega⟩
  have hm : 0 < m := by omega
  set q : ℤ × ℤ := L (kL + m) with hq
  set ζq : ℂ := w * cc q with hζq
  have hζn : (M : ℝ) ≤ ‖ζq‖ := by
    rw [hζq, norm_mul_cc hw]
    exact (by exact_mod_cast hk2 : (M : ℝ) ≤ nrm q).trans (nrm_le_norm_cc q)
  have hζ0 : ζq ≠ 0 := by
    intro h
    rw [h] at hζn
    have : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
    simp at hζn
    linarith only [hMpos, hζn]
  have hφ : |ζq.arg - θ| ≤ β₀ := by
    have h := hk1
    change g₁ + (g₂ - g₁) / 4 < ζq.arg ∧ ζq.arg < g₂ - (g₂ - g₁) / 4 at h
    rw [abs_le]
    exact ⟨by linarith only [h.1, hθ, hβ₀], by linarith only [h.2, hθ, hβ₀]⟩
  obtain ⟨hq0, hq1⟩ := cone_of_arg_le hζ0 hβ₀π hφ
  have hq1' : |(ζq * rotm θ).im| ≤ T₀ * (ζq * rotm θ).re := hq1
  have hrelow : cb * M ≤ (ζq * rotm θ).re := by
    rw [(xi_polar ζq θ).1]
    have hc1 : cb ≤ Real.cos (ζq.arg - θ) := by
      rw [← Real.cos_abs]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [hβ₀π, hp]) hφ
    calc cb * M ≤ cb * ‖ζq‖ := mul_le_mul_of_nonneg_left hζn hcb0.le
      _ = ‖ζq‖ * cb := by ring
      _ ≤ ‖ζq‖ * Real.cos (ζq.arg - θ) := mul_le_mul_of_nonneg_left hc1 (norm_nonneg _)
  have hQv : ∀ j : ℕ, (n : ℤ) < nrm (bres σ τ t q j) ∧ -π + e₂ ≤ psi w (bres σ τ t q j) ∧
      psi w (bres σ τ t q j) ≤ α := by
    intro j
    obtain ⟨e, he, hev⟩ := hB q j
    have hξ : μ * cc (bres σ τ t q j) = ζq * rotm θ + (((j : ℝ) * c : ℝ) : ℂ) + e := by
      rw [hev, hμdef, hζq]; ring
    have hfar : 2 * (1 + T) ≤ (T - T₀) * (ζq * rotm θ).re := by
      calc 2 * (1 + T) ≤ (T - T₀) * cb * M := hM1'
        _ = (T - T₀) * (cb * M) := by ring
        _ ≤ (T - T₀) * (ζq * rotm θ).re := mul_le_mul_of_nonneg_left hrelow hTT'.le
    obtain ⟨hc1, hc2⟩ := cone_step hT0.le (ξ₀ := ζq * rotm θ) (s := (j : ℝ) * c)
      (mul_nonneg (Nat.cast_nonneg j) hc.le) he hξ hq1' hfar
    have hre : 2 * (n : ℝ) + 2 ≤ (μ * cc (bres σ τ t q j)).re := by
      linarith only [hc2, hrelow, hM2']
    refine ⟨?_, ?_⟩
    · have h1 : (μ * cc (bres σ τ t q j)).re ≤ ‖μ * cc (bres σ τ t q j)‖ := Complex.re_le_norm _
      rw [norm_mul, hμ, one_mul] at h1
      have h2 := norm_cc_le (bres σ τ t q j)
      have : (n : ℝ) < nrm (bres σ τ t q j) := by linarith only [hre, h1, h2]
      exact_mod_cast this
    · obtain ⟨hw1, hw2⟩ := window_of_cone (w := w) (θ := θ) (β := β) (hβ0.trans hββ) hwin1 hwin2
        (v := bres σ τ t q j) (by linarith only [hre, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hc1
      exact ⟨by linarith only [hw1, hg1, hθ, hβ], by linarith only [hw2, hg2, hθ, hβ]⟩
  -- the box `K_S`
  obtain ⟨Bs, hBs⟩ := Planar.exists_bound_range (fun j => nrm (L j)) (kL + m)
  set S : ℤ := max Bs ((n : ℤ) + 1) with hS
  have hnS : (n : ℤ) < S := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hLS : ∀ k, k ≤ kL + m → nrm (L k) < S := fun k hk =>
    lt_of_lt_of_le (hBs k hk) (le_max_left _ _)
  -- the west ray
  have h0W : nrm (W 0) ≤ n := by
    have := hBn 0 (Nat.zero_le _)
    have := Int.self_le_toNat Bn
    omega
  obtain ⟨kn, hWn, hWgt⟩ := exists_last_eq hW h0W
  have hkn : K ≤ kn := by
    by_contra hlt
    push Not at hlt
    have h1 := hWgt K hlt
    have h2 := hBn K le_rfl
    have := Int.self_le_toNat Bn
    omega
  obtain ⟨kW, hkW, hWS, hWlt⟩ := exists_first_eq hW (S := S) (k₀ := kn) (by rw [hWn]; exact hnS)
  -- the escape walk from `q`
  obtain ⟨j₁, hj₁⟩ := (eventually_le_nrm (hBray q) (S + 1)).exists
  obtain ⟨γQ, hγQ⟩ := exists_seq_walk (f := bres σ τ t q) (bres_adj hσ hτ ht0 ht1 q) 0 j₁
  let Qw : squareLattice.Walk q (bres σ τ t q j₁) :=
    γQ.copy (bres_zero σ τ t q) (by rw [Nat.zero_add])
  have hQw : ∀ v ∈ Qw.support, (n : ℤ) < nrm v ∧ -π + e₂ ≤ psi w v ∧ psi w v ≤ α := by
    intro v hv
    rw [SimpleGraph.Walk.support_copy] at hv
    obtain ⟨j, -, rfl⟩ := hγQ v hv
    exact hQv (0 + j)
  have hx₁ : bres σ τ t q j₁ ∉ Set.Icc ((-S, -S) : ℤ × ℤ) (S, S) :=
    not_mem_Icc_of_lt_nrm (by omega)
  -- the dart from the staircase from the origin
  obtain ⟨kb, hBn', hBgt⟩ := exists_last_eq (hBray 0) (n := (n : ℤ))
    (by rw [bres_zero]; simp [nrm])
  have hBwin : ∀ j : ℕ, (n : ℤ) ≤ nrm (bres σ τ t 0 j) →
      g₁ ≤ psi w (bres σ τ t 0 j) ∧ psi w (bres σ τ t 0 j) ≤ g₂ := by
    intro j hj
    obtain ⟨e, he, hev⟩ := hB 0 j
    have hv : μ * cc (bres σ τ t 0 j) = (((j : ℝ) * c : ℝ) : ℂ) + e := by
      have h0 : cc ((0 : ℤ × ℤ)) = 0 := by apply Complex.ext <;> simp [cc]
      rw [hev, h0]; simp
    obtain ⟨hr, hcn⟩ := far_origin_cone hμ hT0 (mul_nonneg (Nat.cast_nonneg j) hc.le) he hv hnT' hj
    obtain ⟨hw1, hw2⟩ := window_of_cone (w := w) (θ := θ) (β := β) (hβ0.trans hββ) hwin1 hwin2
      (v := bres σ τ t 0 j) hr hcn
    exact ⟨by linarith only [hw1, hθ, hβ], by linarith only [hw2, hθ, hβ]⟩
  set a : ℤ × ℤ := bres σ τ t 0 kb with ha
  set u : ℤ × ℤ := bres σ τ t 0 (kb + 1) - a with hudef
  have hu : IsUnitStep u := isUnitStep_of_adj ((hBray 0).adj kb)
  have hau0 : a + u = bres σ τ t 0 (kb + 1) := by rw [hudef]; abel
  have hau : nrm (a + u) = (n : ℤ) + 1 := by
    rw [hau0]
    have h1 := hBgt (kb + 1) (by omega)
    have h2 := nrm_adj_le ((hBray 0).adj kb)
    have h3 : nrm (bres σ τ t 0 kb) = (n : ℤ) := hBn'
    omega
  have haψ := hBwin kb (by have h3 : nrm (bres σ τ t 0 kb) = (n : ℤ) := hBn'; omega)
  obtain ⟨j₂, hj₂, hj₂'⟩ := ((eventually_le_nrm (hBray 0) (S + 1)).and
    (eventually_ge_atTop (kb + 1))).exists
  obtain ⟨γ₀, hγ₀⟩ := exists_seq_walk (f := bres σ τ t 0) (hBray 0).adj (kb + 1) (j₂ - (kb + 1))
  let Q₀w : squareLattice.Walk (a + u) (bres σ τ t 0 j₂) :=
    γ₀.copy hau0.symm (by rw [show kb + 1 + (j₂ - (kb + 1)) = j₂ by omega])
  have hQ₀w : ∀ v ∈ Q₀w.support, (n : ℤ) < nrm v ∧ -π + e₂ ≤ psi w v ∧ psi w v ≤ α := by
    intro v hv
    rw [SimpleGraph.Walk.support_copy] at hv
    obtain ⟨j, -, rfl⟩ := hγ₀ v hv
    have h1 := hBgt (kb + 1 + j) (by omega)
    obtain ⟨w1, w2⟩ := hBwin (kb + 1 + j) h1.le
    exact ⟨h1, by linarith only [hg1, w1], by linarith only [w2, hg2]⟩
  have hx₀ : bres σ τ t 0 j₂ ∉ Set.Icc ((-S, -S) : ℤ × ℤ) (S, S) :=
    not_mem_Icc_of_lt_nrm (by omega)
  exact false_of_config hw0 h12 (by linarith only [hg1, hgg, hg2]) (n := (n : ℤ)) (S := S)
    (by exact_mod_cast hn1) hnS hU hUP hUgt
    (fun k hk => (hK₀ k ((le_max_left K₀ K₁).trans (hkU.trans hk))).2.1) hL hLP hLgt hLS
    (fun k hk => (hK₀ k ((le_max_left K₀ K₁).trans (hkL.trans hk))).2.2) hordn
    (fun k j hk hj => hK₁ k j ((le_max_right K₀ K₁).trans (hkL.trans hk))
      ((le_max_right K₀ K₁).trans (hkU.trans hj))) hW hkW hWn hWgt hWS hWlt
    (fun k hk => (hK₀ k ((le_max_left K₀ K₁).trans (hkn.trans hk))).1) hu hBn' hau
    ⟨by linarith only [hg1, haψ.1], by linarith only [haψ.2, hg2]⟩
    Q₀w hQ₀w hx₀ Qw hQw hx₁

end AhlbergHoffman.A2.PartB.Late
