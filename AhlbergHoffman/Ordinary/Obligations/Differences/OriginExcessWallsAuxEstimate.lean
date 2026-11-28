/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Statements.PlaneNorm
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.Statements.AssumptionA1
public import AhlbergHoffman.Infra.Convex.Basic
public import AhlbergHoffman.Infra.Shape.Lattice
public import AhlbergHoffman.Infra.Shape.Unique
public import AhlbergHoffman.R418.Basic.Plane

/-!
# Helper lemmas: the asymptotics of the cancellation bound at the hit vertex

Source: Part I, Section 7 ("Apply (M) ... The error from `T(p,w)/R` is at most
`max_Q μ(u - Q̂) + o(1)`").

For the lattice point `s = -j Q` with `j = ⌊R / |Q|⌋`, the box estimate (M) at scale `2 R` gives
`T(p, 0) = R μ(u) + o(R)`, `T(s, 0) = R μ(Q̂) + o(R)` and `T(p, s) = R μ(u - Q̂) + o(R)`
for `p = -R u + O(1)`; `eventually_wall_term_le` records the resulting bound on
`T(p,0) - λ T(s,0) + C + T(p,s)`.
-/

@[expose] public section

open Filter Topology

namespace AhlbergHoffman.Ordinary.OriginExcessWallsAux

open AhlbergHoffman

/-- The floor `j = ⌊R / q⌋` satisfies `j q ≤ R < (j + 1) q`. -/
theorem floor_facts {q : ℝ} (hq : 0 < q) (R : ℕ) :
    ((⌊(R : ℝ) / q⌋₊ : ℕ) : ℝ) * q ≤ R ∧ (R : ℝ) < (((⌊(R : ℝ) / q⌋₊ : ℕ) : ℝ) + 1) * q := by
  have h0 : 0 ≤ (R : ℝ) / q := by positivity
  constructor
  · have := Nat.floor_le h0
    rwa [le_div_iff₀ hq] at this
  · have := Nat.lt_floor_add_one ((R : ℝ) / q)
    rwa [div_lt_iff₀ hq] at this

/-- **Asymptotics of the cancellation bound** (Part I, Section 7). Under the box estimate (M), for a unit vector
`u`, `p n = -R n u + O(1)`, a nonzero lattice point `Q` with direction `v = Q / |Q|` and `s n = -j n Q` with
`j n |Q| ≤ R n < (j n + 1) |Q|`, for all large `n`
`T(p,0) - λ T(s,0) + c + T(p,s) ≤ (μ(u) - λ μ(v) + μ(u - v) + ε) R n`. -/
theorem eventually_wall_term_le (ω : Config) (μ : PlaneNorm)
    (hM : ∀ A : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop, ∀ x y : ℤ × ℤ, Shape.supNorm x ≤ A * R →
      Shape.supNorm y ≤ A * R → |(passageTime ω x y : ℝ) - μ.1 (toPlane y - toPlane x)| ≤ ε * R)
    (Q : ℤ × ℤ) (hQ : toPlane Q ≠ 0) (u : Plane) (hu : ‖u‖ = 1) (R : ℕ → ℕ) (hR : Tendsto R atTop atTop)
    (p : ℕ → ℤ × ℤ) (hp : ∃ C : ℝ, ∀ n, ‖toPlane (p n) + (R n : ℝ) • u‖ ≤ C) (j : ℕ → ℕ)
    (hj1 : ∀ n, (j n : ℝ) * ‖toPlane Q‖ ≤ R n) (hj2 : ∀ n, (R n : ℝ) < ((j n : ℝ) + 1) * ‖toPlane Q‖)
    (lam c ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (passageTime ω (p n) 0 : ℝ) - lam * passageTime ω ((-(j n : ℤ)) • Q) 0 + c +
          passageTime ω (p n) ((-(j n : ℤ)) • Q) ≤
        (μ.1 u - lam * μ.1 (‖toPlane Q‖⁻¹ • toPlane Q) + μ.1 (u - ‖toPlane Q‖⁻¹ • toPlane Q) + ε) * R n := by
  obtain ⟨C0, hC0⟩ := hp
  obtain ⟨Cμ, hCμ0, hCμ⟩ := Convex.exists_le_mul_norm μ.1
  have hqpos : 0 < ‖toPlane Q‖ := norm_pos_iff.2 hQ
  generalize hqdef : ‖toPlane Q‖ = q at hqpos hj1 hj2 ⊢
  generalize hvdef : q⁻¹ • toPlane Q = v
  have hQv : toPlane Q = q • v := by rw [← hvdef, smul_smul, mul_inv_cancel₀ hqpos.ne', one_smul]
  have hμv : 0 ≤ μ.1 v := apply_nonneg μ.1 v
  have hv1 : ‖v‖ = 1 := by
    rw [← hvdef, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hqpos, hqdef, inv_mul_cancel₀ hqpos.ne']
  have hlam : 0 ≤ |lam| := abs_nonneg lam
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ε / (3 + |lam|) := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; positivity
  have hηε : (3 + |lam|) * η = ε := by rw [hη]; field_simp
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * (Cμ * C0) + (|lam| + 1) * (q * μ.1 v) + c := ⟨_, rfl⟩
  filter_upwards [hR.eventually (hM 2 η hηpos), hR.eventually_ge_atTop ⌈C0⌉₊,
    hR.eventually_ge_atTop ⌈K / η⌉₊] with n hMn hRn1 hRn2
  -- real parameters
  have hρ1 : C0 ≤ (R n : ℝ) := (Nat.le_ceil C0).trans (by exact_mod_cast hRn1)
  have hρ2 : K / η ≤ (R n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hRn2)
  have hρ2' : K ≤ η * R n := by rwa [div_le_iff₀ hηpos, mul_comm] at hρ2
  have hρ0 : 0 ≤ (R n : ℝ) := Nat.cast_nonneg _
  have hj1' := hj1 n
  have hj2' := hj2 n
  generalize hρ : (R n : ℝ) = ρ at hρ0 hρ1 hρ2' hMn hj1' hj2' ⊢
  have hJ0 : 0 ≤ (j n : ℝ) := Nat.cast_nonneg _
  generalize hJ : (j n : ℝ) = J at hJ0 hj1' hj2'
  -- the three lattice points
  set s : ℤ × ℤ := (-(j n : ℤ)) • Q with hs
  have hts : toPlane s = -((J * q) • v) := by
    rw [hs, R418.toPlane_zsmul, hQv, smul_smul]
    push_cast
    rw [hJ]
    simp only [neg_smul, neg_mul]
  set e : Plane := toPlane (p n) + ρ • u with he
  have hee : ‖e‖ ≤ C0 := by
    have := hC0 n
    rwa [hρ] at this
  have hμe : μ.1 e ≤ Cμ * C0 := (hCμ e).trans (mul_le_mul_of_nonneg_left hee hCμ0)
  have hp0 : toPlane 0 - toPlane (p n) = ρ • u - e := by rw [Shape.toPlane_zero, he]; abel
  have hps : toPlane s - toPlane (p n) = ρ • (u - v) + (ρ - J * q) • v - e := by
    rw [hts, he, smul_sub, sub_smul]; abel
  have hs0 : toPlane 0 - toPlane s = (J * q) • v := by
    rw [hts, Shape.toPlane_zero]; abel
  -- box sizes
  have hsupp : Shape.supNorm (p n) ≤ 2 * R n := by
    have h1 : (Shape.supNorm (p n) : ℝ) ≤ ‖toPlane (p n)‖ := Shape.supNorm_le_norm_toPlane _
    have h2 : ‖toPlane (p n)‖ ≤ ‖e‖ + ρ := by
      have : toPlane (p n) = e - ρ • u := by rw [he]; abel
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, hu, Real.norm_eq_abs, abs_of_nonneg hρ0, mul_one]
    have : (Shape.supNorm (p n) : ℝ) ≤ 2 * (R n : ℝ) := by linarith
    exact_mod_cast this
  have hsups : Shape.supNorm s ≤ 2 * R n := by
    have h1 : (Shape.supNorm s : ℝ) ≤ ‖toPlane s‖ := Shape.supNorm_le_norm_toPlane _
    have h2 : ‖toPlane s‖ = J * q := by
      rw [hts, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hv1, mul_one]
    have : (Shape.supNorm s : ℝ) ≤ 2 * (R n : ℝ) := by rw [hρ]; nlinarith
    exact_mod_cast this
  have hsup0 : Shape.supNorm (0 : ℤ × ℤ) ≤ 2 * R n := by simp [Shape.supNorm]
  -- the three box estimates
  have h1 := hMn (p n) 0 hsupp hsup0
  have h2 := hMn s 0 hsups hsup0
  have h3 := hMn (p n) s hsupp hsups
  rw [hp0] at h1
  rw [hs0] at h2
  rw [hps] at h3
  -- the seminorm values
  have m1 : μ.1 (ρ • u - e) ≤ ρ * μ.1 u + Cμ * C0 := by
    have a1 := map_sub_le_add μ.1 (ρ • u) e
    have a3 : μ.1 (ρ • u) = ρ * μ.1 u := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hρ0]
    linarith
  have m2 : μ.1 ((J * q) • v) = J * q * μ.1 v := by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have m3 : μ.1 (ρ • (u - v) + (ρ - J * q) • v - e) ≤ ρ * μ.1 (u - v) + q * μ.1 v + Cμ * C0 := by
    have a1 := map_sub_le_add μ.1 (ρ • (u - v) + (ρ - J * q) • v) e
    have a2 := map_add_le_add μ.1 (ρ • (u - v)) ((ρ - J * q) • v)
    have a3 : μ.1 (ρ • (u - v)) = ρ * μ.1 (u - v) := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hρ0]
    have a4 : μ.1 ((ρ - J * q) • v) = (ρ - J * q) * μ.1 v := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    have a5 : (ρ - J * q) * μ.1 v ≤ q * μ.1 v := mul_le_mul_of_nonneg_right (by linarith) hμv
    linarith
  rw [m2] at h2
  -- combine
  have hT1 : (passageTime ω (p n) 0 : ℝ) ≤ ρ * μ.1 u + Cμ * C0 + η * ρ := by
    have := (abs_le.1 h1).2
    linarith
  have hT3 : (passageTime ω (p n) s : ℝ) ≤ ρ * μ.1 (u - v) + q * μ.1 v + Cμ * C0 + η * ρ := by
    have := (abs_le.1 h3).2
    linarith
  have hT2 : |(passageTime ω s 0 : ℝ) - ρ * μ.1 v| ≤ η * ρ + q * μ.1 v := by
    have a1 : |(passageTime ω s 0 : ℝ) - J * q * μ.1 v| ≤ η * ρ := h2
    have a2 : |J * q * μ.1 v - ρ * μ.1 v| ≤ q * μ.1 v := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hμv]
      refine mul_le_mul_of_nonneg_right ?_ hμv
      rw [abs_le]; constructor <;> linarith
    calc |(passageTime ω s 0 : ℝ) - ρ * μ.1 v|
        = |((passageTime ω s 0 : ℝ) - J * q * μ.1 v) + (J * q * μ.1 v - ρ * μ.1 v)| := by ring_nf
      _ ≤ |(passageTime ω s 0 : ℝ) - J * q * μ.1 v| + |J * q * μ.1 v - ρ * μ.1 v| := abs_add_le _ _
      _ ≤ η * ρ + q * μ.1 v := add_le_add a1 a2
  have hT2' : -(lam * (passageTime ω s 0 : ℝ)) ≤ -(lam * (ρ * μ.1 v)) + |lam| * (η * ρ + q * μ.1 v) := by
    have a1 : |lam * ((passageTime ω s 0 : ℝ) - ρ * μ.1 v)| ≤ |lam| * (η * ρ + q * μ.1 v) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hT2 hlam
    have a2 := (neg_le_abs (lam * ((passageTime ω s 0 : ℝ) - ρ * μ.1 v))).trans a1
    linarith
  have hε' : ε * ρ = (3 + |lam|) * (η * ρ) := by rw [← hηε]; ring
  have hfin : (μ.1 u - lam * μ.1 v + μ.1 (u - v) + ε) * ρ =
      ρ * μ.1 u - lam * (ρ * μ.1 v) + ρ * μ.1 (u - v) + ε * ρ := by ring
  rw [hfin]
  linarith

end AhlbergHoffman.Ordinary.OriginExcessWallsAux
