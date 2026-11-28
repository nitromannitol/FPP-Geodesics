/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Ordinary.Core.Excess
public import AhlbergHoffman.Statements.IsBigeodesic
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.R418.Basic.Geodesic
public import AhlbergHoffman.R418.Sector.Bigeodesic

/-!
# The limiting excess of a line and equal arm fields: helpers

Source: Part I, Section 11 (11.1), Part I, Section 11 (11.2).

For a bigeodesic `g` and a site `y`, the finite excess `T(y, g(-N)) + T(y, g N) - T(g(-N), g N)` splits, because
the segment from `g(-N)` to `g N` passes through `g 0`, into the two brackets
`[T(y, g(-N)) - T(g 0, g(-N))] + [T(y, g N) - T(g 0, g N)]`; each bracket is nonincreasing in `N` along its arm and
converges to the Busemann difference of the arm.

* `LineExcessAndArmFieldsAux.passageTime_add_of_isBigeodesic`: additivity of passage times along a bigeodesic;
* `LineExcessAndArmFieldsAux.part_one`: the excess is antitone with limit `(B⁻ + B⁺)(y, g 0) ≥ 0` (11.1);
* `LineExcessAndArmFieldsAux.part_two`: equal arm fields give limit `0` of the excess of `p` through the vertices of
  `q` (11.2).
-/

@[expose] public section

open Filter Topology
open scoped NNReal

namespace AhlbergHoffman.Ordinary.LineExcessAndArmFieldsAux

open AhlbergHoffman

variable {ω : Config} {g : ℤ → ℤ × ℤ}

/-- Passage times add along a bigeodesic: for `a ≤ b ≤ c`, `T(g a, g c) = T(g a, g b) + T(g b, g c)`. -/
theorem passageTime_add_of_isBigeodesic (hg : IsBigeodesic ω g) {a b c : ℤ} (hab : a ≤ b)
    (hbc : b ≤ c) :
    (passageTime ω (g a) (g c) : ℝ) = passageTime ω (g a) (g b) + passageTime ω (g b) (g c) := by
  have hr : (fun k : ℕ => g (a + k)) ∈ rays ω (g a) := ⟨by simp, hg a⟩
  have h := R418.passageTime_ray_add hr (i := 0) (j := (b - a).toNat) (k := (c - a).toNat)
    (Nat.zero_le _) (by omega)
  have e0 : a + ((0 : ℕ) : ℤ) = a := by simp
  have e1 : a + (((b - a).toNat : ℕ) : ℤ) = b := by omega
  have e2 : a + (((c - a).toNat : ℕ) : ℤ) = c := by omega
  simp only [e0, e1, e2] at h
  exact h

/-- The forward arm of a bigeodesic is a ray from `g 0`. -/
theorem arm_pos_mem_rays (hg : IsBigeodesic ω g) : (fun j : ℕ => g (j : ℤ)) ∈ rays ω (g 0) :=
  ⟨by simp, by simpa using hg 0⟩

/-- The backward arm of a bigeodesic is a ray from `g 0`. -/
theorem arm_neg_mem_rays (hg : IsBigeodesic ω g) :
    (fun j : ℕ => g (-(j : ℤ))) ∈ rays ω (g 0) :=
  ⟨by simp, by simpa using R418.Sector.isBigeodesic_neg hg 0⟩

/-- Along a ray `h` from `x`, `T(y, h n) - T(x, h n)` is nonincreasing in `n`. -/
theorem antitone_ray_diff {x : ℤ × ℤ} {h : ℕ → ℤ × ℤ} (hh : h ∈ rays ω x) (y : ℤ × ℤ) :
    Antitone fun n : ℕ => (passageTime ω y (h n) : ℝ) - passageTime ω x (h n) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have hadd := R418.passageTime_ray_add hh (i := 0) (j := n) (k := n + 1) (Nat.zero_le _)
    (Nat.le_succ n)
  rw [hh.1] at hadd
  have htri := R418.passageTime_tri ω y (h n) (h (n + 1))
  linarith

/-- The finite excess along a bigeodesic splits into the two arm brackets. -/
theorem passExcess_eq_arms (hg : IsBigeodesic ω g) (y : ℤ × ℤ) (N : ℕ) :
    passExcess ω y (g (-(N : ℤ))) (g N) =
      ((passageTime ω y (g (-(N : ℤ))) : ℝ) - passageTime ω (g 0) (g (-(N : ℤ)))) +
        ((passageTime ω y (g N) : ℝ) - passageTime ω (g 0) (g N)) := by
  have h := passageTime_add_of_isBigeodesic hg (a := -(N : ℤ)) (b := 0) (c := N) (by omega)
    (by omega)
  have c1 := R418.passageTime_comm ω (g (-(N : ℤ))) y
  have c2 := R418.passageTime_comm ω (g (-(N : ℤ))) (g 0)
  unfold passExcess
  linarith

/-- The excess of a bigeodesic through one of its own vertices vanishes once the segment reaches it. -/
theorem passExcess_eq_zero_of_isBigeodesic (hg : IsBigeodesic ω g) (m : ℤ) {N : ℕ}
    (hN : m.natAbs ≤ N) : passExcess ω (g m) (g (-(N : ℤ))) (g N) = 0 := by
  have h := passageTime_add_of_isBigeodesic hg (a := -(N : ℤ)) (b := m) (c := N)
    (by omega) (by omega)
  unfold passExcess
  linarith

/-- **(11.1)** The finite excesses along a bigeodesic decrease to `(B⁻ + B⁺)(y, g 0) ≥ 0`. -/
theorem part_one (hg : IsBigeodesic ω g) (y : ℤ × ℤ) :
    Antitone (fun N : ℕ => passExcess ω y (g (-(N : ℤ))) (g N)) ∧
      ∀ Bp Bm : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann ω (fun j : ℕ => g j) Bp →
        IsBusemann ω (fun j : ℕ => g (-(j : ℤ))) Bm →
          Tendsto (fun N : ℕ => passExcess ω y (g (-(N : ℤ))) (g N)) atTop
              (𝓝 (Bm y (g 0) + Bp y (g 0))) ∧
            0 ≤ Bm y (g 0) + Bp y (g 0) := by
  have hanti : Antitone (fun N : ℕ => passExcess ω y (g (-(N : ℤ))) (g N)) := by
    intro M N hMN
    simp only [passExcess_eq_arms hg]
    exact add_le_add (antitone_ray_diff (arm_neg_mem_rays hg) y hMN)
      (antitone_ray_diff (arm_pos_mem_rays hg) y hMN)
  refine ⟨hanti, fun Bp Bm hBp hBm => ?_⟩
  have ht : Tendsto (fun N : ℕ => passExcess ω y (g (-(N : ℤ))) (g N)) atTop
      (𝓝 (Bm y (g 0) + Bp y (g 0))) := by
    refine ((hBm y (g 0)).add (hBp y (g 0))).congr fun N => ?_
    exact (passExcess_eq_arms hg y N).symm
  exact ⟨ht, ge_of_tendsto ht (Eventually.of_forall fun N => passExcess_nonneg ω y _ _)⟩

/-- **(11.2)** If the arm fields of two bigeodesics `p`, `q` coincide, the excess of `p` through every vertex of `q`
tends to zero. -/
theorem part_two {p q : ℤ → ℤ × ℤ} (hp : IsBigeodesic ω p) (hq : IsBigeodesic ω q)
    {Bp Bm Cp Cm : ℤ × ℤ → ℤ × ℤ → ℝ} (hBp : IsBusemann ω (fun j : ℕ => p j) Bp)
    (hBm : IsBusemann ω (fun j : ℕ => p (-(j : ℤ))) Bm) (hCp : IsBusemann ω (fun j : ℕ => q j) Cp)
    (hCm : IsBusemann ω (fun j : ℕ => q (-(j : ℤ))) Cm) (e1 : Bp = Cp) (e2 : Bm = Cm) :
    ∀ y ∈ Set.range q,
      Tendsto (fun N : ℕ => passExcess ω y (p (-(N : ℤ))) (p N)) atTop (𝓝 0) := by
  rw [e1] at hBp
  rw [e2] at hBm
  rintro y ⟨m, rfl⟩
  -- the common limiting excess `D = Cm + Cp` is a cocycle
  have hcoc : ∀ x y z : ℤ × ℤ,
      Cm x z + Cp x z = (Cm x y + Cp x y) + (Cm y z + Cp y z) := fun x y z => by
    rw [R418.isBusemann_add hCm x y z, R418.isBusemann_add hCp x y z]
    ring
  have hself : ∀ x : ℤ × ℤ, Cm x x + Cp x x = 0 := fun x => by
    have := hcoc x x x
    linarith
  -- the excess of `q` through its own vertex `q m` is eventually zero, so `D (q m) (q 0) = 0`
  have ha : Cm (q m) (q 0) + Cp (q m) (q 0) = 0 := by
    have ht := ((part_one hq (q m)).2 Cp Cm hCp hCm).1
    have h0 : Tendsto (fun N : ℕ => passExcess ω (q m) (q (-(N : ℤ))) (q N)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨m.natAbs, fun N hN =>
        (passExcess_eq_zero_of_isBigeodesic hq m (by omega)).symm⟩)
    exact tendsto_nhds_unique ht h0
  -- both `D (q 0) (p 0)` and `D (p 0) (q 0)` are nonnegative and they sum to zero
  have hb : 0 ≤ Cm (q 0) (p 0) + Cp (q 0) (p 0) :=
    ((part_one hp (q 0)).2 Cp Cm hBp hBm).2
  have hc : 0 ≤ Cm (p 0) (q 0) + Cp (p 0) (q 0) :=
    ((part_one hq (p 0)).2 Cp Cm hCp hCm).2
  have hd := hcoc (q 0) (p 0) (q 0)
  have hs := hself (q 0)
  have hz : Cm (q 0) (p 0) + Cp (q 0) (p 0) = 0 := by linarith
  have hy : Cm (q m) (p 0) + Cp (q m) (p 0) = 0 := by
    have := hcoc (q m) (q 0) (p 0)
    linarith
  have ht := ((part_one hp (q m)).2 Cp Cm hBp hBm).1
  rwa [hy] at ht

end AhlbergHoffman.Ordinary.LineExcessAndArmFieldsAux
