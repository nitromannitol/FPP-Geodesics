/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Bigeo.Part2.DistinctAux

/-!
# Distinct labels: the deterministic core

If two bigeodesics `p`, `q` of `T` share their upper and lower Busemann functions, `p` is a bigeodesic of a
smaller configuration `E ≤ T` with the same weights on its edges, and `E` is lower than `T` by `Δ > 0`
on an edge of `q`, we reach a contradiction. The two facts about Busemann functions it uses are hypotheses.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace AhlbergHoffman.Bigeo.Part2

theorem isBusemann_antisymm {ω : Config} {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (h : IsBusemann ω g B) (x y : ℤ × ℤ) : B x y = - B y x := by
  have h1 := R418.isBusemann_add h x y x
  have h2 := R418.isBusemann_add h x x x
  linarith

theorem distinct_core
    (h21 : ∀ (ω : Config) (g : ℤ → ℤ × ℤ), IsBigeodesic ω g →
      ∀ (Bp Bm : ℤ × ℤ → ℤ × ℤ → ℝ), IsBusemann ω (upperArm g) Bp → IsBusemann ω (lowerArm g) Bm →
        ∀ w : ℤ × ℤ, Bp (g 0) w + Bm (g 0) w ≤ 0)
    (h22 : ∀ (ω : Config) (g : ℤ → ℤ × ℤ), IsBigeodesic ω g →
      ∀ (m : ℤ) (B : ℤ × ℤ → ℤ × ℤ → ℝ),
        (IsBusemann ω (upperArm fun n => g (n + m)) B ↔ IsBusemann ω (upperArm g) B) ∧
          (IsBusemann ω (lowerArm fun n => g (n + m)) B ↔ IsBusemann ω (lowerArm g) B))
    (T E : Config) (hle : ∀ e, E e ≤ T e) {p q : ℤ → ℤ × ℤ}
    (hpE : IsBigeodesic E p) (hpT : IsBigeodesic T p) (hqT : IsBigeodesic T q)
    (hpe : ∀ (n : ℤ) (e : Edge), (e : Sym2 (ℤ × ℤ)) = s(p n, p (n + 1)) → T e = E e)
    (hup : ∀ B B' : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann T (upperArm p) B → IsBusemann T (upperArm q) B' →
      B = B')
    (hlow : ∀ B B' : ℤ × ℤ → ℤ × ℤ → ℝ, IsBusemann T (lowerArm p) B → IsBusemann T (lowerArm q) B' →
      B = B')
    (n : ℕ) (e : Edge) (he : (e : Sym2 (ℤ × ℤ)) = s(q n, q (n + 1))) (Δ : ℝ) (hΔ : 0 < Δ)
    (hEe : (E e : ℝ) + Δ ≤ T e) : False := by
  obtain ⟨Bp, hBp⟩ := R418.exists_isBusemann T (isRay_upperArm hpT)
  obtain ⟨Bm, hBm⟩ := R418.exists_isBusemann T (isRay_lowerArm hpT)
  obtain ⟨Bq, hBq⟩ := R418.exists_isBusemann T (isRay_upperArm hqT)
  obtain ⟨Bq', hBq'⟩ := R418.exists_isBusemann T (isRay_lowerArm hqT)
  have hBpq : Bp = Bq := hup _ _ hBp hBq
  have hBmq : Bm = Bq' := hlow _ _ hBm hBq'
  subst hBpq hBmq
  -- the sum of the Busemann functions vanishes at `u = q n`
  have hs1 : Bp (p 0) (q n) + Bm (p 0) (q n) ≤ 0 := h21 T p hpT Bp Bm hBp hBm _
  have hq' : IsBigeodesic T (fun i => q (i + (n : ℤ))) := by
    intro i
    have := hqT (i + n)
    have hfun : (fun k : ℕ => q (i + (n : ℤ) + k)) = fun k : ℕ => q (i + k + (n : ℤ)) := by
      funext k; congr 1; ring
    rw [hfun] at this
    exact this
  have hs2 := h21 T _ hq' Bp Bm ((h22 T q hqT n Bp).1.2 hBq) ((h22 T q hqT n Bm).2.2 hBq') (p 0)
  simp only [zero_add] at hs2
  have a1 := isBusemann_antisymm hBp (p 0) (q n)
  have a2 := isBusemann_antisymm hBm (p 0) (q n)
  have hsum : Bp (p 0) (q n) + Bm (p 0) (q n) = 0 := by linarith
  -- the raised edge
  have hstep : (passageTime T (q n) (q (n + 1)) : ℝ) = T e := by
    have := passageTime_ray_step (isRay_upperArm hqT) n e (by simpa [upperArm] using he)
    simpa [upperArm] using this
  have hcal : Bp (q n) (q (n + 1)) = passageTime T (q n) (q (n + 1)) := by
    have := R418.isBusemann_calibration hBq (isRay_upperArm hqT) (Nat.le_succ n)
    simpa [upperArm] using this
  have hadd : Bp (p 0) (q ((n : ℤ) + 1)) = Bp (p 0) (q n) + Bp (q n) (q ((n : ℤ) + 1)) :=
    R418.isBusemann_add hBp _ (q n) _
  have hL : Tendsto (fun N : ℕ => (passageTime T (q n) (p (-(N : ℤ))) : ℝ) -
      passageTime T (p 0) (p (-(N : ℤ)))) atTop (𝓝 (Bm (q n) (p 0))) := by
    simpa [lowerArm] using hBm (q n) (p 0)
  have hU : Tendsto (fun N : ℕ => (passageTime T (q ((n : ℤ) + 1)) (p N) : ℝ) -
      passageTime T (p 0) (p N)) atTop (𝓝 (Bp (q ((n : ℤ) + 1)) (p 0))) := by
    simpa [upperArm] using hBp (q ((n : ℤ) + 1)) (p 0)
  have hlim := (hL.add hU).add_const (T e : ℝ)
  have hval : Bm (q n) (p 0) + Bp (q ((n : ℤ) + 1)) (p 0) + (T e : ℝ) = 0 := by
    have b1 := isBusemann_antisymm hBm (q n) (p 0)
    have b2 := isBusemann_antisymm hBp (q ((n : ℤ) + 1)) (p 0)
    linarith
  rw [hval] at hlim
  have hge : ∀ N : ℕ, Δ ≤ ((passageTime T (q n) (p (-(N : ℤ))) : ℝ) -
      passageTime T (p 0) (p (-(N : ℤ)))) + ((passageTime T (q ((n : ℤ) + 1)) (p N) : ℝ) -
      passageTime T (p 0) (p N)) + (T e : ℝ) := by
    intro N
    have hvia := passageTime_le_via_edge E T hle e he Δ hEe (p (-(N : ℤ))) (p N)
    have hseg : (passageTime T (p (-(N : ℤ))) (p N) : ℝ) ≤ passageTime E (p (-(N : ℤ))) (p N) := by
      have := passageTime_le_of_eq_on_ray (E := E) (T := T) (g := fun k : ℕ => p (-(N : ℤ) + k))
        (hpE (-(N : ℤ))) (fun j e' hej => by
          have h1 : (-(N : ℤ) + ((j + 1 : ℕ) : ℤ)) = -(N : ℤ) + j + 1 := by push_cast; ring
          simp only [h1] at hej
          exact hpe _ e' hej) (2 * N)
      have e0 : (-(N : ℤ) + ((0 : ℕ) : ℤ)) = -(N : ℤ) := by simp
      have e2 : (-(N : ℤ) + ((2 * N : ℕ) : ℤ)) = N := by push_cast; ring
      simp only [e0, e2] at this
      exact this
    have hD := Part1.passageTime_bigeodesic_add hpT N N
    have c1 := R418.passageTime_comm T (p (-(N : ℤ))) (q n)
    have c2 := R418.passageTime_comm T (p (-(N : ℤ))) (p 0)
    linarith
  have := ge_of_tendsto' hlim hge
  linarith

end AhlbergHoffman.Bigeo.Part2
