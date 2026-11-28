/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL5.RestrictedRay

/-!
# The strict comparison of Busemann differences in `T_H`

The deterministic core: the strict comparison of Busemann differences for four `T_H`-rays with two common
tails, in the restricted metric.
-/

@[expose] public section

open Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

variable {ω : Config} {H : Set (ℤ × ℤ)}

/-- The real triangle inequality for finite values of `T_H`. -/
theorem toReal_passageTimeIn_triangle {u v w : ℤ × ℤ} (h1 : passageTimeIn ω H u v ≠ ⊤)
    (h2 : passageTimeIn ω H v w ≠ ⊤) :
    (passageTimeIn ω H u w).toReal ≤ (passageTimeIn ω H u v).toReal + (passageTimeIn ω H v w).toReal := by
  rw [← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1, h2⟩) (passageTimeIn_triangle ω H u v w)

/-- Along two `T_H`-rays with a common tail the Busemann difference is constant on the tail. -/
theorem restricted_busemann_limit_eq {A A' : ℕ → ℤ × ℤ} (hA : IsRayIn ω H A) (hA' : IsRayIn ω H A')
    {x y : ℤ × ℤ} (hx : A 0 = x) (hy : A' 0 = y) {i j : ℕ} (htail : ∀ m, A (i + m) = A' (j + m))
    {B : ℝ} (hB : Tendsto (fun k => (passageTimeIn ω H x (A k)).toReal -
      (passageTimeIn ω H y (A k)).toReal) atTop (𝓝 B)) :
    B = (passageTimeIn ω H x (A i)).toReal - (passageTimeIn ω H y (A i)).toReal := by
  refine tendsto_nhds_unique hB (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop i] with k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 := hA.passageTimeIn_add 0 i m
  have h2 := hA'.passageTimeIn_add 0 j m
  simp only [zero_add] at h1 h2
  rw [hx] at h1
  rw [hy] at h2
  have h0 : A' j = A i := by simpa using (htail 0).symm
  rw [h0, ← htail m] at h2
  have hD : passageTimeIn ω H (A i) (A (i + m)) ≠ ⊤ := by
    simpa using hA.passageTimeIn_ne_top i m
  have hx1 : passageTimeIn ω H x (A i) ≠ ⊤ := by
    simpa [hx] using hA.passageTimeIn_ne_top 0 i
  have hy1 : passageTimeIn ω H y (A i) ≠ ⊤ := by
    have := hA'.passageTimeIn_ne_top 0 j
    rw [hy] at this
    simpa [Nat.zero_add, ← h0] using this
  rw [h1, h2, ENNReal.toReal_add hx1 hD, ENNReal.toReal_add hy1 hD]
  ring

/-- **The strict comparison display in `T_H`.** -/
theorem restricted_strict_compare_core (hpos : ∀ e : Edge, 0 < ω e)
    (hne : ∀ (u v : ℤ × ℤ) (p q : grid.Walk u v), p.IsPath → q.IsPath → p ≠ q →
      walkCost ω p ≠ walkCost ω q)
    {x y : ℤ × ℤ} {Ax Ay Hx Hy : ℕ → ℤ × ℤ} (hAx : IsRayIn ω H Ax) (hAy : IsRayIn ω H Ay)
    (hHx : IsRayIn ω H Hx) (hHy : IsRayIn ω H Hy) (hx0 : Ax 0 = x) (hy0 : Ay 0 = y)
    (hx0' : Hx 0 = x) (hy0' : Hy 0 = y) (hA : Coalesce Ax Ay) (hH : Coalesce Hx Hy) {BA BH : ℝ}
    (hBA : Tendsto (fun k => (passageTimeIn ω H x (Ax k)).toReal -
      (passageTimeIn ω H y (Ax k)).toReal) atTop (𝓝 BA))
    (hBH : Tendsto (fun k => (passageTimeIn ω H x (Hx k)).toReal -
      (passageTimeIn ω H y (Hx k)).toReal) atTop (𝓝 BH))
    {a c : ℕ} (hmeet : Ax a = Hy c) :
    0 < BA - BH ∨ ((∃ m, Ay m = Ax a) ∧ ∃ m, Hx m = Ax a) := by
  obtain ⟨ia, ja, hAt⟩ := hA
  obtain ⟨ib, jb, hHt⟩ := hH
  -- enlarge the tail indices so that they dominate the meeting indices
  have hAt' : ∀ m, Ax ((ia + a) + m) = Ay ((ja + a) + m) := fun m => by
    have := hAt (a + m); rwa [← Nat.add_assoc, ← Nat.add_assoc] at this
  have hHt' : ∀ m, Hx ((ib + c) + m) = Hy ((jb + c) + m) := fun m => by
    have := hHt (c + m); rwa [← Nat.add_assoc, ← Nat.add_assoc] at this
  set I := ia + a with hI
  set J := ja + a with hJ
  set I' := ib + c with hI'
  set J' := jb + c with hJ'
  have hIa : a ≤ I := by omega
  have hJ'c : c ≤ J' := by omega
  set z := Ax a with hz
  have hBA' := restricted_busemann_limit_eq hAx hAy hx0 hy0 hAt' hBA
  have hBH' := restricted_busemann_limit_eq hHx hHy hx0' hy0' hHt' hBH
  have hv : Ax I = Ay J := by simpa using hAt' 0
  have hw : Hx I' = Hy J' := by simpa using hHt' 0
  -- finiteness
  have fxz : passageTimeIn ω H x z ≠ ⊤ := by
    have := hAx.passageTimeIn_ne_top 0 a; simpa [hx0, hz] using this
  have fzv : passageTimeIn ω H z (Ax I) ≠ ⊤ := by
    have := hAx.passageTimeIn_ne_top a (I - a)
    rwa [Nat.add_sub_cancel' hIa] at this
  have fyz : passageTimeIn ω H y z ≠ ⊤ := by
    have := hHy.passageTimeIn_ne_top 0 c; rw [hy0'] at this; simpa [hmeet] using this
  have fzw : passageTimeIn ω H z (Hy J') ≠ ⊤ := by
    have := hHy.passageTimeIn_ne_top c (J' - c)
    rw [Nat.add_sub_cancel' hJ'c] at this; simpa [hmeet] using this
  have fxw : passageTimeIn ω H x (Hy J') ≠ ⊤ := by
    have := hHx.passageTimeIn_ne_top 0 I'; rw [hx0'] at this; rw [← hw]; simpa using this
  have fyv : passageTimeIn ω H y (Ax I) ≠ ⊤ := by
    have := hAy.passageTimeIn_ne_top 0 J; rw [hy0] at this; rw [hv]; simpa using this
  have fxv : passageTimeIn ω H x (Ax I) ≠ ⊤ := by
    have := hAx.passageTimeIn_ne_top 0 I; rw [hx0] at this; simpa using this
  have fyw : passageTimeIn ω H y (Hy J') ≠ ⊤ := by
    have := hHy.passageTimeIn_ne_top 0 J'; rw [hy0'] at this; simpa using this
  -- additivity along the rays
  have hxs : passageTimeIn ω H x (Ax I) = passageTimeIn ω H x z + passageTimeIn ω H z (Ax I) := by
    have := hAx.passageTimeIn_add 0 a (I - a)
    simp only [zero_add, Nat.add_sub_cancel' hIa] at this
    rwa [hx0] at this
  have hys : passageTimeIn ω H y (Hy J') = passageTimeIn ω H y z + passageTimeIn ω H z (Hy J') := by
    have := hHy.passageTimeIn_add 0 c (J' - c)
    simp only [zero_add, Nat.add_sub_cancel' hJ'c] at this
    rw [hy0'] at this
    simpa [hmeet] using this
  have hxs' := congrArg ENNReal.toReal hxs
  have hys' := congrArg ENNReal.toReal hys
  rw [ENNReal.toReal_add fxz fzv] at hxs'
  rw [ENNReal.toReal_add fyz fzw] at hys'
  rw [hw] at hBH'
  have t1 := toReal_passageTimeIn_triangle (ω := ω) (H := H) fyz fzv
  have t2 := toReal_passageTimeIn_triangle (ω := ω) (H := H) fxz fzw
  have hd : BA - BH =
      ((passageTimeIn ω H y z).toReal + (passageTimeIn ω H z (Ax I)).toReal -
        (passageTimeIn ω H y (Ax I)).toReal) +
      ((passageTimeIn ω H x z).toReal + (passageTimeIn ω H z (Hy J')).toReal -
        (passageTimeIn ω H x (Hy J')).toReal) := by
    rw [hBA', hBH', hxs']
    rw [hys']
    ring
  by_cases hp : 0 < BA - BH
  · exact Or.inl hp
  right
  have d1 : (passageTimeIn ω H y (Ax I)).toReal =
      (passageTimeIn ω H y z).toReal + (passageTimeIn ω H z (Ax I)).toReal := by
    linarith only [hd, hp, t1, t2]
  have d2 : (passageTimeIn ω H x (Hy J')).toReal =
      (passageTimeIn ω H x z).toReal + (passageTimeIn ω H z (Hy J')).toReal := by
    linarith only [hd, hp, t1, t2]
  rw [← ENNReal.toReal_add fyz fzv] at d1
  rw [← ENNReal.toReal_add fxz fzw] at d2
  have e1 := (ENNReal.toReal_eq_toReal_iff' fyv (ENNReal.add_ne_top.2 ⟨fyz, fzv⟩)).1 d1
  have e2 := (ENNReal.toReal_eq_toReal_iff' fxw (ENNReal.add_ne_top.2 ⟨fxz, fzw⟩)).1 d2
  constructor
  · obtain ⟨q, hq, hqm, hqs⟩ := hAy.exists_walk 0 J hy0 (by simpa using hv.symm)
    obtain ⟨p1, hp1, hp1m, -⟩ := hHy.exists_walk 0 c (v := z) hy0' (by rw [zero_add]; exact hmeet.symm)
    obtain ⟨p2, hp2, hp2m, -⟩ := hAx.exists_walk a (I - a) (u := z) (v := Ax I) rfl
      (by rw [Nat.add_sub_cancel' hIa])
    have := mem_support_of_split hpos hne hq hp1 hp2 hqm hp1m hp2m e1.symm
    obtain ⟨j, -, hj⟩ := hqs z this
    exact ⟨j, by simpa using hj⟩
  · obtain ⟨q, hq, hqm, hqs⟩ := hHx.exists_walk 0 I' hx0' (by simpa using hw)
    obtain ⟨p1, hp1, hp1m, -⟩ := hAx.exists_walk 0 a (v := z) hx0 (by rw [zero_add])
    obtain ⟨p2, hp2, hp2m, -⟩ := hHy.exists_walk c (J' - c) (u := z) (v := Hy J') hmeet.symm
      (by rw [Nat.add_sub_cancel' hJ'c])
    have := mem_support_of_split hpos hne hq hp1 hp2 hqm hp1m hp2m e2.symm
    obtain ⟨j, -, hj⟩ := hqs z this
    exact ⟨j, by simpa using hj⟩

end AhlbergHoffman.A2.PartD
