/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.OneCornerCrossing
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.Infra.RayGlue
public import AhlbergHoffman.R418.Rayb.Supporting

/-!
# Proper crossing orbits and the positive velocity system

Escaping geodesic rays exclude a positive period.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartF

open PartB.CornerFlux PartB.CornerFlux.Contour OneCorner

theorem Route.F103 (hF102 : Stmt.F102) (hF139 : Stmt.F139)
    (hF140 : Stmt.F140) : Stmt.F103 := by
  intro P _ hP C hC r₁ r₂ hr₁ hr₂
  filter_upwards [hF102 P hP hC hr₁ hr₂, ae_isMetricConfig P hP,
    (hC r₁ hr₁).1.1.2.1, (hC r₂ hr₂).1.1.2.1] with ω hmon hω hg₁ hg₂
  intro ξ henv hξ
  have hperiod : ∀ m n : ℤ, m < n → crossAt (level C r₁ r₂) ξ m ≠
      crossAt (level C r₁ r₂) ξ n := by
    intro m n hmn heq
    let ζ := crossAt (level C r₁ r₂) ξ m
    have hz := (hF139 (level C r₁ r₂) hξ).1 m
    have hζω : ζ.ω = ω := hz.2.1.trans henv
    have hhigh : ζ.s < level C r₁ r₂ ω (xMinus (level C r₁ r₂) ζ 0) := by
      have hh : ζ.s < level C r₁ r₂ ζ.ω (xMinus (level C r₁ r₂) ζ 0) := hz.1.2.1
      simpa only [hζω] using hh
    have hlow : level C r₁ r₂ ω (xPlus (level C r₁ r₂) ζ 0) < ζ.s := by
      have hh : level C r₁ r₂ ζ.ω (xPlus (level C r₁ r₂) ζ 0) < ζ.s := hz.1.2.2
      simpa only [hζω] using hh
    have hd : 0 < (n - m).toNat := by omega
    have hiter := (hF139 (level C r₁ r₂) hξ).2.1 m (n - m).toNat
    have hind : m + ((n - m).toNat : ℤ) = n := by omega
    rw [hind, ← heq] at hiter
    apply hF140 (level C r₁ r₂) hz.1
      (hg₂ (xMinus (level C r₁ r₂) ζ 0)).1
      (hg₁ (xPlus (level C r₁ r₂) ζ 0)).1
      (Glue.isRay_planar hω.1 (hg₂ _).2)
      (Glue.isRay_planar hω.1 (hg₁ _).2) (d := (n - m).toNat) ?_ ?_ hd hiter.symm
    · change ∀ k, ζ.s < level C r₁ r₂ ζ.ω _
      rw [hζω]
      exact (hmon _).2.2.1 ζ.s hhigh
    · change ∀ k, level C r₁ r₂ ζ.ω _ < ζ.s
      rw [hζω]
      exact (hmon _).2.2.2 ζ.s hlow
  have hinj : Function.Injective (crossAt (level C r₁ r₂) ξ) := by
    intro m n heq
    rcases lt_trichotomy m n with h | h | h
    · exact False.elim (hperiod m n h heq)
    · exact h
    · exact False.elim (hperiod n m h heq.symm)
  exact ⟨hinj, fun m n h => hinj ((hF139 (level C r₁ r₂) hξ).2.2 m n h)⟩

namespace OneCornerCrossingAux

theorem corner_injective_cell (i : Fin 4) : Function.Injective (fun q : Vertex => corner q i) := by
  intro q q' h
  obtain ⟨a, b⟩ := q
  obtain ⟨a', b'⟩ := q'
  fin_cases i <;> simp [corner] at h ⊢ <;> omega

theorem endpoint_tendsto_cofinite {f : ℤ → Vertex} {i : ℤ → Fin 4}
    (h : Function.Injective (fun n => (f n, i n))) : Tendsto f cofinite cofinite := by
  intro s hs
  change {n | f n ∈ s} ∈ cofinite
  rw [mem_cofinite] at hs ⊢
  have hf := ((hs.prod (finite_univ : (univ : Set (Fin 4)).Finite))).preimage h.injOn
  simpa only [preimage, mem_prod, mem_compl_iff, mem_univ, and_true, compl_ofPred] using hf

end OneCornerCrossingAux

theorem Route.F104 (hF103 : Stmt.F103) : Stmt.F104 := by
  intro P _ hP C hC r₁ r₂ hr₁ hr₂
  filter_upwards [hF103 P hP hC hr₁ hr₂] with ω hω
  intro ξ henv hξ
  have he := (hω ξ henv hξ).2
  have hm : Function.Injective (fun n =>
      (xMinus (level C r₁ r₂) ξ n, (crossAt (level C r₁ r₂) ξ n).i)) := by
    intro m n h
    have hi : (crossAt (level C r₁ r₂) ξ m).i =
        (crossAt (level C r₁ r₂) ξ n).i := congrArg Prod.snd h
    have hx := congrArg (fun p : Vertex × Fin 4 => p.1) h
    change corner _ _ = corner _ _ at hx
    rw [hi] at hx
    have hq := OneCornerCrossingAux.corner_injective_cell
      (crossAt (level C r₁ r₂) ξ n).i hx
    apply he m n
    exact Prod.ext (congrArg (fun p : Vertex × Fin 4 => p.1) h) (by simp only [xPlus, hq, hi])
  have hp : Function.Injective (fun n =>
      (xPlus (level C r₁ r₂) ξ n, (crossAt (level C r₁ r₂) ξ n).i)) := by
    intro m n h
    have hi : (crossAt (level C r₁ r₂) ξ m).i =
        (crossAt (level C r₁ r₂) ξ n).i := congrArg Prod.snd h
    have hx := congrArg (fun p : Vertex × Fin 4 => p.1) h
    change corner _ _ = corner _ _ at hx
    rw [hi] at hx
    have hq := OneCornerCrossingAux.corner_injective_cell
      ((crossAt (level C r₁ r₂) ξ n).i + 1) hx
    apply he m n
    exact Prod.ext (by simp only [xMinus, hq, hi]) (congrArg (fun p : Vertex × Fin 4 => p.1) h)
  rw [cocompact_eq_cofinite]
  exact ⟨R418.tendsto_norm_toPlane_cofinite.comp
    (OneCornerCrossingAux.endpoint_tendsto_cofinite hm),
    R418.tendsto_norm_toPlane_cofinite.comp
    (OneCornerCrossingAux.endpoint_tendsto_cofinite hp)⟩

end AhlbergHoffman.A2.PartF
