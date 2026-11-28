/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartD.Route.DefectLong.DEFL6.Joining
public import AhlbergHoffman.Bridge.Shift

/-!
# Restricted Busemann functions: algebra, coalescing rays and translation

Additivity of `IsSiteBusemann`, invariance under change of coalescing ray, and covariance under
the shifts by multiples of the tangent of the half-plane (needed for the equality of restricted Busemann
functions on the joining).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.A2.PartD

theorem dl_bdrySite_add (n t : ℤ × ℤ) (j m : ℤ) :
    bdrySite n t j + m • tangent n = bdrySite n t (j + m) := by
  simp only [bdrySite, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  constructor <;> ring

theorem dl_mem_fwdHalfPlane_add (n t : ℤ × ℤ) (m : ℤ) (x : ℤ × ℤ) :
    x + m • tangent n ∈ fwdHalfPlane n t ↔ x ∈ fwdHalfPlane n t := by
  simp only [fwdHalfPlane, halfPlane, mem_ofPred_eq, tangent, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor <;> intro h <;> nlinarith

theorem dl_latticeShift_eq (z : ℤ × ℤ) (ω : Config) : latticeShift z ω = ω ∘ Bridge.edgeShift z := by
  funext e
  apply congrArg ω
  apply Subtype.ext
  rfl

theorem dl_walkCost_latticeShift (z : ℤ × ℤ) (ω : Config) {u v : ℤ × ℤ} (p : grid.Walk u v) :
    walkCost (latticeShift z ω) p =
      walkCost ω (Bridge.walkEquivOfIso (Bridge.shiftIso z) u v p) := by
  rw [dl_latticeShift_eq]
  exact Bridge.walkCost_comp_edgeShift ω z p

theorem dl_passageTimeIn_latticeShift (z : ℤ × ℤ) (ω : Config) (H : Set (ℤ × ℤ))
    (hH : ∀ w, w + z ∈ H ↔ w ∈ H) (x y : ℤ × ℤ) :
    passageTimeIn (latticeShift z ω) H x y = passageTimeIn ω H (x + z) (y + z) := by
  unfold passageTimeIn
  refine Eq.trans ?_ ((Bridge.walkEquivOfIso (Bridge.shiftIso z) x y).iInf_comp
    (g := fun q : grid.Walk (x + z) (y + z) => ⨅ (_ : ∀ w ∈ q.support, w ∈ H), (walkCost ω q : ℝ≥0∞)))
  refine iInf_congr fun p => ?_
  rw [dl_walkCost_latticeShift]
  have hs := Bridge.support_walkEquivOfIso (Bridge.shiftIso z) p
  refine iInf_congr_Prop ?_ (fun _ => rfl)
  constructor
  · intro h w hw
    have hw' : w ∈ p.support.map (Bridge.shiftIso z) := hs ▸ hw
    obtain ⟨w', hw1, rfl⟩ := List.mem_map.1 hw'
    exact (hH w').2 (h w' hw1)
  · intro h w hw
    have hw' : w + z ∈ (Bridge.walkEquivOfIso (Bridge.shiftIso z) x y p).support := by
      rw [hs]; exact List.mem_map.2 ⟨w, hw, rfl⟩
    exact (hH w).1 (h _ hw')

theorem dl_busemann_add {ω : Config} {n t : ℤ × ℤ} {g : ℕ → ℤ × ℤ} {b : ℤ → ℤ → ℝ}
    (hb : IsSiteBusemann ω n t g b) (i j k : ℤ) : b i k = b i j + b j k := by
  refine tendsto_nhds_unique (hb.2 i k) ?_
  exact ((hb.2 i j).add (hb.2 j k)).congr (fun m => by ring)

theorem dl_busemann_self {ω : Config} {n t : ℤ × ℤ} {g : ℕ → ℤ × ℤ} {b : ℤ → ℤ → ℝ}
    (hb : IsSiteBusemann ω n t g b) (i : ℤ) : b i i = 0 := by
  refine tendsto_nhds_unique (hb.2 i i) ?_
  simp

theorem dl_eventually_of_coalesce {P : ℤ × ℤ → Prop} {g h : ℕ → ℤ × ℤ} (hc : Coalesce g h)
    (hg : ∀ᶠ k in atTop, P (g k)) : ∀ᶠ k in atTop, P (h k) := by
  obtain ⟨a, c, hac⟩ := hc
  obtain ⟨N, hN⟩ := eventually_atTop.1 hg
  refine eventually_atTop.2 ⟨N + c, fun k hk => ?_⟩
  have e : h k = g (a + (k - c)) := by
    rw [hac (k - c)]; congr 1; omega
  rw [e]; exact hN _ (by omega)

theorem dl_tendsto_of_coalesce {β : Type*} {F : ℤ × ℤ → β} {g h : ℕ → ℤ × ℤ} {l : Filter β}
    (hc : Coalesce g h) (ht : Tendsto (fun k => F (g k)) atTop l) :
    Tendsto (fun k => F (h k)) atTop l := by
  obtain ⟨a, c, hac⟩ := hc
  have h1 : Tendsto (fun k => F (g (k + a))) atTop l :=
    ht.comp (tendsto_add_atTop_nat a)
  have h2 : Tendsto (fun k => F (h (k + c))) atTop l := by
    refine h1.congr (fun k => ?_)
    rw [add_comm k c, ← hac k, add_comm a k]
  exact (tendsto_add_atTop_iff_nat c).1 h2

theorem dl_isSiteBusemann_of_coalesce {ω : Config} {n t : ℤ × ℤ} {g h : ℕ → ℤ × ℤ}
    {b : ℤ → ℤ → ℝ} (hb : IsSiteBusemann ω n t g b) (hc : Coalesce g h) :
    IsSiteBusemann ω n t h b := by
  refine ⟨fun i => dl_eventually_of_coalesce (P := fun y =>
    passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t i) y ≠ ⊤) hc (hb.1 i), fun i j => ?_⟩
  exact dl_tendsto_of_coalesce (F := fun y =>
    (passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t i) y).toReal -
      (passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t j) y).toReal) hc (hb.2 i j)

theorem dl_isSiteBusemann_shift {ω : Config} {n t : ℤ × ℤ} {g : ℕ → ℤ × ℤ} {b : ℤ → ℤ → ℝ}
    (hb : IsSiteBusemann ω n t g b) (m : ℤ) :
    IsSiteBusemann (latticeShift (m • tangent n) ω) n t (fun k => g k - m • tangent n)
      (fun i j => b (i + m) (j + m)) := by
  have key : ∀ i k, passageTimeIn (latticeShift (m • tangent n) ω) (fwdHalfPlane n t)
      (bdrySite n t i) (g k - m • tangent n) =
      passageTimeIn ω (fwdHalfPlane n t) (bdrySite n t (i + m)) (g k) := by
    intro i k
    rw [dl_passageTimeIn_latticeShift _ ω _ (dl_mem_fwdHalfPlane_add n t m), dl_bdrySite_add,
      sub_add_cancel]
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · simp only [key]; exact hb.1 (i + m)
  · simp only [key]; exact hb.2 (i + m) (j + m)

end AhlbergHoffman.A2.PartD
