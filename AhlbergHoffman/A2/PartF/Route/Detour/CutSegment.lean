/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartF.Stmt.Detour
public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.Segments
public import AhlbergHoffman.A2.PartD.Route.FusionLowering
public import AhlbergHoffman.A2.PartD.Route.HeavyEdgesRay

/-! # Integer segments and the short output segment -/
@[expose] public section
open Set
open scoped NNReal
namespace AhlbergHoffman.A2.PartF
open PartB.CornerFlux PartC.RowVelocity PartD
namespace DetourAux

theorem integer_edge_injective {q : ℤ → Vertex} (hinj : Function.Injective q) :
    Function.Injective (fun i : ℤ => s(q i, q (i + 1))) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with h | h
  · exact hinj h.1
  · have := hinj h.1
    have := hinj h.2
    omega

theorem integer_segment_path {ω : Config} {q : ℤ → Vertex} (hbi : IsBigeodesic ω q)
    (hinj : Function.Injective q) (a b : ℤ) (hab : a ≤ b) :
    (segment hbi a b hab).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, PartC.RowVelocity.segment, SimpleGraph.Walk.support_copy, Glue.support_rayPrefix]
  exact List.nodup_range.map_on (by
    intro i _ j _ hij
    have := hinj hij
    omega)

theorem integer_segment_avoids {ω : Config} {q : ℤ → Vertex} (hbi : IsBigeodesic ω q)
    (hinj : Function.Injective q) {e : Edge} {i a b : ℤ}
    (he : s(q i, q (i + 1)) = (e : Sym2 Vertex)) (hab : a ≤ b)
    (hout : i < a ∨ b ≤ i) : (e : Sym2 Vertex) ∉ (segment hbi a b hab).edges := by
  rw [← he, SimpleGraph.Walk.mk_mem_edges_iff_exists]
  rintro ⟨k, hk, hke⟩
  rw [segment_length] at hk
  rw [segment_getVert hbi a b hab (by omega), segment_getVert hbi a b hab (by omega)] at hke
  have heq : a + (k : ℤ) = i := integer_edge_injective hinj (by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hke)
  rcases hout with h | h <;> omega

end DetourAux

theorem Route.F419 : Stmt.F419 := by
  classical
  intro L hL ω n hgeo e s hs he q hinj hbi hu
  obtain ⟨i, hie⟩ := hu
  let V : Set ℤ := {j | heavyNorm (q j) ≤ ((2 * n : ℕ) : ℤ)}
  have hfin : V.Finite := (heavyNorm_box_finite (2 * n)).preimage (s := {z : ℤ × ℤ | heavyNorm z ≤ ((2 * n : ℕ) : ℤ)}) hinj.injOn
  have hi : i ∈ V := he (q i) (by rw [← hie]; simp)
  have hi1 : i + 1 ∈ V := he (q (i + 1)) (by rw [← hie]; simp)
  let F := hfin.toFinset
  have hF : F.Nonempty := ⟨i, hfin.mem_toFinset.mpr hi⟩
  let a := F.min' hF
  let b := F.max' hF
  have ha : a ∈ V := hfin.mem_toFinset.mp (F.min'_mem hF)
  have hb : b ∈ V := hfin.mem_toFinset.mp (F.max'_mem hF)
  have hmin : ∀ j ∈ V, a ≤ j := fun j hj => F.min'_le j (hfin.mem_toFinset.mpr hj)
  have hmax : ∀ j ∈ V, j ≤ b := fun j hj => F.le_max' j (hfin.mem_toFinset.mpr hj)
  have hai : a ≤ i := hmin i hi
  have hib : i + 1 ≤ b := hmax (i + 1) hi1
  have hbound (u v : ℤ) (hu : u ∈ V) (hv : v ∈ V) (huv : u ≤ v)
      (hout : i < u ∨ v ≤ i) : ((v - u : ℤ) : ℝ) ≤ L * ((2 * n : ℕ) : ℝ) := by
    let p := segment hbi u v huv
    have hp := DetourAux.integer_segment_path hbi hinj u v huv
    have hpgeo : IsGeodesic ω p := by
      apply PartB.Transfer.isGeodesic_of_update_of_not_mem_edges hs
      · exact segment_isGeodesic hbi u v huv
      · exact DetourAux.integer_segment_avoids hbi hinj hie huv hout
    have hh := hgeo (q u) (q v) hu hv p hp hpgeo
    rw [segment_length] at hh
    have hcast : (((v - u).toNat : ℕ) : ℝ) = ((v - u : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr huv)]
    rwa [hcast] at hh
  have hleft := hbound a i ha hi hai (Or.inr le_rfl)
  have hright := hbound (i + 1) b hi1 hb hib (Or.inl (by omega))
  refine ⟨a, b, ⟨ha, ?_⟩, ⟨hb, ?_⟩, ?_, i, hai, by omega, hie⟩
  · intro j hj
    exact lt_of_not_ge fun h => (not_le_of_gt hj) (hmin j h)
  · intro j hj
    exact lt_of_not_ge fun h => (not_le_of_gt hj) (hmax j h)
  · push_cast at hleft hright ⊢
    linarith

end AhlbergHoffman.A2.PartF
