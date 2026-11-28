/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.StripLimit.Finite
public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.Segments

/-! # Finite intervals in the strip records -/

@[expose] public noncomputable section

open Set SimpleGraph MeasureTheory Filter Classical
open scoped Topology ENNReal

namespace AhlbergHoffman.A2.PartC.StripLimit

theorem dot_add (ξ x y : Vertex) : dotZ ξ (x + y) = dotZ ξ x + dotZ ξ y := by
  simp only [dotZ, Prod.fst_add, Prod.snd_add]
  ring

theorem dot_transverse (ξ : Vertex) (i : ℤ) : dotZ ξ (i • rotZ ξ) = 0 := by
  simp only [dotZ, rotZ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem abs_dot_le (ξ z : Vertex) {N : ℤ}
    (h1 : |z.1| ≤ N) (h2 : |z.2| ≤ N) :
    |dotZ ξ z| ≤ (|ξ.1| + |ξ.2|) * N := by
  calc
    |dotZ ξ z| ≤ |ξ.1 * z.1| + |ξ.2 * z.2| := abs_add_le _ _
    _ = |ξ.1| * |z.1| + |ξ.2| * |z.2| := by rw [abs_mul, abs_mul]
    _ ≤ |ξ.1| * N + |ξ.2| * N := add_le_add
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ = (|ξ.1| + |ξ.2|) * N := by ring

theorem centered_interval {u v : Vertex} (p : grid.Walk u v) (j : ℕ)
    (a : ℤ) (m : ℕ) (ha : 0 ≤ (j : ℤ) + a)
    (hb : (j : ℤ) + a + m ≤ p.length) :
    ∃ q : grid.Walk (centeredFiniteWalk p j a) (centeredFiniteWalk p j (a + m)),
      q.length = m ∧
      (∀ t ≤ m, q.getVert t = centeredFiniteWalk p j (a + t)) ∧
      (∀ ω, IsGeodesic ω p → IsGeodesic ω q) ∧
      q.support ⊆ p.support ∧ q.edges ⊆ p.edges := by
  let b := ((j : ℤ) + a).toNat
  have hbc : (b : ℤ) = (j : ℤ) + a := Int.toNat_of_nonneg ha
  have hbm : b + m ≤ p.length := by omega
  have hidx (t : ℕ) : ((j : ℤ) + (a + t)).toNat = b + t := by omega
  have hm (t : ℕ) : centeredFiniteWalk p j (a + t) = p.getVert (b + t) := by
    rw [centeredFiniteWalk_eq_getVert p j (by omega), hidx]
  have h0 : p.getVert b = centeredFiniteWalk p j a := by simpa only [Nat.cast_zero,
    add_zero, Nat.add_zero] using (hm 0).symm
  let q := (finiteGeodesicSegment p b (b + m) (by omega)).copy h0 (hm m).symm
  have hq : ∀ t ≤ m, q.getVert t = centeredFiniteWalk p j (a + t) := by
    intro t ht
    rw [Walk.getVert_copy, finiteGeodesicSegment_getVert p (by omega) (by omega)]
    exact (hm t).symm
  refine ⟨q, ?_, hq, ?_, ?_, ?_⟩
  · rw [Walk.length_copy, finiteGeodesicSegment_length (by omega) hbm]
    omega
  · intro ω hp
    exact isGeodesic_copy _ _ (isGeodesic_finiteGeodesicSegment hp (by omega))
  · intro x hx
    simp only [q, finiteGeodesicSegment, Walk.support_copy] at hx
    rw [Walk.support_take, Walk.drop_support_eq_support_drop_min] at hx
    exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
  · intro e he
    simp only [q, finiteGeodesicSegment, Walk.edges_copy] at he
    rw [Walk.edges_take, Walk.edges_drop] at he
    exact List.mem_of_mem_drop (List.mem_of_mem_take he)

theorem pointed_lengths {ξ u v : Vertex} (d : PointedWalk u v) (N : ℕ)
    (hu : dotZ ξ u < -((|ξ.1| + |ξ.2|) * N))
    (hv : (|ξ.1| + |ξ.2|) * N < dotZ ξ v) :
    N ≤ (d.1.2 : ℕ) ∧ N ≤ d.1.1.length - d.1.2 := by
  let p := d.1.1
  let j : ℕ := d.1.2
  have hj : j ≤ p.length := by dsimp [j, p]; omega
  have hr : p.getVert j = 0 := d.2
  have hl := supDist_le_walkLength (p.take j)
  have hh := supDist_le_walkLength (p.drop j)
  simp only [Walk.take_length, min_eq_left hj, hr, zero_sub,
    Prod.fst_neg, Prod.snd_neg, abs_neg] at hl
  simp only [Walk.drop_length, hr, sub_zero] at hh
  have hC : 0 ≤ |ξ.1| + |ξ.2| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hdu := abs_dot_le ξ u (le_trans (le_max_left _ _) hl)
    (le_trans (le_max_right _ _) hl)
  have hdv := abs_dot_le ξ v (le_trans (le_max_left _ _) hh)
    (le_trans (le_max_right _ _) hh)
  change N ≤ j ∧ N ≤ p.length - j
  constructor
  · by_contra h
    have hjN : (j : ℤ) ≤ N := by omega
    have hmult := mul_le_mul_of_nonneg_left hjN hC
    have hd := neg_le_abs (dotZ ξ u)
    omega
  · by_contra h
    have hjN : ((p.length - j : ℕ) : ℤ) ≤ N := by omega
    have hmult := mul_le_mul_of_nonneg_left hjN hC
    have hd := le_abs_self (dotZ ξ v)
    omega

def translateWalk (z : Vertex) {u v : Vertex} (p : grid.Walk u v) :
    grid.Walk (u + z) (v + z) := Bridge.walkEquivOfIso (Bridge.shiftIso z) u v p

theorem translateWalk_getVert (z : Vertex) {u v : Vertex} (p : grid.Walk u v) (n : ℕ) :
    (translateWalk z p).getVert n = p.getVert n + z := by
  exact Walk.getVert_map _ p n

theorem translateWalk_length (z : Vertex) {u v : Vertex} (p : grid.Walk u v) :
    (translateWalk z p).length = p.length := Walk.length_map _ p

theorem translateWalk_support (z : Vertex) {u v : Vertex} (p : grid.Walk u v) :
    (translateWalk z p).support = p.support.map (fun x => x + z) := Walk.support_map _ p

theorem centered_translateWalk (z : Vertex) {u v : Vertex} (p : grid.Walk u v) (j : ℕ)
    (n : ℤ) : centeredFiniteWalk (translateWalk z p) j n = centeredFiniteWalk p j n + z := by
  unfold centeredFiniteWalk
  split_ifs <;> exact translateWalk_getVert z p _

theorem translateWalk_geodesic (z : Vertex) {ω : Config} {u v : Vertex} {p : grid.Walk u v}
    (hp : IsGeodesic (latticeShift z ω) p) : IsGeodesic ω (translateWalk z p) := by
  change walkCost (ω ∘ Bridge.edgeShift z) p = passageTime (ω ∘ Bridge.edgeShift z) u v at hp
  rw [Bridge.walkCost_comp_edgeShift, Bridge.passageTime_comp_edgeShift] at hp
  exact hp

theorem active_lift_spec {ξ u v : Vertex} {ω : Config} {i : ℤ}
    (hi : i ∈ active (lift ξ u v ω)) :
    ∃ (p : grid.Walk (u + i • rotZ ξ) (v + i • rotZ ξ)) (j : ℕ),
      j ≤ p.length ∧ p.IsPath ∧ IsGeodesic ω p ∧ p.getVert j = i • rotZ ξ ∧
      (∀ z ∈ p.support, z ∈ strip ξ u v) ∧
      (∀ n, path (rotZ ξ) (lift ξ u v ω) i n = centeredFiniteWalk p j n) ∧
      ∀ N : ℕ, dotZ ξ u < -((|ξ.1| + |ξ.2|) * N) →
        (|ξ.1| + |ξ.2|) * N < dotZ ξ v → N ≤ j ∧ N ≤ p.length - j := by
  let ω' := latticeShift (i • rotZ ξ) ω
  have hs := selected_spec ξ u v ω'
  cases he : selected ξ u v ω' with
  | none =>
    have hn : (baseRecord ξ u v ω').1 = true := hi
    simp only [baseRecord, he, encode, Bool.false_eq_true] at hn
  | some d =>
    have hd : Good ξ u v ω' d := by simpa only [he, Selects] using hs
    let p := translateWalk (i • rotZ ξ) d.1.1
    refine ⟨p, d.1.2, ?_, ?_, translateWalk_geodesic _ hd.2.1, ?_, ?_, ?_, ?_⟩
    · simpa only [p, translateWalk_length] using
        (show (d.1.2 : ℕ) ≤ d.1.1.length by omega)
    · exact (Bridge.isPath_walkEquivOfIso _ _).2 hd.1
    · rw [translateWalk_getVert, d.2, zero_add]
    · intro z hz
      change z ∈ (translateWalk (i • rotZ ξ) d.1.1).support at hz
      rw [translateWalk_support] at hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
      have hy' := hd.2.2 y hy
      change dotZ ξ u ≤ dotZ ξ (y + i • rotZ ξ) ∧
        dotZ ξ (y + i • rotZ ξ) ≤ dotZ ξ v
      rwa [dot_add, dot_transverse, add_zero]
    · intro n
      change i • rotZ ξ + (baseRecord ξ u v ω').2.1 n = _
      rw [baseRecord, he, encode, centered_translateWalk]
      exact add_comm _ _
    · intro N hu hv
      simpa only [p, translateWalk_length] using
        pointed_lengths d N hu hv

end AhlbergHoffman.A2.PartC.StripLimit
