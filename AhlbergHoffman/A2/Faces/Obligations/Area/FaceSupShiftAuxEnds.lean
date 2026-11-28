/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceSupShiftAux
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Cocycle
public import AhlbergHoffman.A2.PartA.EndCongrAux
public import AhlbergHoffman.A2.PartA.EndTranslateAux
public import AhlbergHoffman.A2.PartA.NonAlternationAuxOrder

/-!
# Translated members of a covariant collection of ends

Part II, Section 5.1. If a member `j` of the shifted collection is the translate by `-z`
of a member `i` of the original one, then

* its Busemann potential from the origin is the translate of that of `i` plus a constant
  (`faceSupShift_busemann`);
* the order of ends and non-coalescence are the same for the two (`faceSupShift_isCCWEndList_iff`);
* hence a list of members of the shifted collection and the corresponding list of members of the
  original one have the same counterclockwise property and the same list sums
  (`faceSupShift_transfer`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace AhlbergHoffman.A2.Faces

/-- The unit face with corner `c`, translated by `z`, is the unit face with corner `c + z`. -/
theorem faceSupShift_unitFace_map (c z : ℤ × ℤ) :
    (unitFace c).map (· + z) = unitFace (c + z) := by
  rw [unitFace_eq, unitFace_eq]
  simp only [List.map_cons, List.map_nil, add_right_comm _ z]

/-- The Busemann potential from the origin of a translate of a member is the translate of the
potential of the member, plus a constant. -/
theorem faceSupShift_busemann (z : ℤ × ℤ) (ω : Config) {Hi Hj : ℤ × ℤ → ℕ → ℤ × ℤ}
    {Bi Bj : ℤ × ℤ → ℤ × ℤ → ℝ} (hHi : IsRepresentedEnd ω Hi) (hBi : IsBusemann ω (Hi 0) Bi)
    (hBj : IsBusemann (latticeShift z ω) (Hj 0) Bj) (hrel : ∀ x k, Hj x k = Hi (x + z) k - z)
    (w : ℤ × ℤ) : Bj 0 w = Bi 0 (w + z) - Bi 0 z := by
  have hz : ∀ k, Hj 0 k + z = Hi z k := fun k => by rw [hrel, zero_add, sub_add_cancel]
  have hBz : IsBusemann ω (Hi z) (fun x y => Bj (x - z) (y - z)) := by
    intro x y
    refine (hBj (x - z) (y - z)).congr fun k => ?_
    rw [passageTime_latticeShift, passageTime_latticeShift, sub_add_cancel, sub_add_cancel, hz k]
  have hBz' : IsBusemann ω (Hi z) Bi := R418.IsBusemann.of_coalesce hBi (hHi.coalesce 0 z)
  have h := congrFun (congrFun (R418.isBusemann_unique hBz hBz') z) (w + z)
  simp only [sub_self, add_sub_cancel_right] at h
  have hadd := R418.isBusemann_add hBi 0 z (w + z)
  linarith

/-- The Busemann potential from the origin is dominated by the passage time. -/
theorem faceSupShift_dominated {ω : Config} {g : ℕ → ℤ × ℤ} {B : ℤ × ℤ → ℤ × ℤ → ℝ}
    (hB : IsBusemann ω g B) (x y : ℤ × ℤ) :
    |B 0 x - B 0 y| ≤ (passageTime ω x y : ℝ) := by
  have h := isDominated_of_isBusemann hB x y
  have hadd := R418.isBusemann_add hB 0 x y
  rw [show B 0 x - B 0 y = -B x y by linarith, abs_neg]
  exact h

/-- The order of ends is unchanged by replacing each of three rays by a coalescing ray. -/
theorem faceSupShift_endsCCW_congr {a a' b b' c c' : ℕ → ℤ × ℤ} (ha : Coalesce a a')
    (hb : Coalesce b b') (hc : Coalesce c c') : EndsCCW a b c ↔ EndsCCW a' b' c' := by
  have rot : ∀ {x y w : ℕ → ℤ × ℤ}, EndsCCW x y w ↔ EndsCCW y w x :=
    fun {x y w} => ⟨fun h => h.rotate, fun h => h.rotate.rotate⟩
  rw [AhlbergHoffman.A2.PartA.endsCCW_congr_coalesce_aux ha, rot,
    AhlbergHoffman.A2.PartA.endsCCW_congr_coalesce_aux hb, rot,
    AhlbergHoffman.A2.PartA.endsCCW_congr_coalesce_aux hc, rot]

/-- Translating two paths by the same vector does not change whether they coalesce. -/
theorem faceSupShift_coalesce_add_iff {g h : ℕ → ℤ × ℤ} (z : ℤ × ℤ) :
    Coalesce (fun k => g k + z) (fun k => h k + z) ↔ Coalesce g h :=
  ⟨fun ⟨i, j, hij⟩ => ⟨i, j, fun k => add_right_cancel (hij k)⟩,
    fun ⟨i, j, hij⟩ => ⟨i, j, fun k => by simp only [hij k]⟩⟩

/-- Lists of rays that correspond termwise by translation and coalescence have the same
counterclockwise property. -/
theorem faceSupShift_isCCWEndList_iff (z : ℤ × ℤ) {ω : Config} (hω : IsMetricConfig ω) {α : Type*}
    (L : List α) (ra rb : α → ℕ → ℤ × ℤ)
    (hr : ∀ a ∈ L, (fun k => ra a k + z) ∈ rays ω z ∧ rb a ∈ rays ω 0 ∧
      Coalesce (fun k => ra a k + z) (rb a)) :
    IsCCWEndList (L.map ra) ↔ IsCCWEndList (L.map rb) := by
  have hp : ∀ a ∈ L, ∀ b ∈ L, (Coalesce (ra a) (ra b) ↔ Coalesce (rb a) (rb b)) := by
    intro a ha b hb
    rw [← faceSupShift_coalesce_add_iff z]
    have h1 := (hr a ha).2.2
    have h2 := (hr b hb).2.2
    exact ⟨fun h => AhlbergHoffman.A2.PartA.coalesce_trans
        (AhlbergHoffman.A2.PartA.coalesce_symmetric h1)
        (AhlbergHoffman.A2.PartA.coalesce_trans h h2),
      fun h => AhlbergHoffman.A2.PartA.coalesce_trans h1
        (AhlbergHoffman.A2.PartA.coalesce_trans h
          (AhlbergHoffman.A2.PartA.coalesce_symmetric h2))⟩
  have ht : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L,
      (EndsCCW (ra a) (ra b) (ra c) ↔ EndsCCW (rb a) (rb b) (rb c)) := by
    intro a ha b hb c hc
    have e : ∀ a, (fun k => ra a k + z + -z) = ra a := fun a => funext fun k => by simp
    have h1 := AhlbergHoffman.A2.PartA.endsCCW_add_const_iff_of_mem_rays hω (hr a ha).1
      (hr b hb).1 (hr c hc).1 (-z)
    rw [e a, e b, e c] at h1
    exact h1.trans (faceSupShift_endsCCW_congr (hr a ha).2.2 (hr b hb).2.2 (hr c hc).2.2)
  unfold IsCCWEndList
  rw [List.pairwise_map, List.pairwise_map]
  refine and_congr (List.Pairwise.iff_of_mem fun {a b} ha hb => not_congr (hp a ha b hb)) ?_
  constructor
  · intro h i j k hij hjk hk
    have hk' : k < (L.map ra).length := by simpa using hk
    have h' := h i j k hij hjk hk'
    simp only [List.getElem_map] at h' ⊢
    exact (ht _ (List.getElem_mem _) _ (List.getElem_mem _) _ (List.getElem_mem _)).1 h'
  · intro h i j k hij hjk hk
    have hk' : k < (L.map rb).length := by simpa using hk
    have h' := h i j k hij hjk hk'
    simp only [List.getElem_map] at h' ⊢
    exact (ht _ (List.getElem_mem _) _ (List.getElem_mem _) _ (List.getElem_mem _)).2 h'

/-- Lists of members of the shifted collection and of the original collection that correspond
termwise (the member `p a` of the shifted collection is the translate by `-z` of the member `q a` of
the original one) have the same counterclockwise property and the same list sums on the corresponding
faces. -/
theorem faceSupShift_transfer (z c : ℤ × ℤ) (ω : Config) (hω : IsMetricConfig ω)
    (H : ℕ → Config → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ℕ → Config → ℤ × ℤ → ℤ × ℤ → ℝ)
    (h3 : ∀ i, IsRepresentedEnd ω (H i ω) ∧ IsBusemann ω (H i ω 0) (B i ω))
    (h3' : ∀ j, IsBusemann (latticeShift z ω) (H j (latticeShift z ω) 0)
      (B j (latticeShift z ω)))
    {α : Type*} (L : List α) (p q : α → ℕ)
    (hrel : ∀ a ∈ L, ∀ x k, H (p a) (latticeShift z ω) x k = H (q a) ω (x + z) k - z) :
    (IsCCWEndList (L.map fun a => H (p a) (latticeShift z ω) 0) ↔
        IsCCWEndList (L.map fun a => H (q a) ω 0)) ∧
      listSum (latticeShift z ω) (L.map fun a => B (p a) (latticeShift z ω) 0) (unitFace c) =
        listSum ω (L.map fun a => B (q a) ω 0) (unitFace (c + z)) := by
  refine ⟨faceSupShift_isCCWEndList_iff z hω L _ _ fun a ha => ?_, ?_⟩
  · have e : (fun k => H (p a) (latticeShift z ω) 0 k + z) = H (q a) ω z := funext fun k => by
      rw [hrel a ha 0 k, zero_add, sub_add_cancel]
    rw [e]
    exact ⟨(h3 (q a)).1.mem_rays z, (h3 (q a)).1.mem_rays 0, (h3 (q a)).1.coalesce z 0⟩
  · rw [← faceSupShift_unitFace_map]
    exact faceSupShift_listSum z ω L (fun a => B (p a) (latticeShift z ω) 0)
      (fun a => B (q a) ω 0) (fun a => -B (q a) ω 0 z)
      (fun a ha w => by
        rw [faceSupShift_busemann z ω (h3 (q a)).1 (h3 (q a)).2 (h3' (p a)) (hrel a ha) w]
        ring)
      (fun a _ x y => faceSupShift_dominated (h3 (q a)).2 x y) _

end AhlbergHoffman.A2.Faces
