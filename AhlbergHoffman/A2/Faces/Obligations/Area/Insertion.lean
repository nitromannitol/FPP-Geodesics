/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Statements.AssumptionA2
public import AhlbergHoffman.A2.Surface.IsCanonicalFamily
public import AhlbergHoffman.A2.Surface.EndsCCW
public import AhlbergHoffman.A2.Surface.Coalesce
public import AhlbergHoffman.A2.Surface.SlopeCCW
public import AhlbergHoffman.Statements.Rays
public import AhlbergHoffman.Statements.BusemannLinearTo
public import AhlbergHoffman.Statements.IsBusemann
public import AhlbergHoffman.Statements.PassageTime
public import AhlbergHoffman.A2.Core.Metric
public import AhlbergHoffman.A2.Core.Arrows
public import AhlbergHoffman.A2.Faces.Core.Interpolation
public import AhlbergHoffman.A2.Faces.Core.Colors
public import AhlbergHoffman.A2.Faces.Core.EndLists
public import AhlbergHoffman.A2.Faces.Core.Column
public import AhlbergHoffman.A2.Faces.Core.Collection
public import AhlbergHoffman.A2.Faces.Core.ShapeEvent
public import AhlbergHoffman.A2.Faces.Core.Calibration
public import AhlbergHoffman.A2.Core.Ends
public import AhlbergHoffman.A2.Faces.Obligations.Interpolation.PartsClosedWalk
public import AhlbergHoffman.A2.Faces.Obligations.Area.FaceAreaReal
public import AhlbergHoffman.A2.Faces.Obligations.Area.InsertionAux

/-!
# The insertion identity
Part II, Section 5.1 (inserting k between i and i+1 adds exactly H_F(i,k,i+1)).
-/

public section

open MeasureTheory Filter Set Topology

namespace AhlbergHoffman.A2.Faces

/-- **The insertion identity** (Part II, Section 5.1). Let `l` be a counterclockwise list of at least
two indices of a collection of represented ends and let `k` be inserted right after position `j` so that the list is
still counterclockwise. Then the list sum on a unit face increases by exactly the area `H_F(l_j, k, l_{j+1})`. -/
theorem listSum_insertIdx_sub_eq (ω : Config) (hω : IsMetricConfig ω) {ι : Type*}
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (l : List ι) (hl : IsCCWEndList (l.map fun i => H i 0)) (hm : 2 ≤ l.length) (k : ι) (j : ℕ)
    (hj : j < l.length) (hins : IsCCWEndList ((l.insertIdx (j + 1) k).map fun i => H i 0))
    (z : ℤ × ℤ) :
    listSum ω ((l.insertIdx (j + 1) k).map fun i => B i 0) (unitFace z) -
        listSum ω (l.map fun i => B i 0) (unitFace z) =
      (faceArea (B (l[j]'hj) 0) (B k 0) (B (l[(j + 1) % l.length]'(Nat.mod_lt _ (by omega))) 0)
        (unitFace z)).toReal := by
  classical
  have _hl := hl -- only the counterclockwise hypothesis `hins` on the new list is used
  have hlen : 0 < l.length := by omega
  have hj' : (j + 1) % l.length < l.length := Nat.mod_lt _ hlen
  have hdom : ∀ (i : ι) (x y : ℤ × ℤ), |B i 0 x - B i 0 y| ≤ (passageTime ω x y : ℝ) := by
    intro i x y
    have hc := isCocycle_of_isBusemann (hB i) 0 x y
    have hd := isDominated_of_isBusemann (hB i) x y
    rw [abs_sub_comm, show B i 0 y - B i 0 x = B i x y by linarith]
    exact hd
  -- the pair bookkeeping
  have e1 := insertionAux_listSum_map ω (fun i => B i 0) (unitFace z) (l.insertIdx (j + 1) k)
  have e2 := insertionAux_listSum_map ω (fun i => B i 0) (unitFace z) l
  have hcyc := insertionAux_cyclic_insertIdx_sub
    (fun i i' => loopIntegral ω (B i 0) (B i' 0) (unitFace z)) l k j hj
  -- the three ends are counterclockwise
  have hccw : EndsCCW (H (l[j]'hj) 0) (H k 0) (H (l[(j + 1) % l.length]'hj') 0) := by
    have hlen' : (l.insertIdx (j + 1) k).length = l.length + 1 :=
      List.length_insertIdx_of_le_length (by omega) k
    by_cases hlt : j + 1 < l.length
    · have h3 := hins.endsCCW (i := j) (j := j + 1) (k := j + 2) (by omega) (by omega)
        (by simp [hlen']; omega)
      have a0 : (l.insertIdx (j + 1) k)[j]'(by omega) = l[j]'hj :=
        List.getElem_insertIdx_of_lt (by omega) _
      have a1 : (l.insertIdx (j + 1) k)[j + 1]'(by omega) = k := List.getElem_insertIdx_self _
      have a2 : (l.insertIdx (j + 1) k)[j + 2]'(by omega) = l[j + 1]'hlt := by
        rw [List.getElem_insertIdx_of_gt (by omega) _]
        rfl
      simp only [List.getElem_map, a0, a1, a2] at h3
      simpa only [Nat.mod_eq_of_lt hlt] using h3
    · have hjm : j + 1 = l.length := by omega
      have h3 := hins.endsCCW (i := 0) (j := j) (k := j + 1) (by omega) (by omega)
        (by simp [hlen']; omega)
      have a0 : (l.insertIdx (j + 1) k)[0]'(by omega) = l[0]'hlen :=
        List.getElem_insertIdx_of_lt (by omega) _
      have a1 : (l.insertIdx (j + 1) k)[j]'(by omega) = l[j]'hj :=
        List.getElem_insertIdx_of_lt (by omega) _
      have a2 : (l.insertIdx (j + 1) k)[j + 1]'(by omega) = k := List.getElem_insertIdx_self _
      simp only [List.getElem_map, a0, a1, a2] at h3
      have hb : l[(j + 1) % l.length]'hj' = l[0]'hlen := by
        congr 1
        rw [hjm, Nat.mod_self]
      rw [hb]
      exact h3.rotate
  rw [e1, e2, hcyc]
  have hH3 : ∀ i : Fin 3, IsRepresentedEnd ω
      (![H (l[j]'hj), H k, H (l[(j + 1) % l.length]'hj')] i) := by
    intro i
    fin_cases i
    · exact hH _
    · exact hH _
    · exact hH _
  have hB3 : ∀ i : Fin 3, IsBusemann ω
      (![H (l[j]'hj), H k, H (l[(j + 1) % l.length]'hj')] i 0)
      (![B (l[j]'hj), B k, B (l[(j + 1) % l.length]'hj')] i) := by
    intro i
    fin_cases i
    · exact hB _
    · exact hB _
    · exact hB _
  obtain ⟨-, -, hkey⟩ := faceArea_toReal_eq_listSum ω hω
    ![H (l[j]'hj), H k, H (l[(j + 1) % l.length]'hj')]
    ![B (l[j]'hj), B k, B (l[(j + 1) % l.length]'hj')] hH3 hB3 hccw z
  have hswap := loopIntegral_add_swap ω (B (l[j]'hj) 0) (B (l[(j + 1) % l.length]'hj') 0)
    (unitFace z) (fun p _ => hdom _ p.1 p.2) (fun p _ => hdom _ p.1 p.2)
  have hls : listSum ω [B (l[j]'hj) 0, B k 0, B (l[(j + 1) % l.length]'hj') 0] (unitFace z) =
      loopIntegral ω (B (l[j]'hj) 0) (B k 0) (unitFace z) +
        loopIntegral ω (B k 0) (B (l[(j + 1) % l.length]'hj') 0) (unitFace z) +
        loopIntegral ω (B (l[(j + 1) % l.length]'hj') 0) (B (l[j]'hj) 0) (unitFace z) := by
    simp [listSum, List.rotate, add_assoc]
  have hkey' : (faceArea (B (l[j]'hj) 0) (B k 0) (B (l[(j + 1) % l.length]'hj') 0)
      (unitFace z)).toReal =
      listSum ω [B (l[j]'hj) 0, B k 0, B (l[(j + 1) % l.length]'hj') 0] (unitFace z) := hkey
  rw [hkey', hls]
  linarith

end AhlbergHoffman.A2.Faces
