module

public import AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks.WallCandidates

/-! # Consecutive wall meetings of an actual finite walk

A deterministic argument, with no probability space.
The final cut retains its original occurrence.
-/

@[expose] public noncomputable section

namespace AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks

/-- Split a physical regular piece at the successive first meetings of
its intermediate walls. The last cut is the original terminal occurrence,
including its entire trailing portion even if it met that wall earlier. -/
theorem regular_wall_partition (frame : Plane ≃L[ℝ] (Fin 2 → ℝ))
    (n : ℝ) (hn : 0 < n) (a ρ : ℝ) (hρ : 2*ρ < 1) (q : ℕ+)
    (offset : Fin ((q : ℕ)+1) → ℝ) (W : Fin ((q : ℕ)+1) → ParametrizedWalk)
    (hW : ∀ i : Fin ((q : ℕ)+1), TrackedWall frame n (a+(i : ℕ)) (offset i) ρ (W i))
    {p r : ℤ × ℤ} (P : grid.Walk p r)
    (jp jq : ℤ) (hp : p = (W 0).1.1 jp) (hq : r = (W (Fin.last (q : ℕ))).1.1 jq) :
    ∃ k : Fin ((q : ℕ)+1) → ℕ, StrictMono k ∧ k 0 = 0 ∧
      k (Fin.last (q : ℕ)) = P.length ∧
      (∀ i, k i ≤ P.length ∧ ∃ j : ℤ, P.getVert (k i) = (W i).1.1 j) ∧
      ∀ i : Fin ((q : ℕ)+1), 0 < (i : ℕ) → (i : ℕ) < (q : ℕ) →
        ∀ l < k i, ∀ j : ℤ, P.getVert l ≠ (W i).1.1 j := by
  classical
  let idx : Fin ((q : ℕ)-1) → Fin ((q : ℕ)+1) := fun i => ⟨i.val+1,by omega⟩
  have hstart := tracked_wall_coordinate_bound frame n a (offset 0) ρ (W 0)
    (by simpa only [Fin.val_zero,Nat.cast_zero,add_zero] using hW 0) jp
  have hend := tracked_wall_coordinate_bound frame n (a+(q : ℕ))
    (offset (Fin.last (q : ℕ))) ρ (W (Fin.last (q : ℕ)))
    (by simpa only [Fin.val_last] using hW (Fin.last (q : ℕ))) jq
  rw [← hp] at hstart
  rw [← hq] at hend
  have hsep : ∀ i j : Fin ((q : ℕ)-1), i < j → a+((idx i : ℕ) : ℝ)+2*ρ < a+(idx j : ℕ) := by
    intro i j hij
    have hnat : (idx i : ℕ)+1 ≤ (idx j : ℕ) := by dsimp [idx]; omega
    have hr : ((idx i : ℕ) : ℝ)+1 ≤ (idx j : ℕ) := by exact_mod_cast hnat
    linarith only [hr,hρ]
  have hp' (i : Fin ((q : ℕ)-1)) : frame ((1/n) • toPlane p) 0 < a+(idx i : ℕ)-ρ := by
    have hi : (1 : ℝ) ≤ (idx i : ℕ) := by
      have h : 1 ≤ (idx i : ℕ) := by dsimp [idx]; omega
      exact_mod_cast h
    have hs := (abs_le.1 hstart).2
    linarith only [hi,hs,hρ]
  have hq' (i : Fin ((q : ℕ)-1)) : a+(idx i : ℕ)+ρ < frame ((1/n) • toPlane r) 0 := by
    have hi : (idx i : ℕ)+1 ≤ (q : ℕ) := by dsimp [idx]; have hh := i.isLt; omega
    have hir : ((idx i : ℕ) : ℝ)+1 ≤ (q : ℕ) := by exact_mod_cast hi
    have he := (abs_le.1 hend).1
    linarith only [hir,he,hρ]
  obtain ⟨km,hmono,hspec,hfirst⟩ := ordered_wall_meetings frame n hn ρ
    (fun i => a+(idx i : ℕ)) (fun i => offset (idx i)) (fun i => W (idx i))
    (fun i => hW (idx i)) hsep P hp' hq'
  have hkm0 (i : Fin ((q : ℕ)-1)) : 0 < km i := by
    by_contra! he
    have hki : km i = 0 := by omega
    obtain ⟨j,hj⟩ := (hspec i).2
    rw [hki,SimpleGraph.Walk.getVert_zero] at hj
    have hb := tracked_wall_coordinate_bound frame n (a+(idx i : ℕ)) (offset (idx i)) ρ
      (W (idx i)) (hW (idx i)) j
    rw [← hj] at hb
    have hp'' := hp' i
    have hb' := (abs_le.1 hb).1
    linarith only [hp'',hb']
  have hkml (i : Fin ((q : ℕ)-1)) : km i < P.length := by
    have hk := (hspec i).1
    by_contra! hle
    have hki : km i = P.length := by omega
    obtain ⟨j,hj⟩ := (hspec i).2
    rw [hki,SimpleGraph.Walk.getVert_length] at hj
    have hb := tracked_wall_coordinate_bound frame n (a+(idx i : ℕ)) (offset (idx i)) ρ
      (W (idx i)) (hW (idx i)) j
    rw [← hj] at hb
    have hq'' := hq' i
    have hb' := (abs_le.1 hb).2
    linarith only [hq'',hb']
  let k (i : Fin ((q : ℕ)+1)) : ℕ :=
    if h0 : i.val = 0 then 0 else if hq : i.val = (q : ℕ) then P.length
      else km ⟨i.val-1,by have hh := i.isLt; omega⟩
  have hk0 : k 0 = 0 := by exact dite_eq_left rfl
  have hkl : k (Fin.last (q : ℕ)) = P.length := by
    dsimp only [k,Fin.val_last]
    rw [dite_eq_right (Nat.ne_of_gt q.pos),dite_eq_left rfl]
  have hki (i : Fin ((q : ℕ)+1)) (hi0 : i.val ≠ 0) (hiq : i.val ≠ (q : ℕ)) :
      k i = km ⟨i.val-1,by have hh := i.isLt; omega⟩ := by dsimp only [k]; rw [dite_eq_right hi0,dite_eq_right hiq]
  have hidx (i : Fin ((q : ℕ)+1)) (hi0 : i.val ≠ 0) (hiq : i.val ≠ (q : ℕ)) :
      idx ⟨i.val-1,by have hh := i.isLt; omega⟩ = i := by apply Fin.ext; dsimp [idx]; omega
  refine ⟨k,?_,hk0,hkl,?_,?_⟩
  · intro i j hij
    by_cases hi0 : i.val = 0
    · have hieq : i = 0 := Fin.ext hi0
      rw [hieq,hk0]
      by_cases hjq : j.val = (q : ℕ)
      · have hjeq : j = Fin.last (q : ℕ) := Fin.ext hjq
        rw [hjeq,hkl]
        -- A positive wall displacement forces a nonempty physical path.
        by_contra! hz
        have hlen : P.length = 0 := by omega
        have he : p = r := P.eq_of_length_eq_zero hlen
        rw [he] at hstart
        have hs := (abs_le.1 hstart).2
        have he' := (abs_le.1 hend).1
        have hq1 : (1 : ℝ) ≤ (q : ℕ) := by exact_mod_cast Nat.succ_le_of_lt q.pos
        linarith only [hs,he',hq1,hρ]
      · rw [hki j (by omega) hjq]
        exact hkm0 _
    · by_cases hjq : j.val = (q : ℕ)
      · have hjeq : j = Fin.last (q : ℕ) := Fin.ext hjq
        rw [hjeq,hkl,hki i hi0 (by omega)]
        exact hkml _
      · rw [hki i hi0 (by omega),hki j (by omega) hjq]
        apply hmono
        change i.val-1 < j.val-1
        omega
  · intro i
    by_cases hi0 : i.val = 0
    · have hieq : i = 0 := Fin.ext hi0
      subst i
      rw [hk0]
      exact ⟨Nat.zero_le _,jp,by simpa only [SimpleGraph.Walk.getVert_zero] using hp⟩
    · by_cases hiq : i.val = (q : ℕ)
      · have hieq : i = Fin.last (q : ℕ) := Fin.ext hiq
        subst i
        rw [hkl]
        exact ⟨le_rfl,jq,by simpa only [SimpleGraph.Walk.getVert_length] using hq⟩
      · rw [hki i hi0 hiq]
        simpa only [hidx i hi0 hiq] using hspec ⟨i.val-1,by have hh := i.isLt; omega⟩
  · intro i hi0 hiq l hl j
    rw [hki i (by omega) (by omega)] at hl
    have h := hfirst ⟨i.val-1,by have hh := i.isLt; omega⟩ l hl j
    simpa only [hidx i (by omega) (by omega)] using h

end AhlbergHoffman.Strict.R415.Recipes.Integrator.PieceLinks
