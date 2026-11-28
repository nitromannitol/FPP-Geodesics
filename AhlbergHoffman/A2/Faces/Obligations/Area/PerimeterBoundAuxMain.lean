/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.Faces.Obligations.Area.PerimeterBoundAuxGeometry
public import AhlbergHoffman.A2.Faces.Obligations.Area.CcwDominating

/-!
# The perimeter bound for the face suprema

Part II, Section 5.2. The sum over the faces of `Q_N` of the face suprema is the supremum
over counterclockwise lists of the sums of the list sums (a directed supremum: two lists are dominated by a
third, `exists_isCCWEndList_dominating`). One counterclockwise list that dominates a given one on every unit face, with
nonnegative list sums, has face sums that add up (`perimBound_real_bound`) to at most `4 sup (R + 2 S) Σ S`.
-/

@[expose] public section

namespace AhlbergHoffman.A2.Faces

open AhlbergHoffman.A2

/-- The image of a list sum of nonnegative reals in `ENNReal`. -/
theorem perimBound_ofReal_list_sum {α : Type*} (l : List α) (f : α → ℝ) (hf : ∀ x ∈ l, 0 ≤ f x) :
    ENNReal.ofReal ((l.map f).sum) = (l.map fun x => ENNReal.ofReal (f x)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : 0 ≤ f a := hf a (by simp)
    have h2 : ∀ x ∈ l, 0 ≤ f x := fun x hx => hf x (by simp [hx])
    have h3 : 0 ≤ (l.map f).sum := List.sum_nonneg fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact h2 y hy
    simp only [List.map_cons, List.sum_cons]
    rw [ENNReal.ofReal_add h1 h3, ih h2]

/-- Given finitely many counterclockwise lists, one counterclockwise list has nonnegative list sums on every
face in the signed axes `a`, `Rot a` and dominates each of the given lists there. -/
theorem perimBound_dominated (ω : Config) (hω : IsMetricConfig ω) {ι : Type*}
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (a : ℤ × ℤ) (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1))
    (Ls : Set (List ι)) (hfin : Ls.Finite)
    (hLs : ∀ l ∈ Ls, IsCCWEndList (l.map fun i => H i 0)) :
    ∃ L : List ι, IsCCWEndList (L.map fun i => H i 0) ∧
      (∀ c : ℤ × ℤ, 0 ≤ listSum ω (L.map fun i => B i 0) (axisFace a c)) ∧
      ∀ l ∈ Ls, ∀ c : ℤ × ℤ, listSum ω (l.map fun i => B i 0) (axisFace a c) ≤
        listSum ω (L.map fun i => B i 0) (axisFace a c) := by
  obtain ⟨L, hL, hnn, hdom⟩ := exists_isCCWEndList_dominating ω hω H B hH hB Ls hfin hLs
  refine ⟨L, hL, fun c => ?_, fun l hl c => ?_⟩
  · obtain ⟨d, hd⟩ := perimBound_exists_unitFace a ha c
    rw [hd]
    exact hnn d
  · obtain ⟨d, hd⟩ := perimBound_exists_unitFace a ha c
    rw [hd, hd]
    exact hdom l hl d


/-- The supremum over a finite list of `R + 2 S`, with `R ≤ 2 T`, is finite and dominates each `R + 2 S`. -/
theorem perimBound_sup_toReal {α : Type*} (steps : List α) (S T : α → ℝ) (R : α → ENNReal)
    (hS : ∀ p, 0 ≤ S p) (hT : ∀ p, 0 ≤ T p) (hR : ∀ p, R p ≤ ENNReal.ofReal (2 * T p)) :
    (⨆ p ∈ steps, (R p + 2 * ENNReal.ofReal (S p))) ≠ ⊤ ∧
      ∀ p ∈ steps, (R p).toReal + 2 * S p ≤
        (⨆ p ∈ steps, (R p + 2 * ENNReal.ofReal (S p))).toReal := by
  have hRne : ∀ p, R p ≠ ⊤ := fun p => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hR p)
  have hconv : ∀ p, ENNReal.ofReal ((R p).toReal + 2 * S p) = R p + 2 * ENNReal.ofReal (S p) := by
    intro p
    rw [ENNReal.ofReal_add (show (0 : ℝ) ≤ (R p).toReal from ENNReal.toReal_nonneg)
      (show (0 : ℝ) ≤ 2 * S p from mul_nonneg zero_le_two (hS p)),
      ENNReal.ofReal_toReal (hRne p), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hc0 : ∀ x ∈ steps.map fun p => 2 * T p + 2 * S p, 0 ≤ x := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
    have := hS p
    have := hT p
    positivity
  have hne : (⨆ p ∈ steps, (R p + 2 * ENNReal.ofReal (S p))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (steps.map fun p => 2 * T p + 2 * S p).sum))
      (iSup₂_le fun p hp => ?_)
    have h1 := hS p
    have h2 := hT p
    calc R p + 2 * ENNReal.ofReal (S p)
        ≤ ENNReal.ofReal (2 * T p) + 2 * ENNReal.ofReal (S p) := add_le_add_left (hR p) _
      _ = ENNReal.ofReal (2 * T p + 2 * S p) := by
        rw [ENNReal.ofReal_add (show (0 : ℝ) ≤ 2 * T p by positivity)
          (show (0 : ℝ) ≤ 2 * S p by positivity), ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num)
          (p := 2) (q := S p), ENNReal.ofReal_ofNat]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (List.single_le_sum hc0 _ (List.mem_map_of_mem hp))
  refine ⟨hne, fun p hp => ?_⟩
  rw [← ENNReal.ofReal_le_iff_le_toReal hne, hconv]
  exact le_iSup₂ (f := fun p (_ : p ∈ steps) => R p + 2 * ENNReal.ofReal (S p)) p hp

/-- **The face suprema are controlled by the perimeter** (the statement of `sum_faceSup_le_perimeter`). -/
theorem perimBound_main (ω : Config) (hω : IsMetricConfig ω) {ι : Type*}
    (H : ι → ℤ × ℤ → ℕ → ℤ × ℤ) (B : ι → ℤ × ℤ → ℤ × ℤ → ℝ)
    (hH : ∀ i, IsRepresentedEnd ω (H i)) (hB : ∀ i, IsBusemann ω (H i 0) (B i))
    (a : ℤ × ℤ) (ha : a = (1, 0) ∨ a = (-1, 0) ∨ a = (0, 1) ∨ a = (0, -1)) (β : ℝ)
    (hβ : |β| ≤ 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        faceSup ω H B (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a)) ≤
      4 * (⨆ p ∈ (squarePerimeter a N).zip ((squarePerimeter a N).rotate 1),
          (busemannRange B (columnProj a β p.1) p.1 + 2 * ENNReal.ofReal
            ((passageTime ω p.1 p.2 : ℝ) +
              (passageTime ω (columnProj a β p.1) (columnProj a β p.2) : ℝ)))) *
        (((squarePerimeter a N).zip ((squarePerimeter a N).rotate 1)).map fun p =>
          ENNReal.ofReal ((passageTime ω p.1 p.2 : ℝ) +
            (passageTime ω (columnProj a β p.1) (columnProj a β p.2) : ℝ))).sum := by
  classical
  have hS0 : ∀ p : (ℤ × ℤ) × (ℤ × ℤ), 0 ≤ (passageTime ω p.1 p.2 : ℝ) +
      (passageTime ω (columnProj a β p.1) (columnProj a β p.2) : ℝ) := fun p =>
    add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  obtain ⟨hMx_ne, hstep⟩ := perimBound_sup_toReal
    ((squarePerimeter a N).zip ((squarePerimeter a N).rotate 1))
    (fun p => (passageTime ω p.1 p.2 : ℝ) +
      (passageTime ω (columnProj a β p.1) (columnProj a β p.2) : ℝ))
    (fun p => (passageTime ω (columnProj a β p.1) p.1 : ℝ))
    (fun p => busemannRange B (columnProj a β p.1) p.1) hS0 (fun p => NNReal.coe_nonneg _)
    (fun p => perimBound_busemannRange_le hB _ _)
  set Mx := ⨆ p ∈ (squarePerimeter a N).zip ((squarePerimeter a N).rotate 1),
          (busemannRange B (columnProj a β p.1) p.1 + 2 * ENNReal.ofReal
            ((passageTime ω p.1 p.2 : ℝ) +
              (passageTime ω (columnProj a β p.1) (columnProj a β p.2) : ℝ))) with hMx
  set SS := (((squarePerimeter a N).zip ((squarePerimeter a N).rotate 1)).map fun p =>
          ENNReal.ofReal ((passageTime ω p.1 p.2 : ℝ) +
            (passageTime ω (columnProj a β p.1) (columnProj a β p.2) : ℝ))).sum with hSS
  -- the real bound for one counterclockwise list
  have hkey : ∀ L : List ι, IsCCWEndList (L.map fun i => H i 0) →
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        listSum ω (L.map fun i => B i 0) (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a)) ≤
        4 * Mx.toReal * (((squarePerimeter a N).zip ((squarePerimeter a N).rotate 1)).map fun p =>
          (passageTime ω p.1 p.2 : ℝ) +
            (passageTime ω (columnProj a β p.1) (columnProj a β p.2) : ℝ)).sum := by
    intro L hL
    refine (perimBound_real_bound ω hω H B hH hB a ha β hβ N L hL).trans ?_
    calc _ ≤ (((squarePerimeter a N).zip ((squarePerimeter a N).rotate 1)).map fun p =>
            Mx.toReal * (4 * ((passageTime ω p.1 p.2 : ℝ) +
              (passageTime ω (columnProj a β p.1) (columnProj a β p.2) : ℝ)))).sum :=
          List.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hstep p hp)
            (by have := hS0 p; positivity)
      _ = _ := by
          rw [List.sum_map_mul_left, List.sum_map_mul_left]
          ring
  have hSS' : ENNReal.ofReal ((((squarePerimeter a N).zip ((squarePerimeter a N).rotate 1)).map
      fun p => (passageTime ω p.1 p.2 : ℝ) +
        (passageTime ω (columnProj a β p.1) (columnProj a β p.2) : ℝ)).sum) = SS :=
    perimBound_ofReal_list_sum _ _ fun p _ => hS0 p
  have hconv : ENNReal.ofReal (4 * Mx.toReal * (((squarePerimeter a N).zip
      ((squarePerimeter a N).rotate 1)).map fun p => (passageTime ω p.1 p.2 : ℝ) +
        (passageTime ω (columnProj a β p.1) (columnProj a β p.2) : ℝ)).sum) = 4 * Mx * SS := by
    rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 * Mx.toReal by positivity),
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num), ENNReal.ofReal_toReal hMx_ne, hSS',
      ENNReal.ofReal_ofNat]
  -- directedness of the family of counterclockwise lists
  have hdir : ∀ i j : {l : List ι // IsCCWEndList (l.map fun i => H i 0)},
      ∃ k : {l : List ι // IsCCWEndList (l.map fun i => H i 0)}, ∀ q : ℕ × ℕ,
        ENNReal.ofReal (listSum ω (i.1.map fun i => B i 0)
            (axisFace a ((q.1 : ℤ) • a + (q.2 : ℤ) • rotZ a))) ≤
          ENNReal.ofReal (listSum ω (k.1.map fun i => B i 0)
            (axisFace a ((q.1 : ℤ) • a + (q.2 : ℤ) • rotZ a))) ∧
        ENNReal.ofReal (listSum ω (j.1.map fun i => B i 0)
            (axisFace a ((q.1 : ℤ) • a + (q.2 : ℤ) • rotZ a))) ≤
          ENNReal.ofReal (listSum ω (k.1.map fun i => B i 0)
            (axisFace a ((q.1 : ℤ) • a + (q.2 : ℤ) • rotZ a))) := by
    intro i j
    obtain ⟨L, hL, -, hdom⟩ := perimBound_dominated ω hω H B hH hB a ha {i.1, j.1}
      (Set.toFinite _) (by
        intro l hl
        rcases hl with rfl | rfl
        · exact i.2
        · exact j.2)
    exact ⟨⟨L, hL⟩, fun q => ⟨ENNReal.ofReal_le_ofReal (hdom i.1 (by simp) _),
      ENNReal.ofReal_le_ofReal (hdom j.1 (by simp) _)⟩⟩
  have hex : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      faceSup ω H B (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a)) =
      ⨆ l : {l : List ι // IsCCWEndList (l.map fun i => H i 0)},
        ∑ q ∈ Finset.range N ×ˢ Finset.range N, ENNReal.ofReal (listSum ω (l.1.map fun i => B i 0)
          (axisFace a ((q.1 : ℤ) • a + (q.2 : ℤ) • rotZ a))) := by
    rw [← Finset.sum_product' (f := fun j k : ℕ =>
      faceSup ω H B (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a)))]
    have hfs : ∀ q : ℕ × ℕ, faceSup ω H B (axisFace a ((q.1 : ℤ) • a + (q.2 : ℤ) • rotZ a)) =
        ⨆ l : {l : List ι // IsCCWEndList (l.map fun i => H i 0)},
          ENNReal.ofReal (listSum ω (l.1.map fun i => B i 0)
            (axisFace a ((q.1 : ℤ) • a + (q.2 : ℤ) • rotZ a))) := fun q => by
      unfold faceSup
      exact iSup_subtype'
    rw [Finset.sum_congr rfl fun q _ => hfs q]
    exact ENNReal.finsetSum_iSup hdir
  rw [hex]
  refine iSup_le fun l => ?_
  obtain ⟨L, hL, hnn, hdom⟩ := perimBound_dominated ω hω H B hH hB a ha {l.1}
    (Set.finite_singleton _) (fun l' hl' => by rw [Set.mem_singleton_iff.mp hl']; exact l.2)
  calc ∑ q ∈ Finset.range N ×ˢ Finset.range N, ENNReal.ofReal (listSum ω (l.1.map fun i => B i 0)
          (axisFace a ((q.1 : ℤ) • a + (q.2 : ℤ) • rotZ a)))
      ≤ ∑ q ∈ Finset.range N ×ˢ Finset.range N, ENNReal.ofReal (listSum ω (L.map fun i => B i 0)
          (axisFace a ((q.1 : ℤ) • a + (q.2 : ℤ) • rotZ a))) :=
        Finset.sum_le_sum fun q _ => ENNReal.ofReal_le_ofReal (hdom l.1 rfl _)
    _ = ENNReal.ofReal (∑ q ∈ Finset.range N ×ˢ Finset.range N, listSum ω (L.map fun i => B i 0)
          (axisFace a ((q.1 : ℤ) • a + (q.2 : ℤ) • rotZ a))) :=
        (ENNReal.ofReal_sum_of_nonneg fun q _ => hnn _).symm
    _ = ENNReal.ofReal (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
          listSum ω (L.map fun i => B i 0) (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a))) := by
        rw [Finset.sum_product' (f := fun j k : ℕ =>
          listSum ω (L.map fun i => B i 0) (axisFace a ((j : ℤ) • a + (k : ℤ) • rotZ a)))]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hkey L hL)
    _ = 4 * Mx * SS := hconv

end AhlbergHoffman.A2.Faces
