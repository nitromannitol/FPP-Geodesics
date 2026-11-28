/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartA.CompareAuxDiagonal
public import AhlbergHoffman.A2.PartA.CompareAuxAxial

/-!
# Tail order and meetings in diagonal forward cones
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace AhlbergHoffman.A2.PartA

open R418 R418.Equal

def compareDiagonalRay (F : Frame) (g : ℕ → ℤ × ℤ) : ℕ → ℤ × ℤ :=
  compareDiagonalPath (F.R ∘ g)

def compareDiagonalGood (F : Frame) (R : ℕ) (x : ℤ × ℤ)
    (a b : ℕ → ℤ × ℤ) : Prop :=
  (∃ k ≤ R, a k ≠ b k) ∧ ∀ k,
    Bnd Frame.std R (compareDiagonal (F.R x)) (compareDiagonalRay F a k) ∧
    Bnd Frame.std R (compareDiagonal (F.R x)) (compareDiagonalRay F b k)

theorem compareDiagonalRay_sub (F : Frame) (g : ℕ → ℤ × ℤ) (z : ℤ × ℤ) (k : ℕ) :
    compareDiagonalRay F (fun j => g j - z) k =
      compareDiagonalRay F g k - compareDiagonal (F.R z) := by
  simp only [compareDiagonalRay, Function.comp_def, map_sub, compareDiagonalPath_sub]

theorem compareDiagonalGood_sub (F : Frame) (R : ℕ) (x z : ℤ × ℤ)
    (a b : ℕ → ℤ × ℤ) :
    compareDiagonalGood F R x a b ↔
      compareDiagonalGood F R (x - z) (fun k => a k - z) (fun k => b k - z) := by
  simp only [compareDiagonalGood, map_sub, compareDiagonal_sub, compareDiagonalRay_sub,
    ← bnd_sub_iff, ne_eq, sub_left_inj]

theorem measurable_compareDiagonalRay {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → ℕ → ℤ × ℤ} (hg : ∀ k, Measurable fun ω => g ω k)
    (F : Frame) (k : ℕ) : Measurable fun ω => compareDiagonalRay F (g ω) k := by
  have hm (j : ℕ) : Measurable fun ω => F.R (g ω j) :=
    Measurable.of_discrete.comp (hg j)
  exact (Measurable.of_discrete (f := fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
    compareDiagonalEdge p.1 p.2 (k % 8))).comp ((hm (k / 8)).prodMk (hm (k / 8 + 1)))

theorem measurableSet_compareDiagonalGood {Ω : Type*} [MeasurableSpace Ω]
    {A H : Ω → ℤ × ℤ → ℕ → ℤ × ℤ}
    (hA : ∀ x k, Measurable fun ω => A ω x k)
    (hH : ∀ x k, Measurable fun ω => H ω x k) (F : Frame) (R : ℕ) :
    MeasurableSet {ω | compareDiagonalGood F R 0 (A ω 0) (H ω 0)} := by
  have hm {f : Ω → ℤ × ℤ} (hf : Measurable f) (p : ℤ × ℤ → Prop) :
      Measurable fun ω => p (f ω) :=
    measurableSet_setOfPred.1 (hf (Set.to_countable {z | p z}).measurableSet)
  have hm₂ {f g : Ω → ℤ × ℤ} (hf : Measurable f) (hg : Measurable g)
      (p : ℤ × ℤ → ℤ × ℤ → Prop) : Measurable fun ω => p (f ω) (g ω) :=
    measurableSet_setOfPred.1 ((hf.prodMk hg) (Set.to_countable
      {z : (ℤ × ℤ) × (ℤ × ℤ) | p z.1 z.2}).measurableSet)
  refine measurableSet_setOfPred.2 (Measurable.and ?_ ?_)
  · exact Measurable.exists fun k => Measurable.and measurable_const
      (hm₂ (hA 0 k) (hH 0 k) fun a b => a ≠ b)
  · exact Measurable.forall fun k => Measurable.and
      (hm (measurable_compareDiagonalRay (hA 0) F k) (Bnd Frame.std R (compareDiagonal (F.R 0))))
      (hm (measurable_compareDiagonalRay (hH 0) F k) (Bnd Frame.std R (compareDiagonal (F.R 0))))

theorem compareDiagonalRay_coalesce (F : Frame) {g h : ℕ → ℤ × ℤ}
    (hc : Coalesce g h) : Coalesce (compareDiagonalRay F g) (compareDiagonalRay F h) := by
  apply compareDiagonalPath_coalesce
  obtain ⟨a, b, hab⟩ := hc
  exact ⟨a, b, fun k => congrArg F.R (hab k)⟩

theorem compareDiagonalRay_below_congr (F : Frame) {g g' h h' : ℕ → ℤ × ℤ}
    (hg : ∀ k, grid.Adj (g k) (g (k + 1)))
    (hh : ∀ k, grid.Adj (h k) (h (k + 1)))
    (hgs : Tendsto (fun k => (compareDiagonalRay F g k).1) atTop atTop)
    (hhs : Tendsto (fun k => (compareDiagonalRay F h k).1) atTop atTop)
    (hcg : Coalesce g g') (hch : Coalesce h h') :
    Planar.EventuallyBelow (compareDiagonalRay F g) (compareDiagonalRay F h) ↔
      Planar.EventuallyBelow (compareDiagonalRay F g') (compareDiagonalRay F h') := by
  exact (Planar.eventuallyBelow_congr_left
    (compareDiagonalPath_adj (F.adj_comp hg)) hgs (compareDiagonalRay_coalesce F hcg)).trans
    (Planar.eventuallyBelow_congr_right
      (compareDiagonalPath_adj (F.adj_comp hh)) hhs (compareDiagonalRay_coalesce F hch))

theorem compareDiagonalRay_total (F : Frame) {g h : ℕ → ℤ × ℤ}
    (hg : ∀ k, grid.Adj (g k) (g (k + 1)))
    (hh : ∀ k, grid.Adj (h k) (h (k + 1))) (h0 : g 0 = h 0)
    (ht : Planar.TreeLike g h) (hne : g ≠ h)
    (hgs : Tendsto (fun k => (compareDiagonalRay F g k).1) atTop atTop)
    (hhs : Tendsto (fun k => (compareDiagonalRay F h k).1) atTop atTop) :
    Planar.EventuallyBelow (compareDiagonalRay F g) (compareDiagonalRay F h) ∨
      Planar.EventuallyBelow (compareDiagonalRay F h) (compareDiagonalRay F g) := by
  refine Planar.eventuallyBelow_or_eventuallyBelow
    (compareDiagonalPath_adj (F.adj_comp hg))
    (compareDiagonalPath_adj (F.adj_comp hh)) hgs hhs ?_
  refine ⟨8 * (Planar.splitIndex g h + 1), fun i j hi _ he => ?_⟩
  obtain ⟨a, b, ha, _, hab⟩ := compareDiagonalPath_meet (F.adj_comp hg) (F.adj_comp hh) he
  exact ht.ne_of_lt_left h0 hne (by omega) (F.injective hab)

theorem exists_meet_of_compareDiagonalGood (F : Frame) {x y : ℤ × ℤ}
    {up lo : ℕ → ℤ × ℤ} (hup0 : up 0 = x) (hlo0 : lo 0 = y)
    (hup : ∀ k, grid.Adj (up k) (up (k + 1)))
    (hlo : ∀ k, grid.Adj (lo k) (lo (k + 1)))
    (hups : Tendsto (fun k => (compareDiagonalRay F up k).1) atTop atTop)
    (hlos : Tendsto (fun k => (compareDiagonalRay F lo k).1) atTop atTop)
    (hbelow : Planar.EventuallyBelow (compareDiagonalRay F lo) (compareDiagonalRay F up))
    {R : ℕ}
    (hbx : ∀ k, Bnd Frame.std R (compareDiagonal (F.R x)) (compareDiagonalRay F up k))
    (hby : ∀ k, Bnd Frame.std R (compareDiagonal (F.R y)) (compareDiagonalRay F lo k))
    (h₁ : (compareDiagonal (F.R x)).1 = (compareDiagonal (F.R y)).1)
    (h₂ : (compareDiagonal (F.R x)).2 + 2 * R < (compareDiagonal (F.R y)).2) :
    ∃ i j, up i = lo j := by
  obtain ⟨i, j, hij⟩ := exists_meet (F := Frame.std)
    ((compareDiagonalPath_zero (F.adj_comp hup)).trans (congrArg (compareDiagonal ∘ F.R) hup0))
    ((compareDiagonalPath_zero (F.adj_comp hlo)).trans (congrArg (compareDiagonal ∘ F.R) hlo0))
    (fun k => Glue.grid_eq_squareLattice ▸ compareDiagonalPath_adj (F.adj_comp hup) k)
    (fun k => Glue.grid_eq_squareLattice ▸ compareDiagonalPath_adj (F.adj_comp hlo) k)
    hups hlos hbelow hbx hby h₁ h₂
  obtain ⟨a, b, _, _, hab⟩ := compareDiagonalPath_meet (F.adj_comp hup) (F.adj_comp hlo) hij
  exact ⟨a, b, F.injective hab⟩

theorem exists_compareDiagonalGood (F : Frame) {a b : ℕ → ℤ × ℤ}
    (ha : ∀ k, grid.Adj (a k) (a (k + 1)))
    (hb : ∀ k, grid.Adj (b k) (b (k + 1))) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (has : Tendsto (fun k => (compareDiagonalRay F a k).1) atTop atTop)
    (hbs : Tendsto (fun k => (compareDiagonalRay F b k).1) atTop atTop) (hne : a ≠ b) :
    ∃ R, compareDiagonalGood F R 0 a b := by
  have hfa : ∀ k, grid.Adj (compareDiagonalRay F a k) (compareDiagonalRay F a (k + 1)) :=
    fun k => Glue.grid_eq_squareLattice ▸ compareDiagonalPath_adj (F.adj_comp ha) k
  have hfb : ∀ k, grid.Adj (compareDiagonalRay F b k) (compareDiagonalRay F b (k + 1)) :=
    fun k => Glue.grid_eq_squareLattice ▸ compareDiagonalPath_adj (F.adj_comp hb) k
  have hfa0 : compareDiagonalRay F a 0 = 0 := by
    rw [compareDiagonalRay, compareDiagonalPath_zero (F.adj_comp ha), Function.comp_apply,
      ha0, map_zero]
    rfl
  have hfb0 : compareDiagonalRay F b 0 = 0 := by
    rw [compareDiagonalRay, compareDiagonalPath_zero (F.adj_comp hb), Function.comp_apply,
      hb0, map_zero]
    rfl
  have hne' : compareDiagonalRay F a ≠ compareDiagonalRay F b := by
    apply compareDiagonalPath_ne (F.adj_comp ha) (F.adj_comp hb)
    intro he
    exact hne (funext fun k => F.injective (congrFun he k))
  obtain ⟨R, hR⟩ := exists_good (F := Frame.std) hfa hfb hfa0 hfb0 has hbs hne'
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  refine ⟨max R k, ⟨k, le_max_right _ _, hk⟩, fun j => ?_⟩
  have hmono {z : ℤ × ℤ} (hz : Bnd Frame.std R 0 z) : Bnd Frame.std (max R k) 0 z := by
    simp only [Bnd, Frame.std, AddEquiv.refl_apply, Prod.fst_zero, Prod.snd_zero,
      zero_sub, sub_zero] at hz ⊢
    have hle : (R : ℤ) ≤ max R k := by exact_mod_cast le_max_left R k
    exact ⟨by omega, fun h => (hz.2 h).trans hle⟩
  have hz0 : compareDiagonal (F.R 0) = 0 := by
    rw [map_zero]
    rfl
  rw [hz0]
  exact ⟨hmono (hR.2 j).1, hmono (hR.2 j).2⟩

end AhlbergHoffman.A2.PartA
