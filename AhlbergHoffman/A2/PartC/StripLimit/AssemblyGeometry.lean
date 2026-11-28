/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.A2.PartC.BranchStatAux
public import AhlbergHoffman.A2.PartC.RowLineAux.Velocity.Segments

/-! # Lines in a lattice graph with degree at most two -/

@[expose] public section

open Set

namespace AhlbergHoffman.A2.PartC.StripLimit

theorem line_range_closed {H : SimpleGraph (ℤ × ℤ)}
    (hgrid : ∀ x y, H.Adj x y → grid.Adj x y)
    (hdegree : ∀ x, (H.neighborSet x).ncard < 3)
    {f : ℤ → ℤ × ℤ} (hf : Function.Injective f)
    (hsteps : ∀ n, H.Adj (f n) (f (n + 1)))
    {x y : ℤ × ℤ} (hx : x ∈ range f) (hxy : H.Adj x y) : y ∈ range f := by
  classical
  obtain ⟨n, rfl⟩ := hx
  by_cases hy : y = f (n - 1)
  · exact ⟨n - 1, hy.symm⟩
  by_cases hz : y = f (n + 1)
  · exact ⟨n + 1, hz.symm⟩
  have hprev : H.Adj (f n) (f (n - 1)) := by
    simpa only [sub_add_cancel] using (hsteps (n - 1)).symm
  have hne : f (n - 1) ≠ f (n + 1) := fun h => by
    have := hf h
    omega
  have hbranch : 3 ≤ (H.neighborSet (f n)).ncard := by
    apply (mem_branchEvent_iff_degree (H := fun _ : Unit => H) (w := ()) hgrid).mp
    exact (mem_branchEvent_iff (fun _ : Unit => H) () (f n)).mpr
      ⟨f (n - 1), f (n + 1), y, hne, Ne.symm hy, Ne.symm hz,
        hprev, hsteps n, hxy⟩
  have := hdegree (f n)
  omega

theorem range_subset_of_meeting {H : SimpleGraph (ℤ × ℤ)}
    (hgrid : ∀ x y, H.Adj x y → grid.Adj x y)
    (hdegree : ∀ x, (H.neighborSet x).ncard < 3)
    {f g : ℤ → ℤ × ℤ} (hf : Function.Injective f)
    (hfsteps : ∀ n, H.Adj (f n) (f (n + 1)))
    (hgsteps : ∀ n, H.Adj (g n) (g (n + 1)))
    {m : ℤ} (hm : g m ∈ range f) : range g ⊆ range f := by
  have hall (t : ℤ) : g (m + t) ∈ range f := by
    induction t using Int.induction_on with
    | zero => simpa only [add_zero] using hm
    | succ t ih =>
      exact line_range_closed hgrid hdegree hf hfsteps ih
        (by simpa only [add_assoc] using hgsteps (m + t))
    | pred t ih =>
      apply line_range_closed hgrid hdegree hf hfsteps ih
      have he : m + (-(t : ℤ) - 1) + 1 = m + -(t : ℤ) := by omega
      exact he ▸ (hgsteps (m + (-(t : ℤ) - 1))).symm
  rintro _ ⟨k, rfl⟩
  simpa only [add_sub_cancel] using hall (k - m)

theorem range_eq_of_meeting {H : SimpleGraph (ℤ × ℤ)}
    (hgrid : ∀ x y, H.Adj x y → grid.Adj x y)
    (hdegree : ∀ x, (H.neighborSet x).ncard < 3)
    {f g : ℤ → ℤ × ℤ} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfsteps : ∀ n, H.Adj (f n) (f (n + 1)))
    (hgsteps : ∀ n, H.Adj (g n) (g (n + 1)))
    {z : ℤ × ℤ} (hzf : z ∈ range f) (hzg : z ∈ range g) : range f = range g := by
  obtain ⟨m, hm⟩ := hzf
  obtain ⟨n, hn⟩ := hzg
  exact Subset.antisymm
    (range_subset_of_meeting hgrid hdegree hg hgsteps hfsteps ⟨n, hn.trans hm.symm⟩)
    (range_subset_of_meeting hgrid hdegree hf hfsteps hgsteps ⟨m, hm.trans hn.symm⟩)

theorem line_through_edge {ω : Config} {H : SimpleGraph (ℤ × ℤ)}
    {A : Set ℤ} {Γ : ℤ → ℤ → ℤ × ℤ}
    (hΓ : ∀ i ∈ A, IsBigeodesic ω (Γ i) ∧ ∀ n, H.Adj (Γ i n) (Γ i (n + 1)))
    (hcover : ∀ x y, H.Adj x y → ∃ i ∈ A, ∃ n,
      (Γ i n = x ∧ Γ i (n + 1) = y) ∨ (Γ i n = y ∧ Γ i (n + 1) = x))
    {x y : ℤ × ℤ} (hxy : H.Adj x y) :
    ∃ ℓ : ℤ → ℤ × ℤ, IsBigeodesic ω ℓ ∧
      (∀ n, H.Adj (ℓ n) (ℓ (n + 1))) ∧ ℓ 0 = x ∧ ℓ 1 = y := by
  obtain ⟨i, hi, n, h | h⟩ := hcover x y hxy
  · refine ⟨fun k => Γ i (n + k), RowVelocity.line_shift (hΓ i hi).1 n, ?_, ?_, ?_⟩
    · intro k
      simpa only [add_assoc] using (hΓ i hi).2 (n + k)
    · simpa only [add_zero] using h.1
    · exact h.2
  · refine ⟨fun k => Γ i (n + 1 - k), ?_, ?_, ?_, ?_⟩
    · simpa only [sub_eq_add_neg] using
        RowVelocity.line_reverse (RowVelocity.line_shift (hΓ i hi).1 (n + 1))
    · intro k
      have he : n + 1 - (k + 1) + 1 = n + 1 - k := by omega
      simpa only [he] using ((hΓ i hi).2 (n + 1 - (k + 1))).symm
    · simpa only [sub_zero] using h.2
    · simpa only [add_sub_cancel_right] using h.1

end AhlbergHoffman.A2.PartC.StripLimit
