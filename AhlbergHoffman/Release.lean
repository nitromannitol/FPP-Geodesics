/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import AhlbergHoffman.Release.Law
public import AhlbergHoffman.Release.ShapeLimit

/-!
# Explicit forms of the law and of the shape norm

The comparator challenges state the theorems for the product law of the weights and for the
shape norm written as a limit of mean passage times. These modules connect the two explicit
objects to the objects of the library's statements:

* `Release.Law`: the product law `Measure.infinitePi fun _ ↦ F` has independent weights with
  law `F`, it is the only such law, and A1 for it is a condition on `F` alone;
* `Release.ShapeLimit`: under A1, `E T(0, ⌊n x⌋) / n` converges to the shape norm at `x`.
-/
