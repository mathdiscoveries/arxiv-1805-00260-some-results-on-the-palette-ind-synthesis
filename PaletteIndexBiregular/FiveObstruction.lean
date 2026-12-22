/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PaletteIndexBiregular.DeficitEngine

@[expose] public section

namespace PaletteIndexBiregular

open Classical

/-- A color belonging to one specified palette on the three-palette side
but not a second one can only have two possible frequencies on that side. -/
def distinguishes (x z u v : ℕ) : Prop :=
  x = u ∨ x = v ∨ x = u+v ∨ x+z = u ∨ x+z = v ∨ x+z = u+v

/-- A color of a larger palette on the three-palette side, outside a
specified smaller palette, must have the other smaller palette's weight. -/
def occursIn (u x y z : ℕ) : Prop :=
  u = x ∨ u = x+y ∨ u = x+z ∨ u = x+y+z

/-- If the two-palette side has larger palettes, each has to have a
color outside any specified palette on the three-palette side. -/
def occursOutside (u v y z : ℕ) : Prop :=
  u = y ∨ u = z ∨ u = y+z ∨ u+v = y ∨ u+v = z ∨ u+v = y+z

set_option maxHeartbeats 2000000

lemma smaller_two (u v x y z : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hbal : 5*(u+v) = 7*(x+y+z) ∨ 7*(u+v) = 9*(x+y+z))
    (hxy : distinguishes x y u v)
    (hxz : distinguishes x z u v)
    (hyz : distinguishes y z u v)
    (hyx : distinguishes y x u v)
    (hzx : distinguishes z x u v)
    (hzy : distinguishes z y u v)
    (hxu : occursIn u x y z)
    (hxv : occursIn v x y z)
    (hyu : occursIn u y z x)
    (hyv : occursIn v y z x)
    (hzu : occursIn u z x y)
    (hzv : occursIn v z x y)
    : False := by
  have he : u = v := by
    clear hxy hxz hyz hyx hzx hzy
    unfold occursIn at *
    omega
  subst v
  clear hxv hyv hzv
  unfold distinguishes occursIn at *
  omega

/-- If the two weights differ, the three nonzero subset sums of a
pair must contain both weights or their sum. -/
lemma outside_pair {u v y z : ℕ} (hne : u ≠ v) (a : occursOutside u v y z)
    (b : occursOutside v u y z) :
    y = u+v ∨ z = u+v ∨ y+z = u+v ∨
    (y+z = u ∧ (y = v ∨ z = v)) ∨ (y+z = v ∧ (y = u ∨ z = u)) := by
  unfold occursOutside at *
  omega

lemma outside_distinct {u v x y z : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hbal : 7*(u+v) = 5*(x+y+z) ∨ 9*(u+v) = 7*(x+y+z))
    (hne : u ≠ v)
    (hxu : occursOutside u v y z) (hxv : occursOutside v u y z)
    (hyu : occursOutside u v z x) (hyv : occursOutside v u z x)
    (hzu : occursOutside u v x y) (hzv : occursOutside v u x y) : False := by
  have h1 := outside_pair hne hxu hxv
  have h2 := outside_pair hne hyu hyv
  have h3 := outside_pair hne hzu hzv
  clear hxu hxv hyu hyv hzu hzv
  omega

lemma outside_equal {u x y z : ℕ} (hu : 0 < u)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hbal : 7*(u+u) = 5*(x+y+z) ∨ 9*(u+u) = 7*(x+y+z))
    (hxu : occursOutside u u y z) (hyu : occursOutside u u z x)
    (hzu : occursOutside u u x y)
    (hxy : distinguishes x y u u) (hyz : distinguishes y z u u)
    (hzx : distinguishes z x u u) : False := by
  have pair (a b : ℕ) (ho : occursOutside u u a b) :
      a = u ∨ b = u ∨ a+b = u ∨ a = 2*u ∨ b = 2*u ∨ a+b = 2*u := by
    unfold occursOutside at ho; omega
  have h1 := pair _ _ hxu
  have h2 := pair _ _ hyu
  have h3 := pair _ _ hzu
  clear hxu hyu hzu
  have hh : (x = u ∧ y = u) ∨ (y = u ∧ z = u) ∨ (z = u ∧ x = u) := by
    clear hxy hyz hzx
    omega
  clear h1 h2 h3
  rcases hh with h | h | h
  · unfold distinguishes at hzx; omega
  · unfold distinguishes at hxy; omega
  · unfold distinguishes at hyz; omega

lemma larger_two (u v x y z : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hbal : 7*(u+v) = 5*(x+y+z) ∨ 9*(u+v) = 7*(x+y+z))
    (hxy : distinguishes x y u v)
    (hxz : distinguishes x z u v)
    (hyz : distinguishes y z u v)
    (hyx : distinguishes y x u v)
    (hzx : distinguishes z x u v)
    (hzy : distinguishes z y u v)
    (hxu : occursOutside u v y z)
    (hxv : occursOutside v u y z)
    (hyu : occursOutside u v z x)
    (hyv : occursOutside v u z x)
    (hzu : occursOutside u v x y)
    (hzv : occursOutside v u x y)
    : False := by
  by_cases he : u = v
  · subst v
    exact outside_equal hu hx hy hz hbal hxu hyu hzu hxy hyz hzx
  · exact outside_distinct hu hv hx hy hz hbal he hxu hxv hyu hyv hzu hzv

end PaletteIndexBiregular
