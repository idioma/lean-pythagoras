import Mathlib

/-!
# The Pythagorean theorem, proved from the inner product

We work in the Euclidean plane: points of `EuclideanSpace ℝ (Fin 2)`.
The right angle is expressed as "the two legs, seen as vectors from the corner, have inner product 0".
-/

open EuclideanGeometry

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Pythagoras for vectors: if two vectors are perpendicular (inner product zero),
then the squared length of their difference is the sum of the squared lengths. -/
theorem pythagoras_vectors (u v : Plane) (h : inner ℝ u v = 0) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  -- Expand the squared norm of a difference: ‖u - v‖² = ‖u‖² - 2⟪u, v⟫ + ‖v‖².
  rw [norm_sub_sq_real u v]
  -- The middle term vanishes because the inner product is 0.
  rw [h]
  ring

/-- Pythagoras for a right triangle: if the angle at `b` of the triangle `a b c` is a right angle,
then the square of the hypotenuse `a c` equals the sum of the squares of the legs `a b` and `c b`. -/
theorem pythagoras (a b c : Plane) (h : ∠ a b c = Real.pi / 2) :
    dist a c ^ 2 = dist a b ^ 2 + dist c b ^ 2 := by
  -- Step 1: a right angle means the two legs are perpendicular as vectors.
  have h' : InnerProductGeometry.angle (a -ᵥ b) (c -ᵥ b) = Real.pi / 2 := h
  have hinner : inner ℝ (a -ᵥ b) (c -ᵥ b) = 0 :=
    (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two (a -ᵥ b) (c -ᵥ b)).mpr h'
  -- Step 2: the vector from c to a is the difference of the two legs.
  have hdiff : (a -ᵥ b) - (c -ᵥ b) = a -ᵥ c := vsub_sub_vsub_cancel_right a c b
  -- Step 3: distances are lengths of difference vectors.
  rw [dist_eq_norm_vsub Plane a c, dist_eq_norm_vsub Plane a b, dist_eq_norm_vsub Plane c b, ← hdiff]
  -- Step 4: apply the vector version.
  exact pythagoras_vectors (a -ᵥ b) (c -ᵥ b) hinner

/-- The converse: if the squared distances satisfy the Pythagorean relation,
then the angle at `b` is a right angle. -/
theorem right_angle_of_pythagoras (a b c : Plane)
    (h : dist a c ^ 2 = dist a b ^ 2 + dist c b ^ 2) : ∠ a b c = Real.pi / 2 := by
  have hdiff : (a -ᵥ b) - (c -ᵥ b) = a -ᵥ c := vsub_sub_vsub_cancel_right a c b
  have key : ‖(a -ᵥ b) - (c -ᵥ b)‖ ^ 2 = ‖a -ᵥ b‖ ^ 2 + ‖c -ᵥ b‖ ^ 2 := by
    rw [hdiff, ← dist_eq_norm_vsub Plane a c, ← dist_eq_norm_vsub Plane a b,
      ← dist_eq_norm_vsub Plane c b]
    exact h
  have hinner : inner ℝ (a -ᵥ b) (c -ᵥ b) = 0 := by
    have hexp := norm_sub_sq_real (a -ᵥ b) (c -ᵥ b)
    rw [key] at hexp
    linarith
  exact (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two (a -ᵥ b) (c -ᵥ b)).mp hinner

/-- A quick numeric check: the 3-4-5 triangle with the right angle at the origin. -/
example :
    dist (!₂[(3 : ℝ), 0] : Plane) (!₂[(0 : ℝ), 4]) ^ 2 =
      dist (!₂[(3 : ℝ), 0] : Plane) (!₂[(0 : ℝ), 0]) ^ 2 +
        dist (!₂[(0 : ℝ), 4] : Plane) (!₂[(0 : ℝ), 0]) ^ 2 := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]
  norm_num

#print axioms pythagoras
#print axioms right_angle_of_pythagoras
