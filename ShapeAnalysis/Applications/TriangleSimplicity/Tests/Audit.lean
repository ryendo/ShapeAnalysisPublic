import TriangleSimplicity

open TriangleSimplicity ShapeAnalysis ShapeAnalysis.Triangle

#print MainStatement
#print SimpleSecond
#check First.gap
#check First.simple
#check simple_iff_upper_gap
#check Slices.third
#check Gluing.lift
#check Gluing.second
#check thin_margin
#check simple_thin
#check simple_band
#check band_margin
#check simple_of_thin
#check simple_of_base
#check thin_gap
#check main_of_inputs
#check Doublet.main_short
#check Doublet.Frame.gap
#check Doublet.Frame.wide_gap
#check Doublet.geometry
#check Doublet.reduced_count
#check Certificates.main_of_meshes
#check Certificates.Example.endpoints
#check simple_box
#check Barrier.coercive
#check Ritz.two_trials
#check Fibre.mixed
#check Fibre.dilation_norm
#check Ritz.wave_energy
#check Ritz.physical
#print Ritz.Lift
#check Ritz.trial_input
#print axioms simple_iff
#print axioms First.log_energy
#print axioms First.one_sign
#print axioms First.gap
#print axioms First.simple
#print axioms simple_iff_upper_gap
#print axioms normalize_apex
#print axioms simple_right_region
#print axioms simple_box
#print axioms Grid.checked
#print axioms Grid.size
#print axioms Grid.checkedBins
#print axioms Grid.middle
#print axioms Tip.split
#print axioms Tip.pullback
#print axioms sphere_distance
#print axioms directed_distance
#print axioms Barrier.checked
#print axioms Barrier.coercive
#print axioms Ritz.checked
#print axioms Ritz.two_trials
#print axioms Fibre.ortho
#print axioms Fibre.dilation_norm
#print axioms Fibre.wave_x
#print axioms Fibre.mixed
#print axioms Ritz.wave_energy
#print axioms Ritz.physical
#print axioms Ritz.trial_input
#print axioms Fibre.lower
#print axioms Fibre.sharp
#print axioms Fibre.local_form
#print axioms smooth_lower
#print axioms Slices.exchange
#print axioms Slices.third
#print axioms thin_gap
#print axioms band_margin
#print axioms simple_band
#print axioms Gluing.Good.realize
#print axioms Gluing.supported
#print axioms Gluing.evaluate
#print axioms Gluing.lift
#print axioms Gluing.second
#print axioms thin_margin
#print axioms simple_thin
#print axioms simple_of_thin
#print axioms simple_of_base
#print axioms main_of_inputs
#print axioms Doublet.matrix
#print axioms Doublet.geometry
#print axioms Doublet.Frame.interpolate
#print axioms Doublet.Frame.wide_gap
#print axioms Doublet.Frame.gap
#print axioms Doublet.reduced_count
#print axioms Doublet.main_short
#print axioms Certificates.Upper.sound
#print axioms Certificates.Lower.sound
#print axioms Certificates.Example.endpoints
#print axioms Certificates.main_of_meshes

-- The displayed example has three unequal sides.
example : SimpleSecond (triangle (53/100) (47/100) (by norm_num)) :=
  simple_box (triangle_apex _ _ _) (by norm_num) (by norm_num)

-- The exact height boundary is included.
example : SimpleSecond (triangle (1/2) 0.0262 (by norm_num)) := by
  apply simple_thin (x := 1/2) (y := 0.0262) _ le_rfl
  exact ⟨triangle_apex _ _ _, le_rfl, by norm_num, by norm_num, Or.inr (by norm_num)⟩

example : SimpleSecond (triangle (9/10) 0.3247 (by norm_num)) := by
  apply simple_band (x := 9/10) (y := 0.3247) _ le_rfl
  exact ⟨triangle_apex _ _ _, by norm_num, by norm_num, by norm_num, Or.inl (by norm_num)⟩

-- The chosen base is shorter than another side and the apex projects
-- strictly beyond it. The test does not require a normalized chart.
example : SimpleSecond (triangle 1.2 0.025 (by norm_num)) := by
  apply simple_of_base
  have p := triangle_apex 1.2 0.025 (by norm_num)
  dsimp only
  rw [p.right,p.left,p.apex,show (4:ℕ) = 2*2 by decide,pow_mul,dist_pt,dist_pt,dist_pt]
  norm_num

-- Degenerate or corrupt certificates must fail before any spectral use.
example : Grid.sweep Grid.start [] = false := by decide +kernel
example : Grid.bins 1 0 = false := by decide +kernel
example : Grid.across 1 1 1 0 = false := by decide +kernel
example : Barrier.tile 0 1 0 10000 0 0 0 = false := by decide +kernel
example : Barrier.cover 0 [] = false := by decide +kernel
example : Ritz.psd ⟨1,2,1⟩ = false := by decide +kernel
example : Ritz.joined [1] [0] = false := by decide +kernel
example : Ritz.cover 0 [] = false := by decide +kernel
#check Equi.total
#check Equi.solution
#check Equi.complement
#check Equi.levels
#print axioms Equi.total
#print axioms Equi.solution
#print axioms Equi.complement
#print axioms Equi.fourth
#print axioms Equi.levels
#print Equi.Moments
#check Equi.transplant
#check Equi.frame
#check Equi.near
#check Equi.main
#print axioms Equi.transplant
#print axioms Equi.frame
#print axioms Equi.main
#check Equi.moments
#check Equi.margin
#check Equi.simple_near
#print Doublet.Corners
#check Equi.main_of_corners
#print axioms Equi.Integral.slices
#print axioms Equi.Integral.sq_bundle
#print axioms Equi.Integral.check_sz
#print axioms Equi.moments
#print axioms Equi.margin
#print axioms Equi.simple_near
#print axioms Equi.main_of_corners
#check Disks.equi
#check Disks.right
#check Prune.skip_sound
#check Prune.remaining
#print Prune.Strict
#print Prune.Batch
#check Prune.main
#check Prune.main_of_meshes
#print axioms Disks.equi
#print axioms Prune.skip_sound
#print axioms Prune.remaining
#print axioms Prune.main
#print axioms Prune.main_of_meshes
#check Certificates.Mixed.sound
#check Certificates.lower_form
#check Certificates.RoundedUpper.sound
#check Certificates.Example.one_lower
#check Certificates.Example.rounded_upper
#check Prune.main_of_mixed
#print axioms Certificates.Mixed.sound
#print axioms Certificates.lower_form
#print axioms Certificates.RoundedUpper.sound
#print axioms Certificates.Example.one_lower
#print axioms Certificates.Example.rounded_upper
#print axioms Prune.main_of_mixed
#check Edge.column_exists
#check Edge.energy
#check Edge.scale
#check Edge.lower_checked
#check Edge.second
#check Edge.Pilot.endpoints
#check Edge.main
#print axioms Edge.column_exists
#print axioms Edge.energy
#print axioms Edge.scale
#print axioms Edge.lower_checked
#print axioms Edge.second
#print axioms Edge.Pilot.endpoints
#print axioms Edge.main

-- Do not accept the coarse grid at the intended fine-grid thresholds.
open Edge.Pilot in
set_option maxRecDepth 8000 in
example : Edge.check (Edge.upperQ left trial 143) zero = false := by decide +kernel

open Edge.Pilot in
example : Edge.lowerOK right edges 1 (1/50) 144 zero = false := by decide +kernel

-- Two copies of the same link give a common null vector.
open Edge.Pilot in
set_option maxRecDepth 8000 in
example : Edge.lowerOK right (fun _ : Fin 2 => (p,mid)) 1 (1/50) (100/27) zero = false := by
  decide +kernel

#print TriangleSimplicity.Moments.Pentagon
#check TriangleSimplicity.Moments.main
#print axioms TriangleSimplicity.Moments.main
#print axioms TriangleSimplicity.Moments.middle
#print axioms TriangleSimplicity.Moments.transport
#check TriangleSimplicity.Moments.lower
#print axioms TriangleSimplicity.Moments.gram
#print axioms TriangleSimplicity.Moments.tail
#print axioms TriangleSimplicity.Moments.lower
#print axioms TriangleSimplicity.Moments.form_eq

#check TriangleSimplicity.Moments.certified_lower
#check TriangleSimplicity.Moments.upper_ok
#print axioms TriangleSimplicity.Moments.checked9
#print axioms TriangleSimplicity.Moments.checked10
#print axioms TriangleSimplicity.Moments.checked11
#print axioms TriangleSimplicity.Moments.pentagon
#print axioms TriangleSimplicity.Moments.cap
#check TriangleSimplicity.normalized_gap
#print axioms TriangleSimplicity.normalized_gap
#check TriangleSimplicity.middle_bounds
#print axioms TriangleSimplicity.middle_bounds
#print axioms TriangleSimplicity.Moments.certified_lower
#print axioms TriangleSimplicity.Moments.upper_ok

-- With a zero lower endpoint the terminal Riccati value must be nonnegative.
open TriangleSimplicity.Band in
example : chain range0 0 9 1 true 1 (-1) [] = false := by decide +kernel

-- Detect missing checks for the sign, nonzero margin, and strict determinant.
open TriangleSimplicity.Moments in
example : allowed 500 95000 0 = false := by decide +kernel

open TriangleSimplicity.Moments in
example : block (inverseTest 0) [((0,0),[1])] [((0,0),[0])] = false := by decide +kernel

open TriangleSimplicity.Moments in
example : residual (fun _ _ => -1) (0,0) (0,0) 0 = false := by decide +kernel

open TriangleSimplicity.Moments in
example : bound 500 95000 867 paircc paircc paircc = false := by decide +kernel

-- Check the statement directly on Euclidean vertices, the interior of
-- their convex hull, and the second variational level of the Dirichlet problem.
open SpectralGeometry in
example (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (h : ¬ ∃ r : ℝ, ∀ i j : Fin 3, i ≠ j → dist (T.points i) (T.points j) = r) :
    ((ShapeAnalysis.Triangle.domain T).carrier : Set _) = interior (convexHull ℝ (Set.range T.points)) ∧
    let P := @dirichletVariationalProblem 2 (ShapeAnalysis.Triangle.domain T) (Sobolev.realization (ShapeAnalysis.Triangle.domain T))
    Module.finrank ℝ (variationalEigenspace P
      (variationalEigenvalueAt P ⟨2, SpecGeo.valid (ShapeAnalysis.Triangle.domain T) 2⟩)) = 1 :=
  ⟨rfl, TriangleSimplicity.second_dirichlet_eigenvalue_is_simple T h⟩

#check TriangleSimplicity.strict_gaps
#check TriangleSimplicity.second_dirichlet_eigenvalue_is_simple
#print TriangleSimplicity.main
#print axioms TriangleSimplicity.strict_gaps
#print axioms TriangleSimplicity.second_dirichlet_eigenvalue_is_simple
#print axioms TriangleSimplicity.main
