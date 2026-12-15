import TriangleSimplicity.Basis

/-! All reference data are reduced to integrals of two fixed explicit functions. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

open Collapse Doublet

theorem frame (m : Moments) {T : Triangle} {x y : ℝ} (c : AtApex T x y)
    (hy : 0 < y) (hs : 0 < strain x y) :
    Nonempty (Doublet.Frame T (Doublet.scale x y) (strain x y)) := by
  obtain ⟨d⟩ := direction hs
  obtain ⟨R⟩ := trio m d.unit
  obtain ⟨f,hf,he⟩ := transplant c hy d
  have ht (u) : mass (f.symm u) = mass u := by rw [← hf (f.symm u),f.apply_symm_apply]
  refine ⟨{
    A := fun u => energy (f.symm u)
    B := fun u => bend d.a d.b (f.symm u)
    form := fun u => by simpa only [f.apply_symm_apply] using he (f.symm u)
    bounded := fun _ => bend_le d.unit _
    lift := f.toLinearMap.comp R.lift
    coeff := R.coeff.comp f.symm.toLinearMap
    readback := fun z => by simp [R.read]
    mass_lift := fun z => by simp [hf,R.mass_eq]
    energy_lift := fun z => by simp [R.energy_eq]
    modes := fun b c => by simpa [Trio.lift] using R.low b c
    orth := ?_
    decomp := ?_ }⟩
  · intro u hu
    change ((ip R.g (f.symm u),ip R.u (f.symm u)),ip R.v (f.symm u)) = 0 at hu
    rw [← ht u]
    exact R.high _ (congrArg (fun p => p.1.1) hu) (congrArg (fun p => p.1.2) hu)
      (congrArg Prod.snd hu)
  · intro z u hu
    change mass (f (R.lift z) + u) = m0 z + mass u ∧
      energy (f.symm (f (R.lift z) + u)) = a0 z + energy (f.symm u)
    rw [← ht (f (R.lift z) + u),map_add,f.symm_apply_apply,← ht u]
    exact R.decomp z (f.symm u) hu

theorem near (m : Moments) {T : Triangle} {x y : ℝ} (c : Chart T x y) (hs : 1.478 ≤ y/x) :
    SimpleSecond T := by
  obtain ⟨hm,hp,hh⟩ := geometry c hs
  obtain ⟨R⟩ := frame m c.toAtApex c.height hp
  exact R.simple hm hp hh

end TriangleSimplicity.Equi
