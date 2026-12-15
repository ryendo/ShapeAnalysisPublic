import TriangleSimplicity.Dense

/-! Classical equations of the alternating waves. -/
noncomputable section
open ShapeAnalysis ShapeAnalysis.Triangle ShapeAnalysis.FEM ShapeAnalysis.FEM.Reference
open Set MeasureTheory Filter Topology SpectralGeometry SpectralGeometry.Sobolev Real
open scoped ContDiff ComplexConjugate
namespace TriangleSimplicity.Equi

def Helm (l : ℝ) (p : Plane → ℝ) : Prop :=
  ContDiff ℝ ∞ p ∧ ∃ D : Fin 2 → Plane → ℝ, (∀ i, ContDiff ℝ ∞ (D i)) ∧
    (∀ i x, fderiv ℝ p x (axis i) = D i x) ∧
    ∀ x, fderiv ℝ (D 0) x (axis 0) + fderiv ℝ (D 1) x (axis 1) = -l*p x

theorem Helm.add {l p q} (a : Helm l p) (b : Helm l q) : Helm l (fun x => p x + q x) := by
  obtain ⟨ha,f,hf,df,ef⟩ := a
  obtain ⟨hb,g,hg,dg,eg⟩ := b
  refine ⟨ha.add hb,fun i x => f i x + g i x,fun i => (hf i).add (hg i),?_,?_⟩
  · intro i x
    rw [fderiv_fun_add (ha.differentiable (by simp) x) (hb.differentiable (by simp) x),
      add_apply,df,dg]
  · intro x
    rw [fderiv_fun_add ((hf 0).differentiable (by simp) x) ((hg 0).differentiable (by simp) x),
        fderiv_fun_add ((hf 1).differentiable (by simp) x) ((hg 1).differentiable (by simp) x),
        add_apply,add_apply]
    linear_combination ef x + eg x

theorem Helm.sub {l p q} (a : Helm l p) (b : Helm l q) : Helm l (fun x => p x - q x) := by
  obtain ⟨ha,f,hf,df,ef⟩ := a
  obtain ⟨hb,g,hg,dg,eg⟩ := b
  refine ⟨ha.sub hb,fun i x => f i x - g i x,fun i => (hf i).sub (hg i),?_,?_⟩
  · intro i x
    rw [fderiv_fun_sub (ha.differentiable (by simp) x) (hb.differentiable (by simp) x),
      sub_apply,df,dg]
  · intro x
    rw [fderiv_fun_sub ((hf 0).differentiable (by simp) x) ((hg 0).differentiable (by simp) x),
        fderiv_fun_sub ((hf 1).differentiable (by simp) x) ((hg 1).differentiable (by simp) x),
        sub_apply,sub_apply]
    linear_combination ef x - eg x

abbrev Form := Plane →L[ℝ] ℝ
def packet (r : Bool) (L : Form) (c : ℂ) (q : Plane) := part r (c*ph (L q))
theorem smooth_packet (r L c) : ContDiff ℝ ∞ (packet r L c) :=
  (part r).contDiff.comp (contDiff_const.mul (ph_smooth.comp L.contDiff))

theorem diff_packet (r L c) (q v : Plane) :
    fderiv ℝ (packet r L c) q v = packet r L (c*Complex.I*L v) q := by
  have h := (part r).hasFDerivAt.comp q
    ((((Complex.ofRealCLM.hasFDerivAt.comp q L.hasFDerivAt).mul_const Complex.I).cexp).const_mul c)
  rw [show fderiv ℝ (packet r L c) q = _ from h.fderiv]
  change part r (c*(ph (L q)*(Complex.I*L v))) = _
  unfold packet
  congr 1; ring

def square (L : Form) := (L (axis 0))^2 + (L (axis 1))^2

theorem helm_packet (r L c) : Helm (square L) (packet r L c) := by
  refine ⟨smooth_packet ..,fun i => packet r L (c*Complex.I*L (axis i)),
    fun _ => smooth_packet ..,fun _ _ => diff_packet ..,?_⟩
  intro x
  rw [diff_packet,diff_packet,packet,packet,packet,← map_add,← smul_eq_mul (-square L),← map_smul,
    Complex.real_smul,square]
  congr 1
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

def dir (m n : ℕ) (a b : Form) := (m:ℝ) • a - (n:ℝ) • b
def frequency (m n : ℕ) := 4*k^2*((m^2+m*n+n^2 : ℕ) : ℝ)

theorem helm_D (r m n) (a b : Form)
    (hab : square (dir m n a b) = frequency m n)
    (hba : square (dir m n b a) = frequency m n) :
    Helm (frequency m n) (fun x => part r (D m n (a x) (b x))) := by
  have ha := helm_packet r (dir m n a b) (Complex.I/2)
  have hb := helm_packet r (dir m n b a) (Complex.I/2)
  rw [hab] at ha
  rw [hba] at hb
  simp only [D,mul_sub,map_sub]
  exact ha.sub hb

theorem equation (r m n) : Helm (frequency m n) (mode r m n) := by
  unfold mode F
  simp only [map_add]
  refine ((helm_D _ _ _ A C ?_ ?_).add (helm_D _ _ _ B A ?_ ?_)).add
    (helm_D _ _ _ C B ?_ ?_)
  all_goals
    simp [square,dir,A,B,C,z,w,px,py,axis,frequency]
    ring_nf
    rw [j_sq]
    ring

end TriangleSimplicity.Equi
