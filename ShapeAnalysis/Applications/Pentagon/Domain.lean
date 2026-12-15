import ShapeAnalysis.Certificates.TriangleProjection
import ShapeAnalysis.Certificates.PolynomialCluster

/-! A pentagon obtained by removing two corner elements of the parent mesh. -/
open Set MeasureTheory SpectralGeometry SpectralGeometry.Sobolev
open ShapeAnalysis.FEM ShapeAnalysis.FEM.Lattice
namespace ShapeAnalysis.Pentagon

def T : RatTriangle where
  x := ![4,1,0]
  y := ![0,4,0]
  valid := by decide +kernel

noncomputable section

def X (z : Plane) := z 0 - z 1 / 4
def Y (z : Plane) := z 1

theorem cx : Continuous X := by unfold X; fun_prop
theorem cy : Continuous Y := by unfold Y; fun_prop

def region := {z : Plane | 0 < X z ∧ 0 < Y z ∧ X z + Y z < 4 ∧ X z < 3 ∧ Y z < 3}

theorem weights (z : Plane) :
    T.frame.weight 0 z = X z / 4 ∧ T.frame.weight 1 z = Y z / 4 ∧
    T.frame.weight 2 z = 1 - X z / 4 - Y z / 4 := by
  have h : T.dx 0 = 1/4 ∧ T.dy 0 = -1/16 ∧ T.dx 1 = 0 ∧ T.dy 1 = 1/4 ∧
      T.x 2 = 0 ∧ T.y 2 = 0 := by decide +kernel
  obtain ⟨a,b,c,d,e,f⟩ := h
  have k : T.frame.weight 0 z = X z / 4 ∧ T.frame.weight 1 z = Y z / 4 := by
    norm_num [RatTriangle.frame, RatTriangle.weight, a,b,c,d,e,f, X,Y,
      show (0:Fin 3) ≠ 2 by decide, show (1:Fin 3) ≠ 2 by decide] <;> ring <;> trivial
  have hh := T.frame.total z
  rw [Fin.sum_univ_three,k.1,k.2] at hh
  exact ⟨k.1,k.2,by linarith⟩

theorem coords (z : Plane) : z ∈ (T.frame.dom.carrier : Set Plane) ↔
    0 < X z ∧ 0 < Y z ∧ X z + Y z < 4 := by
  change z ∈ T.frame.triangle.region ↔ _
  rw [T.frame.mem_region]
  rw [show (∀ i, 0 < T.frame.weight i z) ↔ 0 < T.frame.weight 0 z ∧
    0 < T.frame.weight 1 z ∧ 0 < T.frame.weight 2 z from
      ⟨fun h => ⟨h 0,h 1,h 2⟩, fun h i => by fin_cases i; exact h.1; exact h.2.1; exact h.2.2⟩,
    (weights z).1,(weights z).2.1,(weights z).2.2]
  constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem sub : region ⊆ (T.frame.dom.carrier : Set Plane) :=
  fun z h => (coords z).mpr ⟨h.1,h.2.1,h.2.2.1⟩

def Ω : EuclideanDomain 2 where
  positive_dim := by decide
  carrier := ⟨region, by
    exact (isOpen_lt continuous_const cx).inter <|
      (isOpen_lt continuous_const cy).inter <|
      (isOpen_lt (cx.add cy) continuous_const).inter <|
      (isOpen_lt cx continuous_const).inter (isOpen_lt cy continuous_const)⟩
  nonempty_carrier := ⟨Reference.point 1 1, by norm_num [region, X, Y]⟩
  isBounded_carrier := T.frame.dom.isBounded_carrier.subset sub

def eigenvalue := SpecGeo.level Ω

theorem compare (i : SpectralIndex) : Triangle.eigenvalue T.frame.triangle i ≤ eigenvalue i :=
  SpecGeo.level_antitone Ω T.frame.dom sub i

def bubble : Bubble Ω where
  p z := X z * Y z * (4 - X z - Y z) * (3 - X z) * (3 - Y z)
  smooth := by unfold X Y; fun_prop
  pos z h := by
    obtain ⟨ha,hb,hc,hd,he⟩ := (show z ∈ region from h)
    have : 0 < 4 - X z - Y z := by linarith
    exact mul_pos (mul_pos (mul_pos (mul_pos ha hb) this) (sub_pos.mpr hd)) (sub_pos.mpr he)
  boundary z h := by
    have hc : z ∈ closure region := h.1
    have hn : z ∉ region := fun hz => h.2 (by rw [Ω.carrier.isOpen.interior_eq]; exact hz)
    have h' := closure_minimal (s := region)
      (t := {v | 0 ≤ X v ∧ 0 ≤ Y v ∧ X v + Y v ≤ 4 ∧ X v ≤ 3 ∧ Y v ≤ 3})
      (fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.1.le,h.2.2.2.2.le⟩)
      ((isClosed_le continuous_const cx).inter <| (isClosed_le continuous_const cy).inter <|
       (isClosed_le (cx.add cy) continuous_const).inter <|
       (isClosed_le cx continuous_const).inter (isClosed_le cy continuous_const)) hc
    obtain ⟨a,b,c,d,e⟩ := h'
    by_contra hp
    simp only [mul_eq_zero,not_or] at hp
    exact hn ⟨lt_of_le_of_ne a (Ne.symm hp.1.1.1.1),lt_of_le_of_ne b (Ne.symm hp.1.1.1.2),
      lt_of_le_of_ne c (fun h => hp.1.1.2 (by linarith)),
      lt_of_le_of_ne d (fun h => hp.1.2 (by linarith)),
      lt_of_le_of_ne e (fun h => hp.2 (by linarith))⟩

end
end ShapeAnalysis.Pentagon
