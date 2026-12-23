import KRFRank.RectangleLaw
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic

/-! # A rectangular operation identifies the space with the product of two retracts -/
noncomputable section
open Set Filter
open scoped Topology

namespace AncientKRF.Rectangles
variable {X : Type*} {m : X → X → X}

abbrev Leaf (m : X → X → X) (p : X) := {x : X // m x p = x}

namespace RectangleLaw

theorem swap (h : RectangleLaw m) : RectangleLaw (Function.swap m) :=
  ⟨h.diag,fun x y z w => h.rect w z y x⟩

theorem left (h : RectangleLaw m) (x y z : X) : m (m x y) z = m x z := by
  simpa only [h.diag] using h.rect x y z z

theorem right (h : RectangleLaw m) (x y z : X) : m x (m y z) = m x z := by
  simpa only [h.diag] using h.rect x x y z

def project (h : RectangleLaw m) (p x : X) : Leaf m p := ⟨m x p,h.left x p p⟩

theorem fix (h : RectangleLaw m) (p : X) (y : Leaf m p) : h.project p y = y :=
  Subtype.ext y.2

theorem onto (h : RectangleLaw m) (p : X) : Function.Surjective (h.project p) :=
  fun y => ⟨y,h.fix p y⟩

theorem same (h : RectangleLaw m) (p : X) (y : Leaf m p) (x : X) : m x y = m x p :=
  (congrArg (m x) y.2.symm).trans (h.right x y p)

def equiv (h : RectangleLaw m) (p : X) : X ≃ Leaf m p × Leaf (Function.swap m) p where
  toFun := fun x => (h.project p x,h.swap.project p x)
  invFun := fun y => m y.1 y.2
  left_inv := fun x => (h.rect x p p x).trans (h.diag x)
  right_inv := fun y => Prod.ext
    (Subtype.ext ((h.left y.1 y.2 p).trans y.1.2))
    (Subtype.ext ((h.right p y.1 y.2).trans y.2.2))

variable [TopologicalSpace X]

theorem continuous (h : RectangleLaw m) (hm : Continuous (fun z : X × X => m z.1 z.2)) (p : X) :
    Continuous (h.project p) :=
  (hm.comp (continuous_id.prodMk (continuous_const (y := p)))).subtype_mk _

theorem compact [CompactSpace X] (h : RectangleLaw m)
    (hm : Continuous (fun z : X × X => m z.1 z.2)) (p : X) : CompactSpace (Leaf m p) :=
  (h.onto p).compactSpace (h.continuous hm p)

theorem connected [ConnectedSpace X] (h : RectangleLaw m)
    (hm : Continuous (fun z : X × X => m z.1 z.2)) (p : X) : ConnectedSpace (Leaf m p) :=
  (h.onto p).connectedSpace (h.continuous hm p)

end RectangleLaw
end AncientKRF.Rectangles
end
