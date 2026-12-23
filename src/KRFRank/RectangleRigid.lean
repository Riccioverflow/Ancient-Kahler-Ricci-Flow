import KRFRank.LocalRigid
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Injective

/-! # Rigidity for a general model, including the product of two manifolds -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open Filter TopologicalSpace
open scoped Topology

namespace AncientKRF.Rectangles
open Geodesic.Naturality.LocalIsometry
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {p : M}
  {U : Set M} {a b : M → M}

def IsoAt (g : SmoothRiemannianMetric I M) (x : M) (a : M → M) : Prop :=
  IsLocalDiffeomorphAt I I ∞ a x ∧
    ∀ v w : TangentSpace I x, g.inner x v w =
      g.inner (a x) (mfderiv I I a x v) (mfderiv I I a x w)

omit [T2Space M] [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem restrict_deriv (O : Opens M) (ha : ∀ x ∈ (O : Set M), IsoAt g x a) (x : O)
    (z : TangentSpace I x) :
    mfderiv I I (fun y : O => a (y : M)) x z = mfderiv I I a (x : M) z := by
  have hc := mfderiv_comp_apply x ((ha _ x.2).1.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val («I» := I) (U := O) (n := ∞)).mdifferentiable (by simp) x) z
  exact hc.trans (congrArg (mfderiv I I a (x : M)) (mfderiv_subtype_val_apply («I» := I) O x z))

theorem rigid_open (hU : IsOpen U) (hc : IsPreconnected U) (hp : p ∈ U)
    (ha : ∀ x ∈ U, IsoAt g x a) (hb : ∀ x ∈ U, IsoAt g x b)
    (he : a p = b p) (hd : mfderiv I I a p = mfderiv I I b p) :
    EqOn a b U := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  let O : Opens M := ⟨U,hU⟩
  let : PreconnectedSpace O := isPreconnected_iff_preconnectedSpace.mp hc
  have hl (f : M → M) (hf : ∀ x ∈ U, IsoAt g x f) :
      IsLocalDiffeomorph I I ∞ (fun x : O => f (x : M)) :=
    DifferentialGeometry.isLocalDiffeomorph_restrict_open O (fun x => (hf x x.2).1)
  have hm (f : M → M) (hf : ∀ x ∈ U, IsoAt g x f) (x : O) (v w : TangentSpace I x) :
      (g.restrictOpen O).inner x v w =
        g.inner (f x) (mfderiv I I (fun y : O => f (y : M)) x v)
          (mfderiv I I (fun y : O => f (y : M)) x w) := by
    rw [restrict_deriv O hf,restrict_deriv O hf]
    exact (hf x x.2).2 v w
  let z : O := ⟨p,hp⟩
  have e := localIso_rigid (g.restrictOpen O) g (hl a ha) (hl b hb) (hm a ha) (hm b hb)
    z he (by
      apply ContinuousLinearMap.ext
      intro v
      exact (restrict_deriv O ha z v).trans
        ((DFunLike.congr_fun hd v).trans (restrict_deriv O hb z v).symm))
  exact fun x hx => congrFun e (⟨x,hx⟩ : O)


omit [T2Space M] [CompleteSpace E] [BoundarylessManifold I M] in
theorem iso_of_norm (ho : IsOpen U) (hs : ∀ x ∈ U, ContMDiffAt I I ∞ a x)
    (hn : ∀ x ∈ U, ∀ v : TangentSpace I x,
      g.inner (a x) (mfderiv I I a x v) (mfderiv I I a x v) = g.inner x v v)
    {x} (hx : x ∈ U) : IsoAt g x a := by
  constructor
  · apply DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_injective_mfderiv
      (fun y hy => (hs y hy).contMDiffWithinAt) ho hx rfl
    intro u v he
    by_contra hne
    have hh := hn x hx (u-v)
    rw [map_sub,he,sub_self,map_zero] at hh
    exact (g.pos x _ (sub_ne_zero.mpr hne)).ne (by simpa using hh)
  intro v w
  have hh := hn x hx (v+w)
  simp only [map_add,add_apply,hn x hx v,hn x hx w,g.symm x w v,
    g.symm (a x) (mfderiv I I a x w) (mfderiv I I a x v)] at hh
  linarith only [hh]

end AncientKRF.Rectangles
end
