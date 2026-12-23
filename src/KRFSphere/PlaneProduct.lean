import KRFSphere.Collect
import KRFRank.Adjoin

/-! # Joining a split complex plane to a static product model -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology

namespace AncientKRF.Sphere
open Product Descent Whole
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}
variable {d k : ℕ}

attribute [local instance] PositiveFactor.topology PositiveFactor.charted PositiveFactor.smooth
  PositiveFactor.t2 PositiveFactor.sigma PositiveFactor.simply PositiveFactor.compact

local notation "C" k => 𝓘(ℝ,CSpace k)

local notation "R" => 𝓘(ℝ,ℝ)
attribute [local instance] PlaneSplit.topology PlaneSplit.charted PlaneSplit.smooth
  PlaneSplit.t2 PlaneSplit.sigma PlaneSplit.simply
variable {l : ℕ} (S : PlaneSplit (fun _ => g) J l)
  {B : PositiveFactor.{u} d}

attribute [local instance 3000] cspace_t2

def StaticModel (B : PositiveFactor.{u} d) (k : ℕ) (g : SmoothRiemannianMetric 𝓘(ℝ,E) M)
    (J : TangentJ 𝓘(ℝ,E) M) : Prop :=
  ∃ e : (B.N × CSpace k) ≃ₘ⟮(𝓘(ℝ,MorseModel d)).prod (C k),𝓘(ℝ,E)⟯ M,
    (∀ x v, mfderiv ((𝓘(ℝ,MorseModel d)).prod (C k)) 𝓘(ℝ,E) e x (rotation B.complex k x v) =
      J (e x) (mfderiv ((𝓘(ℝ,MorseModel d)).prod (C k)) 𝓘(ℝ,E) e x v)) ∧
    pullbackMetricCross g e =
      B.metric.prod (euclideanMetric (E := CSpace k))

theorem curved_adjoin (h : Curved g J) (hm : StaticModel B k (S.h 0) (leftJ S)) :
    ∃ e : (((B.N × CSpace k) × ℝ) × ℝ) ≃ₘ⟮(((𝓘(ℝ,MorseModel d)).prod (C k)).prod R).prod R,𝓘(ℝ,E)⟯ M,
      (∀ x (v : TangentSpace ((((𝓘(ℝ,MorseModel d)).prod (C k)).prod R).prod R) x), mfderiv ((((𝓘(ℝ,MorseModel d)).prod (C k)).prod R).prod R) 𝓘(ℝ,E) e x
          ((rotation B.complex k x.1.1 v.1.1,v.2),-v.1.2) =
        J (e x) (mfderiv ((((𝓘(ℝ,MorseModel d)).prod (C k)).prod R).prod R) 𝓘(ℝ,E) e x v)) ∧
      pullbackMetricCross g e =
        planeMetric (B.metric.prod (euclideanMetric (E := CSpace k))) := by
  obtain ⟨e,he,hg⟩ := hm
  let Z := Diffeomorph.refl R ℝ ∞
  let D := e.prodCongr Z
  let a := combine S.F D
  let I := (𝓘(ℝ,MorseModel d)).prod (C k)
  let K := 𝓘(ℝ,MorseModel l)
  let L := (I.prod R).prod R
  let T := (K.prod R).prod R
  refine ⟨a,?_,?_⟩
  · intro x v
    have dD (p : (B.N × CSpace k) × ℝ) (w : TangentSpace I p.1) (u : ℝ) :
        mfderiv (I.prod R) (K.prod R) D p (w,u) = (mfderiv I K e p.1 w,u) := by
      change mfderiv (I.prod R) (K.prod R) (Prod.map e id) p (w,u) = _
      have md : MDifferentiableAt R R id p.2 := mdifferentiableAt_id
      rw [mfderiv_prodMap (e.contMDiff.mdifferentiableAt (by simp)) md,mfderiv_id]
      rfl
    have da (w : TangentSpace I x.1.1) (u b : ℝ) :
        mfderiv L 𝓘(ℝ,E) a x ((w,u),b) =
          mfderiv T 𝓘(ℝ,E) S.F (D x.1,x.2) ((mfderiv I K e x.1.1 w,u),b) := by
      unfold a
      rw [combine_deriv S.F D x (w,u) b,dD]
    change mfderiv L 𝓘(ℝ,E) a x ((rotation B.complex k x.1.1 v.1.1,v.2),-v.1.2) =
      J (S.F (D x.1,x.2)) (mfderiv L 𝓘(ℝ,E) a x ((v.1.1,v.1.2),v.2))
    rw [da,da,he]
    have hh := cross_apply S.F J (D x.1,x.2)
      ((mfderiv I K e x.1.1 v.1.1,v.1.2),v.2)
    erw [plane_action (plane_kahler S h.kahler) (plane_rotates S)] at hh
    exact hh
  · unfold a D Z
    apply combine_iso S.F _ (S.iso 0)
    rw [pullbackMetricCross_prodCongr,pullbackMetricCross_refl]
    exact congrArg (fun g => g.prod (euclideanMetric (E := ℝ))) hg

end AncientKRF.Sphere
end
