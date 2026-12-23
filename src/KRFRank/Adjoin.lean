import KRFRank.Base
import KRFRank.Model
import KRFRank.Action

/-! # Adjoin the common plane to a model of the orthogonal complement -/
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

namespace AncientKRF.Product
open Descent Whole
open DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {P : AncientFlow 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {κ : ℝ}
variable {d k : ℕ}

attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply

local notation "C" k => 𝓘(ℝ,CSpace k)

local notation "R" => 𝓘(ℝ,ℝ)
attribute [local instance] PlaneSplit.topology PlaneSplit.charted PlaneSplit.smooth
  PlaneSplit.t2 PlaneSplit.sigma PlaneSplit.simply
variable {l : ℕ} (S : PlaneSplit P.pastFamily.metric J l) {κ' : ℝ}
  {B : RicciFactor.{u} d κ'}

theorem adjoin (h : P.KappaSolution J κ) (hm : Models B k S.pastBase S.pastJ) :
    ∃ e : (((B.N × CSpace k) × ℝ) × ℝ) ≃ₘ⟮(((𝓡 d).prod (C k)).prod R).prod R,𝓘(ℝ,E)⟯ M,
      (∀ x (v : TangentSpace ((((𝓡 d).prod (C k)).prod R).prod R) x), mfderiv ((((𝓡 d).prod (C k)).prod R).prod R) 𝓘(ℝ,E) e x
          ((Cover.modelRotation B.complex k x.1.1 v.1.1,v.2),-v.1.2) =
        J (e x) (mfderiv ((((𝓡 d).prod (C k)).prod R).prod R) 𝓘(ℝ,E) e x v)) ∧
      ∀ t ≤ 0, pullbackMetricCross (P.S.metric t) e =
        planeMetric ((B.flow.S.metric t).prod (euclideanMetric (E := CSpace k))) := by
  obtain ⟨e,he,hg⟩ := hm
  let Z := Diffeomorph.refl R ℝ ∞
  let D := e.prodCongr Z
  let a := combine S.F D
  let I := (𝓡 d).prod (C k)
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
    change mfderiv L 𝓘(ℝ,E) a x ((Cover.modelRotation B.complex k x.1.1 v.1.1,v.2),-v.1.2) =
      J (S.F (D x.1,x.2)) (mfderiv L 𝓘(ℝ,E) a x ((v.1.1,v.1.2),v.2))
    rw [da,da,he]
    have hh := cross_apply S.F J (D x.1,x.2)
      ((mfderiv I K e x.1.1 v.1.1,v.1.2),v.2)
    erw [plane_action (S.past_kahler h le_rfl) S.past_rotates] at hh
    exact hh
  · intro t ht
    unfold a D Z
    apply combine_iso S.F _ (S.past_iso t ht)
    rw [pullbackMetricCross_prodCongr,pullbackMetricCross_refl]
    exact congrArg (fun g => g.prod (euclideanMetric (E := ℝ))) (hg t ht)

end AncientKRF.Product
end
