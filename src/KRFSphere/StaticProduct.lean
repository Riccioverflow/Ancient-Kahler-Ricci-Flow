import KRFSphere.PlaneProduct

/-! # The global product of a simply connected Kähler shrinker -/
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

theorem static_step (h : Curved g J) (hm : StaticModel B k (S.h 0) (leftJ S)) :
    StaticModel B (k+1) g J := by
  obtain ⟨f,hf,hg⟩ := curved_adjoin S h hm
  let a := gather (𝓘(ℝ,MorseModel d)) B.N k
  let L := (𝓘(ℝ,MorseModel d)).prod (C (k+1))
  let T := (((𝓘(ℝ,MorseModel d)).prod (C k)).prod R).prod R
  refine ⟨a.trans f,?_,?_⟩
  · intro x v
    have hd (w : TangentSpace L x) :
        mfderiv L 𝓘(ℝ,E) (a.trans f) x w =
          mfderiv T 𝓘(ℝ,E) f (a x) (mfderiv L T a x w) :=
      mfderiv_comp_apply x (f.contMDiff.mdifferentiableAt (by decide))
        (a.contMDiff.mdifferentiableAt (by decide)) w
    have he : mfderiv L T a x (rotation B.complex (k+1) x v) =
        ((rotation B.complex k (a x).1.1 (mfderiv L T a x v).1.1,
          (mfderiv L T a x v).2),-(mfderiv L T a x v).1.2) := collect_rotation B.complex x v
    rw [hd,hd,he]
    exact hf (a x) _
  · rw [← pullbackMetricCross_trans,hg]
    exact collect_metric _


theorem static_product (m : ℕ) {X : Type u} [TopologicalSpace X]
    [ChartedSpace (MorseModel m) X] [IsManifold 𝓘(ℝ,MorseModel m) ∞ X]
    [T2Space X] [SigmaCompactSpace X] [SimplyConnectedSpace X]
    {h : SmoothRiemannianMetric 𝓘(ℝ,MorseModel m) X}
    {K : TangentJ 𝓘(ℝ,MorseModel m) X} (hs : Curved h K) :
    ∃ (d k : ℕ) (B : PositiveFactor.{u} d), m = d + 2*k ∧ StaticModel B k h K := by
  induction m using Nat.strong_induction_on generalizing X with
  | ind m ih =>
    rcases hs.alternative with ⟨hc,hp⟩ | ⟨l,hl,⟨S⟩⟩
    · let : CompactSpace X := hc
      let B : PositiveFactor.{u} m := ⟨X,h,K,hs,hp⟩
      let I := 𝓘(ℝ,MorseModel m)
      let a := dropPoint I X
      refine ⟨m,0,B,by omega,a,?_,dropPoint_iso h⟩
      intro x v
      change mfderiv (I.prod (C 0)) I a x (rotation K 0 x v) =
        K (a x) (mfderiv (I.prod (C 0)) I a x v)
      unfold a
      rw [dropPoint_deriv,dropPoint_deriv]
      rfl
    · have he : m = l + 2 := by simpa [MorseModel] using hl
      obtain ⟨d,k,B,hd,hm⟩ := ih l (by omega) (hs.remove S)
      exact ⟨d,k+1,B,by omega,static_step S hs hm⟩

theorem Curved.split_noncompact [SimplyConnectedSpace M] (h : Curved g J)
    (hn : ¬CompactSpace M) :
    ∃ (d k : ℕ) (B : PositiveFactor.{u} d), 0 < k ∧
      Module.finrank ℝ E = d + 2*k ∧ 2 ≤ d ∧ Even d ∧ StaticModel B k g J := by
  obtain ⟨l,hl,⟨S⟩⟩ := h.alternative.resolve_left (fun hc => hn hc.1)
  obtain ⟨d,k,B,hd,hm⟩ := static_product l (h.remove S)
  exact ⟨d,k+1,B,Nat.succ_pos _,by omega,B.dimension.1,B.dimension.2,static_step S h hm⟩

end AncientKRF.Sphere
end
