import KRFComplex.Taming
import KRFRank.Leaves
import KRFRank.ProductLimit

/-! # Nearly holomorphic compact slices in the original flow -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set

open DifferentialGeometry.Geometry.Metric.Convergence


open Product Whole DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
set_option backward.isDefEq.respectTransparency false

variable {P : PointedRiemannianManifold.{u} (𝓡 n)} {B : TangentJ (𝓡 n) P.M}
  {u : C^∞⟮𝓡 n, P.M; ℝ⟯} {V : ℕ → TangentJ (𝓡 n) P.M}
  {p : M} {T : ℕ → ℝ} {ht : ∀ i, 0 < T i}

open Sphere

variable {d : ℕ} {c : ℝ}

/-- Quantitative control for an actual map from the compact factor.
All quantities in the target are measured with the indicated metric. -/
structure ApproxSlice (C : RicciFactor.{u} d c) (g : SmoothRiemannianMetric (𝓡 n) M)
    (J : TangentJ (𝓡 n) M) (p : M) (ε : ℝ) (f : C.N → M) : Prop where
  smooth : ContMDiff (𝓡 d) (𝓡 n) ∞ f
  injective : Function.Injective f
  through : p ∈ Set.range f
  tame : ∀ x v, (1/4:ℝ) * (C.flow.S.metric 0).inner x v v ≤
    g.inner (f x) (J (f x) (mfderiv (𝓡 d) (𝓡 n) f x v))
      (mfderiv (𝓡 d) (𝓡 n) f x (C.complex x v))
  defect : ∀ x v,
    let L := mfderiv (𝓡 d) (𝓡 n) f x
    let w := J (f x) (L v) - L (C.complex x v)
    g.inner (f x) w w ≤ ε * (C.flow.S.metric 0).inner x v v

omit [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] in
theorem ApproxSlice.immersion {C : RicciFactor.{u} d c}
    {g : SmoothRiemannianMetric (𝓡 n) M} {ε : ℝ} {f : C.N → M}
    (h : ApproxSlice C g J p ε f) (x : C.N) :
    Function.Injective (mfderiv (𝓡 d) (𝓡 n) f x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hn
  have ht := h.tame x v
  rw [hv,map_zero,map_zero] at ht
  exact (mul_pos (by norm_num : (0:ℝ) < 1/4) ((C.flow.S.metric 0).pos x v hn)).not_ge ht

omit [ConnectedSpace M] in
theorem Blowdown.approximate (h : Blowdown F J κ p ht P B u V) {ε : ℝ} (he : 0 < ε)
    (C : RicciFactor.{u} d c) [CompactSpace C.N] {j : C.N → P.M}
    (hj : HolomorphicImmersion (C.flow.S.metric 0) C.complex P.metric B j)
    (hi : Function.Injective j) (hx : P.basepoint ∈ Set.range j) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᶠ i in atTop, ∃ f : C.N → M,
      ApproxSlice C ((F.dilate (ht (σ i))).metric 0) J p ε f := by
  obtain ⟨σ,G,D,hσ,hg,hp,hd⟩ := h.comparisons
  have hk := isCompact_range hj.smooth.continuous
  refine ⟨σ,hσ,?_⟩
  filter_upwards [(hd _ hk).2,h.smooth.tames hg h.shrinker.kahler hk,
    h.smooth.defect hg hk he] with i hi' hpos herr
  let f := (D i) ∘ j
  have hs x := hi'.1 (mem_range_self (f := j) x)
  have hs' x := (D i).contMDiffOn.contMDiffAt ((D i).open_source.mem_nhds (hs x))
  have heq x v : mfderiv (𝓡 d) (𝓡 n) f x v =
      mfderiv (𝓡 n) (𝓡 n) (D i) (j x) (mfderiv (𝓡 d) (𝓡 n) j x v) :=
    mfderiv_comp_apply x ((hs' x).mdifferentiableAt (by decide))
      (hj.smooth.mdifferentiableAt (by decide)) v
  refine ⟨f,fun x => (hs' x).comp x (hj.smooth x),?_,?_,?_,?_⟩
  · exact fun x y hxy => hi ((D i).injOn (hs x) (hs y) hxy)
  · obtain ⟨x,hx⟩ := hx
    exact ⟨x,by rw [show f x = D i (j x) from rfl,hx,hp i]⟩
  · intro x v
    obtain ⟨hc,hm⟩ := hi'.2 (j x) (mem_range_self x)
    have hu := hpos (j x) (mem_range_self x) (mfderiv (𝓡 d) (𝓡 n) j x v)
    rw [hm,hc,hj.isometry] at hu
    rw [heq,heq,hj.complex]
    exact hu
  · intro x v
    dsimp only
    obtain ⟨hc,hm⟩ := hi'.2 (j x) (mem_range_self x)
    have hu := herr (j x) (mem_range_self x) (mfderiv (𝓡 d) (𝓡 n) j x v)
    rw [hm,map_sub,hc,hj.isometry] at hu
    rw [heq,heq,hj.complex]
    exact hu

end Backward
end AncientKRF
end
