import KRFRank.Leaves
/-! # A global foliation of rank two limits by embedded holomorphic spheres -/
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

theorem sphere_leaves {k : ℕ} {c : ℝ} (C : RicciFactor.{u} 2 c)
    (ha : Sphere.Curved (C.flow.S.metric 0) C.complex)
    (e : (C.N × CSpace k) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ,CSpace k),𝓡 n⟯ P.M)
    (hi : ∀ z : CSpace k, HolomorphicImmersion (C.flow.S.metric 0) C.complex
      P.metric B (fun x => e (x,z))) :
    ∃ Φ : (OnePoint ℂ × CSpace k) ≃ₜ P.M, ∀ z, AffineSphere (P := P) B (fun x => Φ (x,z)) := by
  obtain ⟨a,hu,hc,hpole⟩ := ha.riemann_sphere (by simp)
  let Φ := (a.prodCongr (Homeomorph.refl (CSpace k))).trans e.toHomeomorph
  refine ⟨Φ,?_⟩
  intro y
  let i : C.N → P.M := fun x => e (x,y)
  have hι : HolomorphicImmersion (C.flow.S.metric 0) C.complex P.metric B i := hi y
  have hin := hι.injective_derivative
  change AffineSphere (P := P) B (i ∘ a)
  let v (z : ℂ) := a z
  let f := i ∘ v
  have hD (z w : ℂ) : mfderiv 𝓘(ℝ,ℂ) (𝓡 n) f z w =
      mfderiv (𝓡 2) (𝓡 n) i (v z)
        (mfderiv 𝓘(ℝ,ℂ) (𝓡 2) v z w) :=
    mfderiv_comp_apply z (hι.smooth.mdifferentiableAt (by decide))
      (hu.smooth.mdifferentiableAt (by decide)) w
  refine ⟨hι.smooth.continuous.comp a.continuous,⟨hι.smooth.comp hu.smooth,?_⟩,?_,
    hpole.post hι.smooth hin⟩
  · intro z
    change mfderiv 𝓘(ℝ,ℂ) (𝓡 n) f z Complex.I = B (i (v z)) (mfderiv 𝓘(ℝ,ℂ) (𝓡 n) f z (1:ℂ))
    rw [hD,hD,← hι.complex]
    exact congrArg (mfderiv (𝓡 2) (𝓡 n) i (v z)) (hu.cr z)
  · intro z w hw
    change mfderiv 𝓘(ℝ,ℂ) (𝓡 n) f z w ≠ 0
    rw [hD]
    exact fun hz => hc.nonzero z w hw (hin _ (hz.trans (map_zero _).symm))


/-- A rank two observation on a single limiting tangent space suffices. -/
theorem Blowdown.sphere_foliation (h : Blowdown F J κ p ht P B u V) (hs : F.KappaSolution J κ)
    {x : P.M} (hr : ricciRank P.metric x = 2) :
    ∃ k : ℕ, n = 2 + 2*k ∧ ∃ Φ : (OnePoint ℂ × CSpace k) ≃ₜ P.M,
      ∀ z, AffineSphere (P := P) B (fun a => Φ (a,z)) := by
  obtain ⟨_,G,d,k,c,C,he,_,hdk,_,_,_,hr',_,_,ha,hm⟩ := h.product hs
  have hd : d = 2 := (hr' x).symm.trans hr
  subst d
  obtain ⟨e,hi⟩ := hm.leaves
  rw [he] at hi
  exact ⟨k,hdk,sphere_leaves C ha e hi⟩

theorem Blowdown.four_foliation (h : Blowdown F J κ p ht P B u V) (hs : F.KappaSolution J κ)
    (hn : ¬ CompactSpace M) (hd : n = 4) :
    ∃ Φ : (OnePoint ℂ × CSpace 1) ≃ₜ P.M,
      ∀ z, AffineSphere (P := P) B (fun a => Φ (a,z)) := by
  obtain ⟨_,_,G,C,he,_,_,_,ha,hm⟩ := h.small_noncompact hs hn hd.le
  obtain ⟨e,hi⟩ := hm.leaves
  rw [he] at hi
  exact sphere_leaves C ha e hi

end Backward
end AncientKRF
end
