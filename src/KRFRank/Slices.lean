import KRFRank.Approximate

/-! # An embedded compact slice through each prescribed center -/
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


/-- The source is a compact positive-Ricci shrinking factor of some blowdown.
Its dimension and its κ constant need not be chosen in advance. -/
def HasSlice (F : AncientFlow (𝓡 n) M) (J : TangentJ (𝓡 n) M)
    (κ : ℝ) (p : M) (ε T : ℝ) : Prop :=
  ∃ (hT : 0 < T) (d k : ℕ) (c : ℝ) (C : RicciFactor.{u} d c) (f : C.N → M),
    n = d + 2*k ∧ Even d ∧ 2 ≤ d ∧ c = κ / 4^k ∧
    (CompactSpace M ↔ k = 0) ∧ CompactSpace C.N ∧
    Curved (C.flow.S.metric 0) C.complex ∧
    ApproxSlice C ((F.dilate hT).metric 0) J p ε f

theorem Blowdown.hasSlice (h : Blowdown F J κ p ht P B u V)
    (hs : F.KappaSolution J κ) {ε : ℝ} (he : 0 < ε) :
    ∃ᶠ i in atTop, HasSlice F J κ p ε (T i) := by
  obtain ⟨_,G,d,k,c,C,hG,_,hd,hev,h2,hc,_,hk,hcpt,ha,hm⟩ := h.product hs
  obtain ⟨e,hj⟩ := hm.leaves
  rw [hG] at hj
  let z := (e.symm P.basepoint).2
  have hi : Function.Injective (fun x : C.N => e (x,z)) :=
    fun _ _ hh => congrArg Prod.fst (e.injective hh)
  have hx : P.basepoint ∈ Set.range (fun x : C.N => e (x,z)) :=
    ⟨(e.symm P.basepoint).1,e.apply_symm_apply P.basepoint⟩
  obtain ⟨σ,hσ,hf⟩ := h.approximate he C (hj z) hi hx
  apply frequently_atTop.mpr
  intro N
  obtain ⟨i,hi',f,hf'⟩ := ((eventually_ge_atTop N).and hf).exists
  exact ⟨σ i,hi'.trans (hσ.id_le i),ht _,d,k,c,C,f,hd,hev,h2,hc,hk,hcpt,ha,hf'⟩

/-- The assertion holds for every sufficiently large scale, not just along
a selected sequence. No existence assumption on holomorphic curves is used. -/
theorem flat_or_slices (h : F.KappaSolution J κ) :
    (∀ q, ComplexEuclidean F J q) ∨
    ∀ p : M, ∀ ε > (0:ℝ), ∀ᶠ T in atTop, HasSlice F J κ p ε T := by
  by_cases hf : ∀ q, ComplexEuclidean F J q
  · exact Or.inl hf
  refine Or.inr (fun p ε he => ?_)
  by_contra! hb
  choose T hT hl using fun i : ℕ => frequently_atTop.mp hb ((i:ℝ)+1)
  have ht (i) : 0 < T i := lt_of_lt_of_le (by positivity) (hT i)
  have hu : Tendsto T atTop atTop := tendsto_atTop_mono
    (fun i => (le_add_of_nonneg_right zero_le_one).trans (hT i)) tendsto_natCast_atTop_atTop
  obtain ⟨P,B,u,V,hc⟩ := (flat_or_blowdown h p ht hu).resolve_left hf
  obtain ⟨i,hi⟩ := (hc.hasSlice h he).exists
  exact hl i hi

end Backward
end AncientKRF
end
