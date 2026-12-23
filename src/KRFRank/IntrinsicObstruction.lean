import KRFRank.HamOverlap

/-! # An obstruction phrased entirely on a compact Kähler manifold with positive bisectional curvature -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]


open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
open MeasureTheory EntropyRigidity
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure (𝓡 n) M

variable [CompactSpace M] {m d e : ℕ} {p q : M} {r : ℝ}


open Newton
variable [NeZero n] {L : List ℝ} {h : StrictShrinker G J f}

open Finset
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
local notation "Rk" => Module.finrank ℝ Eu
local notation "Tw" => TangentSpace I₁
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

open Hamiltonian
variable {l : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin l)) N]
    [IsManifold (𝓡 l) ∞ N] [T2Space N] {b : SmoothRiemannianMetric (𝓡 l) N}
    {K : TangentJ (𝓡 l) N} {F : C^∞⟮𝓡 l,N;ℝ⟯} {i : N → M} {t : ℝ}

namespace FixedHamiltonian



omit [SigmaCompactSpace M] in
theorem overlap [CompactSpace N] (D : FixedHamiltonian h t b K F i)
    (H : FastSlice h p q r) {a : M → Fin Rk → ℝ} (ha : WeightEnumeration G a)
    {x y : N} (hx : gradFun b F x = 0) (hy : gradFun b F y = 0)
    (ho : f (i x) < f (i y) ∨ (f (i x) = f (i y) ∧
      ∃ s, i y ∉ fixedComponent (action h.kahler f s) (i x)))
    (hd : l ≤ signedCount (a (i x)) 1 t + signedCount (a (i y)) (-1) t) :
    Hamiltonian.Overlap b K F := by
  obtain ⟨s,hs⟩ : ∃ s, F x < F y ∨
      (F x = F y ∧ i y ∉ fixedComponent (action h.kahler f s) (i x)) := by
    simp only [D.potential]
    rcases ho with hv|⟨hv,s,hs⟩
    · exact ⟨0,.inl hv⟩
    exact ⟨s,.inr ⟨hv,hs⟩⟩
  obtain ⟨S,hS,h₁⟩ := D.piece H ha hx one_ne_zero s
  obtain ⟨T,hT,h₂⟩ := D.piece H ha hy (neg_ne_zero.mpr one_ne_zero) s
  refine ⟨D.kahler,D.positive,D.hol,D.controlled H,_,_,_,_,_,_,hS,hT,?_,?_,?_⟩
  · apply Set.disjoint_left.mpr
    intro w hw hw'
    rcases hs with hv|⟨_,hn⟩
    · have hl : 1*F w = 1*F x := hS.value w hw
      have hr : (-1)*F w = (-1)*F y := hT.value w hw'
      linarith
    apply hn
    have he : fixedComponent (action h.kahler f s) (i y) =
        fixedComponent (action h.kahler f s) (i x) := by
      unfold fixedComponent
      exact (connectedComponentIn_eq (h₂ w hw')).trans (connectedComponentIn_eq (h₁ w hw)).symm
    rw [← he]
    exact fixed_mem (action_fixed h.kahler ((D.critical y).mp hy) s)
  · rcases hs with hv|⟨hv,_⟩ <;> linarith
  · rwa [finrank_euclideanSpace_fin]

end FixedHamiltonian

theorem StrictShrinker.hamiltonian_obstruction (h : StrictShrinker G J f)
    (hf : ∃ x y, f x ≠ f y) :
    ∃ (k : ℕ) (_ : NeZero k) (C : Set M) (_ : CompactSpace C) (_ : ConnectedSpace C)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin k)) C) (_ : IsManifold (𝓡 k) ∞ C)
      (b : SmoothRiemannianMetric (𝓡 k) C) (K : TangentJ (𝓡 k) C) (φ : C^∞⟮𝓡 k,C;ℝ⟯),
        Hamiltonian.Overlap b K φ := by
  obtain ⟨a,ha⟩ := h.enumerate
  obtain ⟨p,q,r,H⟩ := h.fast_slice hf
  obtain ⟨t,x,y,hx,hy,hc,ho,hd⟩ := h.must_overlap hf ha
  let k := fixedDimension h t x
  let C := fixedComponent (action h.kahler f t) x
  obtain ⟨h₀,h₁,c,u,b,K,φ,D⟩ := h.fixed_hamiltonian (t := t) (l := k) hx rfl
  let : CompactSpace C := h₀
  let : ConnectedSpace C := h₁
  let X : C := ⟨x,fixed_mem (action_fixed h.kahler hx t)⟩
  let Y : C := ⟨y,hc⟩
  have hl : k ≤ signedCount (a x) 1 t + signedCount (a y) (-1) t := by
    rw [(ha.signed_count x t).1,(ha.signed_count y t).2]
    exact hd
  have hh := D.overlap H ha ((D.critical X).mpr hx) ((D.critical Y).mpr hy) ho hl
  have hk := hh.pos
  rw [finrank_euclideanSpace_fin] at hk
  exact ⟨k,⟨hk.ne'⟩,C,h₀,h₁,c,u,b,K,φ,hh⟩

end Soliton

end AncientKRF
end
