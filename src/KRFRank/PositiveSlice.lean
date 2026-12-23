import KRFRank.RicciLeaves

/-! # Positive immersed compact slices of dimension exactly the limiting Ricci rank -/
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

open Factor

/-- The same comparison carries the *whole* compact positive leaf into the ancient
flow, with positive ambient Ricci curvature on all tangent directions. -/
theorem Blowdown.positive_slice (h : Blowdown F J κ p ht P B u V)
    (hs : F.KappaSolution J κ) :
    ∃ (d k : ℕ) (c : ℝ) (C : RicciFactor.{u} d c),
      n = d + 2*k ∧ Even d ∧ 2 ≤ d ∧ c = κ / 4^k ∧
      (∀ x, ricciRank P.metric x = d) ∧ CompactSpace C.N ∧
      ∃ᶠ l in atTop, ∃ f : C.N → M, ContMDiff (𝓡 d) (𝓡 n) ∞ f ∧
        (p ∈ range f) ∧ Function.Injective f ∧
        ∀ x, ∀ v : TangentSpace (𝓡 d) x, v ≠ 0 →
          0 < ricciTensor (F.S.metric (-T l)) (f x)
            (mfderiv (𝓡 d) (𝓡 n) f x v) (mfderiv (𝓡 d) (𝓡 n) f x v) := by
  obtain ⟨_,A,d,k,c,C,hA,_,hd,hev,h₂,hc,hr,_,hK,_,hm⟩ := h.product hs
  obtain ⟨e,he⟩ := hm.ricci_leaves
  rw [hA] at he
  let z := (e.symm P.basepoint).2
  let j := fun x : C.N => e (x,z)
  obtain ⟨hj,hg,hr'⟩ := he z
  obtain ⟨a,ha,hb⟩ := uniform_positive_ricci (C.positive 0 le_rfl)
  obtain ⟨σ,G,D,hσ,hG,hp,hD⟩ := h.comparisons
  have hu : IsCompact (range j) := isCompact_range hj.continuous
  let : LocallyCompactSpace P.M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) P.M
  obtain ⟨K,hk,hi,_⟩ := exists_compact_between hu isOpen_univ (subset_univ _)
  refine ⟨d,k,c,C,hd,hev,h₂,hc,hr,hK,frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨i,hi',⟨hd',hm'⟩,hl⟩ :=
    ((eventually_ge_atTop N).and (((hD K hk).2).and (metric_transfer hG hu ha))).exists
  let O : TopologicalSpace.Opens P.M := ⟨interior K,isOpen_interior⟩
  have ho : (O : Set P.M) ⊆ (D i).source := interior_subset.trans hd'
  have hx x := hi (mem_range_self (f := j) x)
  have hy x := (D i).contMDiffOn.contMDiffAt ((D i).open_source.mem_nhds (ho (hx x)))
  refine ⟨σ i,hi'.trans (hσ.id_le i),(D i) ∘ j,fun x => (hy x).comp x (hj x),?_,?_,?_⟩
  · refine ⟨(e.symm P.basepoint).1,?_⟩
    change D i (e (e.symm P.basepoint)) = _
    rw [e.apply_symm_apply,hp i]
  · exact fun x y heq => congrArg Prod.fst
      (e.injective ((D i).injOn (ho (hx x)) (ho (hx y)) heq))
  intro x v hv
  have hv' : mfderiv (𝓡 d) (𝓡 n) j x v ≠ 0 := by
    intro hz
    have heq := hg x v v
    unfold j at hz
    rw [hz,map_zero] at heq
    exact ((C.flow.S.metric 0).pos x v hv).ne heq
  have hpos := hl (j x) (mem_range_self x) _ hv' (by
    unfold j
    rw [hg,hr']
    exact hb x v)
  have hn := neg_nonpos.mpr (ht (σ i)).le
  have hkah : IsKahler ((F.dilate (ht (σ i))).metric 0) J := by
    rw [F.dilate_metric,zero_sub,mul_neg_one]
    exact (hs.kahler _ hn).scale _
  have hbk (y : M) : BKAt ((F.dilate (ht (σ i))).metric 0) J y := by
    rw [F.dilate_metric,zero_sub,mul_neg_one]
    exact (hs.bk _ hn y).scale (hs.kahler _ hn) _
  have ht' := positive_in_chart hkah hbk (D i) O ho
    (fun y hy => (hm' y (interior_subset hy)).2) (hx x) hpos
  rw [F.dilate_metric,zero_sub,mul_neg_one,ricciTensor_scaleMetric] at ht'
  rw [mfderiv_comp_apply x ((hy x).mdifferentiableAt (by decide))
    (hj.mdifferentiableAt (by decide))]
  exact ht'

end Backward
end AncientKRF
end
