import KRFRank.BarrierLiouville
import KRFRank.ScalarFour
import KRFRank.DensityContinuous
import KRFRank.EvolutionFour

/-! # Excluding a noncompact positive Ricci factor of complex dimension two -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply


open TwoPlanes Backward


/-- Local convergence on parabolic balls, without a prescribed global rate,
forces vanishing of the product of the two Ricci eigenvalues in the past. -/
theorem AncientFlow.KappaSolution.density_zero_past_four (h : F.KappaSolution J κ)
    (hn : ¬CompactSpace M) (hd : n = 4) (hf : ¬ ∀ y, ComplexEuclidean F J y) :
    ∃ b < (0:ℝ), ∀ t ≤ b, ∀ x, productDensity F t x = 0 := by
  let : NeZero n := ⟨by omega⟩
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simp [hd]⟩
  let o := Classical.arbitrary M
  obtain ⟨K,_,k⟩ := Propagation.cap_of_decay h.typeI
  obtain ⟨b,hb,hb'⟩ := ParabolicComparison.liouville (Q := productDensity F) h k o
    (fun A _ => scalar_on_balls_four h hn hd hf o A (by norm_num))
    (fun _ ht x => (h.density_four hn hd ht.le x).2.1)
    (fun _ ht _ => (productDensity_cont F).continuousAt
      (prod_mem_nhds (Iic_mem_nhds ht) Filter.univ_mem))
    (fun _ ht x => h.density_evolution_four hn hd ht x)
  exact ⟨b,hb,fun t ht x => (hb' t ht x).antisymm
    (h.density_four hn hd (ht.trans hb.le) x).1⟩

theorem Product.RicciFactor.compact_four {d : ℕ} (C : RicciFactor.{u} d κ) (hd : d = 4) :
    CompactSpace C.N := by
  by_contra hn
  let x := Classical.arbitrary C.N
  have hf : ¬ ∀ y, ComplexEuclidean C.flow C.complex y :=
    fun he => C.nonflat (by omega) x (he x)
  obtain ⟨b,hb,hz⟩ := C.solution.density_zero_past_four hn hd hf
  exact ((C.solution.density_four hn hd hb.le x).2.2 (C.positive b hb.le x)).ne'
    (hz b le_rfl x)

end AncientKRF
end
