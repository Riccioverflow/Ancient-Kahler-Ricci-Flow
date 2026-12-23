import KRFProduct.Plane
import KRFFlat.Ricci

/-! # Splitting a single static Kähler metric along a parallel Ricci-null plane -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.SolutionBasic

namespace AncientKRF.Sphere
open Product
set_option maxHeartbeats 1200000
universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M] [SimplyConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M}

theorem split_null (hk : IsKahler g J) (hb : ∀ x, BKAt g J x)
    (hc : RiemannianMetricComplete g) (hp : ParallelRicciKernel g J)
    {x : M} {v : TangentSpace 𝓘(ℝ,E) x} (hv : v ≠ 0) (hz : ricciTensor g x v v = 0) :
    ∃ d : ℕ, Module.finrank ℝ E = d + 2 ∧ Nonempty (PlaneSplit (fun _ => g) J d) := by
  have mem := (hk.sharp_null_iff x (hb x) v).mpr hz
  let a := g.inner x v v
  have ha : 0 < a := g.pos x v hv
  let w := (Real.sqrt a)⁻¹ • v
  have hw : g.inner x w w = 1 := by
    unfold w
    rw [map_smul,map_smul,smul_apply]
    change (Real.sqrt a)⁻¹ * ((Real.sqrt a)⁻¹ * a) = 1
    rw [← mul_assoc,← pow_two,inv_pow,Real.sq_sqrt ha.le,inv_mul_cancel₀ ha.ne']
  have mw : w ∈ (ricciSharp g x).ker := Submodule.smul_mem _ _ mem
  obtain ⟨X,ex,hX⟩ := hp.extends_null hk x w mw
  have pa : ParallelOn g univ X := ⟨fun y _ => X.contMDiff y,fun y _ => hX y⟩
  have unit (y : M) : g.inner y (X y) (X y) = 1 := by
    rw [pa.inner_eq pa isOpen_univ isPreconnected_univ (mem_univ y) (mem_univ x),ex,hw]
  let Y := hk.rotate X
  have hu : CommonUnit (fun _ => g) X := ⟨unit,fun _ => hX,fun _ _ _ => rfl⟩
  have hy : CommonUnit (fun _ => g) Y :=
    ⟨fun y => (hk.orthogonal y _ _).trans (unit y),fun _ => hk.rotate_parallel hX,fun _ _ _ => rfl⟩
  have orth (y : M) : g.inner y (X y) (Y y) = 0 := by
    have h := hk.orthogonal y (X y) (J y (X y))
    rw [hk.square,map_neg,g.symm y (J y (X y)) (X y)] at h
    change g.inner y (X y) (J y (X y)) = 0
    linarith
  have : Nontrivial E := unit_nontrivial hu
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℝ) (M := E)).ne'
  obtain ⟨S⟩ := split_line hu (fun _ => hc) hm
  obtain ⟨d,hd,h⟩ := split_pair (J := J) S hy (fun _ => rfl) orth
  exact ⟨d,by omega,h⟩

end AncientKRF.Sphere
end
