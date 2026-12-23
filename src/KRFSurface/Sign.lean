import KRFSurface.Orientation
import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff

/-! # The Cauchy–Riemann equation on the whole affine chart from one point -/
noncomputable section
open Bundle Manifold Set Filter Module
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection

namespace AncientKRF.Surface
set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {u : ℂ → M}

theorem Conformal.cr_of_zero (h : Conformal g u) (hk : IsKahler g J) (hn : finrank ℝ E = 2)
    (hu : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ u)
    (h0 : mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u 0 Complex.I =
      J (u 0) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u 0 (1:ℂ))) :
    Sphere.Holomorphic J u := by
  refine ⟨hu,fun z => ?_⟩
  let I := 𝓘(ℝ,E)
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  let : T2Space (TangentBundle I M) := inferInstance
  let c (t : ℝ) := u (t • z)
  let D (t : ℝ) := mfderiv 𝓘(ℝ,ℂ) I u (t • z)
  let V (v : ℂ) (t : ℝ) : TangentBundle I M := ⟨c t,D t v⟩
  have hV (v : ℂ) : ContMDiff 𝓘(ℝ,ℝ) I.tangent ∞ (V v) := by
    have hline : ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,ℂ)).tangent ∞
        (fun t : ℝ => (⟨t • z,v⟩ : TangentBundle 𝓘(ℝ,ℂ) ℂ)) := by
      have h' : ContDiff ℝ ∞ (fun t : ℝ => (t • z,v)) := by fun_prop
      exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ,ℂ))).comp h'.contMDiff
    exact (hu.contMDiff_tangentMap (by simp)).comp hline
  let W (t : ℝ) : TangentBundle I M := ⟨c t,J (c t) (D t (1:ℂ))⟩
  have hW : Continuous W := continuous_iff_continuousAt.mpr fun t =>
    (Cover.rotate_along hk (c := c) (fun r => D r (1:ℂ)) t (hV 1 t)).1.continuousAt
  let U := {t | V Complex.I t = W t}
  let T := {t | V (-Complex.I) t = W t}
  have he (t : ℝ) (v : ℂ) : V v t = W t ↔ D t v = J (c t) (D t (1:ℂ)) := by
    constructor
    · intro hh
      exact congrArg (fun q : TangentBundle I M => (q.2 : E)) hh
    · intro hh
      unfold V W
      rw [hh]
  have hall : (univ : Set ℝ) ⊆ U ∪ T := by
    intro t _
    rcases h.sign hk hn (t • z) with hp|hm
    · exact Or.inl ((he t _).mpr hp)
    · right
      apply (he t _).mpr
      change D t Complex.I = -J (c t) (D t (1:ℂ)) at hm
      exact (map_neg (D t) Complex.I).trans ((congrArg Neg.neg hm).trans (neg_neg _))
  let P (y : ℂ) := mfderiv 𝓘(ℝ,ℂ) I u y Complex.I =
    J (u y) (mfderiv 𝓘(ℝ,ℂ) I u y (1:ℂ))
  have hz : (0:ℝ) ∈ U := (he 0 _).mpr (Eq.mpr (congrArg P (zero_smul ℝ z)) h0)
  have h1 : (1:ℝ) ∈ U := by
    by_contra hf
    have ht := (hall (mem_univ (1:ℝ))).resolve_left hf
    obtain ⟨r,_,hr,hs⟩ := isPreconnected_closed_iff.mp isPreconnected_univ U T
      (isClosed_eq (hV _).continuous hW) (isClosed_eq (hV _).continuous hW)
      hall ⟨0,trivial,hz⟩ ⟨1,trivial,ht⟩
    have eq := ((he r Complex.I).mp hr).trans ((he r (-Complex.I)).mp hs).symm
    apply h.nonzero (r • z) (Complex.I - -Complex.I) (by
      rw [sub_neg_eq_add,← two_mul]
      exact mul_ne_zero two_ne_zero Complex.I_ne_zero)
    exact (map_sub (D r) Complex.I (-Complex.I)).trans (sub_eq_zero.mpr eq)
  exact Eq.mp (congrArg P (one_smul ℝ z)) ((he 1 Complex.I).mp h1)

end AncientKRF.Surface
end
