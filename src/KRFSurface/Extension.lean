import KRFSurface.Pole
import KRFSurface.Sign
import Mathlib.Analysis.Complex.RealDeriv

/-! # The second chart of the sphere is holomorphic through its origin -/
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

omit [T2Space M] in
theorem complex_linear (hk : IsKahler g J) (hu : Sphere.Holomorphic J u) (z b : ℂ) :
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u z (b * Complex.I) =
      J (u z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u z b) := by
  let D : ℂ →L[ℝ] TangentSpace 𝓘(ℝ,E) (u z) := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u z
  have h1 : b = b.re • (1 : ℂ) + b.im • Complex.I := by
    simp [Complex.real_smul]
  have h2 : b * Complex.I = b.re • Complex.I - b.im • (1 : ℂ) := by
    calc
      _ = (b.re • (1 : ℂ) + b.im • Complex.I) * Complex.I := congrArg (· * Complex.I) h1
      _ = _ := by rw [add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,Complex.I_mul_I,smul_neg,sub_eq_add_neg]
  have he : D Complex.I = J (u z) (D 1) := hu.cr z
  change D (b * Complex.I) = J (u z) (D b)
  rw [h2,congrArg D h1,map_sub,map_add,map_smul,map_smul,map_smul,map_smul,he,
    map_add,map_smul,map_smul,hk.square,smul_neg,sub_eq_add_neg]

omit [T2Space M] in
theorem cr_transition (hk : IsKahler g J) (hu : Sphere.Holomorphic J u)
    {z : ℂ} (hz : z ≠ 0) {w : ℂ → M} (he : w =ᶠ[𝓝 z] u ∘ (fun y : ℂ => 4/y)) :
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) w z Complex.I =
      J (w z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) w z (1:ℂ)) := by
  let f (y : ℂ) := 4/y
  let a := (4:ℂ) * (-(z ^ 2)⁻¹)
  have hf : HasDerivAt f a z := by
    simpa only [f,a,div_eq_mul_inv] using (hasDerivAt_inv hz).const_mul (4:ℂ)
  let D (v : ℂ → M) : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) v z
  let A (x : M) : E →ₗ[ℝ] E := J x
  have hd : D w = D (u ∘ f) := he.mfderiv_eq
  change D w Complex.I = A (w z) (D w (1:ℂ))
  rw [hd,he.eq_of_nhds]
  have h (b : ℂ) : D (u ∘ f) b = (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u (f z) (a*b) : E) := by
    have hb := mfderiv_comp_apply z (hu.smooth.mdifferentiableAt (by decide) (x := f z))
      hf.complexToReal_fderiv.differentiableAt.mdifferentiableAt b
    rw [mfderiv_eq_fderiv,hf.complexToReal_fderiv.fderiv] at hb
    exact hb
  rw [h,h,mul_one]
  exact complex_linear hk hu (f z) a

theorem cr_origin (hk : IsKahler g J) (hu : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E) ∞ u)
    (h : ∀ z : ℂ, z ≠ 0 → mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u z Complex.I =
      J (u z) (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) u z (1:ℂ))) :
    Sphere.Holomorphic J u := by
  refine ⟨hu,fun x => ?_⟩
  by_cases hx : x = 0
  swap
  · exact h x hx
  subst x
  let z := (1 : ℂ)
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
  have he : V Complex.I =ᶠ[𝓝[>] (0:ℝ)] W := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hh : D t Complex.I = J (c t) (D t (1:ℂ)) :=
      h _ (smul_ne_zero (show 0 < t from ht).ne' one_ne_zero)
    unfold V W
    rw [hh]
  have hh : V Complex.I 0 = W 0 := tendsto_nhds_unique_of_eventuallyEq
    ((hV _).continuous.continuousWithinAt) (hW.continuousWithinAt) he
  have h0 : D 0 Complex.I = J (c 0) (D 0 (1:ℂ)) :=
    congrArg (fun q : TangentBundle I M => (q.2 : E)) hh
  let P (y : ℂ) := mfderiv 𝓘(ℝ,ℂ) I u y Complex.I =
    J (u y) (mfderiv 𝓘(ℝ,ℂ) I u y (1:ℂ))
  exact Eq.mp (congrArg P (zero_smul ℝ z)) h0

theorem PoleChart.holomorphic {e : OnePoint ℂ → M} (hp : PoleChart (E := E) e)
    (hk : IsKahler g J) (hu : Sphere.Holomorphic J (fun z : ℂ => e z)) :
    ∃ w : ℂ → M, Sphere.Holomorphic J w ∧
      (∀ z v : ℂ, v ≠ 0 → mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E) w z v ≠ 0) ∧
      w 0 = e OnePoint.infty ∧ ∀ z : ℂ, z ≠ 0 → w z = e ((4/z : ℂ) : OnePoint ℂ) := by
  obtain ⟨w,hw,hd,h0,ht⟩ := hp
  refine ⟨w,cr_origin hk hw (fun z hz => cr_transition hk hu hz ?_),hd,h0,ht⟩
  filter_upwards [eventually_ne_nhds hz] with y hy using ht y hy

end AncientKRF.Surface
end
