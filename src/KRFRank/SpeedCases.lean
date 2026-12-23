import KRFRank.FastEndpoints

/-! # Two alternatives for the critical points of a nonconstant shrinking surface -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open EntropyRigidity TwoPlanes

local notation "Eu" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓡 4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {J : TangentJ (𝓡 4) M}
  {f : C^∞⟮𝓡 4,M;ℝ⟯} {p : M} {a b : ℝ}
  {e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable [CompactSpace M] [ConnectedSpace M]
variable {hk : IsKahler g J} {t : ℝ} {x : M}
variable {r : ℝ}

theorem speed_cases (hc : RiemannianMetricComplete g) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1) (hb : ∀ x, BKAt g J x)
    (hf : ∃ x y, f x ≠ f y) :
    ∃ r > (0 : ℝ), let A := action hk f (2*Real.pi/r);
      ((A : M → M) = id ∧ CommonSpeed g f r ∧
        (∃ y, gradFun g f y = 0 ∧ hessianProduct g y = 0) ∧
        ∀ p, gradFun g f p = 0 →
          (hessianProduct g p = 0 ∧ |f p - 2| = 2*r) ∨
          (hessianProduct g p = 8*r^2 ∧ |f p - 2| = 4*r) ∨
          (hessianProduct g p = -(8*r^2) ∧ f p = 2)) ∨
      ((A : M → M) ≠ id ∧ SpeedBound g f r ∧
        ∃ (x y : M) (u v : ℝ), let C := fixedComponent A x;
          y ∈ C ∧ IsMinOn (f : M → ℝ) C x ∧ IsMaxOn (f : M → ℝ) C y ∧
          gradFun g f x = 0 ∧ gradFun g f y = 0 ∧
          (∃ e, WeightFrame g x e u r) ∧ (∃ e, WeightFrame g y e (-r) v) ∧
          u ≠ 0 ∧ |u| < r ∧ v ≠ 0 ∧ |v| < r ∧
          f x = 2 - 2*(r+u) ∧ f y = 2 + 2*(r-v) ∧ f x < 2 ∧ 2 < f y) := by
  by_cases he : HasSeparated g f
  · obtain ⟨p,e,a,b,hp,hw,_,hmax,hA⟩ := fastest hc hk hs hb hf he
    let r := speed a b
    have hr : 0 < r := hw.speed_pos hk hs hf hp
    have ht : AtSpeed g f r p := ⟨hp,e,a,b,hw,rfl⟩
    obtain ⟨x,y,u,v,hx,hy,hl,hu,hrest⟩ := ht.endpoints hc hs hn hb hf hr hmax hA
    refine ⟨r,hr,Or.inr ⟨hA,hmax,x,y,u,v,?_⟩⟩
    dsimp only
    have hC : fixedComponent (action hk f (2*Real.pi/r)) p =
        fixedComponent (action hk f (2*Real.pi/r)) x := connectedComponentIn_eq hx
    rw [← hC]
    exact ⟨hy,hl,hu,hrest⟩
  obtain ⟨r,hr,hA,hcom,hdeg⟩ := common_speed hc hk hs hn hb hf he
  exact ⟨r,hr,Or.inl ⟨hA,hcom,hdeg,fun p h => hcom.levels hr hk hs hn hf (hb p) h⟩⟩

end AncientKRF.Soliton
end
