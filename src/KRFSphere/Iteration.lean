import KRFSphere.NormalInverse

/-! # Iteration for a small nonlinear equation in the two charts -/
noncomputable section
open Filter Set Metric MeasureTheory
open scoped ContDiff Convolution Topology NNReal ComplexConjugate
open DifferentialGeometry.Analysis
namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1000000

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {f : ℂ → F}

variable {g : ℂ → F} {A B : ℂ × Jet F → F} {r : ℝ}

/-- A smooth, based graph in the unit ball of the first-jet norm. -/
structure Graph (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] where
  u : ℂ → F
  v : ℂ → F
  hu : ContDiff ℝ ∞ u
  hv : ContDiff ℝ ∞ v
  hm : Matches (fun _ => 1) u v
  base : u 0 = 0
  bu : JetBound u 1
  bv : JetBound v 1

theorem jetBound_zero : JetBound (fun _ : ℂ => (0:F)) 1 := by
  constructor
  · intro z
    simp [jet]
  intro x y
  simp [jet]

def initial : Graph F :=
  ⟨fun _ => 0,fun _ => 0,contDiff_const,contDiff_const,
   fun _ _ => (one_smul ℂ _).symm,rfl,jetBound_zero,jetBound_zero⟩

def Near (X Y : Graph F) (r : ℝ) : Prop :=
  JetBound (X.u - Y.u) r ∧ JetBound (X.v - Y.v) r

def rhs (A : ℂ × Jet F → F) (u : ℂ → F) (z : ℂ) := A (z,jet u z)

/-- Quantitative conditions on the two local expressions. -/
structure SmallRhs (A : ℂ × Jet F → F) : Prop where
  smooth : ∀ f : ℂ → F, ContDiff ℝ ∞ f → JetBound f 1 → ContDiff ℝ ∞ (rhs A f)
  bound : ∀ f : ℂ → F, ContDiff ℝ ∞ f → JetBound f 1 →
    DiskBound (rhs A f) (1/scale)
  diff : ∀ f g : ℂ → F, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → JetBound f 1 →
    JetBound g 1 → ∀ r ≥ (0:ℝ), JetBound (f-g) r →
      DiskBound (rhs A f - rhs A g) (r/2/scale)

structure Compatible (A B : ℂ × Jet F → F) : Prop where
  north : SmallRhs A
  south : SmallRhs B
  overlap : ∀ X : Graph F, Matches normalForm (rhs A X.u) (rhs B X.v)

def Next (A B : ℂ × Jet F → F) (X Y : Graph F) : Prop :=
  dbar Y.u = rhs A X.u ∧ dbar Y.v = rhs B X.v

variable [CompleteSpace F]

theorem Compatible.next (h : Compatible A B) (X : Graph F) : ∃ Y, Next A B X Y := by
  obtain ⟨u,v,hu,hv,hm,du,dv,h0⟩ := sphere_solve_at normal_weight
    (h.north.smooth _ X.hu X.bu) (h.south.smooth _ X.hv X.bv) (h.overlap X) 0 0
  have hs := scale_pos
  have hb := inverse_bound hu hv hm h0 (show 0 ≤ 1/scale by positivity)
    (du.symm ▸ h.north.bound _ X.hu X.bu) (dv.symm ▸ h.south.bound _ X.hv X.bv)
  rw [mul_one_div,div_self hs.ne'] at hb
  exact ⟨⟨u,v,hu,hv,hm,h0,hb.1,hb.2⟩,du,dv⟩

theorem Compatible.contract (h : Compatible A B) {X Y X' Y' : Graph F}
    (hX : Next A B X X') (hY : Next A B Y Y') (hr : 0 ≤ r) (hh : Near X Y r) :
    Near X' Y' (r/2) := by
  have hm : Matches (fun _ => 1) (X'.u-Y'.u) (X'.v-Y'.v) := fun z hz => by
    rw [Pi.sub_apply,Pi.sub_apply,X'.hm z hz,Y'.hm z hz,smul_sub]
  have h0 : (X'.u-Y'.u) 0 = 0 := by rw [Pi.sub_apply,X'.base,Y'.base,sub_self]
  have hu : dbar (X'.u-Y'.u) = rhs A X.u - rhs A Y.u := by
    rw [← hX.1,← hY.1]
    exact funext fun z => dbar_sub (X'.hu.differentiable (by decide) z)
      (Y'.hu.differentiable (by decide) z)
  have hv : dbar (X'.v-Y'.v) = rhs B X.v - rhs B Y.v := by
    rw [← hX.2,← hY.2]
    exact funext fun z => dbar_sub (X'.hv.differentiable (by decide) z)
      (Y'.hv.differentiable (by decide) z)
  have hs := scale_pos
  have hb := inverse_bound (X'.hu.sub Y'.hu) (X'.hv.sub Y'.hv) hm h0
    (show 0 ≤ r/2/scale by positivity)
    (hu.symm ▸ h.north.diff _ _ X.hu Y.hu X.bu Y.bu r hr hh.1)
    (hv.symm ▸ h.south.diff _ _ X.hv Y.hv X.bv Y.bv r hr hh.2)
  rw [mul_div_cancel₀ _ hs.ne'] at hb
  exact hb

end AncientKRF.Sphere.Dolbeault
end
