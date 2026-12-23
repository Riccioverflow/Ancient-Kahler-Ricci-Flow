import KRFHarnack.Exact

/-! # Converting the metric tensors to curried real multilinear maps. -/
noncomputable section
namespace AncientKRF.Harnack

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
abbrev Multi (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℝ V] :=
  MultilinearMap (RingHom.id ℝ) (fun _ : Fin n => V) ℝ

private def cur0 : Multi 0 V →ₗ[ℝ] ℝ where
  toFun f := f 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def more {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℝ U]
    (L : Multi n V →ₗ[ℝ] U) : Multi (n+1) V →ₗ[ℝ] (V →ₗ[ℝ] U) where
  toFun f := L.comp f.curryLeft
  map_add' f g := by
    ext v
    exact map_add L (f.curryLeft v) (g.curryLeft v)
  map_smul' r f := by
    ext v
    exact map_smul L r (f.curryLeft v)

def cur2 : Multi 2 V →ₗ[ℝ] Form V := more (more cur0)
def cur3 : Multi 3 V →ₗ[ℝ] Tri V := more cur2
def cur4 : Multi 4 V →ₗ[ℝ] Four V := more cur3

theorem cur2_eval (T : Multi 2 V) (a b : V) (v : Fin 2 → V)
    (ha : v 0 = a) (hb : v 1 = b) : cur2 T a b = T v := by
  change T (Fin.cons a (Fin.cons b (0 : Fin 0 → V))) = _
  congr 1
  subst a b
  funext i; fin_cases i <;> rfl

theorem cur3_eval (T : Multi 3 V) (a b c : V) (v : Fin 3 → V)
    (ha : v 0 = a) (hb : v 1 = b) (hc : v 2 = c) : cur3 T a b c = T v := by
  change T (Fin.cons a (Fin.cons b (Fin.cons c (0 : Fin 0 → V)))) = _
  congr 1
  subst a b c
  funext i; fin_cases i <;> rfl

theorem cur4_eval (T : Multi 4 V) (a b c d : V) (v : Fin 4 → V)
    (ha : v 0 = a) (hb : v 1 = b) (hc : v 2 = c) (hd : v 3 = d) :
    cur4 T a b c d = T v := by
  change T (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (0 : Fin 0 → V))))) = _
  congr 1
  subst a b c d
  funext i; fin_cases i <;> rfl

end AncientKRF.Harnack
