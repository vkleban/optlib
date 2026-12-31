/-
Copyright (c) 2024 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/
import Mathlib
import Reaslib.Optlib.Function.KL
import Reaslib.Optlib.Function.Proximal
import Reaslib.Optlib.Differential.Subdifferential

/-!
# Block Coordinate Descent

## Main results

This file mainly concentrates on the scheme of the block coordinate descent method.

- We give the definition of gradient on prod space.
- We define the problem type of BCD method and the update scheme of BCD method.
- We prove the Lipschitz continuity of the gradient of the coordinates.

-/

section diff

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {H : WithLp 2 (E × F) → ℝ}

lemma diff_from_l2 (h : Differentiable ℝ H) :
    Differentiable ℝ (fun p : E × F => H (WithLp.toLp 2 p)) := by
  have h1 : Differentiable ℝ (WithLp.toLp 2 : E × F → WithLp 2 (E × F)) :=
    instIsBoundedLinearMapL2equiv.differentiable
  exact Differentiable.comp h h1

theorem diff_prod₁ (h : Differentiable ℝ H) (y : F) :
    Differentiable ℝ (fun x ↦ H (WithLp.toLp 2 (x, y))) := by
  have h2 : Differentiable ℝ (fun x : E => ((x, y) : E × F)) :=
    Differentiable.prodMk differentiable_fun_id (differentiable_const y)
  show Differentiable ℝ ((fun p : E × F => H (WithLp.toLp 2 p)) ∘ fun x : E => ((x, y) : E × F))
  exact Differentiable.comp (diff_from_l2 h) h2

theorem diff_prod₂ (h : Differentiable ℝ H) (x : E) :
    Differentiable ℝ (fun y ↦ H (WithLp.toLp 2 (x, y))) := by
  have h2 : Differentiable ℝ (fun y : F => ((x, y) : E × F)) :=
    Differentiable.prodMk (differentiable_const x) differentiable_fun_id
  show Differentiable ℝ ((fun p : E × F => H (WithLp.toLp 2 p)) ∘ fun y : F => ((x, y) : E × F))
  exact Differentiable.comp (diff_from_l2 h) h2

end diff

noncomputable section prod_grad

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {H : WithLp 2 (E × F) → ℝ} {x : E} {y : F} {z : WithLp 2 (E × F)} {l : NNReal}

open Set Bornology Filter BigOperators Topology

/- The gradient of the first component -/
def grad_fst (H : WithLp 2 (E × F) → ℝ) (y : F) : E → E := gradient (fun t ↦ H (WithLp.toLp 2 (t, y)))

/- The gradient function of the second component -/
def grad_fun_fst (H : WithLp 2 (E × F) → ℝ) := fun (x, y) ↦ (grad_fst H y x)

/- The gradient of the second component -/
def grad_snd (H : WithLp 2 (E × F) → ℝ) (x : E) : F → F := gradient (fun t ↦ H (WithLp.toLp 2 (x, t)))

/- The gradient function of the second component -/
def grad_fun_snd (H : WithLp 2 (E × F) → ℝ) := fun (x, y) ↦ (grad_snd H x y)

/- The gradient of the prod domain -/
def grad_comp (H : WithLp 2 (E × F) → ℝ) (z : WithLp 2 (E × F)) : WithLp 2 (E × F) :=
    (WithLp.equiv 2 (E × F)).symm (grad_fst H z.snd z.fst, grad_snd H z.fst z.snd)

/- The gradient function of the prod domain -/
def grad_fun_comp (H : WithLp 2 (E × F) → ℝ) := fun z ↦ (grad_comp H z)

/- A gradient on the `L2` product restricts to a gradient in the first block -/
lemma hasGradientAt_fst_of_L2 {g : WithLp 2 (E × F)} (h₃ : HasGradientAt H g z) :
    HasGradientAt (fun x ↦ H (WithLp.toLp 2 (x, z.snd))) g.fst z.fst := by
  let φ : E → WithLp 2 (E × F) := fun x ↦ WithLp.toLp 2 (x, z.snd)
  have hφ : Tendsto φ (𝓝 z.fst) (𝓝 z) :=
    ((WithLp.prod_continuous_toLp 2 E F).comp
      (continuous_id.prodMk continuous_const)).tendsto z.fst
  rw [hasGradientAt_iff_isLittleO] at h₃ ⊢
  have h₅ := (h₃.comp_tendsto hφ).norm_right
  refine Asymptotics.isLittleO_norm_right.mp (h₅.congr (fun x' ↦ ?_) (fun x' ↦ ?_))
  · have : φ x' - z = WithLp.toLp 2 (x' - z.fst, (0 : F)) := by
      show WithLp.toLp 2 (x', z.snd) - WithLp.toLp 2 (z.fst, z.snd) = _
      rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self]
    simp only [Function.comp_apply, this, WithLp.prod_inner_apply, WithLp.toLp_fst,
      WithLp.toLp_snd, inner_zero_right, add_zero]
    rfl
  · have : φ x' - z = WithLp.toLp 2 (x' - z.fst, (0 : F)) := by
      show WithLp.toLp 2 (x', z.snd) - WithLp.toLp 2 (z.fst, z.snd) = _
      rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self]
    simp only [Function.comp_apply, this, norm_prod_right_zero]

/- A gradient on the `L2` product restricts to a gradient in the second block -/
lemma hasGradientAt_snd_of_L2 {g : WithLp 2 (E × F)} (h₃ : HasGradientAt H g z) :
    HasGradientAt (fun y ↦ H (WithLp.toLp 2 (z.fst, y))) g.snd z.snd := by
  let φ : F → WithLp 2 (E × F) := fun y ↦ WithLp.toLp 2 (z.fst, y)
  have hφ : Tendsto φ (𝓝 z.snd) (𝓝 z) :=
    ((WithLp.prod_continuous_toLp 2 E F).comp
      (continuous_const.prodMk continuous_id)).tendsto z.snd
  rw [hasGradientAt_iff_isLittleO] at h₃ ⊢
  have h₅ := (h₃.comp_tendsto hφ).norm_right
  refine Asymptotics.isLittleO_norm_right.mp (h₅.congr (fun y' ↦ ?_) (fun y' ↦ ?_))
  · have : φ y' - z = WithLp.toLp 2 ((0 : E), y' - z.snd) := by
      show WithLp.toLp 2 (z.fst, y') - WithLp.toLp 2 (z.fst, z.snd) = _
      rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self]
    simp only [Function.comp_apply, this, WithLp.prod_inner_apply, WithLp.toLp_fst,
      WithLp.toLp_snd, inner_zero_right, zero_add]
    rfl
  · have : φ y' - z = WithLp.toLp 2 ((0 : E), y' - z.snd) := by
      show WithLp.toLp 2 (z.fst, y') - WithLp.toLp 2 (z.fst, z.snd) = _
      rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self]
    simp only [Function.comp_apply, this, norm_prod_left_zero]

theorem grad_fst_eq (h : Differentiable ℝ H) (z : WithLp 2 (E × F)) :
    (gradient H z).fst = grad_fst H z.snd z.fst := by
  have h₁ : HasGradientAt (fun x ↦ H (WithLp.toLp 2 (x, z.snd)))
      (grad_fst H z.snd z.fst) z.fst := by
    apply DifferentiableAt.hasGradientAt
    apply diff_prod₁ h
  have h₂ : HasGradientAt (fun x ↦ H (WithLp.toLp 2 (x, z.snd))) (gradient H z).fst z.fst :=
    hasGradientAt_fst_of_L2 (DifferentiableAt.hasGradientAt (h z))
  exact HasGradientAt.unique h₂ h₁

theorem grad_snd_eq (h : Differentiable ℝ H) (z : WithLp 2 (E × F)) :
    (gradient H z).snd = grad_snd H z.fst z.snd := by
  have h₁ : HasGradientAt (fun y ↦ H (WithLp.toLp 2 (z.fst, y)))
      (grad_snd H z.fst z.snd) z.snd := by
    apply DifferentiableAt.hasGradientAt
    apply diff_prod₂ h
  have h₂ : HasGradientAt (fun y ↦ H (WithLp.toLp 2 (z.fst, y))) (gradient H z).snd z.snd :=
    hasGradientAt_snd_of_L2 (DifferentiableAt.hasGradientAt (h z))
  exact HasGradientAt.unique h₂ h₁

theorem grad_eq_block_grad (h : Differentiable ℝ H) : gradient H = grad_fun_comp H := by
  funext z
  apply WithLp.ofLp_injective
  exact Prod.ext (grad_fst_eq h z) (grad_snd_eq h z)

theorem lip_grad_fst_of_lip (h : Differentiable ℝ H) (hl : LipschitzWith l (gradient H)) :
    LipschitzWith l (fun (z : WithLp 2 (E × F)) ↦ grad_fst H z.snd z.fst) := by
  rw [lipschitzWith_iff_norm_sub_le] at *
  intro z z'
  calc
    _ = ‖(gradient H z).fst - (gradient H z').fst‖ := by rw [grad_fst_eq h, grad_fst_eq h]
    _ = ‖(gradient H z - gradient H z').fst‖ := rfl
    _ ≤ ‖(gradient H z - gradient H z')‖ := fst_norm_le_prod_L2 _
    _ ≤ _ := hl z z'

theorem lip_grad_snd_of_lip (h : Differentiable ℝ H) (hl : LipschitzWith l (gradient H)) :
    LipschitzWith l (fun (z : WithLp 2 (E × F)) ↦ grad_snd H z.fst z.snd) := by
  rw [lipschitzWith_iff_norm_sub_le] at *
  intro z z'
  calc
    _ = ‖(gradient H z).snd - (gradient H z').snd‖ := by rw [grad_snd_eq h, grad_snd_eq h]
    _ = ‖(gradient H z - gradient H z').snd‖ := rfl
    _ ≤ ‖(gradient H z - gradient H z')‖ := snd_norm_le_prod_L2 _
    _ ≤ _ := hl z z'

end prod_grad

noncomputable section algorithm

open Set Bornology Filter BigOperators Topology

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [ProperSpace F]
variable {f : E → ℝ} {g : F → ℝ}
variable {H : (WithLp 2 (E × F)) → ℝ} {x0 : E} {y0 : F} {l : NNReal}

instance Proper_Prod : ProperSpace (WithLp 2 (E × F)) where
  isCompact_closedBall := by
    intro z r
    have h := ((isCompact_closedBall z.fst r).prod (isCompact_closedBall z.snd r)).image
      (WithLp.prod_continuous_toLp 2 E F)
    refine IsCompact.of_isClosed_subset h Metric.isClosed_closedBall ?_
    intro w hw
    rw [mem_closedBall_iff_norm] at hw
    refine ⟨w.ofLp, Set.mem_prod.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [mem_closedBall_iff_norm]
      exact le_trans (fst_norm_le_prod_L2 (w - z)) hw
    · rw [mem_closedBall_iff_norm]
      exact le_trans (snd_norm_le_prod_L2 (w - z)) hw

/- Assumption: f and g are lower semicontinuous, H is continuously differentiable
∇ H is l- Lipschitz continuous, f and g are lower bounded
-/
class ProblemData (f : E → ℝ) (g : F → ℝ) (H : (WithLp 2 (E × F)) → ℝ) (l : NNReal) : Prop where
  lbdf : BddBelow (f '' univ)
  lbdg : BddBelow (g '' univ)
  hf : LowerSemicontinuous f
  hg : LowerSemicontinuous g
  conf : ContDiff ℝ 1 H
  lpos : l > (0 : ℝ)
  lip : LipschitzWith l (gradient H)

/- The definition of block coordinate descent
-/
structure BCD (f : E → ℝ) (g : F → ℝ) (H : (WithLp 2 (E × F)) → ℝ) (l : NNReal)
    (x0 : E) (y0 : F) extends ProblemData f g H l where
  x : ℕ → E
  y : ℕ → F
  x0 : x 0 = x0
  y0 : y 0 = y0
  c : ℕ → ℝ
  d : ℕ → ℝ
  s₁ : ∀ k, prox_prop (c k • f) (x k - c k • (grad_fst H (y k) (x k))) (x (k + 1))
  s₂ : ∀ k, prox_prop (d k • g) (y k - d k • (grad_snd H (x (k + 1)) (y k))) (y (k + 1))

open BCD

/- the notation z in BCD -/
def BCD.z {self : BCD f g H l x0 y0} : ℕ → WithLp 2 (E × F) :=
  fun n ↦ (WithLp.equiv 2 (E × F)).symm (self.x n, self.y n)

/- the notation ψ in BCD -/
def BCD.ψ {_ : BCD f g H l x0 y0} := fun z : WithLp 2 (E × F) ↦ f z.fst + g z.snd + H z

variable {alg : BCD f g H l x0 y0}

omit [ProperSpace E] [ProperSpace F] in
lemma BCD.Hdiff {self : BCD f g H l x0 y0} : Differentiable ℝ H :=
    self.conf.differentiable one_ne_zero

omit [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
  [InnerProductSpace ℝ F] [CompleteSpace F] [ProperSpace F] in
lemma comp_norm_le (x : E) (y : F) : (‖x‖ ≤ ‖(x,y)‖) ∧ (‖y‖ ≤ ‖(x,y)‖) :=
  ⟨le_max_left ‖x‖ ‖y‖, le_max_right ‖x‖ ‖y‖⟩

omit [ProperSpace E] [ProperSpace F] in
lemma BCD.cpos (γ : ℝ) (hγ : γ > 1) (ck : ∀ k, alg.c k = 1 / (γ * l)) : ∀ k, 0 < (alg.c k) := by
  intro k
  specialize ck k; rw [ck]
  apply div_pos
  · norm_num
  apply mul_pos
  · linarith [hγ]
  · apply alg.lpos

omit [ProperSpace E] [ProperSpace F] in
lemma BCD.dpos (γ : ℝ) (hγ : γ > 1) (dk : ∀ k, alg.d k = 1 / (γ * l)) : ∀ k, 0 < (alg.d k) := by
  intro k
  specialize dk k; rw [dk]
  apply div_pos
  · norm_num
  apply mul_pos
  · linarith [hγ]
  · apply alg.lpos

omit [InnerProductSpace ℝ E] [CompleteSpace E] [ProperSpace E]
  [InnerProductSpace ℝ F] [CompleteSpace F] [ProperSpace F] in
private lemma sub_prod (x x1 : E) (y y1 : F) :
  (WithLp.toLp 2 (x, y) : WithLp 2 (E × F)) - WithLp.toLp 2 (x1, y1) =
    WithLp.toLp 2 (x - x1, y - y1) := rfl

/- Define the A^k_x -/
def BCD.A_kx k := (alg.c k)⁻¹ • (alg.x k - alg.x (k + 1)) - (grad_fst H (alg.y k) (alg.x k))

/- Define the A^k_y -/
def BCD.A_ky k := (alg.d k)⁻¹ • (alg.y k - alg.y (k + 1)) - (grad_snd H (alg.x (k + 1)) (alg.y k))

/- Define the A^k = (A^k_x, A^k_y) -/
def BCD.A_k (k : ℕ) : WithLp 2 (E × F) := WithLp.toLp 2 (alg.A_kx k, alg.A_ky k)

/- Define the gradient of A^k -/
def BCD.subdiff k := alg.A_k k + gradient H (WithLp.toLp 2 (alg.x (k + 1), alg.y (k + 1)))

end algorithm

section Assumption

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {f : E → ℝ} {g : F → ℝ}
variable {H : (WithLp 2 (E × F)) → ℝ} {x0 : E} {y0 : F} {l : NNReal}

theorem BCD.lip₁ {self : BCD f g H l x0 y0} : LipschitzWith l (grad_fun_comp H) := by
  obtain lip := self.lip
  rwa [grad_eq_block_grad self.Hdiff] at lip

/- coordinate Lipschitz continuous -/
theorem BCD.coordinate_lip {self : BCD f g H l x0 y0} : (∀ y, LipschitzWith l (grad_fst H y))
    ∧ (∀ x, LipschitzWith l (grad_snd H x)) := by
  have h : LipschitzWith l (grad_fun_comp H) := self.lip₁
  rw [lipschitzWith_iff_norm_sub_le] at h
  constructor
  · intro y
    rw [lipschitzWith_iff_norm_sub_le]
    intro x1 x2
    have h1 := le_trans (fst_norm_le_prod_L2 _) (h (WithLp.toLp 2 (x1, y)) (WithLp.toLp 2 (x2, y)))
    rw [sub_prod x1 x2 y y, sub_self y, norm_prod_right_zero] at h1
    exact h1
  intro x
  rw [lipschitzWith_iff_norm_sub_le]
  intro y1 y2
  have h1 := le_trans (snd_norm_le_prod_L2 _) (h (WithLp.toLp 2 (x, y1)) (WithLp.toLp 2 (x, y2)))
  rw [sub_prod x x y1 y2, sub_self x, norm_prod_left_zero] at h1
  exact h1

end Assumption
