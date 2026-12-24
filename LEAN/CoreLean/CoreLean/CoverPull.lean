module

public import CoreLean.RetainedCriticalRegularAverages
public import CoreLean.Hessian

@[expose] public section

/-! # Configurations pulled back to a covering torus

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `lem:polarisation-covering`, "The lifted minimisers": "its plaquettes and
its currents are those of `U_j(e^{iB})` at the images", and "for a `1`-form `δA'` on `𝕋'` … the form `δA` on `𝕋` whose
value at a bond is the sum of the values of `δA'` at its preimages … `⟨δA', J(U ∘ p)⟩ = ⟨δA, J(U)⟩`".

For tori of periods `n ∣ n'` the reduction `p : Site n' → Site n` (`criticalRegularPeriodReduction`) is additive and
maps unit vectors to unit vectors (`red_add`, `red_unit`). The pull-back `U ∘ p` of a configuration and of forms
therefore commutes with the plaquettes, the covariant differences, the curvature and the current (`plaq_pullC`,
`Ds2_pull`, `curv_pullC`, `current_pullC`) and with gauge transformations (`gauge_pullC`), and the pairing of a form on
`𝕋'` with a pulled-back form is the pairing of its push-forward, the sum over the fibres
(`criticalRegularPeriodPush`), with the form (`pair1_pull`).
* `red_add`, `red_sub`, `red_unit`, `red_zero`, `pullC`, `pullF1`, `pullF2`, `plaq_pullC`, `val_pullC`,
  `Dbw_pull`, `Ds2_pull`, `curv_pullC`, `current_pullC`, `gauge_pullC`, `pair1_pull`. -/

open Finset

noncomputable section

namespace CoreLean
namespace Cover

open LatticePaths RetainedVariational

variable {N : ℕ} {n n' : ℕ} (hd : n ∣ n')
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "red" => criticalRegularPeriodReduction hd

lemma red_add (x y : Site n') : red (x + y) = red x + red y := by
  funext ν; exact map_add (ZMod.castHom hd (ZMod n)) _ _

lemma red_sub (x y : Site n') : red (x - y) = red x - red y := by
  funext ν; exact map_sub (ZMod.castHom hd (ZMod n)) _ _

lemma red_zero : red (0 : Site n') = 0 := by
  funext ν; exact map_zero (ZMod.castHom hd (ZMod n))

lemma red_unit (μ : Fin 4) : red (unit n' μ) = unit n μ := by
  funext ν
  show ZMod.castHom hd (ZMod n) ((Pi.single μ (1 : ZMod n') : Site n') ν) = (Pi.single μ (1 : ZMod n) : Site n) ν
  by_cases h : ν = μ
  · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]; exact map_one _
  · simp [h]

/-- The pull-back `U ∘ p` of a configuration. -/
def pullC (U : Config N n) : Config N n' := fun μ x => U μ (red x)

/-- The pull-back of a `1`-form. -/
def pullF1 (A : Form1 N n) : Form1 N n' := fun μ x => A μ (red x)

/-- The pull-back of a `2`-form. -/
def pullF2 (F : Form2 N n) : Form2 N n' := fun μ ν x => F μ ν (red x)

lemma val_pullC (U : Config N n) (x : Site n') (μ : Fin 4) (s : Bool) :
    (pullC hd U).val ⟨x, μ, s⟩ = U.val ⟨red x, μ, s⟩ := by
  cases s
  · simp only [Config.val, pullC, Bool.false_eq_true, ↓reduceIte, red_sub, red_unit]
  · simp only [Config.val, pullC, ↓reduceIte]

lemma plaq_pullC [NeZero n] [NeZero n'] (U : Config N n) (μ ν : Fin 4) (x : Site n') :
    plaq (pullC hd U) μ ν x = plaq U μ ν (red x) := by
  simp only [plaq_eq, pullC, red_add, red_unit]

lemma Dbw_pull [NeZero n] [NeZero n'] (a : ℂ) (U : Config N n) (μ : Fin 4) (l : Form0 N n) (x : Site n') :
    Dbw a (pullC hd U) μ (fun y => l (red y)) x = Dbw a U μ l (red x) := by
  simp only [Dbw, val_pullC, red_sub, red_unit]

lemma Ds2_pull [NeZero n] [NeZero n'] (a : ℂ) (U : Config N n) (F : Form2 N n) :
    Ds2 a (pullC hd U) (pullF2 hd F) = pullF1 hd (Ds2 a U F) := by
  funext μ x
  simp only [Ds2, pullF1]
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs
  · exact Dbw_pull hd a U ν (F ν μ) x
  · rfl

variable {G : GaugeGroup N}

lemma curv_pullC [NeZero n] [NeZero n'] (a : ℂ) (hG : G.LieInput) (U : Config N n) :
    curv a hG (pullC hd U) = pullF2 hd (curv a hG U) := by
  funext μ ν x
  simp only [curv, pullF2, plaq_pullC]

/-- **The current of the pull-back is the pull-back of the current.** -/
lemma current_pullC [NeZero n] [NeZero n'] (a : ℂ) (hG : G.LieInput) (U : Config N n) :
    current a hG (pullC hd U) = pullF1 hd (current a hG U) := by
  rw [current, curv_pullC, Ds2_pull]; rfl

lemma gauge_pullC (U : Config N n) (u : Site n → GLN) :
    (pullC hd U).gauge (fun x => u (red x)) = pullC hd (U.gauge u) := by
  funext μ x
  simp only [Config.gauge, pullC, red_add, red_unit]

/-- **The pairing with a pulled-back form is the pairing of the push-forward.** -/
lemma pair1_pull [NeZero n] [NeZero n'] (a : ℂ) (A' : Form1 N n') (J : Form1 N n) :
    pair1 a A' (pullF1 hd J) = pair1 a (criticalRegularPeriodPush hd A') J := by
  classical
  unfold pair1 pair0
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_fiberwise Finset.univ red]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [criticalRegularPeriodPush, pullF1, Finset.sum_mul, ntr_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [(Finset.mem_filter.1 hy).2]

end Cover
end CoreLean

end
