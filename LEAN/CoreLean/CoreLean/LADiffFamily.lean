module

public import CoreLean.LAActionFamily

@[expose] public section

/-! # The covariant differences along holomorphic families

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": "The quadruples `q₁` depend holomorphically on
[the parameter]": the form `p″ = p + (D^*_U − D^*_𝐔)K + (D_U − D_𝐔)ψ` of `lem:space-admissible` is formed from the forms and
from the configuration by the covariant differences, which are polynomial in the values of the configuration and of their
inverses and linear in the forms. Along a family of configurations whose values and inverse values are holomorphic and
holomorphic families of forms:
* `Ad_family_analyticAt`, `Dfw_family_analyticAt`, `Dbw_family_analyticAt`, `D0_family_analyticAt`,
  `Ds2_family_analyticAt`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero n] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`Ad_W X` along families.** -/
theorem Ad_family_analyticAt {W : P → GLN} {X : P → Mat} {p₀ : P} (hW : AnalyticAt ℂ (fun p => ((W p : GLN) : Mat)) p₀)
    (hWi : AnalyticAt ℂ (fun p => (((W p)⁻¹ : GLN) : Mat)) p₀) (hX : AnalyticAt ℂ X p₀) :
    AnalyticAt ℂ (fun p => Ad (W p) (X p)) p₀ := by
  unfold Ad
  exact (hW.mul hX).mul hWi

variable (a : ℂ)

/-- **The forward difference along families.** -/
theorem Dfw_family_analyticAt (V : P → Config N n) {p₀ : P}
    (hV : ∀ μ x, AnalyticAt ℂ (fun p => ((V p μ x : GLN) : Mat)) p₀)
    (hVi : ∀ μ x, AnalyticAt ℂ (fun p => (((V p μ x)⁻¹ : GLN) : Mat)) p₀) (l : P → Form0 N n)
    (hl : ∀ x, AnalyticAt ℂ (fun p => l p x) p₀) (μ : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun p => Dfw a (V p) μ (l p) x) p₀ := by
  unfold Dfw
  exact ((Ad_family_analyticAt (hV μ x) (hVi μ x) (hl _)).sub (hl x)).const_smul (c := a⁻¹)

/-- **The backward difference along families.** -/
theorem Dbw_family_analyticAt (V : P → Config N n) {p₀ : P}
    (hV : ∀ μ x, AnalyticAt ℂ (fun p => ((V p μ x : GLN) : Mat)) p₀)
    (hVi : ∀ μ x, AnalyticAt ℂ (fun p => (((V p μ x)⁻¹ : GLN) : Mat)) p₀) (l : P → Form0 N n)
    (hl : ∀ x, AnalyticAt ℂ (fun p => l p x) p₀) (μ : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun p => Dbw a (V p) μ (l p) x) p₀ := by
  unfold Dbw
  obtain ⟨h1, h2⟩ := val_family_analyticAt V hV hVi ⟨x, μ, false⟩
  exact ((Ad_family_analyticAt h1 h2 (hl _)).sub (hl x)).const_smul (c := a⁻¹)

/-- **`D_Vψ` along families.** -/
theorem D0_family_analyticAt (V : P → Config N n) {p₀ : P}
    (hV : ∀ μ x, AnalyticAt ℂ (fun p => ((V p μ x : GLN) : Mat)) p₀)
    (hVi : ∀ μ x, AnalyticAt ℂ (fun p => (((V p μ x)⁻¹ : GLN) : Mat)) p₀) (ψ : P → Form0 N n)
    (hψ : ∀ x, AnalyticAt ℂ (fun p => ψ p x) p₀) (μ : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun p => D0 a (V p) (ψ p) μ x) p₀ :=
  Dfw_family_analyticAt a V hV hVi ψ hψ μ x

/-- **`D^*_VK` along families.** -/
theorem Ds2_family_analyticAt (V : P → Config N n) {p₀ : P}
    (hV : ∀ μ x, AnalyticAt ℂ (fun p => ((V p μ x : GLN) : Mat)) p₀)
    (hVi : ∀ μ x, AnalyticAt ℂ (fun p => (((V p μ x)⁻¹ : GLN) : Mat)) p₀) (K : P → Form2 N n)
    (hK : ∀ μ ν x, AnalyticAt ℂ (fun p => K p μ ν x) p₀) (μ : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun p => Ds2 a (V p) (K p) μ x) p₀ := by
  unfold Ds2
  refine Finset.analyticAt_fun_sum _ fun ν _ => ?_
  split_ifs
  · exact Dbw_family_analyticAt a V hV hVi (fun p => K p ν μ) (fun y => hK ν μ y) ν x
  · exact analyticAt_const

end CoreLean
