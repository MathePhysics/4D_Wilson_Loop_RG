module

public import CoreLean.RelativeAverageParts
public import CoreLean.RelativeAverageLocal

@[expose] public section

/-!
# The average on the unit lattice at one coarse bond

`def:unit-average` of BALABAN_CORE.tex (`caba3218c234`), the objects at one bond `c` of `T^{(j+1)}`, on the lattice
`Site n` of `T^{(j)}` in its own units (spacing one), `L = 2h + 1`. A coarse bond is given by its first end `y = c₋`
(a site of the fine lattice) and its direction `μ`; its blocks are the centred blocks `B(c₋) = {y + m | |m|_∞ ≤ h}` and
`B(c₊)`, `c₊ = y + Le_μ` (`AxialReference.Bm`, `Bp`), and the average is `RelativeAverage.avgM`, the average of
`def:average` with the logarithm `Log` (`MultiscaleAverages.Mcfg_LogM`).

* `InBc`, `restrictC`, `normC`: the sites of `B¹(c) = B(c₋) ∪ B(c₊)`, the restriction of a form to the bonds of
  `B¹(c)`, and the norm `‖Y‖_c = ‖Y‖_{∞,B¹(c)}`.
* `unitLog V B y μ h`: the left side `(1/i) log(M(e^{iB}V)(c) M(V)(c)⁻¹)` of `eq:unit-average`.
* `Qt = Q^{pl}(V)` (`RelativeAverageParts.Qpl`), so that `L(Q̃B)(c)` is the linear part; `Ct` the remainder `C̃`;
  `secondPart f B = ½ D²f(0)(B, B)` and `Ct2 = C̃^{(2)}`.
* `bZero y μ h`: the central bond `b₀(c) = (y + he_μ, y + (h+1)e_μ)`; `deltaB b Z`: the form with the value `Z` at `b`
  and zero elsewhere; `qc V y μ h`: the map `q_c` of `def:unit-average`(ii).
-/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports AxialReference
  RelativeAverage

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {n : ℕ} [NeZero n]

/-- `z ∈ B¹(c) = B(c₋) ∪ B(c₊)`. -/
def InBc (y : Site n) (h : ℕ) (μ : Fin 4) (z : Site n) : Prop := Bm y h z ∨ Bp y h μ z

/-- The positive bond `(z, z + e_ν)` is a bond of `B¹(c)`: both ends lie in `B¹(c)`. -/
def BondBc (y : Site n) (h : ℕ) (μ : Fin 4) (ν : Fin 4) (z : Site n) : Prop :=
  InBc y h μ z ∧ InBc y h μ (z + unit n ν)

open Classical in
/-- The restriction of a `1`-form to the bonds of `B¹(c)`, extended by zero. -/
def restrictC (y : Site n) (h : ℕ) (μ : Fin 4) (Y : Form1 N n) : Form1 N n :=
  fun ν z => if BondBc y h μ ν z then Y ν z else 0

/-- The restriction as a continuous linear map. -/
def restrictCL (y : Site n) (h : ℕ) (μ : Fin 4) : Form1 N n →L[ℂ] Form1 N n :=
  LinearMap.toContinuousLinearMap
    { toFun := restrictC y h μ
      map_add' := fun Y Y' => by
        classical
        funext ν z; simp only [restrictC, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c Y => by
        classical
        funext ν z; simp only [restrictC, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }

@[simp] lemma restrictCL_apply (y : Site n) (h : ℕ) (μ : Fin 4) (Y : Form1 N n) :
    restrictCL y h μ Y = restrictC y h μ Y := rfl

/-- **The norm `‖Y‖_c`**: the largest operator norm of the values of `Y` on the bonds of `B¹(c)`. -/
def normC (y : Site n) (h : ℕ) (μ : Fin 4) (Y : Form1 N n) : ℝ := ‖restrictC y h μ Y‖

/-- **The left side of `eq:unit-average`**: `(1/i) log(M(e^{iB}V)(c) M(V)(c)⁻¹)` at `c = (y, y + Le_μ)`. -/
def unitLog (V : Config N n) (B : Form1 N n) (y : Site n) (μ : Fin 4) (h : ℕ) : Mat :=
  (1 / Complex.I : ℂ) • LogM ((avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹ : GLN) : Mat)

/-- **`Q̃ = Q^{pl}(V)`** at `c`: `L(Q̃B)(c)` is the linear part of `unitLog V · y μ h` at `0`. -/
abbrev Qt (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) : Form1 N n →L[ℂ] Mat := Qpl V y μ h

/-- **The remainder `C̃`**: `unitLog V B = L(Q̃B)(c) + C̃(B)(c)`. -/
def Ct (V : Config N n) (B : Form1 N n) (y : Site n) (μ : Fin 4) (h : ℕ) : Mat :=
  unitLog V B y μ h - ((2 * h + 1 : ℕ) : ℂ) • Qt V y μ h B

/-- The part of the second order, `½ D²f(0)(B, B)`, of a function `f` of the forms. -/
def secondPart {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E → F) (B : E) : F :=
  (2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ f) 0 B B

/-- **`C̃^{(2)}`**, the part of the second order of `C̃(·)(c)`. -/
def Ct2 (V : Config N n) (B : Form1 N n) (y : Site n) (μ : Fin 4) (h : ℕ) : Mat :=
  secondPart (fun B' => Ct V B' y μ h) B

/-- **The central bond** `b₀(c)`: the bond `(y + he_μ, y + (h+1)e_μ)` of `[c]`, from `B(c₋)` to `B(c₊)`, given by
its first end and its direction. -/
def bZero (y : Site n) (μ : Fin 4) (h : ℕ) : Fin 4 × Site n := (μ, ofs y (Pi.single μ (h : ℤ)))

/-- The first end `z_c` of the central bond. -/
abbrev zc (y : Site n) (μ : Fin 4) (h : ℕ) : Site n := (bZero y μ h).2

/-- The form with the value `Z` on the positive bond `b` and zero on the other bonds. -/
def deltaB (b : Fin 4 × Site n) : Mat →L[ℂ] Form1 N n :=
  ContinuousLinearMap.single ℂ (fun _ : Fin 4 => Site n → Mat) b.1 ∘L
    ContinuousLinearMap.single ℂ (fun _ : Site n => Mat) b.2

lemma deltaB_apply (b : Fin 4 × Site n) (Z : Mat) (ν : Fin 4) (z : Site n) :
    deltaB (N := N) b Z ν z = if ν = b.1 ∧ z = b.2 then Z else 0 := by
  classical
  simp only [deltaB, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
  by_cases h1 : ν = b.1
  · subst h1
    simp only [Pi.single_eq_same, true_and]
    by_cases h2 : z = b.2
    · subst h2; simp
    · simp [Pi.single_eq_of_ne h2, h2]
  · simp [Pi.single_eq_of_ne h1, h1]

/-- **The map `q_c`**: `(Q̃B)(c) = q_c B(b₀(c))` for the forms supported on `b₀(c)`. -/
def qc (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) : Mat →L[ℂ] Mat :=
  (Qt V y μ h).comp (deltaB (bZero y μ h))

end RetainedUnit
end CoreLean

end
