import CoreLean.AverageHolo
import CoreLean.Algebra

/-!
# The conjugation `W ↦ W̄ = (W^*)^{-1}` of configurations and gauge transformations

The identities of the proof of `lem:real-walk-families`(i) (BALABAN_CORE.tex, l. 9762), none of which needs unitarity:

* `conjU`: `W̄ = (W^*)^{-1}`, an involutive group homomorphism of `GL(N, ℂ)` (`conjU_conjU`, `conjU_mul`), equal to
  `W` on unitary matrices (`conjU_of_unitary`), with `\overline{e^{iB}} = e^{iB^*}` (`conjU_expU`);
* `Ad_{W̄}X^* = (Ad_WX)^*` (`Ad_conjU`);
* the configuration `Ū(b) = \overline{U(b)}`: `Ū` on every bond and along every path (`val_conjC`, `hol_conjC`),
  `\overline{e^{iB}U} = e^{iB^*}Ū` (`conjC_moveC`), `\overline{U^u} = Ū^{ū}` (`conjC_gauge`);
* `𝔤^c` is closed under the adjoint (`conjTranspose_mem_lieC'`) and `G^c` under `u ↦ ū` (`conjU_mem_complexified`).
-/

open scoped Matrix

noncomputable section

namespace CoreLean

namespace ConjAlgebra

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `W̄ = (W^*)^{-1}`. -/
def conjU (W : GLN) : GLN := (star W)⁻¹

@[simp] lemma coe_conjU (W : GLN) : ((conjU W : GLN) : Mat) = (((star W)⁻¹ : GLN) : Mat) := rfl

lemma conjU_conjU (W : GLN) : conjU (conjU W) = W := by
  simp [conjU, star_inv]

lemma conjU_mul (W V : GLN) : conjU (W * V) = conjU W * conjU V := by
  simp [conjU, star_mul, mul_inv_rev]

lemma conjU_inv (W : GLN) : conjU W⁻¹ = (conjU W)⁻¹ := by
  simp [conjU, star_inv]

lemma conjU_one : conjU (1 : GLN) = 1 := by simp [conjU]

/-- `W̄ = W` for a unitary `W`. -/
lemma conjU_of_unitary {W : GLN} (hW : (W : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) : conjU W = W := by
  have h1 : star (W : Mat) * (W : Mat) = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  have h2 : ((star W : GLN) : Mat) = star (W : Mat) := rfl
  have h3 : ((star W : GLN) : Mat) * (W : Mat) = 1 := by rw [h2, h1]
  have h4 : (star W : GLN) * W = 1 := Units.ext h3
  rw [conjU, inv_eq_of_mul_eq_one_right h4]

/-- `Ad_{W̄}X^* = (Ad_WX)^*`. -/
lemma Ad_conjU (W : GLN) (X : Mat) : Ad (conjU W) Xᴴ = (Ad W X)ᴴ := by
  have hs : ((star W : GLN) : Mat) = (W : Mat)ᴴ := rfl
  have hsi : (((star W)⁻¹ : GLN) : Mat) = ((W⁻¹ : GLN) : Mat)ᴴ := by
    rw [← star_inv]; rfl
  simp only [Ad, conjU, inv_inv, Matrix.conjTranspose_mul, hs, hsi, Matrix.mul_assoc]

/-- `\overline{e^{iB}} = e^{iB^*}`. -/
lemma conjU_expU (B : Mat) : conjU (expU (Complex.I • B)) = expU (Complex.I • Bᴴ) := by
  apply Units.ext
  have hs : ((star (expU (Complex.I • B)) : GLN) : Mat) = NormedSpace.exp (-(Complex.I • Bᴴ)) := by
    show ((expU (Complex.I • B) : GLN) : Mat)ᴴ = _
    rw [expU_val, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul]
    congr 1
    simp
  have hinv : ∀ X : Mat, NormedSpace.exp (-X) * NormedSpace.exp X = 1 := fun X => by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl X)), neg_add_cancel, NormedSpace.exp_zero]
  rw [conjU, expU_val]
  have h : (star (expU (Complex.I • B)) : GLN) * expU (Complex.I • Bᴴ) = 1 := by
    apply Units.ext
    rw [Units.val_mul, hs, expU_val, Units.val_one, hinv]
  rw [inv_eq_of_mul_eq_one_right h, expU_val]

/-- The conjugate configuration `Ū_μ(x) = \overline{U_μ(x)}`. -/
def conjC (U : Config N n) : Config N n := fun μ x => conjU (U μ x)

lemma conjC_conjC (U : Config N n) : conjC (conjC U) = U := by
  funext μ x; exact conjU_conjU _

/-- `Ū(b) = \overline{U(b)}` on every bond. -/
lemma val_conjC (U : Config N n) (b : Bond n) : (conjC U).val b = conjU (U.val b) := by
  unfold Config.val
  split_ifs
  · rfl
  · simp [conjC, conjU_inv]

/-- `Ū(γ) = \overline{U(γ)}` along every path. -/
lemma hol_conjC (U : Config N n) (γ : List (Bond n)) : (conjC U).hol γ = conjU (U.hol γ) := by
  unfold Config.hol
  induction γ with
  | nil => simp [conjU_one]
  | cons b γ ih => simp only [List.map_cons, List.prod_cons, ih, val_conjC, conjU_mul]

/-- `\overline{e^{iB}U} = e^{iB^*}Ū`. -/
lemma conjC_moveC (U : Config N n) (B : Fin 4 → Site n → Mat) :
    conjC (AverageHolo.moveC U B) = AverageHolo.moveC (conjC U) (fun μ x => (B μ x)ᴴ) := by
  funext μ x
  simp only [conjC, AverageHolo.moveC, conjU_mul, conjU_expU]

/-- `\overline{U^u} = Ū^{ū}`. -/
lemma conjC_gauge (U : Config N n) (u : Site n → GLN) :
    conjC (U.gauge u) = (conjC U).gauge (fun x => conjU (u x)) := by
  funext μ x
  simp only [conjC, Config.gauge, conjU_mul, conjU_inv]

/-- `𝔤^c` is closed under the adjoint. -/
lemma conjTranspose_mem_lieC' {G : GaugeGroup N} {X : Mat} (hX : X ∈ G.lieC) : Xᴴ ∈ G.lieC := by
  obtain ⟨A, hA, B, hB, rfl⟩ := hX
  refine ⟨A, hA, ((-1 : ℝ) : ℂ) • B, G.smul_mem_lie hB (-1), ?_⟩
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA.1, hB.1]
  simp

/-- `G^c` is closed under `u ↦ ū`: the map is a group homomorphism which maps the generators `e^{iA}`, `A ∈ 𝔤^c`, to
the generators `e^{iA^*}`. -/
lemma conjU_mem_complexified {G : GaugeGroup N} {u : GLN} (hu : u ∈ G.complexified) : conjU u ∈ G.complexified := by
  let φ : GLN →* GLN := { toFun := conjU, map_one' := conjU_one, map_mul' := conjU_mul }
  have hle : G.complexified ≤ (G.complexified).comap φ := by
    refine Subgroup.closure_le _ |>.mpr ?_
    rintro _ ⟨A, hA, rfl⟩
    show conjU (expU (Complex.I • A)) ∈ G.complexified
    rw [conjU_expU]
    exact Subgroup.subset_closure ⟨Aᴴ, conjTranspose_mem_lieC' hA, rfl⟩
  exact hle hu

end ConjAlgebra

end CoreLean
