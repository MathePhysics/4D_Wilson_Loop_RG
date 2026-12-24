module

public import CoreLean.InvariantForm
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Lie.InvariantInnerSchur
public import CoreLean.WilsonLoop.GaugeGroup.Killing

@[expose] public section

/-!
# The complexification of a simple Lie algebra of a gauge group is irreducible

For a gauge group `G` whose Lie algebra `𝔤` is simple (`GaugeGroup.IsSimple`: `𝔤` is not abelian
and its real ideals are `0` and `𝔤`), the complexification `𝔤^c = 𝔤 ⊕ i𝔤` is irreducible under its
adjoint action: a complex subspace `W ⊆ 𝔤^c` with `[X, W] ⊆ W` for every `X ∈ 𝔤^c` is `0` or
`𝔤^c` (upstream's `InvariantForm.AdIrreducible`, the first half of upstream's `SimpleLie`, the
hypothesis of Core `prop:polarisation` in upstream's Lean).

## Proof

The real ideals `W ∩ 𝔤` and `Re W` of `𝔤` are `0` or `𝔤`.  If `W ∩ 𝔤 = 𝔤`, then `W = 𝔤^c`; if
`Re W = 0`, then `W ⊆ i𝔤` and `W = iW ⊆ 𝔤 ∩ i𝔤 = 0`.  In the remaining case `W ∩ 𝔤 = 0` and
`Re W = 𝔤`, `W` is the graph `{A + iJA}` of a real linear map `J` of `𝔤` which commutes with the
adjoint action and has `J² = -1`, because `W` is a complex ideal; this is impossible for the compact
form `𝔤`, whose scalar product `tr XY` is positive definite and invariant
(`LieAlgebra.IsInvariantInner.not_forall_apply_apply_eq_neg`, Schur's lemma).

## Main statements

* `CoreLean.GaugeGroup.IsSimple.adIrreducible_lieCSubmodule`: `𝔤^c` is `Ad`-irreducible.

## References

* Core `def:group`(i) (`𝔤^c = 𝔤 ⊕ i𝔤`), `prop:polarisation` (`𝔤` simple).
* [WL] `sec:lattice-theory` (the simple gauge group).
-/

open Complex

namespace CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The complexification of a simple `𝔤` is irreducible**: if `𝔤` is simple, every complex
subspace `W` of `𝔤^c` with `[X, Y] ∈ W` for `X ∈ 𝔤^c` and `Y ∈ W` is `0` or `𝔤^c`. -/
theorem IsSimple.adIrreducible_lieCSubmodule (hsimple : G.IsSimple) (hG : G.LieInput) :
    InvariantForm.AdIrreducible (G.lieCSubmodule hG) := by
  intro W hWle hW
  have hlieC {A : Mat} (hA : A ∈ G.lie) : A ∈ G.lieCSubmodule hG := lie_subset_lieC hA
  -- the real ideal `W ∩ 𝔤`
  let J₁ : Submodule ℝ Mat := W.restrictScalars ℝ ⊓ G.lieSubmodule hG
  rcases hsimple.2 J₁ (fun A hA ↦ hA.2) fun A hA B hB ↦
      ⟨W.smul_mem I (hW A (hlieC hA) B hB.1), hG.bracket_mem A hA B hB.2⟩ with h₁ | h₁
  swap
  · -- `W ∩ 𝔤 = 𝔤`, so `W = 𝔤^c`
    refine Or.inr (le_antisymm hWle fun X hX ↦ ?_)
    obtain ⟨A, hA, B, hB, rfl⟩ := hX
    have hAW : A ∈ (J₁ : Set Mat) := h₁.symm ▸ hA
    have hBW : B ∈ (J₁ : Set Mat) := h₁.symm ▸ hB
    exact W.add_mem hAW.1 (W.smul_mem I hBW.1)
  -- `W ∩ 𝔤 = 0`
  have h₀ (A : Mat) (hA : A ∈ G.lie) (hAW : A ∈ W) : A = 0 := by
    have hA₁ : A ∈ J₁ := ⟨hAW, hA⟩
    rwa [h₁, Submodule.mem_bot] at hA₁
  -- the real ideal `Re W`
  let J₂ : Submodule ℝ Mat :=
    { carrier := {A | A ∈ G.lie ∧ ∃ B ∈ G.lie, A + I • B ∈ W}
      add_mem' := by
        rintro A A' ⟨hA, B, hB, hAB⟩ ⟨hA', B', hB', hAB'⟩
        refine ⟨hG.add_mem _ hA _ hA', B + B', hG.add_mem _ hB _ hB', ?_⟩
        convert W.add_mem hAB hAB' using 1
        module
      zero_mem' := ⟨G.zero_mem_lie, 0, G.zero_mem_lie, by simp⟩
      smul_mem' := by
        rintro r A ⟨hA, B, hB, hAB⟩
        refine ⟨by simpa using G.smul_mem_lie hA r, (r : ℂ) • B, G.smul_mem_lie hB r, ?_⟩
        convert W.smul_mem (r : ℂ) hAB using 1
        rw [smul_add, smul_comm (r : ℂ) I B]
        simp only [Complex.coe_smul] }
  rcases hsimple.2 J₂ (fun A hA ↦ hA.1) fun X hX A ⟨hA, B, hB, hAB⟩ ↦
      ⟨hG.bracket_mem X hX A hA, I • (X * B - B * X), hG.bracket_mem X hX B hB, by
        convert W.smul_mem I (hW X (hlieC hX) _ hAB) using 1
        simp only [InvariantForm.com, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
        module⟩ with h₂ | h₂
  · -- `Re W = 0`, so `W = 0`
    refine Or.inl (eq_bot_iff.2 fun X hX ↦ ?_)
    obtain ⟨A, hA, B, hB, rfl⟩ := hWle hX
    have hA₂ : A ∈ J₂ := ⟨hA, B, hB, hX⟩
    rw [h₂, Submodule.mem_bot] at hA₂
    subst hA₂
    have hB₀ : B = 0 := h₀ B hB (by simpa [smul_smul] using W.smul_mem (-I) hX)
    simp [hB₀]
  -- `Re W = 𝔤` and `W ∩ 𝔤 = 0`: `W` is the graph of a complex structure `J` of `𝔤`
  exfalso
  have hex (A : Mat) (hA : A ∈ G.lie) : ∃ B ∈ G.lie, A + I • B ∈ W :=
    (h₂.symm ▸ hA : A ∈ (J₂ : Set Mat)).2
  have huniq {A B B' : Mat} (hB : B ∈ G.lie) (hB' : B' ∈ G.lie) (hAB : A + I • B ∈ W)
      (hAB' : A + I • B' ∈ W) : B = B' := by
    refine sub_eq_zero.1 (h₀ _ (hG.add_mem _ hB _ (G.neg_mem_lie hB')) ?_)
    convert W.smul_mem (-I) (W.sub_mem hAB hAB') using 1
    rw [add_sub_add_left_eq_sub, ← smul_sub, smul_smul]
    simp
  let Jf (X : LieSpace hG) : LieSpace hG :=
    LieSpace.mk _ (hex (LieSpace.val X) (LieSpace.val_mem X)).choose_spec.1
  have hJf (X : LieSpace hG) : LieSpace.val X + I • LieSpace.val (Jf X) ∈ W :=
    (hex (LieSpace.val X) (LieSpace.val_mem X)).choose_spec.2
  have hadd (X Y : LieSpace hG) : Jf (X + Y) = Jf X + Jf Y := by
    refine LieSpace.ext
      (huniq (LieSpace.val_mem _) (LieSpace.val_mem (Jf X + Jf Y)) (hJf (X + Y)) ?_)
    have h := W.add_mem (hJf X) (hJf Y)
    rw [map_add, map_add, smul_add]
    convert h using 1
    abel
  have hsmul (r : ℝ) (X : LieSpace hG) : Jf (r • X) = r • Jf X := by
    refine LieSpace.ext (huniq (LieSpace.val_mem _) (LieSpace.val_mem (r • Jf X)) (hJf (r • X)) ?_)
    have h := W.smul_mem (r : ℂ) (hJf X)
    rw [LieSpace.val_real_smul, LieSpace.val_real_smul, smul_comm I (r : ℂ)]
    rwa [smul_add] at h
  let J : LieSpace hG →ₗ[ℝ] LieSpace hG := ⟨⟨Jf, hadd⟩, hsmul⟩
  have hJ (X : LieSpace hG) : J X = Jf X := rfl
  have hcomm (Z X : LieSpace hG) : J ⁅Z, X⁆ = ⁅Z, J X⁆ := by
    refine LieSpace.ext (huniq (LieSpace.val_mem _) (LieSpace.val_mem ⁅Z, Jf X⁆) (hJf _) ?_)
    have h := W.smul_mem I (hW _ (hlieC (LieSpace.val_mem Z)) _ (hJf X))
    rw [hJ, LieSpace.val_lie, LieSpace.val_lie]
    convert h using 1
    simp only [InvariantForm.com, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
      smul_add]
    abel
  have hJJ (X : LieSpace hG) : J (J X) = -X := by
    refine LieSpace.ext (huniq (LieSpace.val_mem _) (LieSpace.val_mem (-X)) (hJf (Jf X)) ?_)
    have h := W.smul_mem (-I) (hJf X)
    rw [smul_add, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul] at h
    rw [map_neg, smul_neg, ← neg_smul]
    convert h using 1
    abel
  have := hsimple.lieAlgebra_isSimple hG
  exact LieSpace.isInvariantInner.not_forall_apply_apply_eq_neg J hcomm hJJ

end CoreLean.GaugeGroup
