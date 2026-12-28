module

public import CoreLean.VW3e3
public import CoreLean.VW4f2b
public import CoreLean.BGA5
public import CoreLean.WilsonLoop.Core.Localisation
public import CoreLean.SecondEntry1

@[expose] public section

/-! # `lem:second-entry`, SE5: the vertex reads the second entry near the supports of its arguments

`lem:vertex-walks`(ii) states that the `1`-form of every term of the family, at every admissible quadruple on the set
of its walk, depends on `K`, `ψ`, `p` through `𝐉` only. The pieces of the terms which read the second entry are
`θ(A, λ) = Σ_μ[X_μ, 𝐉_μ] + D^*_𝐔[Y, 𝐉]` (`thetaJ`) and `m(λ) = 2i[𝐉, λ] - ia[D_𝐔λ, 𝐉]` (`mVert`), with
`X_μ = 2iA_μ - iD_μλ` and `Y_μ = iaA_μ + iλ`; each reads `𝐉` at the bonds `(μ, x)` at which its other factor does not
vanish (`thetaJ_congr`, `mVert_congr`), and these factors vanish at `(μ, x)` when `A_μ(x)`, `λ(x)` and
`λ(x + e_μ)` do (`Xv_eq_zero`, `Yv_eq_zero`, `Dfw_eq_zero'`). So the terms of one cube `□`, whose arguments are
multiplied by `h_□²`, read `𝐉` at the bonds whose initial site lies in `□̃⁰` or has its neighbour `x + e_μ` there.

The grouped family of (ii) (`vwgK`) is then treated index by index, as in the proof of `vw_ii_grouped`, with the
relation of the two quadruples required only for the cubes `□` whose walks `ω_Q(□)` lie in the walk of the index
(`vwgK_fSource_local`).
-/

open Set Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

section Pointwise

variable {N n : ℕ} [NeZero n] (a : ℂ)

lemma seBrk_zero_right (X : Matrix (Fin N) (Fin N) ℂ) : brk X 0 = 0 := by simp [brk]

/-- The forward difference vanishes at `(μ, x)` where its argument vanishes at `x` and `x + e_μ`. -/
lemma Dfw_eq_zero' (U : Config N n) (μ : Fin 4) {l : Form0 N n} {x : Site n} (hl : l x = 0)
    (hl' : l (x + unit n μ) = 0) : Dfw a U μ l x = 0 := by
  simp [Dfw, hl, hl', Ad]

lemma Xv_eq_zero (U : Config N n) {A : Form1 N n} {l : Form0 N n} {μ : Fin 4} {x : Site n} (hA : A μ x = 0)
    (hl : l x = 0) (hl' : l (x + unit n μ) = 0) : Xv a U A l μ x = 0 := by
  simp [Xv, Dfw_eq_zero' a U μ hl hl', hA]

lemma Yv_eq_zero {A : Form1 N n} {l : Form0 N n} {μ : Fin 4} {x : Site n} (hA : A μ x = 0) (hl : l x = 0) :
    Yv a A l μ x = 0 := by
  simp [Yv, hA, hl]

/-- **`θ` reads `𝐉` where `X` or `Y` does not vanish.** -/
lemma thetaJ_congr (U : Config N n) {J J' : Form1 N n} (A : Form1 N n) (l : Form0 N n)
    (h : ∀ μ x, (Xv a U A l μ x ≠ 0 ∨ Yv a A l μ x ≠ 0) → J μ x = J' μ x) :
    thetaJ a U J A l = thetaJ a U J' A l := by
  have e1 : ∀ μ x, brk (Xv a U A l μ x) (J μ x) = brk (Xv a U A l μ x) (J' μ x) := fun μ x => by
    by_cases hx : Xv a U A l μ x = 0
    · rw [hx, CoreLean.WalkFamilies.brk_zero_l, CoreLean.WalkFamilies.brk_zero_l]
    · rw [h μ x (Or.inl hx)]
  have e2 : (fun μ x => brk (Yv a A l μ x) (J μ x)) = (fun μ x => brk (Yv a A l μ x) (J' μ x)) := by
    funext μ x
    by_cases hx : Yv a A l μ x = 0
    · rw [hx, CoreLean.WalkFamilies.brk_zero_l, CoreLean.WalkFamilies.brk_zero_l]
    · rw [h μ x (Or.inr hx)]
  unfold thetaJ
  rw [e2]
  simp only [e1]

/-- **`m` reads `𝐉` where `λ` or `D_𝐔λ` does not vanish.** -/
lemma mVert_congr (U : Config N n) {J J' : Form1 N n} (l : Form0 N n)
    (h : ∀ μ x, (l x ≠ 0 ∨ Dfw a U μ l x ≠ 0) → J μ x = J' μ x) : mVert a U J l = mVert a U J' l := by
  funext μ x
  simp only [mVert]
  by_cases hx : l x ≠ 0 ∨ Dfw a U μ l x ≠ 0
  · rw [h μ x hx]
  · push_neg at hx
    rw [hx.1, hx.2, seBrk_zero_right, seBrk_zero_right, CoreLean.WalkFamilies.brk_zero_l, CoreLean.WalkFamilies.brk_zero_l]

/-- **`θ(0, λ)` reads `𝐉` at the bonds `(μ, x)` with `λ(x) ≠ 0` or `λ(x + e_μ) ≠ 0`.** -/
lemma thetaJ_congr_l (U : Config N n) {J J' : Form1 N n} (l : Form0 N n)
    (h : ∀ μ x, (l x ≠ 0 ∨ l (x + unit n μ) ≠ 0) → J μ x = J' μ x) :
    thetaJ a U J 0 l = thetaJ a U J' 0 l := by
  refine thetaJ_congr a U 0 l fun μ x hx => h μ x ?_
  by_contra hc
  push_neg at hc
  rcases hx with hx | hx
  · exact hx (Xv_eq_zero a U (A := 0) rfl hc.1 hc.2)
  · exact hx (Yv_eq_zero a (A := 0) rfl hc.1)

/-- **`θ(A, 0)` reads `𝐉` at the bonds `(μ, x)` with `A_μ(x) ≠ 0`.** -/
lemma thetaJ_congr_A (U : Config N n) {J J' : Form1 N n} (A : Form1 N n)
    (h : ∀ μ x, A μ x ≠ 0 → J μ x = J' μ x) :
    thetaJ a U J A 0 = thetaJ a U J' A 0 := by
  refine thetaJ_congr a U A 0 fun μ x hx => h μ x ?_
  intro hc
  rcases hx with hx | hx
  · exact hx (Xv_eq_zero a U (l := 0) hc rfl rfl)
  · exact hx (Yv_eq_zero a (l := 0) hc rfl)

/-- **`m(λ)` reads `𝐉` at the bonds `(μ, x)` with `λ(x) ≠ 0` or `λ(x + e_μ) ≠ 0`.** -/
lemma mVert_congr_l (U : Config N n) {J J' : Form1 N n} (l : Form0 N n)
    (h : ∀ μ x, (l x ≠ 0 ∨ l (x + unit n μ) ≠ 0) → J μ x = J' μ x) : mVert a U J l = mVert a U J' l := by
  refine mVert_congr a U l fun μ x hx => h μ x ?_
  by_contra hc
  push_neg at hc
  rcases hx with hx | hx
  · exact hx hc.1
  · exact hx (Dfw_eq_zero' a U μ hc.1 hc.2)

end Pointwise

section Grouped

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

local notation "F0" => Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

/-- **The `1`-forms of the terms of the grouped family of (ii), locally**: equal at two quadruples with the same
configuration which are related by `RelQ □` for the cubes `□` whose walks lie in the walk of the index. -/
theorem vwgK_fSource_local {IΛ IQ IT IP : Type} {ωΛ : IΛ → RWalk hD RW} {ωQ : IQ → RWalk hD RW}
    {ωT : IT → RWalk hD RW} {ωP : IP → RWalk hD RW} (KΛ : IΛ → Quad S N → F1 →L[ℂ] F0)
    (KM KN : IQ → Quad S N → F0 →L[ℂ] E3) (KX0 : IQ → Quad S N → F0 →L[ℂ] F0)
    (KXm : Fin 4 → IQ → Quad S N → F0 →L[ℂ] F0) (KA0 : IQ → Quad S N → F1 →L[ℂ] F0)
    (KAm : Fin 4 → IQ → Quad S N → F1 →L[ℂ] F0) (KC : IQ → Quad S N → F0 →L[ℂ] E3)
    (KS : IQ → Quad S N → E3 →L[ℂ] F0) (K2 : IT → Quad S N → F0 →L[ℂ] E3)
    (K3 : Fin 4 → IT → Quad S N → F0 →L[ℂ] E3) (K4 : IT → Quad S N → E3 →L[ℂ] E3)
    (KP : IP → Quad S N → F0 →L[ℂ] F0) (RelQ : IQ → Quad S N → Quad S N → Prop)
    (hΛU : ∀ ι Φ Φ₂, Φ.U = Φ₂.U → KΛ ι Φ = KΛ ι Φ₂) (hPU : ∀ ι Φ Φ₂, Φ.U = Φ₂.U → KP ι Φ = KP ι Φ₂)
    (hCU : ∀ q Φ Φ₂, Φ.U = Φ₂.U → KC q Φ = KC q Φ₂) (hSU : ∀ q Φ Φ₂, Φ.U = Φ₂.U → KS q Φ = KS q Φ₂)
    (hMJ : ∀ q Φ Φ₂, RelQ q Φ Φ₂ → ∀ l, fSource Φ.U (KM q Φ l) = fSource Φ.U (KM q Φ₂ l))
    (hthL : ∀ j q Φ Φ₂, RelQ q Φ Φ₂ → ∀ l : F0,
      K2 j Φ (KX0 q Φ l) + (K3 0 j Φ (KXm 0 q Φ l) + (K3 1 j Φ (KXm 1 q Φ l) + (K3 2 j Φ (KXm 2 q Φ l) +
        K3 3 j Φ (KXm 3 q Φ l)))) + K4 j Φ (KN q Φ l) =
      K2 j Φ₂ (KX0 q Φ₂ l) + (K3 0 j Φ₂ (KXm 0 q Φ₂ l) + (K3 1 j Φ₂ (KXm 1 q Φ₂ l) + (K3 2 j Φ₂ (KXm 2 q Φ₂ l) +
        K3 3 j Φ₂ (KXm 3 q Φ₂ l)))) + K4 j Φ₂ (KN q Φ₂ l))
    (hthA : ∀ j q Φ Φ₂, RelQ q Φ Φ₂ → ∀ A : F1,
      K2 j Φ (KA0 q Φ A) + (K3 0 j Φ (KAm 0 q Φ A) + (K3 1 j Φ (KAm 1 q Φ A) + (K3 2 j Φ (KAm 2 q Φ A) +
        K3 3 j Φ (KAm 3 q Φ A)))) =
      K2 j Φ₂ (KA0 q Φ₂ A) + (K3 0 j Φ₂ (KAm 0 q Φ₂ A) + (K3 1 j Φ₂ (KAm 1 q Φ₂ A) + (K3 2 j Φ₂ (KAm 2 q Φ₂ A) +
        K3 3 j Φ₂ (KAm 3 q Φ₂ A)))))
    (ι : vwgI ωΛ ωQ ωT ωP) (Φ Φ₂ : Quad S N) (hU : Φ.U = Φ₂.U)
    (hRel : ∀ q, (ωQ q).X ⊆ (vwgW ωΛ ωQ ωT ωP ι).X → RelQ q Φ Φ₂) (A : F1) :
    fSource Φ.U ((vwgK (ωΛ := ωΛ) (ωQ := ωQ) (ωT := ωT) (ωP := ωP) KΛ KM KN KX0 KXm KA0 KAm KC KS K2 K3 K4 KP)
        ι Φ A) =
      fSource Φ.U ((vwgK (ωΛ := ωΛ) (ωQ := ωQ) (ωT := ωT) (ωP := ωP) KΛ KM KN KX0 KXm KA0 KAm KC KS K2 K3 K4 KP)
        ι Φ₂ A) := by
  have hl : ∀ ι₁, KΛ ι₁ Φ₂ = KΛ ι₁ Φ := fun ι₁ => (hΛU ι₁ Φ Φ₂ hU).symm
  rcases ι with x | (y | y) | z
  · have hR : RelQ x.1.1 Φ Φ₂ := hRel _ (by
      simp only [vwgW, Sum.elim_inl, prodW_X]; exact subset_union_left)
    simp only [Sum.elim_inl, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hl]
    exact hMJ _ Φ Φ₂ hR _
  · have hR : RelQ y.1.2.1.1 Φ Φ₂ := hRel _ (by
      simp only [vwgW, vwg23W, Sum.elim_inr, Sum.elim_inl, prodW_X]
      exact subset_union_left.trans (subset_union_right))
    simp only [Sum.elim_inr, Sum.elim_inl, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, hl]
    rw [hthL _ _ Φ Φ₂ hR]
  · have hR : RelQ y.1.2 Φ Φ₂ := hRel _ (by
      simp only [vwgW, vwg23W, Sum.elim_inr, Sum.elim_inl, prodW_X]
      exact subset_union_right)
    simp only [Sum.elim_inr, Sum.elim_inl, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
    rw [hthA _ _ Φ Φ₂ hR]
  · obtain ⟨⟨q, ⟨⟨pi, ⟨⟨q', w⟩, h3⟩⟩, h2⟩⟩, h1⟩ := z
    rcases w with ⟨⟨j, ⟨⟨q₂, ι₂⟩, h5⟩⟩, h4⟩ | ⟨⟨j, q₂⟩, h4⟩
    · have hR : RelQ q₂ Φ Φ₂ := hRel _ (by
        simp only [vwgW, vwg23W, Sum.elim_inr, Sum.elim_inl, prodW_X]
        intro y hy
        simp only [mem_union]
        tauto)
      simp only [Sum.elim_inr, Sum.elim_inl, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.add_apply, hCU q Φ Φ₂ hU, hPU pi Φ Φ₂ hU,
        hSU q' Φ Φ₂ hU, hl]
      rw [hthL j q₂ Φ Φ₂ hR]
    · have hR : RelQ q₂ Φ Φ₂ := hRel _ (by
        simp only [vwgW, vwg23W, Sum.elim_inr, prodW_X]
        intro y hy
        simp only [mem_union]
        tauto)
      simp only [Sum.elim_inr, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.add_apply, hCU q Φ Φ₂ hU, hPU pi Φ Φ₂ hU,
        hSU q' Φ Φ₂ hU]
      rw [hthA j q₂ Φ Φ₂ hR]

end Grouped

end WalkFamilies
end CoreLean
