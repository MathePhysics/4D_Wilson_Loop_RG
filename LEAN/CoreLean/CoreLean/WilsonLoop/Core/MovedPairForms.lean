module

public import CoreLean.WilsonLoop.Core.MovedPairConfig

/-!
# The forms of the second entry of a moved pair — `prop:space-stability`(i)

The second entry `𝐉' = 𝐉 + D^*_𝐔(D_𝐔𝐀) + D_𝐔ψ' + 𝐅(𝐔, 𝐀)` of the moved pair (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:moved-pair`) of a pair whose second entry has the
forms `𝐉 = D^*_U K + D_U ψ + p` (`def:local-divergence-form`) has the forms
`K' = K + D_𝐔𝐀`, `ψ + ψ'` and `p' = p + (D^*_𝐔 - D^*_U)K'' + (D_𝐔 - D_U)ψ' + 𝐅(𝐔, 𝐀)`,
`K'' = D_𝐔𝐀`, with respect to the same configuration `U` (the proof of
`prop:space-stability`(i), "The second entry").  `K'` is a `2`-form when `K` is.  This file
states the algebra, with the values in `𝔤^c`; the bounds of the forms are in
`Core/SpaceStability.lean`.

## Main definitions

* `CoreLean.WilsonLoop.SecondEntryForms.move`: the forms of the moved second entry.

## Main statements

* `CoreLean.WilsonLoop.SecondEntryForms.IsFormOf.move`: they are forms of the moved second entry.
* `CoreLean.WilsonLoop.PairOn.move_J_mem`: the moved second entry has its values in `𝔤^c`.
* `CoreLean.WilsonLoop.HasDivergenceSize.of_eq_empty`: on the empty set every second entry is of
  every size.
* `CoreLean.WilsonLoop.IsPairSpaceConfigRep.toConfig_mem_complexified`: the configuration of a
  representative has its values in `G^c`, for `G ⊂ G^c`.

## References

* Core `prop:space-stability`(i), `eq:moved-pair`, `def:local-divergence-form`,
  `lem:current-expansion`.
-/

@[expose] public section

open Complex

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

variable [NeZero n] {G : GaugeGroup N}

/-! ### Values in `𝔤^c` -/

section Mem

variable {a : ℂ} (hG : G.LieInput) {W : Config N n} (hW : ∀ μ x, W μ x ∈ G.complexified)
  {A : Form1 N n} (hA : ∀ μ x, A μ x ∈ G.lieC)

omit [NeZero n] in
include hG hW in
/-- `D_W ψ` has its values in `𝔤^c` for `W` with values in `G^c` and `ψ` in `𝔤^c`. -/
theorem D0_mem {ψ : Form0 N n} (hψ : ∀ x, ψ x ∈ G.lieC) (μ : Fin 4) (x : Site n) :
    D0 a W ψ μ x ∈ G.lieC :=
  (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
    (GaugeGroup.Ad_mem_lieC hG (hW μ x) (hψ _)) (hψ _))

omit [NeZero n] in
include hG hW hA in
/-- `e^{ia𝐀}W` has its values in `G^c`. -/
theorem expMul_mem_complexified (μ : Fin 4) (x : Site n) :
    expMul a A W μ x ∈ G.complexified :=
  G.complexified.mul_mem (Subgroup.subset_closure ⟨a • A μ x,
    (G.lieCSubmodule hG).smul_mem _ (hA μ x), by rw [mul_smul]⟩) (hW μ x)

include hG hW hA in
/-- **The remainder `𝐅(W, 𝐀)` of `eq:current-expansion` has its values in `𝔤^c`.** -/
theorem currentRemainder_mem [NeZero N] (μ : Fin 4) (x : Site n) :
    currentRemainder a hG W A μ x ∈ G.lieC :=
  (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).sub_mem
    (current_mem a hG (expMul_mem_complexified hG hW hA) μ x) (current_mem a hG hW μ x))
    (Ds2_mem a hG hW (D1_mem a hG hW hA) μ x)

end Mem

/-- `e^{iaA} ∈ G^c` for `A ∈ 𝔤^c` and every complex number `a`: a generator of `G^c`. -/
theorem expU_I_mul_smul_mem_complexified (hG : G.LieInput) (a : ℂ) {A : Mat} (hA : A ∈ G.lieC) :
    expU ((I * a) • A) ∈ G.complexified :=
  Subgroup.subset_closure ⟨a • A, (G.lieCSubmodule hG).smul_mem _ hA, by rw [mul_smul]⟩

/-- **The configuration of a pair has its values in a subgroup** which contains the first entries
of the pair: it is continued by `1` off the bonds of `X`.

TODO(move): next to `PairOn.toConfig` (`Core/PairSpace.lean`), which upstream's library imports. -/
theorem PairOn.toConfig_mem {X : Finset (Site n)} {q : PairOn N X}
    {S : Subgroup (Matrix (Fin N) (Fin N) ℂ)ˣ} (h : ∀ b, q.U b ∈ S) (μ : Fin 4) (x : Site n) :
    q.toConfig μ x ∈ S := by
  by_cases hb : (μ, x) ∈ bondsIn X
  · rw [PairOn.toConfig_of_mem q hb]
    exact h _
  · have h1 : q.toConfig μ x = 1 := by simp [PairOn.toConfig, hb]
    rw [h1]
    exact S.one_mem

/-- **The configuration of a representative has its values in `G^c`** (Core, `def:pair-space`,
`𝐔 = e^{ia₀A'}U` with `A'` in `𝔤^c`), for `G ⊂ G^c` (a connected `G`,
`GaugeGroup.carrier_le_complexified`); it is `1` off the bonds of `X`. -/
theorem IsPairSpaceConfigRep.toConfig_mem_complexified {C : CubeSystem} {Br : ℝ} {j : ℕ}
    {X : Finset (Site C.size)} {α₀ α₁ : ℝ} {q : PairOn N X} {U : SupportField G X}
    {A' : Form1 N C.size} (hq : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A') (hG : G.LieInput)
    (hComplex : G.carrier ≤ G.complexified) (μ : Fin 4) (x : Site C.size) :
    q.toConfig μ x ∈ G.complexified :=
  PairOn.toConfig_mem (fun b ↦ by
    rw [← PairOn.toConfig_of_mem q b.2, hq.toConfig_eq b.2]
    exact G.complexified.mul_mem (expU_I_mul_smul_mem_complexified hG _ (hq.form_mem _ b.2))
      (hComplex ((U.extend 1) b.1.1 b.1.2).2)) μ x

/-- **Every second entry on the empty set is of every size**, with the zero forms: the conditions
of `def:local-divergence-form` are at the sites, plaquettes and interior bonds of `X`. -/
theorem HasDivergenceSize.of_eq_empty {S : Scales} {U : Config N S.size}
    {X : Finset (Site S.size)} (hX : X = ∅) {j : ℕ} {β γ : ℝ} (J : bondsIn X → Mat) :
    HasDivergenceSize G S U X j β γ J := by
  subst hX
  have hb (b : Fin 4 × Site S.size) (hb : b ∈ innerBondsIn (∅ : Finset (Site S.size))) : False :=
    by simpa using innerBondsIn_subset_bondsIn _ hb
  have hp (x : Site S.size) (μ ν : Fin 4) (h : plaqCorners x μ ν ⊆ ∅) : False := by
    simpa using h (mem_plaqCorners_self x μ ν)
  exact ⟨0, ⟨fun x μ ν h ↦ (hp x μ ν h).elim, fun x μ ν h ↦ (hp x μ ν h).elim,
    fun x hx ↦ by simp at hx, fun b h ↦ (hb b h).elim, fun b h ↦ (hb b h).elim⟩,
    ⟨fun x hx ↦ by simp at hx, fun _ x _ _ hx ↦ by simp at hx, fun x hx ↦ by simp at hx,
      fun _ x _ _ hx ↦ by simp at hx, fun b h ↦ (hb b h).elim⟩⟩

/-! ### The forms of the moved second entry -/

namespace SecondEntryForms

/-- **The forms of the moved second entry** (Core, the proof of `prop:space-stability`(i)): for
forms `(K, ψ, p)` with respect to `V`, the configuration `W = 𝐔` of the pair, the field `𝐀` and
the function `ψ'`, the forms `K + D_W𝐀`, `ψ + ψ'` and
`p + (D^*_W - D^*_V)(D_W𝐀) + (D_W - D_V)ψ' + 𝐅(W, 𝐀)`. -/
def move (F : SecondEntryForms N n) (a : ℂ) (hG : G.LieInput) (V W : Config N n)
    (A : Form1 N n) (ψ : Form0 N n) : SecondEntryForms N n where
  K := F.K + D1 a W A
  ψ := F.ψ + ψ
  p := F.p + (Ds2 a W (D1 a W A) - Ds2 a V (D1 a W A)) + (D0 a W ψ - D0 a V ψ) +
    currentRemainder a hG W A

variable (F : SecondEntryForms N n) (a : ℂ) (hG : G.LieInput) (V W : Config N n)
  (A : Form1 N n) (ψ : Form0 N n)

omit [NeZero n] in
@[simp] theorem move_K : (F.move a hG V W A ψ).K = F.K + D1 a W A := rfl

omit [NeZero n] in
@[simp] theorem move_ψ : (F.move a hG V W A ψ).ψ = F.ψ + ψ := rfl

omit [NeZero n] in
theorem move_p : (F.move a hG V W A ψ).p = F.p + (Ds2 a W (D1 a W A) - Ds2 a V (D1 a W A)) +
    (D0 a W ψ - D0 a V ψ) + currentRemainder a hG W A := rfl

variable {F a hG V A ψ} {X : Finset (Site n)}

/-- **The forms of the moved second entry are forms of it** (Core, the proof of
`prop:space-stability`(i)): if `𝐉 = D^*_V K + D_V ψ + p` at the interior bonds of `X`, then the
moved second entry `𝐉' = 𝐉 + D^*_𝐔(D_𝐔𝐀) + D_𝐔ψ' + 𝐅(𝐔, 𝐀)` is
`D^*_V K' + D_V(ψ + ψ') + p'` there, with `K' = K + D_𝐔𝐀` a `2`-form on the plaquettes of `X`
and the forms in `𝔤^c`, for `V`, `𝐔` with values in `G^c` and `𝐀`, `ψ'` in `𝔤^c`. -/
theorem IsFormOf.move [NeZero N] {q : PairOn N X} (hF : F.IsFormOf G a V X q.J)
    (hV : ∀ μ x, V μ x ∈ G.complexified) (hW : ∀ μ x, q.toConfig μ x ∈ G.complexified)
    (hA : ∀ μ x, A μ x ∈ G.lieC) (hψ : ∀ x, ψ x ∈ G.lieC) :
    (F.move a hG V q.toConfig A ψ).IsFormOf G a V X (q.move a hG A ψ).J where
  K_mem x μ ν hx := (G.lieCSubmodule hG).add_mem (hF.K_mem x μ ν hx) (D1_mem a hG hW hA μ ν x)
  K_antisymm x μ ν hx := by
    simp only [move_K, Pi.add_apply, hF.K_antisymm x μ ν hx, D1, neg_sub, neg_add]
  ψ_mem x hx := (G.lieCSubmodule hG).add_mem (hF.ψ_mem x hx) (hψ x)
  p_mem b hb := by
    have hK := D1_mem a hG hW hA
    refine (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem
      ((G.lieCSubmodule hG).add_mem (hF.p_mem b hb) ((G.lieCSubmodule hG).sub_mem
        (Ds2_mem a hG hW hK _ _) (Ds2_mem a hG hV hK _ _))) ((G.lieCSubmodule hG).sub_mem
        (D0_mem hG hW hψ _ _) (D0_mem hG hV hψ _ _))) (currentRemainder_mem hG hW hA _ _)
  eq b hb := by
    rw [PairOn.move_J, hF.eq b hb, move_K, move_ψ, move_p, Ds2_add, D0_add]
    simp only [Pi.add_apply, Pi.sub_apply]
    abel

end SecondEntryForms

/-- **The moved second entry has its values in `𝔤^c`** (Core, `prop:space-stability`(i)): for a
second entry with values in `𝔤^c`, a configuration `𝐔` with values in `G^c` and `𝐀`, `ψ'` in
`𝔤^c`, at every bond of `X`. -/
theorem PairOn.move_J_mem [NeZero N] {X : Finset (Site n)} {q : PairOn N X} {a : ℂ}
    (hG : G.LieInput) {A : Form1 N n} {ψ : Form0 N n} (hJ : ∀ b, q.J b ∈ G.lieC)
    (hW : ∀ μ x, q.toConfig μ x ∈ G.complexified) (hA : ∀ μ x, A μ x ∈ G.lieC)
    (hψ : ∀ x, ψ x ∈ G.lieC) (b : bondsIn X) : (q.move a hG A ψ).J b ∈ G.lieC := by
  rw [PairOn.move_J]
  exact (G.lieCSubmodule hG).add_mem (hJ b) ((G.lieCSubmodule hG).add_mem
    ((G.lieCSubmodule hG).add_mem (Ds2_mem a hG hW (D1_mem a hG hW hA) _ _)
      (D0_mem hG hW hψ _ _)) (currentRemainder_mem hG hW hA _ _))

end WilsonLoop

end CoreLean
