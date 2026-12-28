module

public import CoreLean.LW2a
public import CoreLean.SecondEntry8
public import CoreLean.SecondEntry9

@[expose] public section

/-! # `lem:second-entry`, SE13: triple products, the perturbed block inverse, and the block inverse

* `SEProper.trip3`: the linked triple products `K₁K₂K₃` (the walks `trip3W`) have the property (i) when the three
  families have it.
* `SEProper.pbK`: the terms `Y⁻¹_κ` and `Y⁻¹_κ𝒲_{ι₁}⋯𝒲_{ιₙ}`, `𝒲_ι = -𝒵_{ι₁}Y⁻¹_{ι₂}`, of
  `lem:perturbed-block-inverse` have the property (i) when `(Y⁻¹_κ)` and `(𝒵_ι)` have it.
* `SEReads.trip3`, `SEReads.lwKP`, `SEReads.lwKU`: a product reads the source through the `1`-form of its right
  factor, on the last cube of the composed walk, which is the last cube of the right factor
  (`RWalk.last_of_append'`).
* `uonly_biGam`, `uonly_biPK`: the terms of the block inverse (`lem:block-inverse-walks`) of a family reading the
  configuration only read the configuration only: `Γ_□` is the inverse on `S_□` of the compression of a sum of
  terms of the family and of `𝒵_□`.
-/

open Set
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
  GridMaps

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The last cube of a walk whose cubes end with those of another walk. -/
lemma RWalk.last_of_append' {c b : RWalk hD RW} {l : List (Cube S hM hR × ℕ)} (h : c.cubes = l ++ b.cubes) :
    c.last = b.last := by
  unfold RWalk.last
  simp only [h]
  exact List.getLast_append_of_ne_nil _ b.ne

section Proper

variable {E₁ E₂ E₃ E₄ : Type*} [TopologicalSpace E₁] [AddCommMonoid E₁] [Module ℂ E₁] [TopologicalSpace E₂]
  [AddCommMonoid E₂] [Module ℂ E₂] [TopologicalSpace E₃] [AddCommMonoid E₃] [Module ℂ E₃] [TopologicalSpace E₄]
  [AddCommMonoid E₄] [Module ℂ E₄] {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {Ok : Quad S N → Prop}

omit [NeZero N] in
/-- **Linked triple products.** -/
theorem SEProper.trip3 {I₁ I₂ I₃ : Type} {ω₁ : I₁ → RWalk hD RW} {ω₂ : I₂ → RWalk hD RW} {ω₃ : I₃ → RWalk hD RW}
    {K₁ : I₁ → Quad S N → E₃ →L[ℂ] E₄} {K₂ : I₂ → Quad S N → E₂ →L[ℂ] E₃} {K₃ : I₃ → Quad S N → E₁ →L[ℂ] E₂}
    (h₁ : SEProper 𝔔 Ok ω₁ K₁) (h₂ : SEProper 𝔔 Ok ω₂ K₂) (h₃ : SEProper 𝔔 Ok ω₃ K₃) :
    SEProper 𝔔 Ok (trip3W ω₁ ω₂ ω₃) (fun t Φ => (K₁ t.1.1 Φ).comp ((K₂ t.1.2.1 Φ).comp (K₃ t.1.2.2 Φ))) := by
  intro t Φ Φ' hO hO' hΦ hΦ' hU hJ
  have hX : (trip3W ω₁ ω₂ ω₃ t).X = (ω₁ t.1.1).X ∪ ((ω₂ t.1.2.1).X ∪ (ω₃ t.1.2.2).X) := by
    unfold trip3W
    rw [RWalk.append_X, RWalk.compose_X]
  have s₁ : (ω₁ t.1.1).X ⊆ (trip3W ω₁ ω₂ ω₃ t).X := by rw [hX]; exact subset_union_left
  have s₂ : (ω₂ t.1.2.1).X ⊆ (trip3W ω₁ ω₂ ω₃ t).X := by
    rw [hX]; exact subset_union_left.trans subset_union_right
  have s₃ : (ω₃ t.1.2.2).X ⊆ (trip3W ω₁ ω₂ ω₃ t).X := by
    rw [hX]; exact subset_union_right.trans subset_union_right
  dsimp only
  rw [h₁ _ Φ Φ' hO hO' (seAdm_mono s₁ hΦ) (seAdm_mono s₁ hΦ') hU (hJ.mono s₁),
    h₂ _ Φ Φ' hO hO' (seAdm_mono s₂ hΦ) (seAdm_mono s₂ hΦ') hU (hJ.mono s₂),
    h₃ _ Φ Φ' hO hO' (seAdm_mono s₃ hΦ) (seAdm_mono s₃ hΦ') hU (hJ.mono s₃)]

omit [NeZero N] in
/-- **The terms of `lem:perturbed-block-inverse`.** -/
theorem SEProper.pbK {IY IZ : Type} {ωY : IY → RWalk hD RW} {ωZ : IZ → RWalk hD RW}
    {KY : IY → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    {KZ : IZ → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    (hY : SEProper 𝔔 Ok ωY KY) (hZ : SEProper 𝔔 Ok ωZ KZ) :
    SEProper 𝔔 Ok (Sum.elim ωY (pbJPW ωY ωZ)) (pbK (ωY := ωY) (ωZ := ωZ) KY KZ) := by
  rintro (κ | w)
  · exact hY κ
  intro Φ Φ' hO hO' hΦ hΦ' hU hJ
  have hX : (pbJPW ωY ωZ w).X = (ωY w.1.1).X ∪ (pbChainW ωY ωZ w).X := RWalk.compose_X _
  have hXc : (pbChainW ωY ωZ w).X = ⋃ t ∈ w.1.2, (prodW ωZ ωY t).X := chainRW_X _ _ _ _
  have s₀ : (ωY w.1.1).X ⊆ (pbJPW ωY ωZ w).X := by rw [hX]; exact subset_union_left
  have sub : ∀ t ∈ w.1.2, (ωZ t.1.1).X ⊆ (pbJPW ωY ωZ w).X ∧ (ωY t.1.2).X ⊆ (pbJPW ωY ωZ w).X := by
    intro t ht
    have h' : (prodW ωZ ωY t).X ⊆ (pbJPW ωY ωZ w).X := fun y hy => by
      rw [hX, hXc]; exact Or.inr (mem_iUnion₂.mpr ⟨t, ht, hy⟩)
    rw [prodW_X] at h'
    exact ⟨subset_union_left.trans h', subset_union_right.trans h'⟩
  have key : ∀ l : List (ProdIdx ωZ ωY),
      (∀ t ∈ l, (ωZ t.1.1).X ⊆ (pbJPW ωY ωZ w).X ∧ (ωY t.1.2).X ⊆ (pbJPW ωY ωZ w).X) →
      l.foldr (fun t T => (-((KZ t.1.1 Φ').comp (KY t.1.2 Φ'))).comp T) (ContinuousLinearMap.id ℂ (LBond S → Mat)) =
        l.foldr (fun t T => (-((KZ t.1.1 Φ).comp (KY t.1.2 Φ))).comp T)
          (ContinuousLinearMap.id ℂ (LBond S → Mat)) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a t ih =>
      intro hl
      obtain ⟨hz, hy⟩ := hl a List.mem_cons_self
      simp only [List.foldr_cons]
      rw [hZ _ Φ Φ' hO hO' (seAdm_mono hz hΦ) (seAdm_mono hz hΦ') hU (hJ.mono hz),
        hY _ Φ Φ' hO hO' (seAdm_mono hy hΦ) (seAdm_mono hy hΦ') hU (hJ.mono hy),
        ih fun s hs => hl s (List.mem_cons_of_mem _ hs)]
  show (KY w.1.1 Φ').comp (w.1.2.foldr (fun t T => (-((KZ t.1.1 Φ').comp (KY t.1.2 Φ'))).comp T)
      (ContinuousLinearMap.id ℂ (LBond S → Mat))) =
    (KY w.1.1 Φ).comp (w.1.2.foldr (fun t T => (-((KZ t.1.1 Φ).comp (KY t.1.2 Φ))).comp T)
      (ContinuousLinearMap.id ℂ (LBond S → Mat)))
  rw [key w.1.2 sub, hY _ Φ Φ' hO hO' (seAdm_mono s₀ hΦ) (seAdm_mono s₀ hΦ') hU (hJ.mono s₀)]

end Proper

section Reads

variable {E E' E'' : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℂ E] [TopologicalSpace E']
  [AddCommMonoid E'] [Module ℂ E'] [TopologicalSpace E''] [AddCommMonoid E''] [Module ℂ E'']

omit [NeZero N] in
/-- A linked triple product reads the source through the `1`-form of its right factor. -/
theorem SEReads.trip3 {I₁ I₂ I₃ : Type} {ω₁ : I₁ → RWalk hD RW} {ω₂ : I₂ → RWalk hD RW} {ω₃ : I₃ → RWalk hD RW}
    (K₁ : I₁ → Quad S N → E' →L[ℂ] E) (K₂ : I₂ → Quad S N → E'' →L[ℂ] E') {K₃ : I₃ → Quad S N → E3 →L[ℂ] E''}
    (h₃ : SEReads ω₃ K₃) :
    SEReads (trip3W ω₁ ω₂ ω₃) (fun t Φ => (K₁ t.1.1 Φ).comp ((K₂ t.1.2.1 Φ).comp (K₃ t.1.2.2 Φ))) := by
  intro t Φ s s' hs
  have hl : (trip3W ω₁ ω₂ ω₃ t).last = (ω₃ t.1.2.2).last :=
    RWalk.last_of_append' (l := (ω₁ t.1.1).cubes ++ (ω₂ t.1.2.1).cubes)
      (by rw [trip3W_cubes, List.append_assoc])
  rw [hl] at hs
  show K₁ t.1.1 Φ (K₂ t.1.2.1 Φ (K₃ t.1.2.2 Φ s)) = K₁ t.1.1 Φ (K₂ t.1.2.1 Φ (K₃ t.1.2.2 Φ s'))
  rw [h₃ _ Φ s s' hs]

/-- The products `ℛ_{ι₁}⋯ℛ_{ιₙ}F_κ` read the source through the `1`-form of `F_κ`. -/
theorem SEReads.lwKP {IW' IV IF : Type} {ωW' : IW' → RWalk hD RW} {ωV : IV → RWalk hD RW} {ωF : IF → RWalk hD RW}
    (KW' : IW' → Quad S N → E3 →L[ℂ] F1) (KV : IV → Quad S N → F1 →L[ℂ] E3) {KF : IF → Quad S N → E3 →L[ℂ] F1}
    (hF : SEReads ωF KF) : SEReads (lwJPW ωW' ωV ωF) (lwKP (ωW' := ωW') (ωV := ωV) (ωF := ωF) KW' KV KF) := by
  intro w Φ s s' hs
  have hl : (lwJPW ωW' ωV ωF w).last = (ωF w.1.2).last := RWalk.last_of_append' (lwJPW_cubes ωW' ωV ωF w)
  rw [hl] at hs
  show lwProdR KW' KV w.1.1 Φ (KF w.1.2 Φ s) = lwProdR KW' KV w.1.1 Φ (KF w.1.2 Φ s')
  rw [hF _ Φ s s' hs]

/-- The union of `(F_κ)` and of the products `ℛ_{ι₁}⋯ℛ_{ιₙ}F_κ`. -/
theorem SEReads.lwKU {IW' IV IF : Type} {ωW' : IW' → RWalk hD RW} {ωV : IV → RWalk hD RW} {ωF : IF → RWalk hD RW}
    (KW' : IW' → Quad S N → E3 →L[ℂ] F1) (KV : IV → Quad S N → F1 →L[ℂ] E3) {KF : IF → Quad S N → E3 →L[ℂ] F1}
    (hF : SEReads ωF KF) :
    SEReads (Sum.elim ωF (lwJPW ωW' ωV ωF)) (lwKU (ωW' := ωW') (ωV := ωV) (ωF := ωF) KW' KV KF) :=
  hF.sumElim (SEReads.lwKP KW' KV hF)

end Reads

section BlockInverse

variable {G : GaugeGroup N} (hG : G.LieInput)

omit [NeZero N] in
/-- **`Γ_□`** of a family reading the configuration only reads the configuration only. -/
theorem uonly_biGam (γb : ℝ) {I : Type} {KY : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)}
    {ωY : I → RWalk hD RW} (hY : UOnly' KY) : UOnly' (fun sq Φ => biGam hG hD RW γb KY ωY sq Φ) := by
  intro sq Φ Φ' hU
  have eA : ∀ ι, Aterm hD hG γb KY ι Φ' = Aterm hD hG γb KY ι Φ := by
    rintro (ι | q)
    · exact hY ι Φ Φ' hU
    · rfl
  simp only [WalkFamilies.biGam, Γsh, Fsh, eA]

/-- **The terms of the block inverse** of a family reading the configuration only read the configuration only. -/
theorem uonly_biPK {RX : ℕ} (hRXW : RX ≤ RW) (γb : ℝ) {I : Type}
    {KY : I → Quad S N → (LBond S → Mat) →L[ℂ] (LBond S → Mat)} {ωY : I → RWalk hD RW} (hY : UOnly' KY) :
    UOnly' (biPK hG hD hRXW γb KY ωY) := by
  intro w Φ Φ' hU
  have eG : ∀ sq, biGam hG hD RW γb KY ωY sq Φ' = biGam hG hD RW γb KY ωY sq Φ :=
    fun sq => uonly_biGam hG γb hY sq Φ Φ' hU
  have eA : ∀ ι, Aterm hD hG γb KY ι Φ' = Aterm hD hG γb KY ι Φ := by
    rintro (ι | q)
    · exact hY ι Φ Φ' hU
    · rfl
  simp only [biPK, eG, eA]

end BlockInverse

end WalkFamilies
end CoreLean
